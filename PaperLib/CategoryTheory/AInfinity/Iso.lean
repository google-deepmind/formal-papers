module

public import TauCeti.CategoryTheory.AInfinity.Functor.QuasiEquivalence
public import TauCeti.CategoryTheory.AInfinity.Unit

import PaperLib.CategoryTheory.AInfinity.Homotopy
import PaperLib.CategoryTheory.AInfinity.Unital

/-!
# Isomorphisms of A-Infinity Functors and Inverse Construction

This module characterizes invertible `A∞` functors between uncurved nonunital `A∞` categories over
commutative rings and constructs their unique two-sided inverses:

1. **Isomorphisms of `A∞` functors**:
   `AInfinityFunctor.IsIso` defines two-sided invertibility in the category of `A∞` categories and
   `A∞` functors. Isomorphisms contain identities, are closed under composition, satisfy
   two-out-of-three cancellation, have bijective object and unary Hom maps, are quasi-fully
   faithful, and are quasi-equivalences whenever the target is cohomologically unital.
2. **Word-path compatibility of inverse bar maps and `AInfinityFunctor.inverse`**:
   given an `A∞` functor `ℱ : ℬ ⟶ 𝒞` whose object map `ℱ.obj` and unary Hom maps `ℱ.map X Y` are
   bijective, `AInfinityHom.isWordPathCompatible_taylor_inverse` proves that the inverse
   bar-coalgebra morphism of the induced total `A∞` morphism preserves composable and
   non-composable word spans along `(Equiv.ofBijective ℱ.obj hobj).symm`. Factoring through the
   induced category constructs the unique two-sided inverse `AInfinityFunctor.inverse`, yielding
   `AInfinityFunctor.isIso_iff : ℱ.IsIso ↔ Function.Bijective ℱ.obj ∧ ∀ X Y,
   Function.Bijective (ℱ.map X Y)` alongside `AInfinityStrictFunctor.inverse`, composition
   compatibility `AInfinityStrictFunctor.toAInfinityFunctor_comp`, and a sharpness witness over any
   `[Nontrivial R]` separating Hom-wise bijectivity and quasi-full faithfulness from `IsIso`.

## Main declarations

* `TauCeti.AInfinityFunctor.IsIso`, `TauCeti.AInfinityFunctor.isIso_def`,
  `TauCeti.AInfinityFunctor.isIso_id`, `TauCeti.AInfinityFunctor.IsIso.comp`,
  `TauCeti.AInfinityFunctor.IsIso.of_postcomp`, `TauCeti.AInfinityFunctor.IsIso.of_precomp`,
  `TauCeti.AInfinityFunctor.IsIso.obj_bijective`, `TauCeti.AInfinityFunctor.IsIso.map_bijective`,
  `TauCeti.AInfinityFunctor.IsIso.isQuasiFullyFaithful`,
  `TauCeti.AInfinityFunctor.IsIso.isQuasiEquivalence`
* `TauCeti.AInfinityHom.barMap_inverse_mem_composableWords`,
  `TauCeti.AInfinityHom.barMap_inverse_mem_nonComposableWords`,
  `TauCeti.AInfinityHom.isWordPathCompatible_taylor_inverse`
* `TauCeti.AInfinityFunctor.inverse`, `TauCeti.AInfinityFunctor.inverse_obj`,
  `TauCeti.AInfinityFunctor.homInclusion_inverse_map_apply`,
  `TauCeti.AInfinityFunctor.inverse_map`, `TauCeti.AInfinityFunctor.inverse_comp_cancel`,
  `TauCeti.AInfinityFunctor.comp_inverse_cancel`,
  `TauCeti.AInfinityFunctor.eq_inverse_of_comp_eq_id_left`,
  `TauCeti.AInfinityFunctor.eq_inverse_of_comp_eq_id_right`,
  `TauCeti.AInfinityFunctor.isIso_iff`
* `TauCeti.AInfinityStrictFunctor.toAInfinityFunctor_comp`,
  `TauCeti.AInfinityStrictFunctor.inverse`, `TauCeti.AInfinityStrictFunctor.inverse_obj`,
  `TauCeti.AInfinityStrictFunctor.inverse_comp_cancel`,
  `TauCeti.AInfinityStrictFunctor.comp_inverse_cancel`,
  `TauCeti.AInfinityStrictFunctor.isIso_toAInfinityFunctor_iff`,
  `TauCeti.AInfinityStrictFunctor.toAInfinityFunctor_inverse`,
  `TauCeti.AInfinityFunctor.exists_map_bijective_and_isQuasiFullyFaithful_and_not_isIso`
-/

public section

namespace TauCeti

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver ReducedTensorWords

universe u₁ u₂ u₃ v₁ v₂ v₃ w

/-! ### Part 1: Isomorphisms of `A∞` Functors -/

section FunctorIso

variable {R : Type w} [CommRing R]
  {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D] [GradedLinearQuiver.{u₃, v₃, w} R E]

namespace AInfinityFunctor

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} {𝒟 : AInfinityCategory R E}

/-- An `A∞` functor `ℱ : ℬ ⟶ 𝒞` is an **`A∞` isomorphism** if it admits a two-sided inverse `A∞`
functor `𝒢 : 𝒞 ⟶ ℬ` satisfying `𝒢.comp ℱ = AInfinityFunctor.id ℬ` and
`ℱ.comp 𝒢 = AInfinityFunctor.id 𝒞`. -/
def IsIso (ℱ : AInfinityFunctor ℬ 𝒞) : Prop :=
  ∃ 𝒢 : AInfinityFunctor 𝒞 ℬ,
    𝒢.comp ℱ = AInfinityFunctor.id ℬ ∧ ℱ.comp 𝒢 = AInfinityFunctor.id 𝒞

/-- Unfolding characterization of `AInfinityFunctor.IsIso`. -/
theorem isIso_def (ℱ : AInfinityFunctor ℬ 𝒞) :
    ℱ.IsIso ↔ ∃ 𝒢 : AInfinityFunctor 𝒞 ℬ,
      𝒢.comp ℱ = AInfinityFunctor.id ℬ ∧ ℱ.comp 𝒢 = AInfinityFunctor.id 𝒞 :=
  Iff.rfl

/-- The identity `A∞` functor on any `A∞` category is an `A∞` isomorphism. -/
@[simp]
theorem isIso_id (ℬ : AInfinityCategory R C) : (AInfinityFunctor.id ℬ).IsIso :=
  ⟨AInfinityFunctor.id ℬ, id_comp _, id_comp _⟩

namespace IsIso

/-- `A∞` functor isomorphisms are closed under composition. -/
theorem comp {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    (h𝒢 : 𝒢.IsIso) (hℱ : ℱ.IsIso) : (𝒢.comp ℱ).IsIso := by
  obtain ⟨𝒢', h𝒢₁, h𝒢₂⟩ := h𝒢
  obtain ⟨ℱ', hℱ₁, hℱ₂⟩ := hℱ
  refine ⟨ℱ'.comp 𝒢', ?_, ?_⟩
  · rw [AInfinityFunctor.comp_assoc, ← AInfinityFunctor.comp_assoc 𝒢 ℱ 𝒢', h𝒢₁, id_comp, hℱ₁]
  · rw [AInfinityFunctor.comp_assoc, ← AInfinityFunctor.comp_assoc ℱ' 𝒢' ℱ, hℱ₂, id_comp, h𝒢₂]

/-- Two-out-of-three left cancellation: if `𝒢 ∘ ℱ` and `𝒢` are `A∞` isomorphisms, then `ℱ` is an
`A∞` isomorphism. -/
theorem of_postcomp {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    (h𝒢 : 𝒢.IsIso) (h𝒢ℱ : (𝒢.comp ℱ).IsIso) : ℱ.IsIso := by
  obtain ⟨𝒢', h𝒢₁, h𝒢₂⟩ := h𝒢
  have h := (show 𝒢'.IsIso from ⟨𝒢, h𝒢₂, h𝒢₁⟩).comp h𝒢ℱ
  rwa [← AInfinityFunctor.comp_assoc, h𝒢₁, id_comp] at h

/-- Two-out-of-three right cancellation: if `𝒢 ∘ ℱ` and `ℱ` are `A∞` isomorphisms, then `𝒢` is an
`A∞` isomorphism. -/
theorem of_precomp {𝒢 : AInfinityFunctor 𝒞 𝒟} {ℱ : AInfinityFunctor ℬ 𝒞}
    (hℱ : ℱ.IsIso) (h𝒢ℱ : (𝒢.comp ℱ).IsIso) : 𝒢.IsIso := by
  obtain ⟨ℱ', hℱ₁, hℱ₂⟩ := hℱ
  have h := h𝒢ℱ.comp (show ℱ'.IsIso from ⟨ℱ, hℱ₂, hℱ₁⟩)
  rwa [AInfinityFunctor.comp_assoc, hℱ₂, comp_id] at h

/-- The object map of an `A∞` isomorphism is bijective. -/
theorem obj_bijective {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso) :
    Function.Bijective ℱ.obj := by
  obtain ⟨𝒢, h₁, h₂⟩ := hℱ
  exact Function.bijective_iff_has_inverse.2
    ⟨𝒢.obj, fun X ↦ congrArg (fun ℋ ↦ ℋ.obj X) h₁, fun Y ↦ congrArg (fun ℋ ↦ ℋ.obj Y) h₂⟩

/-- Every unary Hom map of an `A∞` isomorphism is bijective. -/
theorem map_bijective {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso) (X Y : C) :
    Function.Bijective (ℱ.map X Y) := by
  obtain ⟨𝒢, h₁, h₂⟩ := hℱ
  have hGF : ∀ X' : C, 𝒢.obj (ℱ.obj X') = X' := fun X' ↦ congrArg (fun ℋ ↦ ℋ.obj X') h₁
  have hinj : Function.Injective (ℱ.map X Y) := fun f₁ f₂ hf ↦ by
    have heq : (𝒢.comp ℱ).map X Y f₁ = (𝒢.comp ℱ).map X Y f₂ := by
      rw [comp_map_apply, comp_map_apply, hf]
    rwa [h₁, id_map_apply, id_map_apply] at heq
  refine ⟨hinj, fun g ↦ ?_⟩
  have hX : 𝒢.obj (ℱ.obj X) = X := hGF X
  have hY : 𝒢.obj (ℱ.obj Y) = Y := hGF Y
  refine ⟨hX ▸ hY ▸ 𝒢.map (ℱ.obj X) (ℱ.obj Y) g, homInclusion_injective (ℱ.obj X) (ℱ.obj Y) ?_⟩
  have hcast : ∀ (X₀ Y₀ : C) (pX : X₀ = X) (pY : Y₀ = Y) (m : homModule (R := R) X₀ Y₀),
      homInclusion (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y (pX ▸ pY ▸ m)) =
        homInclusion (ℱ.obj X₀) (ℱ.obj Y₀) (ℱ.map X₀ Y₀ m) := by
    intro X₀ Y₀ pX pY m; cases pX; cases pY; rfl
  rw [hcast _ _ hX hY (𝒢.map (ℱ.obj X) (ℱ.obj Y) g), ← comp_map_apply]
  have hcomp_eq : homInclusion ((ℱ.comp 𝒢).obj (ℱ.obj X)) ((ℱ.comp 𝒢).obj (ℱ.obj Y))
        ((ℱ.comp 𝒢).map (ℱ.obj X) (ℱ.obj Y) g) =
      homInclusion ((AInfinityFunctor.id 𝒞).obj (ℱ.obj X))
        ((AInfinityFunctor.id 𝒞).obj (ℱ.obj Y))
        ((AInfinityFunctor.id 𝒞).map (ℱ.obj X) (ℱ.obj Y) g) := by rw [h₂]
  rwa [id_map_apply] at hcomp_eq

/-- Every `A∞` isomorphism is quasi-fully faithful. -/
theorem isQuasiFullyFaithful {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso) :
    ℱ.IsQuasiFullyFaithful := by
  refine ℱ.isQuasiFullyFaithful_iff.2 fun X Y ↦ ⟨fun f _ hf ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨h, hh⟩ := hf
    obtain ⟨k, rfl⟩ := (hℱ.map_bijective X Y).2 h
    rw [← ℱ.map_homDifferential] at hh
    exact ⟨k, (hℱ.map_bijective X Y).1 hh⟩
  · obtain ⟨f, rfl⟩ := (hℱ.map_bijective X Y).2 g
    exact ⟨f, (hℱ.map_bijective X Y).1 (by rw [ℱ.map_homDifferential, hg, map_zero]),
      by rw [sub_self]; exact zero_mem _⟩

/-- Every `A∞` isomorphism into a cohomologically unital `A∞` category is a quasi-equivalence. -/
theorem isQuasiEquivalence {ℱ : AInfinityFunctor ℬ 𝒞} (hℱ : ℱ.IsIso)
    (h𝒞 : 𝒞.CohomologicallyUnital) : ℱ.IsQuasiEquivalence h𝒞 :=
  hℱ.isQuasiFullyFaithful.isQuasiEquivalence_of_surjective hℱ.obj_bijective.2

end IsIso

end AInfinityFunctor

/-! ### Part 2: Word-Path Compatibility of Inverse `A∞` Morphisms -/

private theorem homInclusion_homProjection_apply_of_mem_range (e : C ≃ D)
    {Θ : TotalHom R C →ₗ[R] TotalHom R D}
    (hΘ : ∀ (X Y : C) (f : homModule (R := R) X Y),
      Θ (homInclusion X Y f) ∈ LinearMap.range (homInclusion (R := R) (e X) (e Y)))
    (X Y : C) (x : TotalHom R C) :
    homInclusion (R := R) (e X) (e Y) (homProjection (R := R) (e X) (e Y) (Θ x)) =
      Θ (homInclusion X Y (homProjection X Y x)) := by
  induction x using totalHom_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homInclusion X' Y' g =>
    by_cases h : (X', Y') = (X, Y)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [homProjection_homInclusion, homInclusion_homProjection_of_mem_range (hΘ X' Y' g)]
    · obtain ⟨k, hk⟩ := hΘ X' Y' g
      have hne : (e X', e Y') ≠ (e X, e Y) := fun he ↦
        h (Prod.ext (e.injective (Prod.mk.inj he).1) (e.injective (Prod.mk.inj he).2))
      rw [← hk, homProjection_homInclusion_of_ne hne, homProjection_homInclusion_of_ne h,
        map_zero, map_zero, map_zero]

private theorem linearEquiv_symm_homInclusion_mem_range (e : C ≃ D)
    {Θ : TotalHom R C →ₗ[R] TotalHom R D} (hbij : Function.Bijective Θ)
    (hΘ : ∀ (X Y : C) (f : homModule (R := R) X Y),
      Θ (homInclusion X Y f) ∈ LinearMap.range (homInclusion (R := R) (e X) (e Y)))
    (U V : D) (k : homModule (R := R) U V) :
    (LinearEquiv.ofBijective Θ hbij).symm (homInclusion U V k) ∈
      LinearMap.range (homInclusion (R := R) (e.symm U) (e.symm V)) := by
  set L := LinearEquiv.ofBijective Θ hbij
  set x := L.symm (homInclusion U V k)
  have hΘx : Θ x = homInclusion U V k := L.apply_symm_apply (homInclusion U V k)
  refine ⟨homProjection (e.symm U) (e.symm V) x, totalHom_ext fun X Y ↦ ?_⟩
  by_cases h : (e.symm U, e.symm V) = (X, Y)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact homProjection_homInclusion _ _ _
  · rw [homProjection_homInclusion_of_ne h]
    symm
    apply homInclusion_injective X Y
    rw [map_zero]
    apply hbij.1
    rw [map_zero, ← homInclusion_homProjection_apply_of_mem_range e hΘ X Y x, hΘx]
    have hne : (U, V) ≠ (e X, e Y) := fun he ↦
      h (Prod.ext (by rw [(Prod.mk.inj he).1, e.symm_apply_apply])
        (by rw [(Prod.mk.inj he).2, e.symm_apply_apply]))
    rw [homProjection_homInclusion_of_ne hne, map_zero]

namespace AInfinityHom

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

private theorem inverse_linearEquiv_symm_mem_range (e : C ≃ D)
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)
    (hft : IsWordPathCompatible e f.taylor)
    (hf₁ : Function.Bijective (letter R (TotalHom R D) ∘ₗ f.barMap ∘ₗ ofLetter R (TotalHom R C)))
    (U' V' : D) (k : homModule (R := R) U' V') :
    (LinearEquiv.ofBijective _ hf₁).symm.toLinearMap (homInclusion U' V' k) ∈
      LinearMap.range (homInclusion (R := R) (e.symm U') (e.symm V')) :=
  linearEquiv_symm_homInclusion_mem_range e hf₁ (fun X Y g ↦ by
    rw [LinearMap.congr_fun f.letter_comp_barMap_comp_ofLetter (homInclusion X Y g),
      linearPart_apply]
    exact hft.mem_range_of_mem_composableWords
      (ofLetter_mem_composableWords (LinearMap.mem_range_self _ g))) U' V' k

/-- If `f : ℬ.toAInfinityAlgebra ⟶ 𝒞.toAInfinityAlgebra` has path-compatible Taylor map along an
object equivalence `e : C ≃ D` and bijective linear part, then the bar map of `f.inverse hf` maps
composable words from `U` to `V` into composable words from `e.symm U` to `e.symm V`. -/
theorem barMap_inverse_mem_composableWords (e : C ≃ D)
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)
    (hft : IsWordPathCompatible e f.taylor) (hf : Function.Bijective f.linearPart)
    {U V : D} {w : ReducedTensorWords R (TotalHom R D)} (hw : w ∈ composableWords R U V) :
    (f.inverse hf).barMap w ∈ composableWords R (e.symm U) (e.symm V) := by
  have hf₁ : Function.Bijective
      (letter R (TotalHom R D) ∘ₗ f.barMap ∘ₗ ofLetter R (TotalHom R C)) := by
    rwa [f.letter_comp_barMap_comp_ofLetter]
  set L := LinearEquiv.ofBijective _ hf₁
  have hLsymm := f.inverse_linearEquiv_symm_mem_range e hft hf₁
  set G := ReducedTensorWords.map (R := R) L.symm.toLinearMap ∘ₗ f.barMap
  have hG : IsCoalgHom R G := (isCoalgHom_map L.symm.toLinearMap).comp f.isCoalgHom_barMap
  have hG₁ : G ∘ₗ ofLetter R (TotalHom R C) = ofLetter R (TotalHom R C) :=
    f.isCoalgHom_barMap.map_symm_comp_comp_ofLetter hf₁
  have hpres : (composableWords R (e.symm U) (e.symm V)).map G ≤
      composableWords R (e.symm U) (e.symm V) := by
    rintro _ ⟨z, hz, rfl⟩
    have hbz : f.barMap z ∈ composableWords R (e (e.symm U)) (e (e.symm V)) := by
      rw [f.barMap_eq_coalgHom]; exact hft.coalgHom_mem_composableWords hz
    have hmz := map_mem_composableWords hLsymm hbz
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hmz
  have hu : ReducedTensorWords.map (R := R) L.symm.toLinearMap w ∈
      (composableWords R (e.symm U) (e.symm V)).map G := by
    rw [hG.map_eq_of_map_le hG₁ hpres]; exact map_mem_composableWords hLsymm hw
  obtain ⟨z, hz, hGz⟩ := hu
  rw [barMap_inverse, ← (ReducedTensorWords.map_bijective R L.symm).1 hGz,
    LinearEquiv.coe_toLinearMap, f.barEquiv_symm_barMap hf]
  exact hz

/-- If `f : ℬ.toAInfinityAlgebra ⟶ 𝒞.toAInfinityAlgebra` has path-compatible Taylor map along an
object equivalence `e : C ≃ D` and bijective linear part, then the bar map of `f.inverse hf` maps
non-composable words into non-composable words. -/
theorem barMap_inverse_mem_nonComposableWords (e : C ≃ D)
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)
    (hft : IsWordPathCompatible e f.taylor) (hf : Function.Bijective f.linearPart)
    {w : ReducedTensorWords R (TotalHom R D)} (hw : w ∈ nonComposableWords R D) :
    (f.inverse hf).barMap w ∈ nonComposableWords R C := by
  have hf₁ : Function.Bijective
      (letter R (TotalHom R D) ∘ₗ f.barMap ∘ₗ ofLetter R (TotalHom R C)) := by
    rwa [f.letter_comp_barMap_comp_ofLetter]
  set L := LinearEquiv.ofBijective _ hf₁
  have hLsymm := f.inverse_linearEquiv_symm_mem_range e hft hf₁
  set G := ReducedTensorWords.map (R := R) L.symm.toLinearMap ∘ₗ f.barMap
  have hG : IsCoalgHom R G := (isCoalgHom_map L.symm.toLinearMap).comp f.isCoalgHom_barMap
  have hG₁ : G ∘ₗ ofLetter R (TotalHom R C) = ofLetter R (TotalHom R C) :=
    f.isCoalgHom_barMap.map_symm_comp_comp_ofLetter hf₁
  have hpres : (nonComposableWords R C).map G ≤ nonComposableWords R C := by
    rintro _ ⟨z, hz, rfl⟩
    have hbz : f.barMap z ∈ nonComposableWords R D := by
      rw [f.barMap_eq_coalgHom]; exact hft.coalgHom_mem_nonComposableWords e.injective hz
    exact map_mem_nonComposableWords hLsymm e.symm.injective hbz
  have hu : ReducedTensorWords.map (R := R) L.symm.toLinearMap w ∈
      (nonComposableWords R C).map G := by
    rw [hG.map_eq_of_map_le hG₁ hpres]; exact map_mem_nonComposableWords hLsymm e.symm.injective hw
  obtain ⟨z, hz, hGz⟩ := hu
  rw [barMap_inverse, ← (ReducedTensorWords.map_bijective R L.symm).1 hGz,
    LinearEquiv.coe_toLinearMap, f.barEquiv_symm_barMap hf]
  exact hz

/-- **Word-path compatibility of inverse `A∞` morphisms**: if
`f : ℬ.toAInfinityAlgebra ⟶ 𝒞.toAInfinityAlgebra` has path-compatible Taylor map along `e : C ≃ D`
and bijective linear part, then `(f.inverse hf).taylor` is word-path-compatible along `e.symm`. -/
theorem isWordPathCompatible_taylor_inverse (e : C ≃ D)
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)
    (hft : IsWordPathCompatible e f.taylor) (hf : Function.Bijective f.linearPart) :
    IsWordPathCompatible e.symm (f.inverse hf).taylor where
  mem_range_of_mem_composableWords hw := by
    rw [taylor_def, LinearMap.comp_apply]
    exact isWordPathCompatible_letter.mem_range_of_mem_composableWords
      (f.barMap_inverse_mem_composableWords e hft hf hw)
  eq_zero_of_mem_nonComposableWords hw := by
    rw [taylor_def, LinearMap.comp_apply]
    exact isWordPathCompatible_letter.eq_zero_of_mem_nonComposableWords
      (f.barMap_inverse_mem_nonComposableWords e hft hf hw)

end AInfinityHom

/-! ### Part 3: The Inverse `A∞` Functor and Characterization of `A∞` Isomorphisms -/

namespace AInfinityFunctor

section Inverse

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} (ℱ : AInfinityFunctor ℬ 𝒞)

private noncomputable def totalHomOfInjective (hinj : Function.Injective ℱ.obj) :
    AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra :=
  (𝒞.inducedInclusion hinj).toAInfinityHom.comp ℱ.toAInfinityHom

private theorem taylor_totalHomOfInjective (hinj : Function.Injective ℱ.obj) :
    (ℱ.totalHomOfInjective hinj).taylor = totalHomMap R ℱ.obj ∘ₗ ℱ.toAInfinityHom.taylor := by
  rw [totalHomOfInjective, AInfinityStrictHom.taylor_toAInfinityHom_comp,
    AInfinityCategory.inducedInclusion_toLinearMap]

private theorem linearPart_totalHomOfInjective (hinj : Function.Injective ℱ.obj) :
    (ℱ.totalHomOfInjective hinj).linearPart =
      totalHomMap R ℱ.obj ∘ₗ ℱ.toAInfinityHom.linearPart := by
  rw [totalHomOfInjective, AInfinityHom.linearPart_comp,
    AInfinityStrictHom.linearPart_toAInfinityHom, AInfinityCategory.inducedInclusion_toLinearMap]

private theorem isWordPathCompatible_totalHomOfInjective (hinj : Function.Injective ℱ.obj) :
    IsWordPathCompatible ℱ.obj (ℱ.totalHomOfInjective hinj).taylor where
  mem_range_of_mem_composableWords {X Y w} hw := by
    obtain ⟨g, hg⟩ := ℱ.isWordPathCompatible_taylor.mem_range_of_mem_composableWords hw
    rw [ℱ.taylor_totalHomOfInjective hinj, LinearMap.comp_apply, ← hg, totalHomMap_homInclusion]
    exact LinearMap.mem_range_self _ g
  eq_zero_of_mem_nonComposableWords {w} hw := by
    rw [ℱ.taylor_totalHomOfInjective hinj, LinearMap.comp_apply,
      ℱ.isWordPathCompatible_taylor.eq_zero_of_mem_nonComposableWords hw, map_zero]

private theorem linearPart_toAInfinityHom_bijective
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) :
    Function.Bijective ℱ.toAInfinityHom.linearPart := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ totalHom_ext fun X Y ↦ ?_, fun y ↦ ?_⟩
  · rw [map_zero]
    exact (hmap X Y).1 (by rw [map_zero, ← ℱ.homProjection_linearPart X Y x, hx, map_zero])
  · induction y using totalHom_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv
      exact ⟨u' + v', map_add _ _ _⟩
    | homInclusion X Y g =>
      obtain ⟨f, rfl⟩ := (hmap X.obj Y.obj).2 g
      exact ⟨homInclusion X.obj Y.obj f, (ℱ.homInclusion_map X.obj Y.obj f).symm⟩

private theorem linearPart_totalHomOfInjective_bijective (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) :
    Function.Bijective (ℱ.totalHomOfInjective hobj.1).linearPart := by
  rw [ℱ.linearPart_totalHomOfInjective hobj.1, LinearMap.coe_comp]
  have htot : Function.Bijective (totalHomMap R ℱ.obj) :=
    ⟨totalHomMap_injective hobj.1, totalHomMap_surjective hobj.2⟩
  exact htot.comp (ℱ.linearPart_toAInfinityHom_bijective hmap)

private theorem isWordPathCompatible_inverse_totalHomOfInjective
    (hobj : Function.Bijective ℱ.obj) (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) :
    IsWordPathCompatible (Equiv.ofBijective ℱ.obj hobj).symm
      ((ℱ.totalHomOfInjective hobj.1).inverse
        (ℱ.linearPart_totalHomOfInjective_bijective hobj hmap)).taylor :=
  (ℱ.totalHomOfInjective hobj.1).isWordPathCompatible_taylor_inverse
    (Equiv.ofBijective ℱ.obj hobj) (ℱ.isWordPathCompatible_totalHomOfInjective hobj.1)
    (ℱ.linearPart_totalHomOfInjective_bijective hobj hmap)

/-- **The inverse `A∞` functor** of an `A∞` functor `ℱ : ℬ ⟶ 𝒞` with bijective object map and
bijective unary Hom maps. -/
noncomputable def inverse (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) : AInfinityFunctor 𝒞 ℬ :=
  ofAInfinityHom
    ((ℱ.totalHomOfInjective hobj.1).inverse
      (ℱ.linearPart_totalHomOfInjective_bijective hobj hmap))
    (Equiv.ofBijective ℱ.obj hobj).symm.injective
    (ℱ.isWordPathCompatible_inverse_totalHomOfInjective hobj hmap)

/-- The object map of `ℱ.inverse` is `(Equiv.ofBijective ℱ.obj hobj).symm`. -/
@[simp]
theorem inverse_obj (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) (Y : D) :
    (ℱ.inverse hobj hmap).obj Y = (Equiv.ofBijective ℱ.obj hobj).symm Y :=
  (rfl)

/-- On `(ℱ.obj X, ℱ.obj Y)`, the unary Hom map of `ℱ.inverse` reverses `ℱ.map X Y` after
transporting along the canonical object-bijection round-trip. -/
theorem homInclusion_inverse_map_apply (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) (X Y : C)
    (f : homModule (R := R) X Y) :
    homInclusion ((ℱ.inverse hobj hmap).obj (ℱ.obj X)) ((ℱ.inverse hobj hmap).obj (ℱ.obj Y))
        ((ℱ.inverse hobj hmap).map (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y f)) =
      homInclusion X Y f := by
  rw [inverse, homInclusion_map_ofAInfinityHom, AInfinityHom.linearPart_inverse]
  have hf_eq : (ℱ.totalHomOfInjective hobj.1).linearPart (homInclusion X Y f) =
      homInclusion (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y f) := by
    rw [ℱ.linearPart_totalHomOfInjective hobj.1, LinearMap.comp_apply, ← ℱ.homInclusion_map,
      totalHomMap_homInclusion]
  rw [← hf_eq]
  exact (LinearEquiv.ofBijective _ _).symm_apply_apply (homInclusion X Y f)

/-- Evaluating the unary map of `ℱ.inverse` on `g : ℱ.obj X ⟶ ℱ.obj Y` recovers the inverse linear
equivalence of `ℱ.map X Y` inside the total morphism module. -/
theorem inverse_map (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) (X Y : C)
    (g : homModule (R := R) (ℱ.obj X) (ℱ.obj Y)) :
    homInclusion ((ℱ.inverse hobj hmap).obj (ℱ.obj X)) ((ℱ.inverse hobj hmap).obj (ℱ.obj Y))
        ((ℱ.inverse hobj hmap).map (ℱ.obj X) (ℱ.obj Y) g) =
      homInclusion X Y ((LinearEquiv.ofBijective (ℱ.map X Y) (hmap X Y)).symm g) := by
  obtain ⟨f, rfl⟩ := (hmap X Y).2 g
  rw [LinearEquiv.ofBijective_symm_apply_apply,
    ℱ.homInclusion_inverse_map_apply hobj hmap X Y f]

private theorem totalHomOfInjective_comp {ℰ : AInfinityCategory R E}
    (𝒢 : AInfinityFunctor 𝒞 ℰ) (h𝒢 : Function.Injective 𝒢.obj)
    (hℱ : Function.Injective ℱ.obj) (h𝒢ℱ : Function.Injective (𝒢.comp ℱ).obj) :
    (𝒢.comp ℱ).totalHomOfInjective h𝒢ℱ =
      (𝒢.totalHomOfInjective h𝒢).comp (ℱ.totalHomOfInjective hℱ) := by
  apply AInfinityHom.ext
  have hL : ((𝒢.comp ℱ).totalHomOfInjective h𝒢ℱ).taylor =
      totalHomMap R (𝒢.obj ∘ ℱ.obj) ∘ₗ (𝒢.inducedHom ℱ.obj).taylor ∘ₗ
        ℱ.toAInfinityHom.barMap := by
    rw [taylor_totalHomOfInjective]
    change totalHomMap R (𝒢.obj ∘ ℱ.obj) ∘ₗ
      AInfinityHom.taylor ((𝒢.inducedHom ℱ.obj).comp ℱ.toAInfinityHom) = _
    rw [AInfinityHom.taylor_comp]
  have hR : ((𝒢.totalHomOfInjective h𝒢).comp (ℱ.totalHomOfInjective hℱ)).taylor =
      totalHomMap R 𝒢.obj ∘ₗ 𝒢.toAInfinityHom.taylor ∘ₗ
        ReducedTensorWords.map (R := R) (totalHomMap R ℱ.obj) ∘ₗ ℱ.toAInfinityHom.barMap := by
    rw [AInfinityHom.taylor_comp, 𝒢.taylor_totalHomOfInjective h𝒢, totalHomOfInjective,
      AInfinityHom.barMap_comp, AInfinityStrictHom.barMap_toAInfinityHom,
      AInfinityStrictHom.barMap_def, AInfinityCategory.inducedInclusion_toLinearMap]
    simp only [LinearMap.comp_assoc]
  rw [hL, hR]
  suffices hmid : totalHomMap R (𝒢.obj ∘ ℱ.obj) ∘ₗ (𝒢.inducedHom ℱ.obj).taylor =
      totalHomMap R 𝒢.obj ∘ₗ 𝒢.toAInfinityHom.taylor ∘ₗ
        ReducedTensorWords.map (R := R) (totalHomMap R ℱ.obj) by
    change (totalHomMap R (𝒢.obj ∘ ℱ.obj) ∘ₗ (𝒢.inducedHom ℱ.obj).taylor) ∘ₗ
        ℱ.toAInfinityHom.barMap = _
    rw [hmid]; simp only [LinearMap.comp_assoc]
  refine linearMap_ext_composableWords (fun X Y w hw ↦ ?_) (fun w hw ↦ ?_)
  · exact AInfinityFunctor.Homotopy.totalHomMap_inducedHom_taylor 𝒢 ℱ.obj hw
  · have h₁ : IsWordPathCompatible
        (fun X : InducedQuiver D ℱ.obj ↦ (⟨X.obj⟩ : InducedQuiver E (𝒢.obj ∘ ℱ.obj)))
        (𝒢.inducedHom ℱ.obj).taylor :=
      (𝒢.inducedHom ℱ.obj).isWordPathCompatible_taylor_iff.2 fun n _ ↦
        𝒢.isPathCompatible_component_inducedHom ℱ.obj n
    have h₂ : ReducedTensorWords.map (R := R) (totalHomMap R ℱ.obj) w ∈
        nonComposableWords R D :=
      map_mem_nonComposableWords
        (fun X Y f ↦ by rw [totalHomMap_homInclusion]; exact LinearMap.mem_range_self _ _)
        (fun X Y h ↦ InducedQuiver.ext (hℱ h)) hw
    simp only [LinearMap.comp_apply, h₁.eq_zero_of_mem_nonComposableWords hw,
      𝒢.isWordPathCompatible_taylor.eq_zero_of_mem_nonComposableWords h₂, map_zero]

private theorem totalHomOfInjective_id
    (hinj : Function.Injective (AInfinityFunctor.id ℬ).obj) :
    (AInfinityFunctor.id ℬ).totalHomOfInjective hinj =
      AInfinityHom.id ℬ.toAInfinityAlgebra := by
  apply AInfinityHom.ext
  rw [taylor_totalHomOfInjective, AInfinityHom.taylor_id]
  have ht : (AInfinityFunctor.id ℬ).toAInfinityHom.taylor =
      (AInfinityFunctor.id ℬ).toAInfinityHom.linearPart ∘ₗ letter R (TotalHom R C) := by
    change (AInfinityStrictFunctor.id ℬ).totalHom.toAInfinityHom.taylor =
      (AInfinityStrictFunctor.id ℬ).totalHom.toAInfinityHom.linearPart ∘ₗ letter R (TotalHom R C)
    rw [AInfinityStrictHom.taylor_toAInfinityHom, AInfinityStrictHom.linearPart_toAInfinityHom]
  rw [ht, ← LinearMap.comp_assoc]
  suffices hlin : totalHomMap R (AInfinityFunctor.id ℬ).obj ∘ₗ
      (AInfinityFunctor.id ℬ).toAInfinityHom.linearPart = LinearMap.id by
    rw [hlin, LinearMap.id_comp]
  refine totalHom_linearMap_ext fun X Y f ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← homInclusion_map, totalHomMap_homInclusion,
    id_map_apply]
  rfl

private theorem totalHomOfInjective_ofAInfinityHom {F : C → D}
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)
    (hF : Function.Injective F) (hf : IsWordPathCompatible F f.taylor)
    (hinj : Function.Injective (ofAInfinityHom f hF hf).obj) :
    (ofAInfinityHom f hF hf).totalHomOfInjective hinj = f := by
  have heq : hinj = hF := Subsingleton.elim _ _
  dsimp only [totalHomOfInjective]
  change (𝒞.inducedInclusion hinj).toAInfinityHom.comp (f.liftInduced hF hf) = f
  rw [heq]
  exact f.inducedInclusion_comp_liftInduced hF hf

private theorem eq_of_obj_eq_of_totalHomOfInjective_eq {ℱ₁ ℱ₂ : AInfinityFunctor ℬ 𝒞}
    (hobj : ℱ₁.obj = ℱ₂.obj) (hinj₁ : Function.Injective ℱ₁.obj)
    (hinj₂ : Function.Injective ℱ₂.obj)
    (htot : ℱ₁.totalHomOfInjective hinj₁ = ℱ₂.totalHomOfInjective hinj₂) :
    ℱ₁ = ℱ₂ := by
  cases ℱ₁ with
  | mk F₁ f₁ hp₁ =>
    cases ℱ₂ with
    | mk F₂ f₂ hp₂ =>
      dsimp only at hobj; subst hobj
      refine AInfinityFunctor.ext rfl (heq_of_eq (AInfinityHom.ext ?_))
      have h := congrArg AInfinityHom.taylor htot
      rw [taylor_totalHomOfInjective, taylor_totalHomOfInjective] at h
      exact LinearMap.ext fun w ↦ totalHomMap_injective hinj₁ (LinearMap.congr_fun h w)

private theorem inverse_totalHomOfInjective (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y))
    (hinj_inv : Function.Injective (ℱ.inverse hobj hmap).obj) :
    (ℱ.inverse hobj hmap).totalHomOfInjective hinj_inv =
      (ℱ.totalHomOfInjective hobj.1).inverse
        (ℱ.linearPart_totalHomOfInjective_bijective hobj hmap) :=
  totalHomOfInjective_ofAInfinityHom
    ((ℱ.totalHomOfInjective hobj.1).inverse
      (ℱ.linearPart_totalHomOfInjective_bijective hobj hmap))
    (Equiv.ofBijective ℱ.obj hobj).symm.injective
    (ℱ.isWordPathCompatible_inverse_totalHomOfInjective hobj hmap) hinj_inv

/-- **Left-inverse cancellation**: `ℱ.inverse hobj hmap` is a strict left inverse to `ℱ`. -/
@[simp]
theorem inverse_comp_cancel (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) :
    (ℱ.inverse hobj hmap).comp ℱ = AInfinityFunctor.id ℬ := by
  have hinj : Function.Injective ℱ.obj := hobj.1
  have hobj_eq : ((ℱ.inverse hobj hmap).comp ℱ).obj = (AInfinityFunctor.id ℬ).obj :=
    funext fun X ↦ by
      rw [comp_obj, inverse_obj, id_obj]; exact (Equiv.ofBijective ℱ.obj hobj).symm_apply_apply X
  have hinj_inv : Function.Injective (ℱ.inverse hobj hmap).obj := fun Y₁ Y₂ hY ↦ by
    rw [inverse_obj, inverse_obj] at hY; exact (Equiv.ofBijective ℱ.obj hobj).symm.injective hY
  have hinj_comp : Function.Injective ((ℱ.inverse hobj hmap).comp ℱ).obj :=
    fun _ _ hX ↦ hinj (hinj_inv hX)
  have hinj_id : Function.Injective (AInfinityFunctor.id ℬ).obj := fun _ _ h ↦ h
  refine eq_of_obj_eq_of_totalHomOfInjective_eq hobj_eq hinj_comp hinj_id ?_
  rw [totalHomOfInjective_comp ℱ (ℱ.inverse hobj hmap) hinj_inv hinj hinj_comp,
    ℱ.inverse_totalHomOfInjective hobj hmap hinj_inv, AInfinityHom.inverse_comp_cancel,
    totalHomOfInjective_id]

/-- **Right-inverse cancellation**: `ℱ.inverse hobj hmap` is a strict right inverse to `ℱ`. -/
@[simp]
theorem comp_inverse_cancel (hobj : Function.Bijective ℱ.obj)
    (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y)) :
    ℱ.comp (ℱ.inverse hobj hmap) = AInfinityFunctor.id 𝒞 := by
  have hinj : Function.Injective ℱ.obj := hobj.1
  have hobj_eq : (ℱ.comp (ℱ.inverse hobj hmap)).obj = (AInfinityFunctor.id 𝒞).obj :=
    funext fun Y ↦ by
      rw [comp_obj, inverse_obj, id_obj]; exact (Equiv.ofBijective ℱ.obj hobj).apply_symm_apply Y
  have hinj_inv : Function.Injective (ℱ.inverse hobj hmap).obj := fun Y₁ Y₂ hY ↦ by
    rw [inverse_obj, inverse_obj] at hY; exact (Equiv.ofBijective ℱ.obj hobj).symm.injective hY
  have hinj_comp : Function.Injective (ℱ.comp (ℱ.inverse hobj hmap)).obj :=
    fun _ _ hY ↦ hinj_inv (hinj hY)
  have hinj_id : Function.Injective (AInfinityFunctor.id 𝒞).obj := fun _ _ h ↦ h
  refine eq_of_obj_eq_of_totalHomOfInjective_eq hobj_eq hinj_comp hinj_id ?_
  rw [totalHomOfInjective_comp (ℱ.inverse hobj hmap) ℱ hinj hinj_inv hinj_comp,
    ℱ.inverse_totalHomOfInjective hobj hmap hinj_inv, AInfinityHom.comp_inverse_cancel,
    totalHomOfInjective_id]

/-- Any left inverse of `ℱ` equals `ℱ.inverse hobj hmap`. -/
theorem eq_inverse_of_comp_eq_id_left {𝒢 : AInfinityFunctor 𝒞 ℬ}
    (hobj : Function.Bijective ℱ.obj) (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y))
    (h : 𝒢.comp ℱ = AInfinityFunctor.id ℬ) :
    𝒢 = ℱ.inverse hobj hmap := by
  rw [← comp_id 𝒢, ← ℱ.comp_inverse_cancel hobj hmap, ← comp_assoc, h, id_comp]

/-- Any right inverse of `ℱ` equals `ℱ.inverse hobj hmap`. -/
theorem eq_inverse_of_comp_eq_id_right {𝒢 : AInfinityFunctor 𝒞 ℬ}
    (hobj : Function.Bijective ℱ.obj) (hmap : ∀ X Y : C, Function.Bijective (ℱ.map X Y))
    (h : ℱ.comp 𝒢 = AInfinityFunctor.id 𝒞) :
    𝒢 = ℱ.inverse hobj hmap := by
  rw [← id_comp 𝒢, ← ℱ.inverse_comp_cancel hobj hmap, comp_assoc, h, comp_id]

/-- **Characterization of `A∞` functor isomorphisms**: an `A∞` functor `ℱ : ℬ ⟶ 𝒞` is an `A∞`
isomorphism if and only if its object map `ℱ.obj` is bijective and its unary Hom map `ℱ.map X Y`
is bijective for every pair of objects `X, Y`. -/
theorem isIso_iff :
    ℱ.IsIso ↔ Function.Bijective ℱ.obj ∧ ∀ X Y : C, Function.Bijective (ℱ.map X Y) :=
  ⟨fun h ↦ ⟨h.obj_bijective, h.map_bijective⟩,
    fun ⟨hobj, hmap⟩ ↦
      ⟨ℱ.inverse hobj hmap, ℱ.inverse_comp_cancel hobj hmap, ℱ.comp_inverse_cancel hobj hmap⟩⟩

end Inverse

end AInfinityFunctor

/-! ### Part 4: Strict `A∞` Functor Composition Compatibility and Inverses -/

namespace AInfinityStrictFunctor

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} {𝒟 : AInfinityCategory R E}

/-- Passing from strict `A∞` functors to general `A∞` functors commutes with composition. -/
@[simp]
theorem toAInfinityFunctor_comp (G : AInfinityStrictFunctor 𝒞 𝒟)
    (F : AInfinityStrictFunctor ℬ 𝒞) :
    (G.comp F).toAInfinityFunctor = G.toAInfinityFunctor.comp F.toAInfinityFunctor := by
  refine AInfinityFunctor.ext rfl (heq_of_eq ?_)
  let s_comp : AInfinityStrictHom ℬ.toAInfinityAlgebra
      (𝒟.induced (G.obj ∘ F.obj)).toAInfinityAlgebra := (G.comp F).totalHom
  let g_ind : AInfinityHom (𝒞.induced F.obj).toAInfinityAlgebra
      (𝒟.induced (G.obj ∘ F.obj)).toAInfinityAlgebra := G.toAInfinityFunctor.inducedHom F.obj
  let f_strict : AInfinityStrictHom ℬ.toAInfinityAlgebra (𝒞.induced F.obj).toAInfinityAlgebra :=
    F.totalHom
  change s_comp.toAInfinityHom = g_ind.comp f_strict.toAInfinityHom
  apply AInfinityHom.ext_component
  intro n
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [s_comp.toAInfinityHom.component_one, (g_ind.comp f_strict.toAInfinityHom).component_one,
      s_comp.linearPart_toAInfinityHom, g_ind.linearPart_comp f_strict.toAInfinityHom,
      f_strict.linearPart_toAInfinityHom]
    congr 1
    refine totalHom_linearMap_ext fun X Y f ↦ ?_
    have hs : s_comp.toLinearMap (homInclusion X Y f) =
        homInclusion (R := R) (C := InducedQuiver E (G.obj ∘ F.obj)) ⟨X⟩ ⟨Y⟩
          (G.map (F.obj X) (F.obj Y) (F.map X Y f)) := (G.comp F).totalHom_homInclusion X Y f
    have hf : f_strict.toLinearMap (homInclusion X Y f) =
        homInclusion (R := R) (C := InducedQuiver D F.obj) ⟨X⟩ ⟨Y⟩ (F.map X Y f) :=
      F.totalHom_homInclusion X Y f
    have hg : g_ind.linearPart
          (homInclusion (R := R) (C := InducedQuiver D F.obj) ⟨X⟩ ⟨Y⟩ (F.map X Y f)) =
        homInclusion (R := R) (C := InducedQuiver E (G.obj ∘ F.obj)) ⟨X⟩ ⟨Y⟩
          (G.toAInfinityFunctor.map (F.obj X) (F.obj Y) (F.map X Y f)) :=
      G.toAInfinityFunctor.linearPart_inducedHom_homInclusion F.obj ⟨X⟩ ⟨Y⟩ (F.map X Y f)
    rw [hs, LinearMap.comp_apply, hf, hg, toAInfinityFunctor_map]
    rfl
  · rw [s_comp.component_toAInfinityHom_eq_zero hn1,
      AInfinityHom.component_comp_of_isStrict_inner (g := g_ind)
        (AInfinityHom.isStrict_toAInfinityHom f_strict)]
    suffices hG0 : g_ind.component n = 0 by rw [hG0, MultilinearMap.zero_compLinearMap]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact AInfinityHom.component_zero _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn0.ne'
    refine (G.toAInfinityFunctor.isPathCompatible_component_inducedHom F.obj (m + 1)).ext
      ⟨fun _ _ ↦ zero_mem _, fun _ _ _ _ _ _ _ ↦ rfl⟩ fun X x ↦ ?_
    have hcomp_zero : G.toAInfinityFunctor.component (fun k ↦ F.obj (X k).obj) x = 0 := by
      rw [AInfinityFunctor.component_apply]
      change homProjection (R := R) (C := InducedQuiver E G.obj)
          ⟨F.obj (X 0).obj⟩ ⟨F.obj (X (Fin.last (m + 1))).obj⟩
          (G.totalHom.toAInfinityHom.component (m + 1) fun i ↦
            homInclusion (F.obj (X i.rev.castSucc).obj) (F.obj (X i.rev.succ).obj) (x i)) = 0
      rw [G.totalHom.component_toAInfinityHom_eq_zero hn1, zero_apply, map_zero]
    rw [G.toAInfinityFunctor.component_inducedHom_homInclusion F.obj X x, hcomp_zero, map_zero]
    rfl

private noncomputable def castHomEquiv : ∀ {U₀ V₀ U₁ V₁ : D}, U₁ = U₀ → V₁ = V₀ →
    homModule (R := R) U₀ V₀ ≃ₗ[R] homModule (R := R) U₁ V₁
  | _, _, _, _, rfl, rfl => LinearEquiv.refl R _

private theorem homInclusion_castHomEquiv : ∀ {U₀ V₀ U₁ V₁ : D} (hU : U₁ = U₀) (hV : V₁ = V₀)
    (g : homModule (R := R) U₀ V₀),
    homInclusion U₁ V₁ (castHomEquiv hU hV g) = homInclusion U₀ V₀ g
  | _, _, _, _, rfl, rfl, _ => rfl

private theorem castHomEquiv_mem : ∀ {U₀ V₀ U₁ V₁ : D} (hU : U₁ = U₀) (hV : V₁ = V₀)
    {p : ℤ} {g : homModule (R := R) U₀ V₀},
    g ∈ (grading (R := R) U₀ V₀).piece p → castHomEquiv hU hV g ∈ (grading (R := R) U₁ V₁).piece p
  | _, _, _, _, rfl, rfl, _, _, hg => hg

private noncomputable def invLinearMap (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y))
    (U V : D) :
    homModule (R := R) U V →ₗ[R]
      homModule (R := R) ((Equiv.ofBijective F.obj hobj).symm U)
        ((Equiv.ofBijective F.obj hobj).symm V) :=
  let e := Equiv.ofBijective F.obj hobj
  have hU : F.obj (e.symm U) = U :=
    (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply U)
  have hV : F.obj (e.symm V) = V :=
    (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply V)
  (LinearEquiv.ofBijective (F.map (e.symm U) (e.symm V))
    (hmap (e.symm U) (e.symm V))).symm.toLinearMap ∘ₗ (castHomEquiv hU hV).toLinearMap

private theorem map_invLinearMap (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y))
    (U V : D) (g : homModule (R := R) U V) :
    homInclusion (F.obj ((Equiv.ofBijective F.obj hobj).symm U))
        (F.obj ((Equiv.ofBijective F.obj hobj).symm V))
        (F.map _ _ (invLinearMap F hobj hmap U V g)) =
      homInclusion U V g := by
  let e := Equiv.ofBijective F.obj hobj
  let hU := (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply U)
  let hV := (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply V)
  let L := LinearEquiv.ofBijective (F.map (e.symm U) (e.symm V)) (hmap (e.symm U) (e.symm V))
  change homInclusion (F.obj (e.symm U)) (F.obj (e.symm V))
    (L (L.symm (castHomEquiv hU hV g))) = homInclusion U V g
  rw [L.apply_symm_apply]
  exact homInclusion_castHomEquiv hU hV g

private theorem invLinearMap_mem (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y))
    (U V : D) {p : ℤ} {g : homModule (R := R) U V} (hg : g ∈ (grading (R := R) U V).piece p) :
    invLinearMap F hobj hmap U V g ∈
      (grading (R := R) ((Equiv.ofBijective F.obj hobj).symm U)
        ((Equiv.ofBijective F.obj hobj).symm V)).piece p := by
  let e := Equiv.ofBijective F.obj hobj
  let hU := (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply U)
  let hV := (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply V)
  let L := LinearEquiv.ofBijective (F.map (e.symm U) (e.symm V)) (hmap (e.symm U) (e.symm V))
  have hhom : LinearMap.IsHomogeneous L.toLinearMap
      (grading (R := R) (e.symm U) (e.symm V)).piece
      (grading (R := R) (F.obj (e.symm U)) (F.obj (e.symm V))).piece 0 :=
    LinearMap.isHomogeneous_def.2 fun q x hx ↦ by rw [add_zero]; exact F.map_mem _ _ hx
  change L.symm (castHomEquiv hU hV g) ∈ (grading (R := R) (e.symm U) (e.symm V)).piece p
  simpa only [add_zero, LinearEquiv.coe_toLinearMap] using
    hhom.linearEquiv_symm.map_mem (castHomEquiv_mem hU hV hg)

/-- **The inverse strict `A∞` functor** of a strict `A∞` functor with bijective object and Hom
maps. -/
noncomputable def inverse (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    AInfinityStrictFunctor 𝒞 ℬ where
  obj := (Equiv.ofBijective F.obj hobj).symm
  map := invLinearMap F hobj hmap
  map_mem' U V {_ _} hg := invLinearMap_mem F hobj hmap U V hg
  map_m' {n} U g := by
    set e := Equiv.ofBijective F.obj hobj
    apply (hmap (e.symm (U 0)) (e.symm (U (Fin.last n)))).1
    apply homInclusion_injective (F.obj (e.symm (U 0))) (F.obj (e.symm (U (Fin.last n))))
    have hL := map_invLinearMap F hobj hmap (U 0) (U (Fin.last n))
      (homProjection (U 0) (U (Fin.last n))
        (𝒞.m n fun i ↦ homInclusion (U i.rev.castSucc) (U i.rev.succ) (g i)))
    have hR := congrArg (homInclusion (F.obj (e.symm (U 0))) (F.obj (e.symm (U (Fin.last n)))))
      (F.map_m (fun k ↦ e.symm (U k)) (fun i ↦ invLinearMap F hobj hmap _ _ (g i)))
    refine hL.trans (Eq.trans ?_ hR.symm)
    have h_inputs : (fun i : Fin n ↦
          homInclusion (F.obj (e.symm (U i.rev.castSucc))) (F.obj (e.symm (U i.rev.succ)))
            (F.map _ _ (invLinearMap F hobj hmap _ _ (g i)))) =
        fun i : Fin n ↦ homInclusion (U i.rev.castSucc) (U i.rev.succ) (g i) :=
      funext fun i ↦ map_invLinearMap F hobj hmap _ _ (g i)
    rw [h_inputs]
    have hU0 : F.obj (e.symm (U 0)) = U 0 :=
      (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply (U 0))
    have hUn : F.obj (e.symm (U (Fin.last n))) = U (Fin.last n) :=
      (Equiv.ofBijective_apply F.obj hobj _).symm.trans (e.apply_symm_apply (U (Fin.last n)))
    have hproj : ∀ (A₀ B₀ A₁ B₁ : D) (pA : A₀ = A₁) (pB : B₀ = B₁) (z : TotalHom R D),
        homInclusion A₁ B₁ (homProjection A₁ B₁ z) =
          homInclusion A₀ B₀ (homProjection A₀ B₀ z) := by
      intro A₀ B₀ A₁ B₁ pA pB z; cases pA; cases pB; rfl
    exact hproj _ _ _ _ hU0 hUn _

/-- Object map of `F.inverse hobj hmap`. -/
@[simp]
theorem inverse_obj (F : AInfinityStrictFunctor ℬ 𝒞) (hobj : Function.Bijective F.obj)
    (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) (Y : D) :
    (F.inverse hobj hmap).obj Y = (Equiv.ofBijective F.obj hobj).symm Y :=
  (rfl)

/-- Left-inverse cancellation for `AInfinityStrictFunctor.inverse`. -/
@[simp]
theorem inverse_comp_cancel (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    (F.inverse hobj hmap).comp F = AInfinityStrictFunctor.id ℬ := by
  set e := Equiv.ofBijective F.obj hobj
  have hobj_eq : ((F.inverse hobj hmap).comp F).obj = (AInfinityStrictFunctor.id ℬ).obj :=
    funext fun X ↦ by rw [comp_obj, inverse_obj, id_obj]; exact e.symm_apply_apply X
  refine ext_of_obj_eq hobj_eq fun X Y f ↦ ?_
  apply (hmap X Y).1
  apply homInclusion_injective (F.obj X) (F.obj Y)
  have hpt : ∀ (G₁ G₂ : C → C) (hG : G₁ = G₂) (m : homModule (R := R) (G₁ X) (G₁ Y)),
      homInclusion (F.obj (G₂ X)) (F.obj (G₂ Y)) (F.map (G₂ X) (G₂ Y) (hG ▸ m)) =
        homInclusion (F.obj (G₁ X)) (F.obj (G₁ Y)) (F.map (G₁ X) (G₁ Y) m) := by
    intro G₁ G₂ hG m; cases hG; rfl
  change homInclusion (F.obj ((AInfinityStrictFunctor.id ℬ).obj X))
      (F.obj ((AInfinityStrictFunctor.id ℬ).obj Y))
      (F.map _ _ (hobj_eq ▸ ((F.inverse hobj hmap).comp F).map X Y f)) =
    homInclusion (F.obj X) (F.obj Y) (F.map X Y ((AInfinityStrictFunctor.id ℬ).map X Y f))
  rw [hpt _ _ hobj_eq (((F.inverse hobj hmap).comp F).map X Y f)]
  exact map_invLinearMap F hobj hmap (F.obj X) (F.obj Y) (F.map X Y f)

/-- Right-inverse cancellation for `AInfinityStrictFunctor.inverse`. -/
@[simp]
theorem comp_inverse_cancel (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    F.comp (F.inverse hobj hmap) = AInfinityStrictFunctor.id 𝒞 := by
  set e := Equiv.ofBijective F.obj hobj
  have hobj_eq : (F.comp (F.inverse hobj hmap)).obj = (AInfinityStrictFunctor.id 𝒞).obj :=
    funext fun U ↦ by rw [comp_obj, inverse_obj, id_obj]; exact e.apply_symm_apply U
  refine ext_of_obj_eq hobj_eq fun U V g ↦ ?_
  apply homInclusion_injective U V
  have hpt : ∀ (G₁ G₂ : D → D) (hG : G₁ = G₂) (m : homModule (R := R) (G₁ U) (G₁ V)),
      homInclusion (G₂ U) (G₂ V) (hG ▸ m) = homInclusion (G₁ U) (G₁ V) m := by
    intro G₁ G₂ hG m; cases hG; rfl
  change homInclusion ((AInfinityStrictFunctor.id 𝒞).obj U) ((AInfinityStrictFunctor.id 𝒞).obj V)
      (hobj_eq ▸ (F.comp (F.inverse hobj hmap)).map U V g) =
    homInclusion U V ((AInfinityStrictFunctor.id 𝒞).map U V g)
  rw [hpt _ _ hobj_eq ((F.comp (F.inverse hobj hmap)).map U V g)]
  exact map_invLinearMap F hobj hmap U V g

/-- A strict `A∞` functor is an `A∞` isomorphism (when viewed as an `A∞` functor) if and only if
its object map and all its Hom maps are bijective. -/
theorem isIso_toAInfinityFunctor_iff (F : AInfinityStrictFunctor ℬ 𝒞) :
    F.toAInfinityFunctor.IsIso ↔
      Function.Bijective F.obj ∧ ∀ X Y : C, Function.Bijective (F.map X Y) := by
  rw [AInfinityFunctor.isIso_iff]
  simp only [toAInfinityFunctor_map]
  rfl

/-- Viewing `F.inverse hobj hmap` as an `A∞` functor agrees with `F.toAInfinityFunctor.inverse`. -/
@[simp]
theorem toAInfinityFunctor_inverse (F : AInfinityStrictFunctor ℬ 𝒞)
    (hobj : Function.Bijective F.obj) (hmap : ∀ X Y : C, Function.Bijective (F.map X Y)) :
    (F.inverse hobj hmap).toAInfinityFunctor =
      F.toAInfinityFunctor.inverse hobj
        (fun X Y ↦ by rw [toAInfinityFunctor_map]; exact hmap X Y) := by
  refine AInfinityFunctor.eq_inverse_of_comp_eq_id_left F.toAInfinityFunctor hobj _ ?_
  rw [← toAInfinityFunctor_comp, F.inverse_comp_cancel hobj hmap]
  rfl

end AInfinityStrictFunctor

end FunctorIso

/-! ### Part 5: Sharpness Witness Separating Hom-Wise Bijectivity from `IsIso` -/

section SharpnessWitness

namespace AInfinityFunctor

/-- **Sharpness witness over any nontrivial commutative ring**: there exist strictly unital `A∞`
categories `ℬ` (on a single object) and `𝒞` (on two objects with nonzero endomorphism rings) and an
`A∞` functor `ℱ : ℬ ⟶ 𝒞` such that every unary Hom map `ℱ.map X Y` is bijective and `ℱ` is
quasi-fully faithful, yet `¬ ℱ.IsIso` because `ℱ.obj` is not surjective. -/
theorem exists_map_bijective_and_isQuasiFullyFaithful_and_not_isIso
    (R : Type w) [CommRing R] [Nontrivial R] :
    ∃ (C : Type) (D : Type) (_ : GradedLinearQuiver.{0, w, w} R C)
      (_ : GradedLinearQuiver.{0, w, w} R D)
      (ℬ : AInfinityCategory R C) (𝒞 : AInfinityCategory R D)
      (ℱ : AInfinityFunctor ℬ 𝒞),
      ℬ.StrictlyUnital ∧ 𝒞.StrictlyUnital ∧
      (∃ X : D, Nontrivial (homModule (R := R) X X)) ∧
      (∀ X Y : C, Function.Bijective (ℱ.map X Y)) ∧
      ℱ.IsQuasiFullyFaithful ∧ ¬ ℱ.IsIso := by
  let 𝒜R : AInfinityAlgebra R R :=
    (isDGAlgebra_trivialGrading R).toIsNonUnitalDGAlgebra.toAInfinityAlgebra
  let 𝒞₀ : AInfinityCategory R (AInfinitySingleObj 𝒜R) := AInfinitySingleObj.aInfinityCategory 𝒜R
  let σ : Fin 2 → AInfinitySingleObj 𝒜R := fun _ ↦ AInfinitySingleObj.star 𝒜R
  let 𝒞₂ : AInfinityCategory R (InducedQuiver (AInfinitySingleObj 𝒜R) σ) := 𝒞₀.induced σ
  let P : InducedQuiver (AInfinitySingleObj 𝒜R) σ → Prop := fun X ↦ X.obj = 0
  let ℬ₁ : AInfinityCategory R (FullSubquiver P) := 𝒞₂.fullSubcategory P
  let ι : AInfinityStrictFunctor ℬ₁ 𝒞₂ :=
    { obj := fun X ↦ X.obj.val
      map := fun _ _ ↦ LinearMap.id
      map_mem' := fun _ _ {_ _} hf ↦ hf
      map_m' := fun X f ↦ by
        simp only [LinearMap.id_apply]
        have hproj := congrArg (homProjection (R := R) (C := FullSubquiver P)
          (X 0) (X (Fin.last _))) (𝒞₂.induced_m_homInclusion (Subtype.val : Subtype P → _) X f)
        rwa [homProjection_homInclusion] at hproj }
  have he₀ : 𝒞₀.StrictUnit (fun _ ↦ (1 : R)) :=
    AInfinitySingleObj.strictUnit 𝒜R (IsDGAlgebra.strictUnit_one (isDGAlgebra_trivialGrading R))
  have he₂ : 𝒞₂.StrictUnit (fun _ ↦ (1 : R)) := he₀.induced σ
  refine ⟨FullSubquiver P, InducedQuiver (AInfinitySingleObj 𝒜R) σ, inferInstance, inferInstance,
    ℬ₁, 𝒞₂, ι.toAInfinityFunctor, ⟨_, he₂.fullSubcategory P⟩, ⟨_, he₂⟩,
    ⟨⟨0⟩, inferInstanceAs (Nontrivial R)⟩, fun X Y ↦ ?_, ?_, ?_⟩
  · rw [AInfinityStrictFunctor.toAInfinityFunctor_map]; exact Function.bijective_id
  · refine (isQuasiFullyFaithful_iff _).2 fun X Y ↦ ⟨fun f _ hf ↦ ?_, fun g hg ↦ ⟨g, ?_, ?_⟩⟩
    · rw [AInfinityStrictFunctor.toAInfinityFunctor_map] at hf
      obtain ⟨k, hk⟩ := hf
      refine ⟨k, ?_⟩
      dsimp only [ℬ₁]; rw [AInfinityCategory.homDifferential_induced]; exact hk
    · dsimp only [ℬ₁]; rw [AInfinityCategory.homDifferential_induced]; exact hg
    · rw [AInfinityStrictFunctor.toAInfinityFunctor_map]
      dsimp only [ι]; rw [LinearMap.id_apply, sub_self]; exact zero_mem _
  · intro hIso
    obtain ⟨X, hX⟩ := hIso.obj_bijective.2 ⟨1⟩
    have h01 : (0 : Fin 2) = 1 := X.obj.property.symm.trans (congrArg InducedQuiver.obj hX)
    exact absurd h01 (by decide)

end AInfinityFunctor

end SharpnessWitness

end TauCeti
