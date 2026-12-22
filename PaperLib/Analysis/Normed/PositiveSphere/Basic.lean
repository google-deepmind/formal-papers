/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Order.Bounds.Basic

/-!
# Positive Unit Spheres, Phase-Isometries, Norm-Additive Maps, and Lattice Atoms

This module introduces foundational predicates and basic equivalences for metric rigidity
and Tingley-type extension problems on positive unit spheres of ordered normed spaces:

1. `NormedSpace.positiveUnitSphere`: the positive part `{x : E | ‖x‖ = 1 ∧ 0 ≤ x}` of the unit
   sphere of an ordered normed space `E`.
2. `NormedSpace.IsPhaseIsometry`: maps `T : A → B` between nonempty subsets of complex normed
   spaces preserving `{‖x - α • y‖ | α : Circle}`.
3. `NormedSpace.IsNormAdditiveMap`: maps `φ : A → B` between subsets of normed additive spaces
   satisfying `‖φ x + φ y‖ = ‖x + y‖`.
4. `NormedSpace.IsComplexLinearIsometricOrderIso`: complex-linear surjective isometries
   `Φ : E ≃ₗᵢ[ℂ] F` preserving and reflecting the positive cone (`0 ≤ Φ x ↔ 0 ≤ x`, equivalently
   `Φ '' {0 ≤ x} = {0 ≤ y}` and `Φ.symm '' {0 ≤ y} = {0 ≤ x}`).
5. `Order.IsLatticeAtom`: nonzero positive elements `u` such that `0 ≤ v ≤ u` implies `v = r • u`
   for some `r ∈ [0, 1]`, together with preservation by positive-homogeneous order isomorphisms.
6. Restriction of any `IsComplexLinearIsometricOrderIso` to positive unit spheres yields a
   surjective isometry, a surjective phase-isometry, and a surjective norm-additive map.

## Main declarations

* `NormedSpace.positiveUnitSphere`, `NormedSpace.mem_positiveUnitSphere_iff`
* `NormedSpace.IsPhaseIsometry`, `NormedSpace.isPhaseIsometry_iff`
* `NormedSpace.IsNormAdditiveMap`, `NormedSpace.isNormAdditiveMap_iff`
* `NormedSpace.IsComplexLinearIsometricOrderIso`, `NormedSpace.isComplexLinearIsometricOrderIso_iff`
* `NormedSpace.IsComplexLinearIsometricOrderIso.orderIso`
* `Order.IsLatticeAtom`, `Order.isLatticeAtom_iff`, `Order.IsLatticeAtom.map_of_orderIso`
* `NormedSpace.IsComplexLinearIsometricOrderIso.restrictPositiveUnitSphere`
* `NormedSpace.IsComplexLinearIsometricOrderIso.positiveUnitSphereIsometryEquiv`
* `NormedSpace.IsComplexLinearIsometricOrderIso.isPhaseIsometry_restrictPositiveUnitSphere`
* `NormedSpace.IsComplexLinearIsometricOrderIso.isNormAdditiveMap_restrictPositiveUnitSphere`

## References

* Min-Ruei Lin, *Metric Rigidity in Anchored Sobolev Spaces on Intervals*, arXiv:2607.27646
  (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set

namespace NormedSpace

section PositiveUnitSphere

variable (E : Type*) [Norm E] [LE E] [Zero E]

/-- The positive unit sphere `{x : E | ‖x‖ = 1 ∧ 0 ≤ x}` of an ordered normed space `E`. -/
def positiveUnitSphere : Set E :=
  {x : E | ‖x‖ = 1 ∧ 0 ≤ x}

theorem positiveUnitSphere_def : positiveUnitSphere E = {x : E | ‖x‖ = 1 ∧ 0 ≤ x} :=
  rfl

@[simp, grind =]
theorem mem_positiveUnitSphere_iff {x : E} : x ∈ positiveUnitSphere E ↔ ‖x‖ = 1 ∧ 0 ≤ x :=
  Iff.rfl

end PositiveUnitSphere

section MapPredicates

variable {E F : Type*}

/-- A map `T : A → B` between subsets of complex normed spaces is a *phase-isometry* if
`{‖T x - α • T y‖ | α : Circle} = {‖x - α • y‖ | α : Circle}` for all `x, y ∈ A`. -/
def IsPhaseIsometry [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A : Set E} {B : Set F} (T : A → B) : Prop :=
  ∀ x y : A,
    {r : ℝ | ∃ α : Circle, ‖(T x : F) - (α : ℂ) • (T y : F)‖ = r} =
      {r : ℝ | ∃ α : Circle, ‖(x : E) - (α : ℂ) • (y : E)‖ = r}

theorem isPhaseIsometry_def [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A : Set E} {B : Set F} (T : A → B) :
    IsPhaseIsometry T =
      (∀ x y : A,
        {r : ℝ | ∃ α : Circle, ‖(T x : F) - (α : ℂ) • (T y : F)‖ = r} =
          {r : ℝ | ∃ α : Circle, ‖(x : E) - (α : ℂ) • (y : E)‖ = r}) :=
  rfl

@[simp, grind =]
theorem isPhaseIsometry_iff [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A : Set E} {B : Set F} (T : A → B) :
    IsPhaseIsometry T ↔
      ∀ x y : A,
        {r : ℝ | ∃ α : Circle, ‖(T x : F) - (α : ℂ) • (T y : F)‖ = r} =
          {r : ℝ | ∃ α : Circle, ‖(x : E) - (α : ℂ) • (y : E)‖ = r} :=
  Iff.rfl

/-- A map `φ : A → B` between subsets of normed additive spaces is *norm-additive* if
`‖φ x + φ y‖ = ‖x + y‖` for all `x, y ∈ A`. -/
def IsNormAdditiveMap [Add E] [Norm E] [Add F] [Norm F] {A : Set E} {B : Set F}
    (φ : A → B) : Prop :=
  ∀ x y : A, ‖(φ x : F) + (φ y : F)‖ = ‖(x : E) + (y : E)‖

theorem isNormAdditiveMap_def [Add E] [Norm E] [Add F] [Norm F] {A : Set E} {B : Set F}
    (φ : A → B) :
    IsNormAdditiveMap φ = (∀ x y : A, ‖(φ x : F) + (φ y : F)‖ = ‖(x : E) + (y : E)‖) :=
  rfl

@[simp, grind =]
theorem isNormAdditiveMap_iff [Add E] [Norm E] [Add F] [Norm F] {A : Set E} {B : Set F}
    (φ : A → B) :
    IsNormAdditiveMap φ ↔ ∀ x y : A, ‖(φ x : F) + (φ y : F)‖ = ‖(x : E) + (y : E)‖ :=
  Iff.rfl

/-- A complex-linear surjective isometry `Φ : E ≃ₗᵢ[ℂ] F` between ordered complex normed spaces
is a *complex-linear isometric order isomorphism* if it preserves and reflects the positive cone:
`0 ≤ Φ x ↔ 0 ≤ x` for all `x : E`. -/
def IsComplexLinearIsometricOrderIso
    [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    (Φ : E ≃ₗᵢ[ℂ] F) : Prop :=
  ∀ x : E, 0 ≤ Φ x ↔ 0 ≤ x

theorem isComplexLinearIsometricOrderIso_def
    [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    (Φ : E ≃ₗᵢ[ℂ] F) :
    IsComplexLinearIsometricOrderIso Φ = (∀ x : E, 0 ≤ Φ x ↔ 0 ≤ x) :=
  rfl

@[simp, grind =]
theorem isComplexLinearIsometricOrderIso_iff
    [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
    (Φ : E ≃ₗᵢ[ℂ] F) :
    IsComplexLinearIsometricOrderIso Φ ↔ ∀ x : E, 0 ≤ Φ x ↔ 0 ≤ x :=
  Iff.rfl

end MapPredicates

namespace IsComplexLinearIsometricOrderIso

section OrderAPI

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [PartialOrder G]

theorem refl : IsComplexLinearIsometricOrderIso (LinearIsometryEquiv.refl ℂ E) :=
  fun _ ↦ Iff.rfl

theorem symm {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    IsComplexLinearIsometricOrderIso Φ.symm := fun y ↦ by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (hΦ (Φ.symm y)).symm

theorem trans {Φ : E ≃ₗᵢ[ℂ] F} {Ψ : F ≃ₗᵢ[ℂ] G}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) (hΨ : IsComplexLinearIsometricOrderIso Ψ) :
    IsComplexLinearIsometricOrderIso (Φ.trans Ψ) := fun x ↦ by
  simpa only [LinearIsometryEquiv.coe_trans, Function.comp_apply] using (hΨ (Φ x)).trans (hΦ x)

theorem image_cone_eq {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    Φ '' {x : E | 0 ≤ x} = {y : F | 0 ≤ y} := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨Φ.symm y, (hΦ.symm y).mpr hy, Φ.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (hΦ x).mpr hx

theorem of_image_cone_eq {Φ : E ≃ₗᵢ[ℂ] F}
    (h1 : Φ '' {x : E | 0 ≤ x} = {y : F | 0 ≤ y}) :
    IsComplexLinearIsometricOrderIso Φ := fun x ↦ by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem : Φ x ∈ Φ '' {z : E | 0 ≤ z} := h1.symm ▸ hx
    obtain ⟨z, hz, hzx⟩ := hmem
    rwa [← Φ.injective hzx]
  · change Φ x ∈ {y : F | 0 ≤ y}
    rw [← h1]
    exact ⟨x, hx, rfl⟩

variable [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]

theorem le_iff {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) (x y : E) :
    Φ x ≤ Φ y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub, hΦ (y - x), sub_nonneg]

/-- Bundle a complex-linear isometric order isomorphism as an `OrderIso E F`. -/
def orderIso {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) : E ≃o F where
  toEquiv := Φ.toEquiv
  map_rel_iff' := hΦ.le_iff _ _

@[simp]
theorem orderIso_apply {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) (x : E) :
    hΦ.orderIso x = Φ x :=
  rfl

end OrderAPI

section PositiveSphereRestriction

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [PartialOrder E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [PartialOrder F]

/-- Restrict a complex-linear isometric order isomorphism `Φ : E ≃ₗᵢ[ℂ] F` to the positive unit
spheres. -/
def restrictPositiveUnitSphere {Φ : E ≃ₗᵢ[ℂ] F} (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    positiveUnitSphere E → positiveUnitSphere F :=
  fun x ↦ ⟨Φ x.val, by rw [mem_positiveUnitSphere_iff, Φ.norm_map, hΦ x.val]; exact x.property⟩

@[simp, grind =]
theorem restrictPositiveUnitSphere_coe {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) (x : positiveUnitSphere E) :
    (hΦ.restrictPositiveUnitSphere x : F) = Φ x.val :=
  rfl

theorem surjective_restrictPositiveUnitSphere {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    Function.Surjective hΦ.restrictPositiveUnitSphere := fun y ↦
  ⟨⟨Φ.symm y.val, by
      rw [mem_positiveUnitSphere_iff, Φ.symm.norm_map, hΦ.symm y.val]; exact y.property⟩,
    Subtype.ext (Φ.apply_symm_apply y.val)⟩

/-- Bundle the restriction of a complex-linear isometric order isomorphism to positive unit spheres
as a surjective isometry `positiveUnitSphere E ≃ᵢ positiveUnitSphere F`. -/
def positiveUnitSphereIsometryEquiv {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    positiveUnitSphere E ≃ᵢ positiveUnitSphere F where
  toFun := hΦ.restrictPositiveUnitSphere
  invFun := hΦ.symm.restrictPositiveUnitSphere
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (Φ.apply_symm_apply y.val)
  isometry_toFun := isometry_iff_dist_eq.mpr fun x y ↦ by
    change dist (Φ x.val) (Φ y.val) = dist x.val y.val
    exact Φ.isometry.dist_eq x.val y.val

@[simp]
theorem positiveUnitSphereIsometryEquiv_coe {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) (x : positiveUnitSphere E) :
    (hΦ.positiveUnitSphereIsometryEquiv x : F) = Φ x.val :=
  rfl

/-- Any complex-linear isometric order isomorphism restricts to a phase-isometry between positive
unit spheres (and in fact on the entire space). -/
theorem isPhaseIsometry_restrictPositiveUnitSphere {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    IsPhaseIsometry hΦ.restrictPositiveUnitSphere := fun x y ↦ by
  ext r
  simp only [mem_ofPred_eq, restrictPositiveUnitSphere_coe]
  refine ⟨fun ⟨α, hα⟩ ↦ ⟨α, ?_⟩, fun ⟨α, hα⟩ ↦ ⟨α, ?_⟩⟩ <;>
    simpa only [← map_smul, ← map_sub, Φ.norm_map] using hα

/-- Any complex-linear isometric order isomorphism restricts to a norm-additive map between
positive unit spheres. -/
theorem isNormAdditiveMap_restrictPositiveUnitSphere {Φ : E ≃ₗᵢ[ℂ] F}
    (hΦ : IsComplexLinearIsometricOrderIso Φ) :
    IsNormAdditiveMap hΦ.restrictPositiveUnitSphere := fun x y ↦ by
  simp only [restrictPositiveUnitSphere_coe, ← map_add, Φ.norm_map]

end PositiveSphereRestriction

end IsComplexLinearIsometricOrderIso

end NormedSpace

namespace Order

/-- An element `u` of an ordered real cone is a *lattice atom* if `0 < u` and every `0 ≤ v ≤ u`
is a scalar multiple `r • u` with `r ∈ [0, 1]`. -/
def IsLatticeAtom {E : Type*} [Zero E] [Preorder E] [SMul ℝ E] (u : E) : Prop :=
  0 < u ∧ ∀ v : E, 0 ≤ v → v ≤ u → ∃ r ∈ Set.Icc (0 : ℝ) 1, v = r • u

theorem isLatticeAtom_def {E : Type*} [Zero E] [Preorder E] [SMul ℝ E] (u : E) :
    IsLatticeAtom u = (0 < u ∧ ∀ v : E, 0 ≤ v → v ≤ u → ∃ r ∈ Set.Icc (0 : ℝ) 1, v = r • u) :=
  rfl

@[simp, grind =]
theorem isLatticeAtom_iff {E : Type*} [Zero E] [Preorder E] [SMul ℝ E] (u : E) :
    IsLatticeAtom u ↔ 0 < u ∧ ∀ v : E, 0 ≤ v → v ≤ u → ∃ r ∈ Set.Icc (0 : ℝ) 1, v = r • u :=
  Iff.rfl

/-- An `ℝ`-linear order isomorphism preserves lattice atoms. -/
theorem IsLatticeAtom.map_of_orderIso {E F : Type*}
    [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (e : E ≃o F) (he_zero : e 0 = 0) (he_smul : ∀ (r : ℝ) (x : E), e (r • x) = r • e x)
    {u : E} (hu : IsLatticeAtom u) : IsLatticeAtom (e u) := by
  refine ⟨he_zero ▸ e.strictMono hu.1, fun w hw0 hwu ↦ ?_⟩
  have hinv0 : 0 ≤ e.symm w := by
    rw [← e.map_rel_iff, e.apply_symm_apply, he_zero]
    exact hw0
  have hinvu : e.symm w ≤ u := by
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact hwu
  obtain ⟨r, hr, hreq⟩ := hu.2 (e.symm w) hinv0 hinvu
  refine ⟨r, hr, ?_⟩
  have h := congrArg e hreq
  rw [e.apply_symm_apply, he_smul] at h
  exact h

theorem isLatticeAtom_map_iff_of_orderIso {E F : Type*}
    [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    [AddCommGroup F] [PartialOrder F] [Module ℝ F]
    (e : E ≃o F) (he_zero : e 0 = 0) (he_smul : ∀ (r : ℝ) (x : E), e (r • x) = r • e x)
    {u : E} : IsLatticeAtom (e u) ↔ IsLatticeAtom u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_orderIso e he_zero he_smul⟩
  have hinv_zero : e.symm 0 = 0 := by apply e.injective; simp [he_zero]
  have hinv_smul : ∀ (r : ℝ) (y : F), e.symm (r • y) = r • e.symm y := fun r y ↦ by
    apply e.injective; simp [he_smul]
  simpa only [e.symm_apply_apply] using h.map_of_orderIso e.symm hinv_zero hinv_smul

end Order
