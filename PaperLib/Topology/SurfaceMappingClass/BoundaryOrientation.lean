module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
public import PaperLib.Topology.SurfaceMappingClass.NielsenBoundary
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.ConjJ
public import TauCeti.Topology.Covering.Proper

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Equivalence
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Boundary Orientation, Half-Plane Gluing, and Proper Local Homeomorphisms on `ℍ`

This module provides the topological and boundary-geometric building blocks for realizing
automorphisms of Fuchsian groups via pants hexagon tilings (`HexagonRealization.lean`):

1. **Proper local homeomorphisms of `ℍ` are global homeomorphisms**:
   - `TauCeti.UpperHalfPlane.isHomeomorph_of_isLocalHomeomorph_of_isProperMap` and
     `TauCeti.UpperHalfPlane.homeomorphOfIsLocalHomeomorphOfIsProperMap`: combining
     `IsLocalHomeomorph.isCoveringMap_of_isProperMap` with the uniqueness of the
     universal cover of simply connected `ℍ`.
2. **Closed-set pasting and closed-union local homeomorphisms**:
   - `TauCeti.UpperHalfPlane.closedUnionHomeomorph`: pastes two homeomorphisms between closed
     subsets of topological spaces agreeing on their intersection.
   - `TauCeti.UpperHalfPlane.isLocalHomeomorphAt_of_closedUnion`: if a map `f : X → Y` restricts to
     homeomorphisms on two closed sets whose unions are neighborhoods of `x` and `f x`, with
     compatible inverses on the overlap, then `f` is a local homeomorphism at `x`.
3. **Ultraparallel minimum distance and disjoint-support collar twists**:
   - `TauCeti.UpperHalfPlane.dist_orthoInter_le_dist_of_areUltraparallel`: the common perpendicular
     realizes the exact minimum hyperbolic distance between two ultraparallel geodesics.
   - `TauCeti.UpperHalfPlane.symmCollarTwist`: symmetric two-sided hyperbolic collar twist with
     explicit Fermi-coordinate unfolding, conjugation (`symmCollarTwist_mul_left`), and global
     commutation for well-separated geodesics (`symmCollarTwist_comm_of_dist_ge`).
4. **Ideal-boundary orientation and preservation of `IsCCWInwardTriple`**:
   - `TauCeti.UpperHalfPlane.IsOrientationPreservingBoundary`: orientation preservation on
     `OnePoint ℝ` via `Homeomorph.circleOrientationHom` across `cayleyBoundary`.
   - `TauCeti.UpperHalfPlane.isOrientationPreservingBoundary_psl`: every `g : PSL(2, ℝ)` acts
     orientation-preservingly on `∂ℍ`.
   - `TauCeti.UpperHalfPlane.isCCWInwardTriple_of_boundaryHomeomorph`: every orientation-preserving
     boundary homeomorphism carries any `IsCCWInwardTriple` to an `IsCCWInwardTriple`.
   - `TauCeti.UpperHalfPlane.pslConjJSubgroup`: conjugation of a discrete subgroup by `pslConjJ`,
     used to reduce orientation-reversing automorphisms to orientation-preserving isomorphisms.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation rotation)
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom)

/-! ### 1. Proper Local Homeomorphisms of `ℍ` are Global Homeomorphisms -/

section ProperLocalHomeomorph

/-- Explicit global homeomorphism `ℍ ≃ₜ ℂ` sending `x + i y ↦ x + i log y`. -/
def upperHalfPlaneHomeomorphComplex : ℍ ≃ₜ ℂ where
  toFun z := ⟨z.re, Real.log z.im⟩
  invFun w := UpperHalfPlane.mk ⟨w.re, Real.exp w.im⟩ (Real.exp_pos w.im)
  left_inv z := UpperHalfPlane.ext (Complex.ext rfl (Real.exp_log z.im_pos))
  right_inv w := Complex.ext rfl (Real.log_exp w.im)
  continuous_toFun := by
    have hre : Continuous fun z : ℍ ↦ z.re :=
      Complex.continuous_re.comp UpperHalfPlane.continuous_coe
    have him : Continuous fun z : ℍ ↦ Real.log z.im :=
      continuous_iff_continuousAt.2 fun z ↦
        (Real.continuousAt_log z.im_pos.ne').comp
          (Complex.continuous_im.comp UpperHalfPlane.continuous_coe).continuousAt
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)
  continuous_invFun := by
    have h : Continuous fun w : ℂ ↦ (⟨w.re, Real.exp w.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im))
    exact UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 h

/-- `ℍ` is simply connected, being homeomorphic to `ℂ`. -/
theorem simplyConnectedSpace_upperHalfPlane : SimplyConnectedSpace ℍ :=
  upperHalfPlaneHomeomorphComplex.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

/-- `ℍ` is locally path-connected, being homeomorphic to `ℂ`. -/
theorem locallyPathConnectedSpace_upperHalfPlane : LocallyPathConnectedSpace ℍ :=
  inferInstance

/-- `ℍ` is locally compact, being homeomorphic to `ℂ`. -/
theorem locallyCompactSpace_upperHalfPlane : LocallyCompactSpace ℍ :=
  inferInstance

/-- **Proper local homeomorphism theorem on `ℍ`**: any proper local homeomorphism `f : ℍ → ℍ`
is a global homeomorphism. -/
theorem isHomeomorph_of_isLocalHomeomorph_of_isProperMap {f : ℍ → ℍ}
    (hloc : IsLocalHomeomorph f) (hprop : IsProperMap f) : IsHomeomorph f := by
  let _ : SimplyConnectedSpace ℍ := simplyConnectedSpace_upperHalfPlane
  have hcov : IsCoveringMap f := hloc.isCoveringMap_of_isProperMap hprop
  have hcov_id : IsCoveringMap (id : ℍ → ℍ) :=
    (Homeomorph.refl ℍ).isLocalHomeomorph.isCoveringMap_of_isProperMap isProperMap_id
  obtain ⟨e, _, he⟩ := IsCoveringMap.exists_homeomorph_comp_eq_of_simplyConnectedSpace
    hcov hcov_id (e₀ := UpperHalfPlane.I) (f₀ := f UpperHalfPlane.I) (x := f UpperHalfPlane.I)
    rfl rfl
  have hfe : f = e := by funext z; exact (congrFun he z).symm
  rw [hfe]; exact e.isHomeomorph

/-- Packages a proper local homeomorphism `f : ℍ → ℍ` as a global homeomorphism `ℍ ≃ₜ ℍ`. -/
def homeomorphOfIsLocalHomeomorphOfIsProperMap {f : ℍ → ℍ}
    (hloc : IsLocalHomeomorph f) (hprop : IsProperMap f) : ℍ ≃ₜ ℍ :=
  (isHomeomorph_of_isLocalHomeomorph_of_isProperMap hloc hprop).homeomorph

/-- Pointwise evaluation of `homeomorphOfIsLocalHomeomorphOfIsProperMap`. -/
@[simp]
theorem homeomorphOfIsLocalHomeomorphOfIsProperMap_apply {f : ℍ → ℍ}
    (hloc : IsLocalHomeomorph f) (hprop : IsProperMap f) (z : ℍ) :
    homeomorphOfIsLocalHomeomorphOfIsProperMap hloc hprop z = f z := by
  rfl

end ProperLocalHomeomorph

/-! ### 2. Closed-Set Pasting and Closed-Union Local Homeomorphisms -/

section HalfPlaneGluing

private theorem continuous_closedUnion_paste {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {S₁ S₂ : Set U} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂)
    {g : (S₁ ∪ S₂ : Set U) → V} {g₁ : S₁ → V} {g₂ : S₂ → V}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (heq₁ : ∀ (x : (S₁ ∪ S₂ : Set U)) (h : x.val ∈ S₁), g x = g₁ ⟨x.val, h⟩)
    (heq₂ : ∀ (x : (S₁ ∪ S₂ : Set U)) (h : x.val ∈ S₂), g x = g₂ ⟨x.val, h⟩) :
    Continuous g := by
  rw [continuous_iff_isClosed]; intro F hF
  let K₁ : Set (S₁ ∪ S₂ : Set U) := Subtype.val ⁻¹' S₁
  let K₂ : Set (S₁ ∪ S₂ : Set U) := Subtype.val ⁻¹' S₂
  have hK₁ : IsClosed K₁ := hS₁.preimage continuous_subtypeVal
  have hK₂ : IsClosed K₂ := hS₂.preimage continuous_subtypeVal
  have hdecomp : g ⁻¹' F = (K₁ ∩ g ⁻¹' F) ∪ (K₂ ∩ g ⁻¹' F) := by
    ext x; rcases x.property with hx | hx <;> simp [K₁, K₂, hx]
  rw [hdecomp]
  refine IsClosed.union ?_ ?_
  · let incl₁ : K₁ → S₁ := fun x ↦ ⟨x.val.val, x.property⟩
    have hsub : IsClosed (Subtype.val ⁻¹' (K₁ ∩ g ⁻¹' F) : Set K₁) := by
      have hpre : (Subtype.val ⁻¹' (K₁ ∩ g ⁻¹' F) : Set K₁) = (g₁ ∘ incl₁) ⁻¹' F := by
        ext ⟨x, hx⟩; simp [incl₁, heq₁ x hx]
      rw [hpre]
      exact hF.preimage
        (hg₁.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    have himg : K₁ ∩ g ⁻¹' F = Subtype.val '' (Subtype.val ⁻¹' (K₁ ∩ g ⁻¹' F) : Set K₁) := by
      ext x; simp
    rw [himg]; exact hK₁.isClosedEmbedding_subtypeVal.isClosedMap _ hsub
  · let incl₂ : K₂ → S₂ := fun x ↦ ⟨x.val.val, x.property⟩
    have hsub : IsClosed (Subtype.val ⁻¹' (K₂ ∩ g ⁻¹' F) : Set K₂) := by
      have hpre : (Subtype.val ⁻¹' (K₂ ∩ g ⁻¹' F) : Set K₂) = (g₂ ∘ incl₂) ⁻¹' F := by
        ext ⟨x, hx⟩; simp [incl₂, heq₂ x hx]
      rw [hpre]
      exact hF.preimage
        (hg₂.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))
    have himg : K₂ ∩ g ⁻¹' F = Subtype.val '' (Subtype.val ⁻¹' (K₂ ∩ g ⁻¹' F) : Set K₂) := by
      ext x; simp
    rw [himg]; exact hK₂.isClosedEmbedding_subtypeVal.isClosedMap _ hsub

private def closedUnionMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (x : (A₁ ∪ A₂ : Set X)) : (B₁ ∪ B₂ : Set Y) := by
  classical
  exact if h₁ : x.val ∈ A₁ then ⟨(e₁ ⟨x.val, h₁⟩ : Y), Or.inl (e₁ ⟨x.val, h₁⟩).property⟩
    else ⟨(e₂ ⟨x.val, x.property.resolve_left h₁⟩ : Y), Or.inr
        (e₂ ⟨x.val, x.property.resolve_left h₁⟩).property⟩

/-- **Closed-set pasting of two homeomorphisms**: if `e₁ : A₁ ≃ₜ B₁` and `e₂ : A₂ ≃ₜ B₂` between
closed subsets of topological spaces agree on `A₁ ∩ A₂`, and their inverses agree on `B₁ ∩ B₂`,
they paste to a homeomorphism `((A₁ ∪ A₂ : Set X) : Type _) ≃ₜ ((B₁ ∪ B₂ : Set Y) : Type _)`. -/
def closedUnionHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hagree_inv : ∀ y (h₁ : y ∈ B₁) (h₂ : y ∈ B₂),
      (e₁.symm ⟨y, h₁⟩ : X) = (e₂.symm ⟨y, h₂⟩ : X)) :
    (A₁ ∪ A₂ : Set X) ≃ₜ (B₁ ∪ B₂ : Set Y) := by
  have hto1 : ∀ (x : (A₁ ∪ A₂ : Set X)) (h₁ : x.val ∈ A₁),
      (closedUnionMap e₁ e₂ x : Y) = (e₁ ⟨x.val, h₁⟩ : Y) := fun x h₁ ↦ by
    classical simp [closedUnionMap, h₁]
  have hto2 : ∀ (x : (A₁ ∪ A₂ : Set X)) (h₂ : x.val ∈ A₂),
      (closedUnionMap e₁ e₂ x : Y) = (e₂ ⟨x.val, h₂⟩ : Y) := fun x h₂ ↦ by
    classical dsimp only [closedUnionMap]; split_ifs with h₁
    · exact hagree x.val h₁ h₂
    · rfl
  have hinv1 : ∀ (y : (B₁ ∪ B₂ : Set Y)) (h₁ : y.val ∈ B₁),
      (closedUnionMap e₁.symm e₂.symm y : X) = (e₁.symm ⟨y.val, h₁⟩ : X) := fun y h₁ ↦ by
    classical simp [closedUnionMap, h₁]
  have hinv2 : ∀ (y : (B₁ ∪ B₂ : Set Y)) (h₂ : y.val ∈ B₂),
      (closedUnionMap e₁.symm e₂.symm y : X) = (e₂.symm ⟨y.val, h₂⟩ : X) := fun y h₂ ↦ by
    classical dsimp only [closedUnionMap]; split_ifs with h₁
    · exact hagree_inv y.val h₁ h₂
    · rfl
  refine
    { toFun := closedUnionMap e₁ e₂
      invFun := closedUnionMap e₁.symm e₂.symm
      left_inv := fun x ↦ Subtype.ext <| by
        rcases x.property with h₁ | h₂
        · have hy : (closedUnionMap e₁ e₂ x : Y) ∈ B₁ := by
            rw [hto1 x h₁]; exact (e₁ ⟨x.val, h₁⟩).property
          rw [hinv1 (closedUnionMap e₁ e₂ x) hy]
          exact congrArg Subtype.val
            ((congrArg e₁.symm (Subtype.ext (hto1 x h₁))).trans (e₁.symm_apply_apply ⟨x.val, h₁⟩))
        · have hy : (closedUnionMap e₁ e₂ x : Y) ∈ B₂ := by
            rw [hto2 x h₂]; exact (e₂ ⟨x.val, h₂⟩).property
          rw [hinv2 (closedUnionMap e₁ e₂ x) hy]
          exact congrArg Subtype.val
            ((congrArg e₂.symm (Subtype.ext (hto2 x h₂))).trans (e₂.symm_apply_apply ⟨x.val, h₂⟩))
      right_inv := fun y ↦ Subtype.ext <| by
        rcases y.property with h₁ | h₂
        · have hx : (closedUnionMap e₁.symm e₂.symm y : X) ∈ A₁ := by
            rw [hinv1 y h₁]; exact (e₁.symm ⟨y.val, h₁⟩).property
          rw [hto1 (closedUnionMap e₁.symm e₂.symm y) hx]
          exact congrArg Subtype.val
            ((congrArg e₁ (Subtype.ext (hinv1 y h₁))).trans (e₁.apply_symm_apply ⟨y.val, h₁⟩))
        · have hx : (closedUnionMap e₁.symm e₂.symm y : X) ∈ A₂ := by
            rw [hinv2 y h₂]; exact (e₂.symm ⟨y.val, h₂⟩).property
          rw [hto2 (closedUnionMap e₁.symm e₂.symm y) hx]
          exact congrArg Subtype.val
            ((congrArg e₂ (Subtype.ext (hinv2 y h₂))).trans (e₂.apply_symm_apply ⟨y.val, h₂⟩))
      continuous_toFun := continuous_closedUnion_paste hA₁ hA₂
        (g₁ := fun x : A₁ ↦ (⟨(e₁ x : Y), Or.inl (e₁ x).property⟩ : (B₁ ∪ B₂ : Set Y)))
        (g₂ := fun x : A₂ ↦ (⟨(e₂ x : Y), Or.inr (e₂ x).property⟩ : (B₁ ∪ B₂ : Set Y)))
        ((continuous_subtypeVal.comp e₁.continuous).subtype_mk _)
        ((continuous_subtypeVal.comp e₂.continuous).subtype_mk _)
        (fun x h₁ ↦ Subtype.ext (hto1 x h₁)) (fun x h₂ ↦ Subtype.ext (hto2 x h₂))
      continuous_invFun := continuous_closedUnion_paste hB₁ hB₂
        (g₁ := fun y : B₁ ↦ (⟨(e₁.symm y : X), Or.inl (e₁.symm y).property⟩ : (A₁ ∪ A₂ : Set X)))
        (g₂ := fun y : B₂ ↦ (⟨(e₂.symm y : X), Or.inr (e₂.symm y).property⟩ : (A₁ ∪ A₂ : Set X)))
        ((continuous_subtypeVal.comp e₁.symm.continuous).subtype_mk _)
        ((continuous_subtypeVal.comp e₂.symm.continuous).subtype_mk _)
        (fun y h₁ ↦ Subtype.ext (hinv1 y h₁)) (fun y h₂ ↦ Subtype.ext (hinv2 y h₂)) }

/-- On `A₁`, `closedUnionHomeomorph` agrees with `e₁`. -/
theorem closedUnionHomeomorph_apply_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hagree_inv : ∀ y (h₁ : y ∈ B₁) (h₂ : y ∈ B₂),
      (e₁.symm ⟨y, h₁⟩ : X) = (e₂.symm ⟨y, h₂⟩ : X))
    {x : X} (h₁ : x ∈ A₁) :
    (closedUnionHomeomorph hA₁ hA₂ hB₁ hB₂ e₁ e₂ hagree hagree_inv ⟨x, Or.inl h₁⟩ : Y) =
      (e₁ ⟨x, h₁⟩ : Y) := by
  classical
  change (closedUnionMap e₁ e₂ ⟨x, Or.inl h₁⟩ : Y) = (e₁ ⟨x, h₁⟩ : Y)
  simp [closedUnionMap, h₁]

/-- On `A₂`, `closedUnionHomeomorph` agrees with `e₂`. -/
theorem closedUnionHomeomorph_apply_right {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂) (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (hagree : ∀ x (h₁ : x ∈ A₁) (h₂ : x ∈ A₂), (e₁ ⟨x, h₁⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y))
    (hagree_inv : ∀ y (h₁ : y ∈ B₁) (h₂ : y ∈ B₂),
      (e₁.symm ⟨y, h₁⟩ : X) = (e₂.symm ⟨y, h₂⟩ : X))
    {x : X} (h₂ : x ∈ A₂) :
    (closedUnionHomeomorph hA₁ hA₂ hB₁ hB₂ e₁ e₂ hagree hagree_inv ⟨x, Or.inr h₂⟩ : Y) =
      (e₂ ⟨x, h₂⟩ : Y) := by
  classical
  change (closedUnionMap e₁ e₂ ⟨x, Or.inr h₂⟩ : Y) = (e₂ ⟨x, h₂⟩ : Y)
  dsimp only [closedUnionMap]; split_ifs with h₁
  · exact hagree x h₁ h₂
  · rfl

/-- If `f : X → Y` restricts to a homeomorphism between open sets `U ∋ x` and `V`, then `f` admits
an `OpenPartialHomeomorph` around `x`. -/
theorem exists_openPartialHomeomorph_of_open_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {x : X} {U : Set X} {V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U) (e : U ≃ₜ V)
    (he : ∀ u : U, (e u : Y) = f u) :
    ∃ φ : OpenPartialHomeomorph X Y, x ∈ φ.source ∧ f = φ := by
  classical
  let _ : Nonempty X := ⟨x⟩
  let _ : Nonempty Y := ⟨f x⟩
  refine ⟨{ toFun := f
            invFun := fun y ↦ if hy : y ∈ V then (e.symm ⟨y, hy⟩ : X) else x
            source := U
            target := V
            map_source' := fun u hu ↦ by rw [← he ⟨u, hu⟩]; exact (e ⟨u, hu⟩).property
            map_target' := fun y hy ↦ by simp [hy]
            left_inv' := fun u hu ↦ by
              have hfu : f u ∈ V := by rw [← he ⟨u, hu⟩]; exact (e ⟨u, hu⟩).property
              simp only [hfu, ↓reduceDIte]
              exact congrArg Subtype.val
                ((congrArg e.symm (Subtype.ext (he ⟨u, hu⟩).symm)).trans
                  (e.symm_apply_apply ⟨u, hu⟩))
            right_inv' := fun y hy ↦ by
              simp only [hy, ↓reduceDIte]
              exact (he (e.symm ⟨y, hy⟩)).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
            open_source := hU
            open_target := hV
            continuousOn_toFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              exact (continuous_subtypeVal.comp e.continuous).congr fun u ↦ he u
            continuousOn_invFun := by
              rw [continuousOn_iff_continuous_domRestrict]
              exact (continuous_subtypeVal.comp e.symm.continuous).congr fun y ↦ by simp
                  [y.property] },
    hx, rfl⟩

/-- `closure (leftHalfPlane g) ∪ closure (rightHalfPlane g) = Set.univ`. -/
theorem closure_leftHalfPlane_union_closure_rightHalfPlane (g : PSL(2, ℝ)) :
    closure (leftHalfPlane g) ∪ closure (rightHalfPlane g) = Set.univ := by
  ext z; simp only [mem_union, mem_univ, iff_true, closure_leftHalfPlane, closure_rightHalfPlane]
  rw [mem_leftHalfPlane_iff, mem_rightHalfPlane_iff]
  rcases lt_trichotomy (g⁻¹ • z).re 0 with h | h | h
  · exact Or.inl (Or.inl h)
  · right; right
    refine ⟨Real.log (g⁻¹ • z).im, ?_⟩
    rw [show geodesicLine g (Real.log (g⁻¹ • z).im) = g • geodesicLine 1 (Real.log (g⁻¹ • z).im) by
      rw [smul_geodesicLine, mul_one]]
    apply (smul_left_cancel_iff (g := g⁻¹)).1
    rw [inv_smul_smul]; apply UpperHalfPlane.ext; rw [geodesicLine_one_apply]
    apply Complex.ext
    · simpa using h.symm
    · simpa using Real.exp_log (UpperHalfPlane.im_pos (g⁻¹ • z))
  · exact Or.inr (Or.inl h)

/-- `closure (leftHalfPlane g) ∩ closure (rightHalfPlane g) = Set.range (geodesicLine g)`. -/
theorem closure_leftHalfPlane_inter_closure_rightHalfPlane (g : PSL(2, ℝ)) :
    closure (leftHalfPlane g) ∩ closure (rightHalfPlane g) = Set.range (geodesicLine g) := by
  ext z
  simp only [mem_inter_iff, closure_leftHalfPlane, closure_rightHalfPlane, mem_union]
  constructor
  · rintro ⟨hL | hz, hR | hz⟩
    · exact absurd ((mem_leftHalfPlane_iff g z).1 hL)
        (not_lt.2 ((mem_rightHalfPlane_iff g z).1 hR).le)
    · exact hz
    · exact hz
    · exact hz
  · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩

/-- **Closed-union local homeomorphism criterion**: if `f : X → Y` restricts to homeomorphisms
`e₁ : A₁ ≃ₜ B₁` and `e₂ : A₂ ≃ₜ B₂` on closed sets whose unions are neighborhoods of `x` and
`f x`, and whose inverses agree on `B₁ ∩ B₂`, then `f` admits an `OpenPartialHomeomorph` around
`x`. -/
theorem isLocalHomeomorphAt_of_closedUnion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {x : X} {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (hA₁_cl : IsClosed A₁) (hA₂_cl : IsClosed A₂)
    (hB₁_cl : IsClosed B₁) (hB₂_cl : IsClosed B₂)
    (hA_nhds : A₁ ∪ A₂ ∈ 𝓝 x) (hB_nhds : B₁ ∪ B₂ ∈ 𝓝 (f x))
    (e₁ : A₁ ≃ₜ B₁) (e₂ : A₂ ≃ₜ B₂)
    (he₁ : ∀ u : A₁, (e₁ u : Y) = f u) (he₂ : ∀ u : A₂, (e₂ u : Y) = f u)
    (hinv_agree : ∀ y (h1 : y ∈ B₁) (h2 : y ∈ B₂),
      (e₁.symm ⟨y, h1⟩ : X) = (e₂.symm ⟨y, h2⟩ : X)) :
    ∃ φ : OpenPartialHomeomorph X Y, x ∈ φ.source ∧ f = φ := by
  let eU : (A₁ ∪ A₂ : Set X) ≃ₜ (B₁ ∪ B₂ : Set Y) :=
    closedUnionHomeomorph hA₁_cl hA₂_cl hB₁_cl hB₂_cl e₁ e₂
      (fun u h1 h2 ↦ (he₁ ⟨u, h1⟩).trans (he₂ ⟨u, h2⟩).symm) hinv_agree
  have heU : ∀ u : (A₁ ∪ A₂ : Set X), (eU u : Y) = f u := fun u ↦ by
    rcases u.property with h1 | h2
    · exact (closedUnionHomeomorph_apply_left hA₁_cl hA₂_cl hB₁_cl hB₂_cl
        e₁ e₂ _ hinv_agree h1).trans (he₁ ⟨u.val, h1⟩)
    · exact (closedUnionHomeomorph_apply_right hA₁_cl hA₂_cl hB₁_cl hB₂_cl
        e₁ e₂ _ hinv_agree h2).trans (he₂ ⟨u.val, h2⟩)
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := mem_nhds_iff.1 hA_nhds
  obtain ⟨V₀, hV₀_sub, hV₀_open, hfxV₀⟩ := mem_nhds_iff.1 hB_nhds
  let U : Set X := {u ∈ U₀ | f u ∈ V₀}
  have hU_sub : U ⊆ A₁ ∪ A₂ := fun u hu ↦ hU₀_sub hu.1
  have hU_open : IsOpen U := by
    have hpre : IsOpen {u : (A₁ ∪ A₂ : Set X) | (u : X) ∈ U₀ ∧ (eU u : Y) ∈ V₀} :=
      (hU₀_open.preimage continuous_subtypeVal).inter
        (hV₀_open.preimage (continuous_subtypeVal.comp eU.continuous))
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.1 hpre
    have hUW : U = W ∩ U₀ := by
      ext u; constructor
      · rintro ⟨huU₀, hfuV₀⟩
        have huA : u ∈ A₁ ∪ A₂ := hU₀_sub huU₀
        have hmem : (⟨u, huA⟩ : (A₁ ∪ A₂ : Set X)) ∈ Subtype.val ⁻¹' W := by
          rw [hW_eq]; exact ⟨huU₀, by rw [heU ⟨u, huA⟩]; exact hfuV₀⟩
        exact ⟨hmem, huU₀⟩
      · rintro ⟨huW, huU₀⟩
        have huA : u ∈ A₁ ∪ A₂ := hU₀_sub huU₀
        have hmem : (⟨u, huA⟩ : (A₁ ∪ A₂ : Set X)) ∈
            {w : (A₁ ∪ A₂ : Set X) | (w : X) ∈ U₀ ∧ (eU w : Y) ∈ V₀} := by
          rw [← hW_eq]; exact huW
        exact ⟨huU₀, by rw [← heU ⟨u, huA⟩]; exact hmem.2⟩
    rw [hUW]; exact hW_open.inter hU₀_open
  let V' : Set Y := {y : Y | ∃ hy : y ∈ V₀, (eU.symm ⟨y, hV₀_sub hy⟩ : X) ∈ U₀}
  have hV'_sub : V' ⊆ B₁ ∪ B₂ := fun y ⟨hy, _⟩ ↦ hV₀_sub hy
  have hV'_open : IsOpen V' := by
    have hpre : IsOpen {y : (B₁ ∪ B₂ : Set Y) | (y : Y) ∈ V₀ ∧ (eU.symm y : X) ∈ U₀} :=
      (hV₀_open.preimage continuous_subtypeVal).inter
        (hU₀_open.preimage (continuous_subtypeVal.comp eU.symm.continuous))
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.1 hpre
    have hVW : V' = W ∩ V₀ := by
      ext y; constructor
      · rintro ⟨hyV₀, hyU₀⟩
        have hyB : y ∈ B₁ ∪ B₂ := hV₀_sub hyV₀
        have hmem : (⟨y, hyB⟩ : (B₁ ∪ B₂ : Set Y)) ∈ Subtype.val ⁻¹' W := by
          rw [hW_eq]; exact ⟨hyV₀, hyU₀⟩
        exact ⟨hmem, hyV₀⟩
      · rintro ⟨hyW, hyV₀⟩
        have hyB : y ∈ B₁ ∪ B₂ := hV₀_sub hyV₀
        have hmem : (⟨y, hyB⟩ : (B₁ ∪ B₂ : Set Y)) ∈
            {w : (B₁ ∪ B₂ : Set Y) | (w : Y) ∈ V₀ ∧ (eU.symm w : X) ∈ U₀} := by
          rw [← hW_eq]; exact hyW
        exact ⟨hyV₀, hmem.2⟩
    rw [hVW]; exact hW_open.inter hV₀_open
  let eUV : U ≃ₜ V' :=
    { toFun := fun u ↦ ⟨f u.val, u.property.2, by
        have h1 : (⟨f u.val, hV₀_sub u.property.2⟩ : (B₁ ∪ B₂ : Set Y)) =
            eU ⟨u.val, hU_sub u.property⟩ :=
          Subtype.ext (heU ⟨u.val, hU_sub u.property⟩).symm
        rw [h1, eU.symm_apply_apply]; exact u.property.1⟩
      invFun := fun y ↦ ⟨(eU.symm ⟨y.val, hV₀_sub y.property.1⟩ : X), y.property.2, by
        rw [← heU (eU.symm ⟨y.val, hV₀_sub y.property.1⟩), eU.apply_symm_apply]; exact y.property.1⟩
      left_inv := fun u ↦ Subtype.ext <| by
        dsimp only
        have h1 : (⟨f u.val, hV₀_sub u.property.2⟩ : (B₁ ∪ B₂ : Set Y)) =
            eU ⟨u.val, hU_sub u.property⟩ :=
          Subtype.ext (heU ⟨u.val, hU_sub u.property⟩).symm
        rw [h1, eU.symm_apply_apply]
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only
        rw [← heU (eU.symm ⟨y.val, hV₀_sub y.property.1⟩), eU.apply_symm_apply]
      continuous_toFun :=
        ((continuous_subtypeVal.comp (eU.continuous.comp
          (continuous_subtypeVal.subtype_mk fun u : U ↦ hU_sub u.property))).congr fun u ↦
            heU ⟨u.val, hU_sub u.property⟩).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp (eU.symm.continuous.comp
          (continuous_subtypeVal.subtype_mk fun y : V' ↦ hV'_sub y.property))).subtype_mk _ }
  exact exists_openPartialHomeomorph_of_open_homeomorph hU_open hV'_open ⟨hxU₀, hfxV₀⟩ eUV
    fun _ ↦ rfl

end HalfPlaneGluing

/-! ### 3. Ultraparallel Minimum Distance and Disjoint-Support Collar Twists -/

section UltraparallelDistanceAndTwists

/-- **Exact minimum distance between ultraparallel geodesics**: if `h : AreUltraparallel g₁ g₂`,
the distance between the two feet of their common perpendicular is strictly positive and is a
global lower bound on `dist z₁ z₂` for all `z₁ ∈ range (geodesicLine g₁)` and
`z₂ ∈ range (geodesicLine g₂)`. -/
theorem dist_orthoInter_le_dist_of_areUltraparallel {g₁ g₂ : PSL(2, ℝ)}
    (h : AreUltraparallel g₁ g₂) :
    let p₁ := orthoInter (areOrthogonal_left_commonPerpendicular h)
    let p₂ := orthoInter (areOrthogonal_commonPerpendicular_right h)
    0 < dist p₁ p₂ ∧
      ∀ z₁ ∈ Set.range (geodesicLine g₁), ∀ z₂ ∈ Set.range (geodesicLine g₂),
        dist p₁ p₂ ≤ dist z₁ z₂ := by
  set m := commonPerpendicular h
  set p₁ := orthoInter (areOrthogonal_left_commonPerpendicular h)
  set p₂ := orthoInter (areOrthogonal_commonPerpendicular_right h)
  have hp₁_ne_p₂ : p₁ ≠ p₂ := fun heq ↦ by
    have hdisj := ((areUltraparallel_iff_disjoint g₁ g₂).1 h).1
    have h1 : p₁ ∈ Set.range (geodesicLine g₁) := orthoInter_mem_left _
    have h2 : p₂ ∈ Set.range (geodesicLine g₂) := orthoInter_mem_right _
    exact Set.disjoint_left.1 hdisj h1 (heq ▸ h2)
  refine ⟨dist_pos.2 hp₁_ne_p₂, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have horth₁ : AreOrthogonal (1 : PSL(2, ℝ)) (m⁻¹ * g₁) := by
    have := (areOrthogonal_mul_left m⁻¹ m g₁).2 (areOrthogonal_left_commonPerpendicular h).symm
    simpa [inv_mul_cancel] using this
  have horth₂ : AreOrthogonal (1 : PSL(2, ℝ)) (m⁻¹ * g₂) := by
    have := (areOrthogonal_mul_left m⁻¹ m g₂).2 (areOrthogonal_commonPerpendicular_right h)
    simpa [inv_mul_cancel] using this
  obtain ⟨s₁, hs₁⟩ := (areOrthogonal_iff_exists_range_eq (g₁ := 1) (g₂ := m⁻¹ * g₁)).1 horth₁
  obtain ⟨s₂, hs₂⟩ := (areOrthogonal_iff_exists_range_eq (g₁ := 1) (g₂ := m⁻¹ * g₂)).1 horth₂
  simp only [one_mul] at hs₁ hs₂
  have hnorm_semi : ∀ (s : ℝ) (w : ℍ),
      w ∈ Set.range (geodesicLine (↑(dilation s) * ↑(rotation (π / 4)) : PSL(2, ℝ))) →
      Complex.normSq (w : ℂ) = Real.exp (2 * s) := by
    rintro s w ⟨t, rfl⟩
    rw [← smul_geodesicLine, UpperHalfPlane.pslMk_smul, coe_dilation_smul, Complex.normSq_mul,
      Complex.normSq_ofReal]
    have h1 : Complex.normSq ((geodesicLine (↑(rotation (π / 4)) : PSL(2, ℝ)) t : ℍ) : ℂ) = 1 := by
      have hrot_line : geodesicLine (↑(rotation (π / 4)) : PSL(2, ℝ)) t =
          (↑(rotation (π / 4)) : PSL(2, ℝ)) • geodesicLine 1 t := by
        rw [smul_geodesicLine, mul_one]
      rw [hrot_line, UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
      have hc : Real.cos (π / 4) = Real.sin (π / 4) := by
        rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hpos : 0 < Real.cos (π / 4) := by rw [Real.cos_pi_div_four]; positivity
      rw [Complex.normSq_div]
      simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        geodesicLine_one_apply, UpperHalfPlane.coe_mk, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Algebra.algebraMap_self, RingHom.id_apply,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add]
      have hden : Real.cos (π / 4) * Real.cos (π / 4) +
          -Real.sin (π / 4) * Real.exp t * (-Real.sin (π / 4) * Real.exp t) ≠ 0 := by
        nlinarith [sq_nonneg (Real.sin (π / 4) * Real.exp t), mul_pos hpos hpos]
      rw [div_eq_one_iff_eq hden, ← hc]; ring
    rw [h1, mul_one, ← Real.exp_add, two_mul]
  have hp1_eq : m⁻¹ • p₁ = geodesicLine 1 s₁ := by
    have hmem1 : m⁻¹ • p₁ ∈ Set.range (geodesicLine 1) := by
      obtain ⟨t, ht⟩ := orthoInter_mem_right (areOrthogonal_left_commonPerpendicular h)
      change geodesicLine m t = p₁ at ht
      exact ⟨t, by rw [← ht, smul_geodesicLine, inv_mul_cancel]⟩
    have hmem2 : m⁻¹ • p₁ ∈
        Set.range (geodesicLine (↑(dilation s₁) * ↑(rotation (π / 4)) : PSL(2, ℝ))) := by
      rw [← hs₁]
      obtain ⟨t, ht⟩ := orthoInter_mem_left (areOrthogonal_left_commonPerpendicular h)
      change geodesicLine g₁ t = p₁ at ht
      exact ⟨t, by rw [← ht, smul_geodesicLine]⟩
    obtain ⟨t, ht⟩ := hmem1
    have hns := hnorm_semi s₁ (m⁻¹ • p₁) hmem2
    rw [← ht, geodesicLine_one_apply, Complex.normSq_apply] at hns
    change (0 : ℝ) * 0 + Real.exp t * Real.exp t = Real.exp (2 * s₁) at hns
    rw [zero_mul, zero_add, ← Real.exp_add, ← two_mul] at hns
    have hts : t = s₁ := by linarith [Real.exp_injective hns]
    rw [← ht, hts]
  have hp2_eq : m⁻¹ • p₂ = geodesicLine 1 s₂ := by
    have hmem1 : m⁻¹ • p₂ ∈ Set.range (geodesicLine 1) := by
      obtain ⟨t, ht⟩ := orthoInter_mem_left (areOrthogonal_commonPerpendicular_right h)
      change geodesicLine m t = p₂ at ht
      exact ⟨t, by rw [← ht, smul_geodesicLine, inv_mul_cancel]⟩
    have hmem2 : m⁻¹ • p₂ ∈
        Set.range (geodesicLine (↑(dilation s₂) * ↑(rotation (π / 4)) : PSL(2, ℝ))) := by
      rw [← hs₂]
      obtain ⟨t, ht⟩ := orthoInter_mem_right (areOrthogonal_commonPerpendicular_right h)
      change geodesicLine g₂ t = p₂ at ht
      exact ⟨t, by rw [← ht, smul_geodesicLine]⟩
    obtain ⟨t, ht⟩ := hmem1
    have hns := hnorm_semi s₂ (m⁻¹ • p₂) hmem2
    rw [← ht, geodesicLine_one_apply, Complex.normSq_apply] at hns
    change (0 : ℝ) * 0 + Real.exp t * Real.exp t = Real.exp (2 * s₂) at hns
    rw [zero_mul, zero_add, ← Real.exp_add, ← two_mul] at hns
    have hts : t = s₂ := by linarith [Real.exp_injective hns]
    rw [← ht, hts]
  have hdp : dist p₁ p₂ = |s₁ - s₂| := by
    rw [← (isometry_smul ℍ m⁻¹).dist_eq, hp1_eq, hp2_eq, dist_geodesicLine]
  set w₁ := m⁻¹ • z₁
  set w₂ := m⁻¹ • z₂
  have hw₁ : Complex.normSq (w₁ : ℂ) = Real.exp (2 * s₁) := by
    apply hnorm_semi s₁ w₁; rw [← hs₁]
    obtain ⟨t, rfl⟩ := hz₁; exact ⟨t, (smul_geodesicLine m⁻¹ g₁ t).symm⟩
  have hw₂ : Complex.normSq (w₂ : ℂ) = Real.exp (2 * s₂) := by
    apply hnorm_semi s₂ w₂; rw [← hs₂]
    obtain ⟨t, rfl⟩ := hz₂; exact ⟨t, (smul_geodesicLine m⁻¹ g₂ t).symm⟩
  have hdist_eq : dist z₁ z₂ = dist w₁ w₂ := ((isometry_smul ℍ m⁻¹).dist_eq z₁ z₂).symm
  rw [hdp, hdist_eq]
  have hcosh_le : Real.cosh (s₁ - s₂) ≤ Real.cosh (dist w₁ w₂) := by
    rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply,
      Real.cosh_eq, Real.exp_sub, Real.exp_neg, Real.exp_sub, inv_div]
    have hns1 : w₁.re ^ 2 + w₁.im ^ 2 = Real.exp (2 * s₁) := by
      simpa [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq] using hw₁
    have hns2 : w₂.re ^ 2 + w₂.im ^ 2 = Real.exp (2 * s₂) := by
      simpa [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sq] using hw₂
    have hy1 : 0 < w₁.im := w₁.im_pos
    have hy2 : 0 < w₂.im := w₂.im_pos
    have he1 : 0 < Real.exp s₁ := Real.exp_pos s₁
    have he2 : 0 < Real.exp s₂ := Real.exp_pos s₂
    have hsq1 : Real.exp (2 * s₁) = Real.exp s₁ ^ 2 := by
        rw [← Real.exp_natCast_mul]; push_cast; rfl
    have hsq2 : Real.exp (2 * s₂) = Real.exp s₂ ^ 2 := by
        rw [← Real.exp_natCast_mul]; push_cast; rfl
    have hcs : (w₁.re * w₂.re + w₁.im * w₂.im) ^ 2 ≤ (Real.exp s₁ * Real.exp s₂) ^ 2 := by
      rw [mul_pow, ← hsq1, ← hsq2]; nlinarith [sq_nonneg (w₁.re * w₂.im - w₁.im * w₂.re)]
    have hcs2 : w₁.re * w₂.re + w₁.im * w₂.im ≤ Real.exp s₁ * Real.exp s₂ :=
      le_of_sq_le_sq hcs (mul_nonneg he1.le he2.le)
    have hmain : (Real.exp (2 * s₁) + Real.exp (2 * s₂)) * (w₁.im * w₂.im) ≤
        (Real.exp (2 * s₁) + Real.exp (2 * s₂) - 2 * w₁.re * w₂.re) *
          (Real.exp s₁ * Real.exp s₂) := by
      have h1 : 0 ≤ Real.exp (2 * s₁) + Real.exp (2 * s₂) - 2 * (Real.exp s₁ * Real.exp s₂) := by
        nlinarith [sq_nonneg (Real.exp s₁ - Real.exp s₂), hsq1, hsq2]
      have h2a : w₁.im ≤ Real.exp s₁ :=
        le_of_sq_le_sq (by nlinarith [sq_nonneg w₁.re, hns1, hsq1]) he1.le
      have h2b : w₂.im ≤ Real.exp s₂ :=
        le_of_sq_le_sq (by nlinarith [sq_nonneg w₂.re, hns2, hsq2]) he2.le
      have h2 : w₁.im * w₂.im ≤ Real.exp s₁ * Real.exp s₂ :=
        mul_le_mul h2a h2b hy2.le he1.le
      nlinarith [mul_nonneg h1 (sub_nonneg.2 h2)]
    have hden1 : 0 < 2 * Real.exp s₁ * Real.exp s₂ := by positivity
    have hden2 : 0 < 2 * w₁.im * w₂.im := by positivity
    rw [show (Real.exp s₁ / Real.exp s₂ + Real.exp s₂ / Real.exp s₁) / 2 =
        (Real.exp (2 * s₁) + Real.exp (2 * s₂)) / (2 * Real.exp s₁ * Real.exp s₂) by
      rw [hsq1, hsq2, sq, sq]; field_simp [he1.ne', he2.ne']]
    rw [show 1 + (((w₁ : ℂ) - (w₂ : ℂ)).re * ((w₁ : ℂ) - (w₂ : ℂ)).re +
          ((w₁ : ℂ) - (w₂ : ℂ)).im * ((w₁ : ℂ) - (w₂ : ℂ)).im) / (2 * w₁.im * w₂.im) =
        (Real.exp (2 * s₁) + Real.exp (2 * s₂) - 2 * w₁.re * w₂.re) / (2 * w₁.im * w₂.im) by
      simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      field_simp [hy1.ne', hy2.ne']; nlinarith [hns1, hns2]]
    rw [div_le_div_iff₀ hden1 hden2]; linarith
  simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 hcosh_le

/-- Symmetric two-sided hyperbolic collar twist around `geodesicLine g` of half-width `w` and
shift `α`, defined in global Fermi coordinates `fermiCoord g`. -/
def symmCollarTwist (g : PSL(2, ℝ)) (w α : ℝ) : ℍ ≃ₜ ℍ :=
  (fermiCoord g).symm.trans ((collarTwist w α).trans (fermiCoord g))

/-- Evaluation of `symmCollarTwist` in Fermi coordinates. -/
theorem symmCollarTwist_fermiCoord (g : PSL(2, ℝ)) (w α t r : ℝ) :
    symmCollarTwist g w α (fermiCoord g (t, r)) =
      fermiCoord g (t + α * collarCutoff w r, r) := by
  simp only [symmCollarTwist, Homeomorph.trans_apply, Homeomorph.symm_apply_apply,
    collarTwist_apply]

/-- On the axis `geodesicLine g`, `symmCollarTwist` shifts parameter by `+α`. -/
theorem symmCollarTwist_geodesicLine (g : PSL(2, ℝ)) (w α t : ℝ) :
    symmCollarTwist g w α (geodesicLine g t) = geodesicLine g (t + α) := by
  rw [← fermiCoord_zero_snd g t, symmCollarTwist_fermiCoord, collarCutoff_zero, mul_one,
    fermiCoord_zero_snd]

/-- Outside distance `w` from `geodesicLine g`, `symmCollarTwist g w α` is the identity. -/
theorem symmCollarTwist_eq_self_of_le_infDist (g : PSL(2, ℝ)) {w : ℝ} (hw : 0 < w) (α : ℝ)
    {z : ℍ} (hz : w ≤ Metric.infDist z (Set.range (geodesicLine g))) :
    symmCollarTwist g w α z = z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at hz
  rw [← hzeq, symmCollarTwist_fermiCoord, collarCutoff_eq_zero_of_le_abs hw hz, mul_zero, add_zero]

/-- `symmCollarTwist` commutes with every hyperbolic translation along `geodesicLine g`. -/
theorem symmCollarTwist_smul_conj_dilation (g : PSL(2, ℝ)) (w α τ : ℝ) (z : ℍ) :
    symmCollarTwist g w α ((g * ↑(dilation τ) * g⁻¹) • z) =
      (g * ↑(dilation τ) * g⁻¹) • symmCollarTwist g w α z := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, ← fermiCoord_add_fst g t τ r, symmCollarTwist_fermiCoord,
    symmCollarTwist_fermiCoord, ← fermiCoord_add_fst g (t + α * collarCutoff w r) τ r]
  congr 1; ext <;> [ring; rfl]

/-- `symmCollarTwist` preserves `infDist` to its axis. -/
theorem infDist_symmCollarTwist (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    Metric.infDist (symmCollarTwist g w α z) (Set.range (geodesicLine g)) =
      Metric.infDist z (Set.range (geodesicLine g)) := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, symmCollarTwist_fermiCoord, infDist_fermiCoord_range_geodesicLine,
    infDist_fermiCoord_range_geodesicLine]

/-- `symmCollarTwist` preserves `leftHalfPlane g`. -/
theorem symmCollarTwist_mem_leftHalfPlane_iff (g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    symmCollarTwist g w α z ∈ leftHalfPlane g ↔ z ∈ leftHalfPlane g := by
  rcases hp : (fermiCoord g).symm z with ⟨t, r⟩
  have hzeq : fermiCoord g (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, symmCollarTwist_fermiCoord, fermiCoord_mem_leftHalfPlane_iff,
    fermiCoord_mem_leftHalfPlane_iff]

/-- Conjugating `symmCollarTwist g w α` by `h : PSL(2, ℝ)` yields
`symmCollarTwist (h * g) w α`. -/
theorem symmCollarTwist_mul_left (h g : PSL(2, ℝ)) (w α : ℝ) (z : ℍ) :
    h • symmCollarTwist g w α (h⁻¹ • z) = symmCollarTwist (h * g) w α z := by
  have hfermi : ∀ p : ℝ × ℝ, fermiCoord (h * g) p = h • fermiCoord g p := fun ⟨t, r⟩ ↦ by
    rw [fermiCoord_apply, fermiCoord_apply, mul_smul]
  rcases hp : (fermiCoord (h * g)).symm z with ⟨t, r⟩
  have hzeq : fermiCoord (h * g) (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  have hinv : h⁻¹ • z = fermiCoord g (t, r) := by rw [← hzeq, hfermi, inv_smul_smul]
  rw [hinv, ← hzeq, symmCollarTwist_fermiCoord, symmCollarTwist_fermiCoord, hfermi]

/-- If two geodesics `g₁, g₂` have minimum separation at least `2 * w` (`w > 0`), their symmetric
`w`-collar twists have disjoint supports and commute globally on `ℍ`. -/
theorem symmCollarTwist_comm_of_dist_ge {g₁ g₂ : PSL(2, ℝ)} {w : ℝ} (hw : 0 < w)
    (hsep : ∀ z₁ ∈ Set.range (geodesicLine g₁), ∀ z₂ ∈ Set.range (geodesicLine g₂),
      2 * w ≤ dist z₁ z₂) (α₁ α₂ : ℝ) (z : ℍ) :
    symmCollarTwist g₁ w α₁ (symmCollarTwist g₂ w α₂ z) =
      symmCollarTwist g₂ w α₂ (symmCollarTwist g₁ w α₁ z) := by
  have hdisj : ∀ u : ℍ, Metric.infDist u (Set.range (geodesicLine g₁)) < w →
      w ≤ Metric.infDist u (Set.range (geodesicLine g₂)) := by
    intro u hu
    obtain ⟨z₁, hz₁, hd₁⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).1 hu
    refine (Metric.le_infDist (Set.range_nonempty _)).2 fun z₂ hz₂ ↦ ?_
    have htri := dist_triangle z₁ u z₂
    rw [dist_comm z₁ u] at htri
    linarith [hsep z₁ hz₁ z₂ hz₂]
  by_cases h1 : Metric.infDist z (Set.range (geodesicLine g₁)) < w
  · have h2 : w ≤ Metric.infDist z (Set.range (geodesicLine g₂)) := hdisj z h1
    have h2' : w ≤ Metric.infDist (symmCollarTwist g₁ w α₁ z) (Set.range (geodesicLine g₂)) :=
      hdisj _ (by rwa [infDist_symmCollarTwist])
    rw [symmCollarTwist_eq_self_of_le_infDist g₂ hw α₂ h2,
      symmCollarTwist_eq_self_of_le_infDist g₂ hw α₂ h2']
  · push Not at h1
    by_cases h2 : Metric.infDist z (Set.range (geodesicLine g₂)) < w
    · have h2t : Metric.infDist (symmCollarTwist g₂ w α₂ z) (Set.range (geodesicLine g₂)) < w := by
        rwa [infDist_symmCollarTwist]
      have h1' : w ≤ Metric.infDist (symmCollarTwist g₂ w α₂ z) (Set.range (geodesicLine g₁)) := by
        obtain ⟨z₂, hz₂, hd₂⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).1 h2t
        refine (Metric.le_infDist (Set.range_nonempty _)).2 fun z₁ hz₁ ↦ ?_
        have htri := dist_triangle z₁ (symmCollarTwist g₂ w α₂ z) z₂
        rw [dist_comm z₁] at htri
        linarith [hsep z₁ hz₁ z₂ hz₂, dist_comm z₁ z₂,
          dist_comm z₁ (symmCollarTwist g₂ w α₂ z)]
      rw [symmCollarTwist_eq_self_of_le_infDist g₁ hw α₁ h1,
        symmCollarTwist_eq_self_of_le_infDist g₁ hw α₁ h1']
    · push Not at h2
      rw [symmCollarTwist_eq_self_of_le_infDist g₁ hw α₁ h1,
        symmCollarTwist_eq_self_of_le_infDist g₂ hw α₂ h2,
        symmCollarTwist_eq_self_of_le_infDist g₁ hw α₁ h1]

end UltraparallelDistanceAndTwists

/-! ### 4. Boundary Orientation and Preservation of `IsCCWInwardTriple` -/

section BoundaryOrientation

/-- The Möbius action of `g : PSL(2, ℝ)` as a homeomorphism `OnePoint ℝ ≃ₜ OnePoint ℝ`. -/
def pslOnePointHomeomorph (g : PSL(2, ℝ)) : OnePoint ℝ ≃ₜ OnePoint ℝ where
  toFun ξ := g • ξ
  invFun ξ := g⁻¹ • ξ
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun :=
    (continuous_boundaryMapOfQI (isometry_smul ℍ g).isQuasiIsometricEmbedding).congr
      (boundaryMapOfQI_smul g)
  continuous_invFun :=
    (continuous_boundaryMapOfQI (isometry_smul ℍ g⁻¹).isQuasiIsometricEmbedding).congr
      (boundaryMapOfQI_smul g⁻¹)

/-- Unfolding lemma for `pslOnePointHomeomorph`. -/
@[simp]
theorem pslOnePointHomeomorph_apply (g : PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    pslOnePointHomeomorph g ξ = g • ξ := by rfl

/-- Conjugation of a boundary homeomorphism `F : OnePoint ℝ ≃ₜ OnePoint ℝ` to `Circle ≃ₜ Circle`
via `cayleyBoundary`. -/
def boundaryToCircle (F : OnePoint ℝ ≃ₜ OnePoint ℝ) : Circle ≃ₜ Circle :=
  cayleyBoundary.symm.trans (F.trans cayleyBoundary)

/-- Unfolding lemma for `boundaryToCircle`. -/
theorem boundaryToCircle_def (F : OnePoint ℝ ≃ₜ OnePoint ℝ) :
    boundaryToCircle F = cayleyBoundary.symm.trans (F.trans cayleyBoundary) := by rfl

/-- The reflection `J : x ↦ -x, ∞ ↦ ∞` as a homeomorphism `OnePoint ℝ ≃ₜ OnePoint ℝ`. -/
def jOnePointHomeomorph : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  cayleyBoundary.trans (Circle.conjHomeomorph.trans cayleyBoundary.symm)

/-- Pointwise evaluation of `jOnePointHomeomorph`: it coincides with `UpperHalfPlane.J • ·`. -/
@[simp]
theorem jOnePointHomeomorph_apply (ξ : OnePoint ℝ) :
    jOnePointHomeomorph ξ = UpperHalfPlane.J • ξ := by
  apply cayleyBoundary.injective
  simp only [jOnePointHomeomorph, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  apply Circle.coe_injective
  induction ξ using OnePoint.rec with
  | infty =>
    rw [J_smul_infty, cayleyBoundary_infty, Circle.conjHomeomorph_apply, Circle.coe_one,
      Circle.coe_inv_eq_conj, Circle.coe_one, map_one]
  | coe x =>
    rw [J_smul_coe, cayleyBoundary_coe, cayleyBoundary_coe, Circle.conjHomeomorph_apply,
      Circle.coe_inv_eq_conj, TauCeti.coe_boundaryCayley, TauCeti.coe_boundaryCayley,
      map_div₀, map_sub, map_add, Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add,
      Complex.ofReal_neg]
    have h1 : (x : ℂ) + -Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h2 : -(x : ℂ) + Complex.I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this
    rw [div_eq_div_iff h1 h2]; ring

/-- Under `boundaryToCircle`, `jOnePointHomeomorph` is `Circle.conjHomeomorph`. -/
theorem boundaryToCircle_jOnePoint :
    boundaryToCircle jOnePointHomeomorph = Circle.conjHomeomorph := by
  ext u
  simp [boundaryToCircle_def, jOnePointHomeomorph]

/-- A homeomorphism `F : OnePoint ℝ ≃ₜ OnePoint ℝ` is **orientation-preserving** if its Cayley
conjugate on `Circle` has `Homeomorph.circleOrientationHom = 1`. -/
def IsOrientationPreservingBoundary (F : OnePoint ℝ ≃ₜ OnePoint ℝ) : Prop :=
  Homeomorph.circleOrientationHom (boundaryToCircle F) = 1

/-- Unfolding lemma for `IsOrientationPreservingBoundary`. -/
theorem isOrientationPreservingBoundary_def (F : OnePoint ℝ ≃ₜ OnePoint ℝ) :
    IsOrientationPreservingBoundary F =
      (Homeomorph.circleOrientationHom (boundaryToCircle F) = 1) := by rfl

/-- The identity on `OnePoint ℝ` is orientation-preserving. -/
theorem isOrientationPreservingBoundary_refl :
    IsOrientationPreservingBoundary (Homeomorph.refl (OnePoint ℝ)) := by
  rw [isOrientationPreservingBoundary_def,
    show boundaryToCircle (Homeomorph.refl _) = Homeomorph.refl Circle by
      ext u; simp [boundaryToCircle_def]]
  exact Homeomorph.circleOrientationHom_refl

/-- Composition of orientation-preserving boundary homeomorphisms is orientation-preserving. -/
theorem isOrientationPreservingBoundary_trans {F G : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hF : IsOrientationPreservingBoundary F) (hG : IsOrientationPreservingBoundary G) :
    IsOrientationPreservingBoundary (F.trans G) := by
  rw [isOrientationPreservingBoundary_def,
    show boundaryToCircle (F.trans G) = (boundaryToCircle F).trans (boundaryToCircle G) by
      ext u; simp [boundaryToCircle_def],
    Homeomorph.circleOrientationHom_trans, hF, hG, mul_one]

/-- The inverse of an orientation-preserving boundary homeomorphism is orientation-preserving. -/
theorem isOrientationPreservingBoundary_symm {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hF : IsOrientationPreservingBoundary F) :
    IsOrientationPreservingBoundary F.symm := by
  rw [isOrientationPreservingBoundary_def,
    show boundaryToCircle F.symm = (boundaryToCircle F).symm by
      ext u; simp [boundaryToCircle_def],
    Homeomorph.circleOrientationHom_symm, hF, inv_one]

/-- `jOnePointHomeomorph` reverses boundary orientation (`circleOrientationHom = -1`). -/
theorem circleOrientationHom_boundaryToCircle_jOnePoint :
    Homeomorph.circleOrientationHom (boundaryToCircle jOnePointHomeomorph) = -1 := by
  rw [boundaryToCircle_jOnePoint, Homeomorph.circleOrientationHom_conjHomeomorph]

/-- **Every `g : PSL(2, ℝ)` acts orientation-preservingly on `∂ℍ`**: proved purely algebraically
via the Iwasawa decomposition `g = upperRightHom x * dilation s * rotation θ`, since every factor
is a square in `PSL(2, ℝ)` and every element of `ℤˣ` squares to `1`. -/
theorem isOrientationPreservingBoundary_psl (g : PSL(2, ℝ)) :
    IsOrientationPreservingBoundary (pslOnePointHomeomorph g) := by
  let ψ : PSL(2, ℝ) →* ℤˣ :=
    { toFun := fun k ↦ Homeomorph.circleOrientationHom (boundaryToCircle (pslOnePointHomeomorph k))
      map_one' := by
        rw [show pslOnePointHomeomorph 1 = Homeomorph.refl _ by ext ξ; simp]
        exact isOrientationPreservingBoundary_refl
      map_mul' := fun k₁ k₂ ↦ by
        rw [show boundaryToCircle (pslOnePointHomeomorph (k₁ * k₂)) =
            (boundaryToCircle (pslOnePointHomeomorph k₂)).trans
              (boundaryToCircle (pslOnePointHomeomorph k₁)) by
          ext u; simp [boundaryToCircle_def, mul_smul]]
        exact Homeomorph.circleOrientationHom_trans _ _ }
  have hsq : ∀ k : PSL(2, ℝ), ψ (k * k) = 1 := fun k ↦ by
    rw [map_mul]; rcases Int.units_eq_one_or (ψ k) with h | h <;> simp [h]
  have hur : ∀ x : ℝ, ψ (upperRightHom x) = 1 := fun x ↦ by
    rw [show upperRightHom x = upperRightHom (x / 2) * upperRightHom (x / 2) by
      rw [← AddChar.map_add_eq_mul, add_halves]]
    exact hsq _
  have hdil : ∀ s : ℝ, ψ (↑(dilation s) : PSL(2, ℝ)) = 1 := fun s ↦ by
    rw [show (↑(dilation s) : PSL(2, ℝ)) = ↑(dilation (s / 2)) * ↑(dilation (s / 2)) by
      rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add, add_halves]]
    exact hsq _
  have hrot : ∀ θ : ℝ, ψ (↑(rotation θ) : PSL(2, ℝ)) = 1 := fun θ ↦ by
    rw [show (↑(rotation θ) : PSL(2, ℝ)) = ↑(rotation (θ / 2)) * ↑(rotation (θ / 2)) by
      rw [← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.rotation_add, add_halves]]
    exact hsq _
  set z := g • UpperHalfPlane.I
  set x := z.re
  set s := Real.log z.im
  set k := (↑(dilation (-s)) : PSL(2, ℝ)) * upperRightHom (-x) * g
  have hkI : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [k]
    rw [mul_smul, mul_smul]
    change (↑(dilation (-s)) : PSL(2, ℝ)) • (upperRightHom (-x) • z) = UpperHalfPlane.I
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.pslMk_smul, coe_dilation_smul, upperRightHom_smul]
    apply Complex.ext
    · simp only [Complex.re_ofReal_mul, UpperHalfPlane.coe_re, UpperHalfPlane.vadd_re,
        UpperHalfPlane.I_re, x, neg_add_cancel, mul_zero]
    · simp only [Complex.im_ofReal_mul, UpperHalfPlane.coe_im, UpperHalfPlane.vadd_im,
        UpperHalfPlane.I_im, s, Real.exp_neg, Real.exp_log z.im_pos]
      exact inv_mul_cancel₀ z.im_pos.ne'
  obtain ⟨θ, hθ⟩ := Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hkI
  have hg_eq : g = upperRightHom x * ↑(dilation s) * ↑(rotation θ) := by
    have hk' : upperRightHom x * ↑(dilation s) * k = g := by
      dsimp only [k]
      rw [mul_assoc, ← mul_assoc (↑(dilation s) : PSL(2, ℝ)),
        ← mul_assoc (↑(dilation s) : PSL(2, ℝ)), ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, add_neg_cancel,
        Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, one_mul,
        ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul]
    rw [← hk', hθ]
  change ψ g = 1
  rw [hg_eq, map_mul, map_mul, hur, hdil, hrot, one_mul, one_mul]

private theorem cayleyAngle_strictMono : StrictMono TauCeti.cayleyAngle := fun _ _ h ↦ by
  simp only [TauCeti.cayleyAngle_def]; linarith [Real.arctan_strictMono h]

/-- **Boundary-orientation preservation of `IsCCWInwardTriple`**: if `F : OnePoint ℝ ≃ₜ OnePoint ℝ`
is orientation-preserving and `(g₀', g₁', g₂')` have ideal endpoints equal to `F` of the ideal
endpoints of an `IsCCWInwardTriple g₀ g₁ g₂`, then `IsCCWInwardTriple g₀' g₁' g₂'`. -/
theorem isCCWInwardTriple_of_boundaryHomeomorph {F : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hF : IsOrientationPreservingBoundary F) {g₀ g₁ g₂ g₀' g₁' g₂' : PSL(2, ℝ)}
    (h : IsCCWInwardTriple g₀ g₁ g₂)
    (h00 : g₀' • ((0 : ℝ) : OnePoint ℝ) = F (g₀ • ((0 : ℝ) : OnePoint ℝ)))
    (h0i : g₀' • (∞ : OnePoint ℝ) = F (g₀ • (∞ : OnePoint ℝ)))
    (h10 : g₁' • ((0 : ℝ) : OnePoint ℝ) = F (g₁ • ((0 : ℝ) : OnePoint ℝ)))
    (h1i : g₁' • (∞ : OnePoint ℝ) = F (g₁ • (∞ : OnePoint ℝ)))
    (h20 : g₂' • ((0 : ℝ) : OnePoint ℝ) = F (g₂ • ((0 : ℝ) : OnePoint ℝ)))
    (h2i : g₂' • (∞ : OnePoint ℝ) = F (g₂ • (∞ : OnePoint ℝ))) :
    IsCCWInwardTriple g₀' g₁' g₂' := by
  obtain ⟨u, a₁, b₁, a₂, b₂, ha₁, hab₁, hb₁a₂, hab₂, hug0, hug10, hug1i, hug20, hug2i⟩ :=
    (isCCWInwardTriple_def g₀ g₁ g₂).1 h
  set u' : PSL(2, ℝ) := pslS * g₀'⁻¹
  have hu'g0' : u' * g₀' = pslS := by simp [u']
  let H : OnePoint ℝ ≃ₜ OnePoint ℝ :=
    (pslOnePointHomeomorph u).symm.trans (F.trans (pslOnePointHomeomorph u'))
  have hH_orient : IsOrientationPreservingBoundary H :=
    isOrientationPreservingBoundary_trans
      (isOrientationPreservingBoundary_symm (isOrientationPreservingBoundary_psl u))
      (isOrientationPreservingBoundary_trans hF (isOrientationPreservingBoundary_psl u'))
  have hH_infty : H ∞ = ∞ := by
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply]
    have hsym : (pslOnePointHomeomorph u).symm ∞ = g₀ • ((0 : ℝ) : OnePoint ℝ) := by
      apply (pslOnePointHomeomorph u).injective
      rw [Homeomorph.apply_symm_apply, pslOnePointHomeomorph_apply, ← mul_smul, hug0,
        pslS_smul_zero]
    rw [hsym, ← h00, ← mul_smul, hu'g0', pslS_smul_zero]
  have hH_zero : H ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply]
    have hsym : (pslOnePointHomeomorph u).symm ((0 : ℝ) : OnePoint ℝ) = g₀ • (∞ : OnePoint ℝ) := by
      apply (pslOnePointHomeomorph u).injective
      rw [Homeomorph.apply_symm_apply, pslOnePointHomeomorph_apply, ← mul_smul, hug0,
        pslS_smul_infty]
    rw [hsym, ← h0i, ← mul_smul, hu'g0', pslS_smul_infty]
  have hH_map : ∀ {g g' : PSL(2, ℝ)} {ξ η : OnePoint ℝ},
      g' • ξ = F (g • ξ) → (u * g) • ξ = η → H η = (u' * g') • ξ := by
    intro g g' ξ η hgg' huη
    simp only [H, Homeomorph.trans_apply, pslOnePointHomeomorph_apply]
    have hsym : (pslOnePointHomeomorph u).symm η = g • ξ := by
      apply (pslOnePointHomeomorph u).injective
      rw [Homeomorph.apply_symm_apply, pslOnePointHomeomorph_apply, ← mul_smul, huη]
    rw [hsym, ← hgg', ← mul_smul]
  obtain ⟨L₀, hL₀⟩ := (boundaryToCircle H).toContinuousMap.exists_isCircleLift
  have hL₀_exp0 : Circle.exp (L₀ 0) = 1 := by
    rw [hL₀.exp_eq, Circle.exp_zero, Homeomorph.coe_toContinuousMap, boundaryToCircle_def,
      Homeomorph.trans_apply, Homeomorph.trans_apply, ← cayleyBoundary_infty,
      Homeomorph.symm_apply_apply, hH_infty, cayleyBoundary_infty]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hL₀_exp0
  let L : ℝ → ℝ := fun t ↦ L₀ t + (-k : ℤ) * (2 * π)
  have hL : (boundaryToCircle H).toContinuousMap.IsCircleLift L := hL₀.add_int_mul_const (-k)
  have hL_mono : StrictMono L :=
    ((boundaryToCircle H).circleOrientationHom_eq_one_iff_strictMono hL).1 hH_orient
  have hL_zero : L 0 = 0 := by
    dsimp only [L]; push_cast; linarith
  have hL_two_pi : L (2 * π) = 2 * π := by
    have hper := hL.add_two_pi 0
    have hdeg : ((boundaryToCircle H).toContinuousMap.circleDegree : ℝ) = 1 := by
      have : (Homeomorph.circleOrientationHom (boundaryToCircle H) : ℤ) =
          (boundaryToCircle H).toContinuousMap.circleDegree :=
        Homeomorph.val_circleOrientationHom _
      rw [hH_orient, Units.val_one] at this
      exact_mod_cast this.symm
    rw [zero_add, hL_zero, hdeg, one_mul, zero_add] at hper
    exact hper
  have hL_pi : L π = π := by
    have hexp_pi : Circle.exp (L π) = Circle.exp π := by
      rw [hL.exp_eq]
      have hc0 : Circle.exp π = cayleyBoundary ((0 : ℝ) : OnePoint ℝ) := by
        simpa [TauCeti.cayleyAngle_def] using
          (TauCeti.exp_cayleyAngle 0).trans (cayleyBoundary_coe 0).symm
      rw [hc0, Homeomorph.coe_toContinuousMap, boundaryToCircle_def, Homeomorph.trans_apply,
        Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hH_zero]
    have h1 : Circle.exp (L π - π) = 1 := by
      rw [Circle.exp_sub, hexp_pi, div_self']
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
    have hlt0 : 0 < L π := hL_zero ▸ hL_mono Real.pi_pos
    have hlt2 : L π < 2 * π := hL_two_pi ▸ hL_mono (by linarith [Real.pi_pos])
    have hm0 : m = 0 := by
      have hpi : 0 < π := Real.pi_pos
      have hm_lt : (m : ℝ) < 1 := by nlinarith
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have h1 : m < 1 := by exact_mod_cast hm_lt
      have h2 : -1 < m := by exact_mod_cast hm_gt
      omega
    subst hm0; simp at hm; linarith
  have hpos_val : ∀ x : ℝ, 0 < x →
      let y := Real.tan ((L (TauCeti.cayleyAngle x) - π) / 2)
      0 < y ∧ H (x : OnePoint ℝ) = (y : OnePoint ℝ) := by
    intro x hx
    have hgt : π < TauCeti.cayleyAngle x := by
      have := cayleyAngle_strictMono hx; simpa [TauCeti.cayleyAngle_def] using this
    have hlt : TauCeti.cayleyAngle x < 2 * π :=
      (TauCeti.range_cayleyAngle ▸ Set.mem_range_self x).2
    have hLgt : π < L (TauCeti.cayleyAngle x) := hL_pi ▸ hL_mono hgt
    have hLlt : L (TauCeti.cayleyAngle x) < 2 * π := hL_two_pi ▸ hL_mono hlt
    set θ := (L (TauCeti.cayleyAngle x) - π) / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by dsimp only [θ]; linarith
    refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt, ?_⟩
    apply cayleyBoundary.injective
    rw [cayleyBoundary_coe, ← TauCeti.exp_cayleyAngle (Real.tan θ)]
    have hang : TauCeti.cayleyAngle (Real.tan θ) = L (TauCeti.cayleyAngle x) := by
      rw [TauCeti.cayleyAngle_def, Real.arctan_tan (by linarith) hθ_lt]; dsimp only [θ]; ring
    rw [hang, hL.exp_eq, TauCeti.exp_cayleyAngle, ← cayleyBoundary_coe,
      Homeomorph.coe_toContinuousMap, boundaryToCircle_def]
    exact (congrArg cayleyBoundary (congrArg H (cayleyBoundary.symm_apply_apply _))).symm
  have hstrict : ∀ {x y : ℝ}, 0 < x → x < y →
      Real.tan ((L (TauCeti.cayleyAngle x) - π) / 2) <
        Real.tan ((L (TauCeti.cayleyAngle y) - π) / 2) := by
    intro x y hx hxy
    have hlt_x : TauCeti.cayleyAngle x < 2 * π :=
      (TauCeti.range_cayleyAngle ▸ Set.mem_range_self x).2
    have hlt_y : TauCeti.cayleyAngle y < 2 * π :=
      (TauCeti.range_cayleyAngle ▸ Set.mem_range_self y).2
    have hgt_x : π < TauCeti.cayleyAngle x := by
      have := cayleyAngle_strictMono hx; simpa [TauCeti.cayleyAngle_def] using this
    have hLx : L (TauCeti.cayleyAngle x) ∈ Set.Ioo π (2 * π) :=
      ⟨hL_pi ▸ hL_mono hgt_x, hL_two_pi ▸ hL_mono hlt_x⟩
    have hLy : L (TauCeti.cayleyAngle y) ∈ Set.Ioo π (2 * π) :=
      ⟨hL_pi ▸ hL_mono (hgt_x.trans (cayleyAngle_strictMono hxy)), hL_two_pi ▸ hL_mono hlt_y⟩
    exact Real.strictMonoOn_tan
      ⟨by linarith [hLx.1, Real.pi_pos], by linarith [hLx.2]⟩
      ⟨by linarith [hLy.1, Real.pi_pos], by linarith [hLy.2]⟩
      (by linarith [hL_mono (cayleyAngle_strictMono hxy)])
  refine (isCCWInwardTriple_def g₀' g₁' g₂').2
    ⟨u',
      Real.tan ((L (TauCeti.cayleyAngle a₁) - π) / 2),
      Real.tan ((L (TauCeti.cayleyAngle b₁) - π) / 2),
      Real.tan ((L (TauCeti.cayleyAngle a₂) - π) / 2),
      Real.tan ((L (TauCeti.cayleyAngle b₂) - π) / 2),
      (hpos_val a₁ ha₁).1, hstrict ha₁ hab₁, hstrict (ha₁.trans hab₁) hb₁a₂,
      hstrict ((ha₁.trans hab₁).trans hb₁a₂) hab₂, hu'g0', ?_, ?_, ?_, ?_⟩
  · exact (hH_map h10 hug10).symm.trans (hpos_val a₁ ha₁).2
  · exact (hH_map h1i hug1i).symm.trans (hpos_val b₁ (ha₁.trans hab₁)).2
  · exact (hH_map h20 hug20).symm.trans (hpos_val a₂ ((ha₁.trans hab₁).trans hb₁a₂)).2
  · exact (hH_map h2i hug2i).symm.trans (hpos_val b₂ (((ha₁.trans hab₁).trans hb₁a₂).trans hab₂)).2

/-- Conjugation of a subgroup `Γ ≤ PSL(2, ℝ)` by `pslConjJ`. -/
def pslConjJSubgroup (Γ : Subgroup PSL(2, ℝ)) : Subgroup PSL(2, ℝ) :=
  Γ.map pslConjJ.toMonoidHom

/-- Unfolding lemma for `pslConjJSubgroup`. -/
theorem pslConjJSubgroup_def (Γ : Subgroup PSL(2, ℝ)) :
    pslConjJSubgroup Γ = Γ.map pslConjJ.toMonoidHom := by rfl

/-- `pslConjJ` restricts to a multiplicative equivalence `Γ ≃* pslConjJSubgroup Γ`. -/
def pslConjJSubgroupEquiv (Γ : Subgroup PSL(2, ℝ)) : Γ ≃* pslConjJSubgroup Γ where
  toFun γ := ⟨pslConjJ (γ : PSL(2, ℝ)), ⟨γ, γ.property, rfl⟩⟩
  invFun x := ⟨pslConjJ (x : PSL(2, ℝ)), by
    obtain ⟨γ, hγ, hxeq⟩ := x.property
    change pslConjJ γ = (x : PSL(2, ℝ)) at hxeq
    rw [← hxeq, pslConjJ_pslConjJ]; exact hγ⟩
  left_inv γ := Subtype.ext (pslConjJ_pslConjJ (γ : PSL(2, ℝ)))
  right_inv x := Subtype.ext (pslConjJ_pslConjJ (x : PSL(2, ℝ)))
  map_mul' γ₁ γ₂ := Subtype.ext (map_mul pslConjJ _ _)

/-- Coercion of `pslConjJSubgroupEquiv`. -/
@[simp]
theorem coe_pslConjJSubgroupEquiv (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) :
    ((pslConjJSubgroupEquiv Γ γ : pslConjJSubgroup Γ) : PSL(2, ℝ)) =
      pslConjJ (γ : PSL(2, ℝ)) := by
  rfl

/-- `pslConjJ` is a continuous map `PSL(2, ℝ) → PSL(2, ℝ)`. -/
theorem continuous_pslConjJ : Continuous (pslConjJ : PSL(2, ℝ) → PSL(2, ℝ)) := by
  have hcomp : Continuous (fun A : SL(2, ℝ) ↦ pslConjJ (A : PSL(2, ℝ))) := by
    have heq : (fun A : SL(2, ℝ) ↦ pslConjJ (A : PSL(2, ℝ))) =
        (fun A : SL(2, ℝ) ↦ (Matrix.SpecialLinearGroup.conjJ A : PSL(2, ℝ))) :=
      funext pslConjJ_mk
    rw [heq]
    refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hentry : ∀ a b : Fin 2,
        Continuous (fun A : SL(2, ℝ) ↦ (A : Matrix (Fin 2) (Fin 2) ℝ) a b) := fun a b ↦
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtypeVal)
    fin_cases i <;> fin_cases j
    · simpa [Matrix.SpecialLinearGroup.coe_conjJ] using hentry 0 0
    · simpa [Matrix.SpecialLinearGroup.coe_conjJ] using (hentry 0 1).neg
    · simpa [Matrix.SpecialLinearGroup.coe_conjJ] using (hentry 1 0).neg
    · simpa [Matrix.SpecialLinearGroup.coe_conjJ] using hentry 1 1
  exact isQuotientMap_quotient_mk'.continuous_iff.2 hcomp

/-- Conjugating a discrete subgroup `Γ ≤ PSL(2, ℝ)` by `pslConjJ` preserves `DiscreteTopology`. -/
theorem discreteTopology_pslConjJSubgroup (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    DiscreteTopology (pslConjJSubgroup Γ) := by
  have hmem : ∀ x : pslConjJSubgroup Γ, pslConjJ (x : PSL(2, ℝ)) ∈ Γ := fun x ↦ by
    obtain ⟨γ, hγ, hxeq⟩ := x.property
    change pslConjJ γ = (x : PSL(2, ℝ)) at hxeq
    rw [← hxeq, pslConjJ_pslConjJ]; exact hγ
  let e : Γ ≃ₜ pslConjJSubgroup Γ :=
    { toEquiv := (pslConjJSubgroupEquiv Γ).toEquiv
      continuous_toFun := (continuous_pslConjJ.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        ((continuous_pslConjJ.comp continuous_subtypeVal).subtype_mk hmem).congr fun x ↦ by
          apply Subtype.ext
          have hx := congrArg Subtype.val ((pslConjJSubgroupEquiv Γ).apply_symm_apply x)
          rw [coe_pslConjJSubgroupEquiv] at hx
          simpa [pslConjJ_pslConjJ] using congrArg pslConjJ hx.symm }
  exact e.symm.isEmbedding.discreteTopology

end BoundaryOrientation

end TauCeti.UpperHalfPlane
