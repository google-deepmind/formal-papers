/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.Normed.Module.DualitySet

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Algebraic and spatial numerical ranges, radii, and Vidav–Lumer Hermitian elements

Algebraic state spaces, algebraic and spatial numerical ranges and radii, noncommutative spectral
inclusion, complex inner-product polarization, and Vidav–Lumer Hermitian elements.

## Main declarations

* `NormedSpace.algStateSpace`, `NormedSpace.algNumericalRange`, `NormedSpace.algNumericalRadius`:
  algebraic state space, numerical range, and numerical radius in a unital seminormed algebra.
* `NormedSpace.spatialNumericalRange`, `NormedSpace.spatialNumericalRadius`: spatial numerical
  range and radius from `TauCeti.dualitySet`.
* `NormedSpace.IsVidavLumerHermitian`: the predicate `∀ z ∈ algNumericalRange ℂ a, z.im = 0`.
* `NormedSpace.algStateSpace_eq_cstarStateSpace`: agreement with `TauCeti.stateSpace A`.
* `NormedSpace.spectrum_subset_algNumericalRange`: noncommutative spectral inclusion.
* `NormedSpace.norm_le_two_mul_spatialNumericalRadius`: complex inner-product polarization bound.
* `NormedSpace.nilpotentShift2`, `NormedSpace.diagPauliZ2`: 2D Hilbert shift and Pauli-`Z`.
* `NormedSpace.IsVidavLumerHermitian.tfae_exp`, `NormedSpace.IsVidavLumerHermitian.commutator`:
  Lumer's isometric exponential group equivalence and Vidav's commutator theorem.
-/

@[expose] public section
noncomputable section

open Set Filter WeakDual NormedSpace Asymptotics
open scoped Pointwise Topology InnerProductSpace

namespace NormedSpace

section Defs
variable (𝕜 A : Type*) [RCLike 𝕜] [SeminormedRing A] [NormedAlgebra 𝕜 A]
/-- The algebraic state space `{φ : WeakDual 𝕜 A | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1}` of a
unital seminormed `𝕜`-algebra `A`. -/
def algStateSpace : Set (WeakDual 𝕜 A) := {φ | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1}

variable {A} in
/-- Definitional unfolding of `NormedSpace.algStateSpace 𝕜 A`. -/
theorem algStateSpace_def :
    algStateSpace 𝕜 A = {φ : WeakDual 𝕜 A | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1} := rfl

variable {𝕜 A} in
/-- Membership criterion for `NormedSpace.algStateSpace 𝕜 A`:
`φ ∈ algStateSpace 𝕜 A ↔ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1`. -/
@[simp, grind =] theorem mem_algStateSpace_iff {φ : WeakDual 𝕜 A} :
    φ ∈ algStateSpace 𝕜 A ↔ ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ φ 1 = 1 := Iff.rfl
variable {A}
/-- The algebraic numerical range `V_𝕜(A, a)` of `a : A`, defined as the image of
`NormedSpace.algStateSpace 𝕜 A` under evaluation at `a`. -/
def algNumericalRange (a : A) : Set 𝕜 := (fun φ : WeakDual 𝕜 A ↦ φ a) '' algStateSpace 𝕜 A

/-- Definitional unfolding of `NormedSpace.algNumericalRange 𝕜 a`. -/
theorem algNumericalRange_def (a : A) :
    algNumericalRange 𝕜 a = (fun φ : WeakDual 𝕜 A ↦ φ a) '' algStateSpace 𝕜 A := rfl

variable {𝕜} in
/-- Membership criterion for `NormedSpace.algNumericalRange 𝕜 a`:
`z ∈ algNumericalRange 𝕜 a ↔ ∃ φ ∈ algStateSpace 𝕜 A, φ a = z`. -/
@[grind =] theorem mem_algNumericalRange_iff {a : A} {z : 𝕜} :
    z ∈ algNumericalRange 𝕜 a ↔ ∃ φ ∈ algStateSpace 𝕜 A, φ a = z := Iff.rfl

/-- The algebraic numerical radius `v_𝕜(A, a)` of `a : A`, defined as
`sSup (norm '' NormedSpace.algNumericalRange 𝕜 a)`. -/
def algNumericalRadius (a : A) : ℝ := sSup (norm '' algNumericalRange 𝕜 a)

/-- Definitional unfolding of `NormedSpace.algNumericalRadius 𝕜 a`. -/
theorem algNumericalRadius_def (a : A) :
    algNumericalRadius 𝕜 a = sSup (norm '' algNumericalRange 𝕜 a) := rfl
end Defs

section SpatialDefs
variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The spatial numerical range `W_𝕜(T)` of `T : E →L[𝕜] E`, consisting of all `f (T x)` with
`‖x‖ = 1` and `f ∈ TauCeti.dualitySet 𝕜 x`. -/
def spatialNumericalRange (T : E →L[𝕜] E) : Set 𝕜 :=
  {z | ∃ x : E, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, f (T x) = z}

/-- Definitional unfolding of `NormedSpace.spatialNumericalRange 𝕜 T`. -/
theorem spatialNumericalRange_def (T : E →L[𝕜] E) :
    spatialNumericalRange 𝕜 T =
      {z | ∃ x : E, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, f (T x) = z} := rfl

variable {𝕜} in
/-- Membership criterion for `NormedSpace.spatialNumericalRange 𝕜 T` via unit vectors and
`TauCeti.dualitySet`. -/
@[grind =] theorem mem_spatialNumericalRange_iff {T : E →L[𝕜] E} {z : 𝕜} :
    z ∈ spatialNumericalRange 𝕜 T ↔
      ∃ x : E, ‖x‖ = 1 ∧ ∃ f ∈ TauCeti.dualitySet 𝕜 x, f (T x) = z := Iff.rfl

/-- The spatial numerical radius `w_𝕜(T)` of `T : E →L[𝕜] E`, defined as
`sSup (norm '' NormedSpace.spatialNumericalRange 𝕜 T)`. -/
def spatialNumericalRadius (T : E →L[𝕜] E) : ℝ := sSup (norm '' spatialNumericalRange 𝕜 T)

/-- Definitional unfolding of `NormedSpace.spatialNumericalRadius 𝕜 T`. -/
theorem spatialNumericalRadius_def (T : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜 T = sSup (norm '' spatialNumericalRange 𝕜 T) := rfl
end SpatialDefs

section HermitianDef
variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
/-- An element `a` of a unital seminormed `ℂ`-algebra `A` is Vidav–Lumer Hermitian if every
scalar in `NormedSpace.algNumericalRange ℂ a` has zero imaginary part. -/
def IsVidavLumerHermitian (a : A) : Prop := ∀ z ∈ algNumericalRange ℂ a, z.im = 0

/-- Definitional unfolding of `NormedSpace.IsVidavLumerHermitian a`. -/
theorem isVidavLumerHermitian_def (a : A) :
    IsVidavLumerHermitian a = (∀ z ∈ algNumericalRange ℂ a, z.im = 0) := rfl

/-- Characterization of `NormedSpace.IsVidavLumerHermitian a`: every `z ∈ algNumericalRange ℂ a`
satisfies `z.im = 0`. -/
@[grind =] theorem isVidavLumerHermitian_iff {a : A} :
    IsVidavLumerHermitian a ↔ ∀ z ∈ algNumericalRange ℂ a, z.im = 0 := Iff.rfl

/-- `IsVidavLumerHermitian a` holds iff `(φ a).im = 0` for every state `φ ∈ algStateSpace ℂ A`. -/
theorem isVidavLumerHermitian_iff_forall_state {a : A} :
    IsVidavLumerHermitian a ↔ ∀ φ ∈ algStateSpace ℂ A, (φ a).im = 0 :=
  ⟨fun h φ hφ ↦ h (φ a) ⟨φ, hφ, rfl⟩, by rintro h _ ⟨φ, hφ, rfl⟩; exact h φ hφ⟩
end HermitianDef

section StateSpaceGeometry
variable {𝕜 A : Type*} [RCLike 𝕜] [SeminormedRing A] [NormedAlgebra 𝕜 A]
/-- Every algebraic state is contractive: `‖φ a‖ ≤ ‖a‖` for all `a : A`. -/
theorem norm_apply_le_of_mem_algStateSpace {φ : WeakDual 𝕜 A} (hφ : φ ∈ algStateSpace 𝕜 A)
    (a : A) : ‖φ a‖ ≤ ‖a‖ :=
  ((WeakDual.toStrongDual φ).le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a) hφ.1)

/-- Every element `z` of the algebraic numerical range of `a` satisfies `‖z‖ ≤ ‖a‖`. -/
theorem norm_le_of_mem_algNumericalRange {a : A} {z : 𝕜} (hz : z ∈ algNumericalRange 𝕜 a) :
    ‖z‖ ≤ ‖a‖ := by rcases hz with ⟨φ, hφ, rfl⟩; exact norm_apply_le_of_mem_algStateSpace hφ a

/-- The norms of elements in `algNumericalRange 𝕜 a` are bounded above by `‖a‖`. -/
theorem bddAbove_norm_image_algNumericalRange (a : A) :
    BddAbove (norm '' algNumericalRange 𝕜 a) :=
  ⟨‖a‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_of_mem_algNumericalRange hz⟩

/-- Every `z ∈ algNumericalRange 𝕜 a` satisfies `‖z‖ ≤ algNumericalRadius 𝕜 a`. -/
theorem norm_le_algNumericalRadius {a : A} {z : 𝕜} (hz : z ∈ algNumericalRange 𝕜 a) :
    ‖z‖ ≤ algNumericalRadius 𝕜 a :=
  le_csSup (bddAbove_norm_image_algNumericalRange a) ⟨z, hz, rfl⟩

/-- For every algebraic state `φ`, `‖φ a‖ ≤ algNumericalRadius 𝕜 a`. -/
theorem norm_apply_le_algNumericalRadius {φ : WeakDual 𝕜 A} (hφ : φ ∈ algStateSpace 𝕜 A)
    (a : A) : ‖φ a‖ ≤ algNumericalRadius 𝕜 a := norm_le_algNumericalRadius ⟨φ, hφ, rfl⟩

/-- The algebraic numerical radius is nonnegative. -/
theorem algNumericalRadius_nonneg (a : A) : 0 ≤ algNumericalRadius 𝕜 a := by
  rw [algNumericalRadius]
  rcases (algNumericalRange 𝕜 a).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  · exact (norm_nonneg z).trans (norm_le_algNumericalRadius hz)

/-- The algebraic numerical radius of `a` is bounded above by `‖a‖`. -/
theorem algNumericalRadius_le_norm (a : A) : algNumericalRadius 𝕜 a ≤ ‖a‖ := by
  rw [algNumericalRadius]
  rcases (algNumericalRange 𝕜 a).eq_empty_or_nonempty with h | hne
  · simp [h]
  · exact csSup_le (hne.image norm)
      (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_of_mem_algNumericalRange hz)

/-- The algebraic state space is convex over `ℝ`. -/
theorem convex_algStateSpace : Convex ℝ (algStateSpace 𝕜 A) := by
  intro φ hφ ψ hψ u v hu hv huv
  refine ⟨(WeakDual.toStrongDual (u • φ + v • ψ)).opNorm_le_bound zero_le_one fun x ↦ ?_,
    by simp [hφ.2, hψ.2, ← add_smul, huv]⟩
  rw [one_mul, WeakDual.toStrongDual_apply, add_apply, smul_apply, smul_apply]
  calc ‖u • φ x + v • ψ x‖ ≤ ‖u • φ x‖ + ‖v • ψ x‖ := norm_add_le _ _
    _ = u * ‖φ x‖ + v * ‖ψ x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ u * ‖x‖ + v * ‖x‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_apply_le_of_mem_algStateSpace hφ x) hu)
        (mul_le_mul_of_nonneg_left (norm_apply_le_of_mem_algStateSpace hψ x) hv)
    _ = ‖x‖ := by linear_combination ‖x‖ * huv

/-- The algebraic state space is closed in the weak-* topology on `WeakDual 𝕜 A`. -/
theorem isClosed_algStateSpace : IsClosed (algStateSpace 𝕜 A) := by
  have heq : algStateSpace 𝕜 A = toStrongDual ⁻¹' Metric.closedBall 0 1 ∩ {φ | φ 1 = 1} := by
    ext φ; simp [algStateSpace]
  exact heq ▸ (WeakDual.isClosed_closedBall 0 1).inter
    (isClosed_eq (WeakDual.continuous_eval continuous_id 1) continuous_const)

/-- The algebraic state space is compact in the weak-* topology by the Banach–Alaoglu theorem. -/
theorem isCompact_algStateSpace : IsCompact (algStateSpace 𝕜 A) :=
  (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset isClosed_algStateSpace fun φ hφ ↦ by
    simpa using hφ.1

/-- For every `a : A`, `algNumericalRange 𝕜 a` is a compact subset of `𝕜`. -/
theorem isCompact_algNumericalRange (a : A) : IsCompact (algNumericalRange 𝕜 a) :=
  isCompact_algStateSpace.image (WeakDual.continuous_eval continuous_id a)

/-- For every `a : A`, `algNumericalRange 𝕜 a` is convex over `ℝ`. -/
theorem convex_algNumericalRange (a : A) : Convex ℝ (algNumericalRange 𝕜 a) := by
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ u v hu hv huv
  exact ⟨u • φ + v • ψ, convex_algStateSpace hφ hψ hu hv huv, by simp⟩

section NormOneClass
variable [NormOneClass A]
/-- When `‖(1 : A)‖ = 1`, `φ ∈ algStateSpace 𝕜 A` iff `‖WeakDual.toStrongDual φ‖ = 1 ∧ φ 1 = 1`. -/
theorem mem_algStateSpace_iff_norm_eq_one {φ : WeakDual 𝕜 A} :
    φ ∈ algStateSpace 𝕜 A ↔ ‖WeakDual.toStrongDual φ‖ = 1 ∧ φ 1 = 1 := by
  refine ⟨fun ⟨hle, h1⟩ ↦ ⟨le_antisymm hle ?_, h1⟩, fun ⟨heq, h1⟩ ↦ ⟨heq.le, h1⟩⟩
  simpa [h1] using (WeakDual.toStrongDual φ).le_opNorm (1 : A)

/-- Under `‖(1 : A)‖ = 1`, `toStrongDual φ ∈ TauCeti.dualitySet 𝕜 1 ↔ φ ∈ algStateSpace 𝕜 A`. -/
@[grind =] theorem toStrongDual_mem_dualitySet_one_iff {φ : WeakDual 𝕜 A} :
    WeakDual.toStrongDual φ ∈ TauCeti.dualitySet 𝕜 (1 : A) ↔ φ ∈ algStateSpace 𝕜 A := by
  rw [TauCeti.mem_dualitySet_iff_norm_le]; simp [and_comm]

/-- Under `‖(1 : A)‖ = 1`, `f.toWeakDual ∈ algStateSpace 𝕜 A ↔ f ∈ TauCeti.dualitySet 𝕜 1`. -/
@[grind =] theorem toWeakDual_mem_algStateSpace_iff {f : StrongDual 𝕜 A} :
    StrongDual.toWeakDual f ∈ algStateSpace 𝕜 A ↔ f ∈ TauCeti.dualitySet 𝕜 (1 : A) := by
  rw [← toStrongDual_mem_dualitySet_one_iff, StrongDual.toStrongDual_toWeakDual]

/-- Under `‖(1 : A)‖ = 1`, `WeakDual.toStrongDual '' algStateSpace 𝕜 A = TauCeti.dualitySet 𝕜 1`. -/
theorem image_toStrongDual_algStateSpace :
    WeakDual.toStrongDual '' algStateSpace 𝕜 A = TauCeti.dualitySet 𝕜 (1 : A) := by
  ext f
  exact ⟨by rintro ⟨φ, hφ, rfl⟩; exact toStrongDual_mem_dualitySet_one_iff.mpr hφ,
    fun hf ↦ ⟨StrongDual.toWeakDual f, toWeakDual_mem_algStateSpace_iff.mpr hf,
      StrongDual.toStrongDual_toWeakDual f⟩⟩

variable (𝕜 A) in
/-- When `‖(1 : A)‖ = 1`, `algStateSpace 𝕜 A` is nonempty. -/
theorem algStateSpace_nonempty : (algStateSpace 𝕜 A).Nonempty := by
  obtain ⟨f, hf⟩ := TauCeti.dualitySet_nonempty 𝕜 (1 : A)
  exact ⟨StrongDual.toWeakDual f, toWeakDual_mem_algStateSpace_iff.mpr hf⟩

variable (𝕜) in
/-- When `‖(1 : A)‖ = 1`, `algNumericalRange 𝕜 a` is nonempty for every `a : A`. -/
theorem algNumericalRange_nonempty (a : A) : (algNumericalRange 𝕜 a).Nonempty :=
  (algStateSpace_nonempty 𝕜 A).image _

variable (𝕜) in
/-- When `‖(1 : A)‖ = 1`, `algNumericalRadius 𝕜 a` is attained on `algNumericalRange 𝕜 a`. -/
theorem exists_mem_algNumericalRange_norm_eq_algNumericalRadius (a : A) :
    ∃ z ∈ algNumericalRange 𝕜 a, ‖z‖ = algNumericalRadius 𝕜 a := by
  rcases ((isCompact_algNumericalRange a).image continuous_norm).sSup_mem
    ((algNumericalRange_nonempty 𝕜 a).image norm) with ⟨z, hz, hsup⟩
  exact ⟨z, hz, hsup⟩
end NormOneClass
end StateSpaceGeometry

section CStarBridge
/-- On a nontrivial unital C⋆-algebra `A` endowed with its canonical spectral order,
`algStateSpace ℂ A` coincides with `TauCeti.stateSpace A`. -/
theorem algStateSpace_eq_cstarStateSpace (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] : algStateSpace ℂ A = TauCeti.stateSpace A := by
  ext φ; rw [mem_algStateSpace_iff_norm_eq_one, TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one]
end CStarBridge

section AffineAndSpectrum
variable {𝕜 A B : Type*} [RCLike 𝕜] [SeminormedRing A] [NormedAlgebra 𝕜 A]
  [SeminormedRing B] [NormedAlgebra 𝕜 B]
/-- Affine transformation law `V_𝕜(A, c • a + algebraMap 𝕜 A d) = c • V_𝕜(A, a) + {d}`. -/
theorem algNumericalRange_smul_add_algebraMap (c d : 𝕜) (a : A) :
    algNumericalRange 𝕜 (c • a + algebraMap 𝕜 A d) = c • algNumericalRange 𝕜 a + {d} := by
  ext z
  simp only [mem_algNumericalRange_iff, Set.mem_add, Set.mem_smul_set, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨φ, hφ, rfl⟩; exact ⟨c * φ a, ⟨φ a, ⟨φ, hφ, rfl⟩, rfl⟩, d, rfl,
      (by simp [Algebra.algebraMap_eq_smul_one, map_add, map_smul, hφ.2] :
        φ (c • a + algebraMap 𝕜 A d) = c * φ a + d).symm⟩,
    by rintro ⟨_, ⟨w, ⟨φ, hφ, rfl⟩, rfl⟩, x, rfl, rfl⟩
       exact ⟨φ, hφ, by simp [Algebra.algebraMap_eq_smul_one, map_add, map_smul, hφ.2]⟩⟩

/-- Scalar equivariance `V_𝕜(A, c • a) = c • V_𝕜(A, a)` of the algebraic numerical range. -/
@[simp] theorem algNumericalRange_smul (c : 𝕜) (a : A) :
    algNumericalRange 𝕜 (c • a) = c • algNumericalRange 𝕜 a := by
  simpa using algNumericalRange_smul_add_algebraMap c 0 a

/-- Negation equivariance `V_𝕜(A, -a) = -V_𝕜(A, a)` of the algebraic numerical range. -/
@[simp] theorem algNumericalRange_neg (a : A) :
    algNumericalRange 𝕜 (-a) = -algNumericalRange 𝕜 a := by
  simpa using algNumericalRange_smul (-1 : 𝕜) a

/-- Subadditivity inclusion `V_𝕜(A, a + b) ⊆ V_𝕜(A, a) + V_𝕜(A, b)`. -/
theorem algNumericalRange_add_subset (a b : A) :
    algNumericalRange 𝕜 (a + b) ⊆ algNumericalRange 𝕜 a + algNumericalRange 𝕜 b := by
  rintro z ⟨φ, hφ, rfl⟩
  exact ⟨φ a, ⟨φ, hφ, rfl⟩, φ b, ⟨φ, hφ, rfl⟩, (map_add (WeakDual.toStrongDual φ) a b).symm⟩

/-- The algebraic numerical radius of `0` is `0`. -/
@[simp] theorem algNumericalRadius_zero : algNumericalRadius 𝕜 (0 : A) = 0 :=
  le_antisymm (by simpa using algNumericalRadius_le_norm (𝕜 := 𝕜) (0 : A))
    (algNumericalRadius_nonneg 0)

/-- Homogeneous scaling `v_𝕜(A, c • a) = ‖c‖ * v_𝕜(A, a)`. -/
@[simp] theorem algNumericalRadius_smul (c : 𝕜) (a : A) :
    algNumericalRadius 𝕜 (c • a) = ‖c‖ * algNumericalRadius 𝕜 a := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases (algStateSpace 𝕜 A).eq_empty_or_nonempty with hemp | hne
  · simp [algNumericalRadius, algNumericalRange, hemp]
  refine le_antisymm (csSup_le ((hne.image _).image norm) ?_) ?_
  · rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    change ‖(WeakDual.toStrongDual φ) (c • a)‖ ≤ ‖c‖ * algNumericalRadius 𝕜 a
    rw [map_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_apply_le_algNumericalRadius hφ a) (norm_nonneg c)
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    rw [← le_div_iff₀' hpos]
    refine csSup_le ((hne.image _).image norm) ?_
    rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
    rw [le_div_iff₀' hpos, show ‖c‖ * ‖φ a‖ = ‖φ (c • a)‖ by simp [map_smul, norm_mul]]
    exact norm_apply_le_algNumericalRadius hφ (c • a)

/-- Negation invariance `v_𝕜(A, -a) = v_𝕜(A, a)` of the algebraic numerical radius. -/
@[simp] theorem algNumericalRadius_neg (a : A) :
    algNumericalRadius 𝕜 (-a) = algNumericalRadius 𝕜 a := by
  simpa using algNumericalRadius_smul (-1 : 𝕜) a

/-- Triangle inequality `v_𝕜(A, a + b) ≤ v_𝕜(A, a) + v_𝕜(A, b)`. -/
theorem algNumericalRadius_add_le (a b : A) :
    algNumericalRadius 𝕜 (a + b) ≤ algNumericalRadius 𝕜 a + algNumericalRadius 𝕜 b := by
  rcases (algStateSpace 𝕜 A).eq_empty_or_nonempty with hemp | hne
  · simp [algNumericalRadius, algNumericalRange, hemp]
  refine csSup_le ((hne.image _).image norm) ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  calc ‖(WeakDual.toStrongDual φ) (a + b)‖ = ‖φ a + φ b‖ := by rw [map_add]; rfl
    _ ≤ ‖φ a‖ + ‖φ b‖ := norm_add_le _ _
    _ ≤ algNumericalRadius 𝕜 a + algNumericalRadius 𝕜 b :=
        add_le_add (norm_apply_le_algNumericalRadius hφ a) (norm_apply_le_algNumericalRadius hφ b)

/-- Under `‖(1 : A)‖ = 1`, `V_𝕜(A, algebraMap 𝕜 A d) = {d}`. -/
@[simp] theorem algNumericalRange_algebraMap [NormOneClass A] (d : 𝕜) :
    algNumericalRange 𝕜 (algebraMap 𝕜 A d) = {d} := by
  ext z
  simp only [mem_algNumericalRange_iff, Set.mem_singleton_iff]
  refine ⟨by rintro ⟨φ, hφ, rfl⟩; simp [Algebra.algebraMap_eq_smul_one, map_smul, hφ.2],
    fun h ↦ ?_⟩
  subst h; obtain ⟨φ, hφ⟩ := algStateSpace_nonempty 𝕜 A
  exact ⟨φ, hφ, by simp [Algebra.algebraMap_eq_smul_one, map_smul, hφ.2]⟩

/-- Under `‖(1 : A)‖ = 1`, `V_𝕜(A, 1) = {1}`. -/
@[simp] theorem algNumericalRange_one [NormOneClass A] : algNumericalRange 𝕜 (1 : A) = {1} := by
  simpa using algNumericalRange_algebraMap (A := A) (1 : 𝕜)

/-- Under `‖(1 : A)‖ = 1`, `v_𝕜(A, 1) = 1`. -/
@[simp] theorem algNumericalRadius_one [NormOneClass A] : algNumericalRadius 𝕜 (1 : A) = 1 := by
  simp [algNumericalRadius]

/-- Contravariant functoriality on state spaces along continuous unital contractions. -/
theorem comp_mem_algStateSpace_of_norm_le_one {Φ : A →L[𝕜] B} (hΦ1 : Φ 1 = 1) (hΦn : ‖Φ‖ ≤ 1)
    {ψ : WeakDual 𝕜 B} (hψ : ψ ∈ algStateSpace 𝕜 B) :
    StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp Φ) ∈ algStateSpace 𝕜 A := by
  refine ⟨?_, by change ψ (Φ 1) = 1; rw [hΦ1, hψ.2]⟩
  rw [StrongDual.toStrongDual_toWeakDual]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hψ.1 hΦn (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))

/-- Contravariant functoriality: if `Φ 1 = 1` and `‖Φ‖ ≤ 1`, then `V_𝕜(B, Φ a) ⊆ V_𝕜(A, a)`. -/
theorem algNumericalRange_map_subset {Φ : A →L[𝕜] B} (hΦ1 : Φ 1 = 1) (hΦn : ‖Φ‖ ≤ 1) (a : A) :
    algNumericalRange 𝕜 (Φ a) ⊆ algNumericalRange 𝕜 a := by
  rintro z ⟨ψ, hψ, rfl⟩
  exact ⟨StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp Φ),
    comp_mem_algStateSpace_of_norm_le_one hΦ1 hΦn hψ, rfl⟩

/-- Contravariant functoriality: if `Φ 1 = 1` and `‖Φ‖ ≤ 1`, then `v_𝕜(B, Φ a) ≤ v_𝕜(A, a)`. -/
theorem algNumericalRadius_map_le {Φ : A →L[𝕜] B} (hΦ1 : Φ 1 = 1) (hΦn : ‖Φ‖ ≤ 1) (a : A) :
    algNumericalRadius 𝕜 (Φ a) ≤ algNumericalRadius 𝕜 a := by
  rcases (algNumericalRange 𝕜 (Φ a)).eq_empty_or_nonempty with hemp | hne
  · rw [algNumericalRadius, hemp, Set.image_empty, Real.sSup_empty]
    exact algNumericalRadius_nonneg a
  refine csSup_le (hne.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_le_algNumericalRadius (algNumericalRange_map_subset hΦ1 hΦn a hz)
end AffineAndSpectrum

section SpectralInclusion
variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
private lemma exists_mem_algStateSpace_apply_eq_zero_of_infDist_ge_one (M : Submodule 𝕜 A)
    {b : A} (hb : b ∈ M) (hd : 1 ≤ Metric.infDist (1 : A) (M : Set A)) :
    ∃ φ ∈ algStateSpace 𝕜 A, φ b = 0 := by
  set d := Metric.infDist (1 : A) (M : Set A)
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hd_ne : (d : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hd_pos.ne'
  obtain ⟨f, hfM, hfn, hf1⟩ := M.exists_dual_eq_infDist (1 : A)
  let φ : WeakDual 𝕜 A := StrongDual.toWeakDual ((d : 𝕜)⁻¹ • f)
  refine ⟨φ, ⟨?_, by change ((d : 𝕜)⁻¹ • f) 1 = 1; simp [hf1, d, inv_mul_cancel₀ hd_ne]⟩,
    by change ((d : 𝕜)⁻¹ • f) b = 0; simp [hfM b hb]⟩
  simp only [φ, StrongDual.toStrongDual_toWeakDual, norm_smul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos hd_pos]
  exact (mul_le_mul_of_nonneg_left hfn (inv_nonneg.mpr hd_pos.le)).trans
    ((mul_one d⁻¹).trans_le (inv_le_one_of_one_le₀ hd))
variable [HasSummableGeomSeries A]
/-- Noncommutative spectral inclusion: in any unital normed `𝕜`-algebra `A` with summable
geometric series, `spectrum 𝕜 a ⊆ algNumericalRange 𝕜 a`. -/
theorem spectrum_subset_algNumericalRange (a : A) :
    spectrum 𝕜 a ⊆ algNumericalRange 𝕜 a := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · simp [spectrum.of_subsingleton]
  intro μ hμ
  rw [spectrum.mem_iff, ← IsUnit.neg_iff, neg_sub] at hμ
  set b : A := a - algebraMap 𝕜 A μ
  let L : Submodule 𝕜 A := LinearMap.range (LinearMap.mulRight 𝕜 b)
  let R : Submodule 𝕜 A := LinearMap.range (LinearMap.mulLeft 𝕜 b)
  have hLR : 1 ≤ Metric.infDist (1 : A) (L : Set A) ∨ 1 ≤ Metric.infDist (1 : A) (R : Set A) := by
    by_contra! hlt
    obtain ⟨hL, hR⟩ := hlt
    rw [Metric.infDist_lt_iff L.nonempty] at hL
    rw [Metric.infDist_lt_iff R.nonempty] at hR
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hL
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hR
    rw [dist_eq_norm] at hx hz
    have hux : IsUnit (x * b) := by
      simpa [sub_sub_self] using isUnit_one_sub_of_norm_lt_one hx
    have hbz : IsUnit (b * z) := by
      simpa [sub_sub_self] using isUnit_one_sub_of_norm_lt_one hz
    obtain ⟨u, hu⟩ := hux.exists_left_inv
    obtain ⟨v, hv⟩ := hbz.exists_right_inv
    exact hμ <| isUnit_iff_exists_and_exists.mpr
      ⟨⟨z * v, by rwa [← mul_assoc]⟩, ⟨u * x, by rwa [mul_assoc]⟩⟩
  obtain ⟨φ, hφ, hφb⟩ :=
    hLR.elim (exists_mem_algStateSpace_apply_eq_zero_of_infDist_ge_one L ⟨1, one_mul b⟩)
      (exists_mem_algStateSpace_apply_eq_zero_of_infDist_ge_one R ⟨1, mul_one b⟩)
  refine ⟨φ, hφ, ?_⟩
  have h1 : (WeakDual.toStrongDual φ) b = 0 := hφb
  simp only [b, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] at h1
  change φ a - μ * φ 1 = 0 at h1
  rwa [hφ.2, mul_one, sub_eq_zero] at h1

/-- Every `μ ∈ spectrum 𝕜 a` in a normed `𝕜`-algebra with summable geometric series satisfies
`‖μ‖ ≤ algNumericalRadius 𝕜 a`. -/
theorem norm_le_algNumericalRadius_of_mem_spectrum {a : A} {μ : 𝕜} (hμ : μ ∈ spectrum 𝕜 a) :
    ‖μ‖ ≤ algNumericalRadius 𝕜 a :=
  norm_le_algNumericalRadius (spectrum_subset_algNumericalRange a hμ)
end SpectralInclusion

section SpatialRange
variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- For every `T : E →L[𝕜] E`, `spatialNumericalRange 𝕜 T ⊆ algNumericalRange 𝕜 T`. -/
theorem spatialNumericalRange_subset_algNumericalRange (T : E →L[𝕜] E) :
    spatialNumericalRange 𝕜 T ⊆ algNumericalRange 𝕜 T := by
  rintro z ⟨x, hx, f, hf, rfl⟩
  obtain ⟨hfx, hfn⟩ := TauCeti.mem_dualitySet_iff.mp hf
  let ψ : StrongDual 𝕜 (E →L[𝕜] E) := f.comp (ContinuousLinearMap.apply 𝕜 E x)
  refine ⟨StrongDual.toWeakDual ψ, ⟨?_, by change f x = 1; simp [hfx, hx]⟩, rfl⟩
  rw [StrongDual.toStrongDual_toWeakDual]
  refine ψ.opNorm_le_bound zero_le_one fun S ↦ ?_
  calc ‖f (S x)‖ ≤ ‖f‖ * ‖S x‖ := f.le_opNorm (S x)
    _ ≤ ‖f‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg f)
    _ = 1 * ‖S‖ := by rw [hfn, hx]; ring

/-- The norms of elements in `spatialNumericalRange 𝕜 T` are bounded above by `‖T‖`. -/
theorem bddAbove_norm_image_spatialNumericalRange (T : E →L[𝕜] E) :
    BddAbove (norm '' spatialNumericalRange 𝕜 T) :=
  (bddAbove_norm_image_algNumericalRange T).mono
    (Set.image_mono (spatialNumericalRange_subset_algNumericalRange T))

/-- Every `z ∈ spatialNumericalRange 𝕜 T` satisfies `‖z‖ ≤ spatialNumericalRadius 𝕜 T`. -/
theorem norm_le_spatialNumericalRadius {T : E →L[𝕜] E} {z : 𝕜}
    (hz : z ∈ spatialNumericalRange 𝕜 T) : ‖z‖ ≤ spatialNumericalRadius 𝕜 T :=
  le_csSup (bddAbove_norm_image_spatialNumericalRange T) ⟨z, hz, rfl⟩

/-- The spatial numerical radius is nonnegative. -/
theorem spatialNumericalRadius_nonneg (T : E →L[𝕜] E) : 0 ≤ spatialNumericalRadius 𝕜 T := by
  rw [spatialNumericalRadius]
  rcases (spatialNumericalRange 𝕜 T).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  · exact (norm_nonneg z).trans (norm_le_spatialNumericalRadius hz)

/-- The spatial numerical radius of `T` is at most its algebraic numerical radius in `E →L[𝕜] E`. -/
theorem spatialNumericalRadius_le_algNumericalRadius (T : E →L[𝕜] E) :
    spatialNumericalRadius 𝕜 T ≤ algNumericalRadius 𝕜 T := by
  rcases (spatialNumericalRange 𝕜 T).eq_empty_or_nonempty with h | hne
  · rw [spatialNumericalRadius, h, Set.image_empty, Real.sSup_empty]
    exact algNumericalRadius_nonneg T
  refine csSup_le (hne.image norm) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact norm_le_algNumericalRadius (spatialNumericalRange_subset_algNumericalRange T hz)

/-- The spatial numerical radius of `T` is bounded above by `‖T‖`. -/
theorem spatialNumericalRadius_le_norm (T : E →L[𝕜] E) : spatialNumericalRadius 𝕜 T ≤ ‖T‖ :=
  (spatialNumericalRadius_le_algNumericalRadius T).trans (algNumericalRadius_le_norm T)
end SpatialRange

section InnerProduct
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
/-- On an inner product space `H`, the Hahn–Banach duality set of `x : H` is `{innerSL 𝕜 x}`. -/
@[simp] theorem dualitySet_eq_singleton_innerSL (x : H) :
    TauCeti.dualitySet 𝕜 x = {innerSL 𝕜 x} := by
  ext f
  simp only [TauCeti.mem_dualitySet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hfx, hfn⟩ ↦ DFunLike.ext _ _ fun y ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp only [norm_zero] at hfn
      simpa using norm_le_zero_iff.mp ((f.le_opNorm y).trans (by simp [hfn]))
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hne : (‖x‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
    let α : 𝕜 := inner 𝕜 x y / ((‖x‖ : 𝕜) ^ 2)
    let u : H := y - α • x
    have horth : inner 𝕜 x u = 0 := by
      simp [u, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
    let w : H := star (f u) • u
    have hfw : f w = ((‖f u‖ ^ 2 : ℝ) : 𝕜) := by simp [w, RCLike.star_def, RCLike.conj_mul]
    let t : ℝ := ‖f u‖ ^ 2 / (‖w‖ ^ 2 + 1)
    have ht : 0 ≤ t := by positivity
    have h1 : ‖f (x + (t : 𝕜) • w)‖ ≤ ‖x‖ * ‖x + (t : 𝕜) • w‖ := hfn ▸ f.le_opNorm _
    have h2 : ‖f (x + (t : 𝕜) • w)‖ = ‖x‖ ^ 2 + t * ‖f u‖ ^ 2 := by
      have heq : f (x + (t : 𝕜) • w) = ((‖x‖ ^ 2 + t * ‖f u‖ ^ 2 : ℝ) : 𝕜) := by
        simp [map_add, map_smul, hfx, hfw]
      rw [heq, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    have h3 := pow_le_pow_left₀ (by positivity) (h2 ▸ h1) 2
    have horthw : inner 𝕜 x ((t : 𝕜) • w) = 0 := by simp [w, inner_smul_right, horth]
    have h4 : ‖x + (t : 𝕜) • w‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthw,
        norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht]; ring
    rw [mul_pow, h4] at h3
    have htle : t * ‖w‖ ^ 2 ≤ ‖f u‖ ^ 2 := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have h4' : t * ‖x‖ ^ 2 * (t * ‖w‖ ^ 2) ≤ t * ‖x‖ ^ 2 * ‖f u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left htle (by positivity)
    have hprod : t * ‖x‖ ^ 2 * ‖f u‖ ^ 2 ≤ 0 := by
      have : 2 * (t * ‖x‖ ^ 2 * ‖f u‖ ^ 2) ≤ t * ‖x‖ ^ 2 * (t * ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg (t * ‖f u‖ ^ 2)]
      linarith
    have hfu : f u = 0 := by
      by_contra hnz
      have ht_pos : 0 < t := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hnz)) (by positivity)
      have : 0 < t * ‖x‖ ^ 2 * ‖f u‖ ^ 2 :=
        mul_pos (mul_pos ht_pos (sq_pos_of_pos hpos)) (sq_pos_of_pos (norm_pos_iff.mpr hnz))
      linarith
    calc f y = f (α • x + u) := congrArg f (by simp [u])
      _ = α * f x + f u := by rw [map_add, map_smul, smul_eq_mul]
      _ = inner 𝕜 x y := by simp [α, hfx, hfu, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
  · subst h
    exact ⟨by simp [innerSL_apply_apply, inner_self_eq_norm_sq_to_K], innerSL_apply_norm 𝕜 x⟩

/-- On an inner product space `H`, `spatialNumericalRange 𝕜 T = {⟪x, T x⟫_𝕜 | ‖x‖ = 1}`. -/
theorem spatialNumericalRange_eq_inner_image (T : H →L[𝕜] H) :
    spatialNumericalRange 𝕜 T = {inner 𝕜 x (T x) | (x : H) (_ : ‖x‖ = 1)} := by
  ext z; simp [spatialNumericalRange]

/-- On an inner product space `H`, `‖⟪v, T v⟫_𝕜‖ ≤ spatialNumericalRadius 𝕜 T * ‖v‖ ^ 2`. -/
theorem norm_inner_apply_le_spatialNumericalRadius_mul_sq (T : H →L[𝕜] H) (v : H) :
    ‖inner 𝕜 v (T v)‖ ≤ spatialNumericalRadius 𝕜 T * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : H := (‖v‖ : 𝕜)⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hmem : inner 𝕜 u (T u) ∈ spatialNumericalRange 𝕜 T := by
    rw [spatialNumericalRange_eq_inner_image]; exact ⟨u, hu, rfl⟩
  have hle := norm_le_spatialNumericalRadius hmem
  have hrel : ‖inner 𝕜 u (T u)‖ = ‖inner 𝕜 v (T v)‖ / ‖v‖ ^ 2 := by
    simp [u, map_smul, inner_smul_left, inner_smul_right, norm_mul, sq, div_eq_inv_mul, mul_assoc]
  rwa [hrel, div_le_iff₀ (sq_pos_of_pos hv_pos)] at hle
end InnerProduct

section ComplexPolarization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Complex polarization inequality: on any complex inner product space `H`,
`‖T‖ ≤ 2 * spatialNumericalRadius ℂ T`. -/
theorem norm_le_two_mul_spatialNumericalRadius (T : H →L[ℂ] H) :
    ‖T‖ ≤ 2 * spatialNumericalRadius ℂ T := by
  have hw_nonneg : 0 ≤ spatialNumericalRadius ℂ T := spatialNumericalRadius_nonneg T
  refine T.opNorm_le_bound (by positivity) fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne (T y) 0 with hTy | hTy
  · rw [hTy, norm_zero]; positivity
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let y₁ : H := (‖y‖ : ℂ)⁻¹ • y
  have hy₁_norm : ‖y₁‖ = 1 := by simp [y₁, norm_smul, inv_mul_cancel₀ hy_pos.ne']
  have hTy₁_pos : 0 < ‖T y₁‖ := by
    simp [y₁, map_smul, norm_smul, inv_pos.mpr hy_pos, norm_pos_iff.mpr hTy]
  let x₁ : H := (‖T y₁‖ : ℂ)⁻¹ • T y₁
  have hx₁_norm : ‖x₁‖ = 1 := by simp [x₁, norm_smul, inv_mul_cancel₀ hTy₁_pos.ne']
  have hpol : ‖inner ℂ (T y₁) x₁‖ =
      ‖inner ℂ (T (x₁ + y₁)) (x₁ + y₁) - inner ℂ (T (x₁ - y₁)) (x₁ - y₁) +
        Complex.I * inner ℂ (T (x₁ + Complex.I • y₁)) (x₁ + Complex.I • y₁) -
        Complex.I * inner ℂ (T (x₁ - Complex.I • y₁)) (x₁ - Complex.I • y₁)‖ / 4 := by
    simpa [norm_div] using congrArg norm (inner_map_polarization T.toLinearMap x₁ y₁)
  have hrev (v : H) : ‖inner ℂ (T v) v‖ ≤ spatialNumericalRadius ℂ T * ‖v‖ ^ 2 := by
    rw [norm_inner_symm]
    exact norm_inner_apply_le_spatialNumericalRadius_mul_sq T v
  have htri : 4 * ‖inner ℂ (T y₁) x₁‖ ≤
      ‖inner ℂ (T (x₁ + y₁)) (x₁ + y₁)‖ + ‖inner ℂ (T (x₁ - y₁)) (x₁ - y₁)‖ +
        ‖inner ℂ (T (x₁ + Complex.I • y₁)) (x₁ + Complex.I • y₁)‖ +
        ‖inner ℂ (T (x₁ - Complex.I • y₁)) (x₁ - Complex.I • y₁)‖ := by
    rw [hpol, show (4 : ℝ) * (_ / 4) = _ by ring]
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul]
    linarith [norm_add_le (inner ℂ (T (x₁ + y₁)) (x₁ + y₁) - inner ℂ (T (x₁ - y₁)) (x₁ - y₁))
        (Complex.I * inner ℂ (T (x₁ + Complex.I • y₁)) (x₁ + Complex.I • y₁)),
      norm_sub_le (inner ℂ (T (x₁ + y₁)) (x₁ + y₁)) (inner ℂ (T (x₁ - y₁)) (x₁ - y₁)),
      show ‖Complex.I * inner ℂ (T (x₁ + Complex.I • y₁)) (x₁ + Complex.I • y₁)‖ =
        ‖inner ℂ (T (x₁ + Complex.I • y₁)) (x₁ + Complex.I • y₁)‖ by simp]
  have hpar₁ := parallelogram_law_with_norm ℂ x₁ y₁
  have hpar₂ := parallelogram_law_with_norm ℂ x₁ (Complex.I • y₁)
  simp only [norm_smul, Complex.norm_I, one_mul, hx₁_norm, hy₁_norm] at hpar₁ hpar₂
  have hquad : 4 * ‖inner ℂ (T y₁) x₁‖ ≤ 8 * spatialNumericalRadius ℂ T := by
    have hsum : ‖x₁ + y₁‖ ^ 2 + ‖x₁ - y₁‖ ^ 2 + ‖x₁ + Complex.I • y₁‖ ^ 2 +
        ‖x₁ - Complex.I • y₁‖ ^ 2 = 8 := by linarith
    calc 4 * ‖inner ℂ (T y₁) x₁‖
        ≤ spatialNumericalRadius ℂ T *
            (‖x₁ + y₁‖ ^ 2 + ‖x₁ - y₁‖ ^ 2 + ‖x₁ + Complex.I • y₁‖ ^ 2 +
              ‖x₁ - Complex.I • y₁‖ ^ 2) := by
          linarith [hrev (x₁ + y₁), hrev (x₁ - y₁),
            hrev (x₁ + Complex.I • y₁), hrev (x₁ - Complex.I • y₁)]
      _ = 8 * spatialNumericalRadius ℂ T := by rw [hsum]; ring
  have hne : (‖T y₁‖ : ℂ) ≠ 0 := RCLike.ofReal_ne_zero.mpr hTy₁_pos.ne'
  have hinner_x₁ : ‖inner ℂ (T y₁) x₁‖ = ‖T y₁‖ := by
    rw [norm_inner_symm]
    have h1 : inner ℂ x₁ (T y₁) = (‖T y₁‖ : ℂ) := by
      simp [x₁, inner_smul_left, inner_self_eq_norm_sq_to_K, sq, ← mul_assoc, inv_mul_cancel₀ hne]
    simpa using congrArg norm h1
  have hTy₁_le : ‖T y₁‖ ≤ 2 * spatialNumericalRadius ℂ T := by linarith
  have hTy_eq : ‖T y₁‖ = ‖y‖⁻¹ * ‖T y‖ := by simp [y₁, map_smul, norm_smul]
  rwa [hTy_eq, inv_mul_le_iff₀ hy_pos, mul_comm ‖y‖] at hTy₁_le
end ComplexPolarization

section Euclidean2Witnesses
/-- The nilpotent shift operator `S(z₀, z₁) = (z₁, 0)` on `EuclideanSpace ℂ (Fin 2)`. -/
def nilpotentShift2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 (![x 1, 0] : Fin 2 → ℂ)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Definitional unfolding of `NormedSpace.nilpotentShift2`. -/
theorem nilpotentShift2_def :
    nilpotentShift2 = LinearMap.toContinuousLinearMap
      { toFun := fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 (![x 1, 0] : Fin 2 → ℂ)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } := rfl

/-- Zeroth coordinate evaluation `nilpotentShift2 x 0 = x 1`. -/
@[simp, grind =]
theorem nilpotentShift2_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : nilpotentShift2 x 0 = x 1 := rfl

/-- First coordinate evaluation `nilpotentShift2 x 1 = 0`. -/
@[simp, grind =]
theorem nilpotentShift2_apply_one (x : EuclideanSpace ℂ (Fin 2)) : nilpotentShift2 x 1 = 0 := rfl

/-- The diagonal Pauli-`Z` operator `D(z₀, z₁) = (z₀, -z₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
def diagPauliZ2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 (![x 0, -x 1] : Fin 2 → ℂ)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

/-- Definitional unfolding of `NormedSpace.diagPauliZ2`. -/
theorem diagPauliZ2_def :
    diagPauliZ2 = LinearMap.toContinuousLinearMap
      { toFun := fun x : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 (![x 0, -x 1] : Fin 2 → ℂ)
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp } := rfl

/-- Zeroth coordinate evaluation `diagPauliZ2 x 0 = x 0`. -/
@[simp, grind =]
theorem diagPauliZ2_apply_zero (x : EuclideanSpace ℂ (Fin 2)) : diagPauliZ2 x 0 = x 0 := rfl

/-- First coordinate evaluation `diagPauliZ2 x 1 = -x 1`. -/
@[simp, grind =]
theorem diagPauliZ2_apply_one (x : EuclideanSpace ℂ (Fin 2)) : diagPauliZ2 x 1 = -x 1 := rfl

/-- The operator norm of `nilpotentShift2` on `EuclideanSpace ℂ (Fin 2)` is `1`. -/
@[simp] theorem norm_nilpotentShift2 : ‖nilpotentShift2‖ = 1 := by
  refine ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one (fun x ↦ ?_) (fun N _ h ↦ ?_)
  · rw [one_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, nilpotentShift2_apply_zero, nilpotentShift2_apply_one, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [sq_nonneg ‖x 0‖]
  · let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have hSe₁ : nilpotentShift2 e₁ = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> simp [e₁]
    simpa [e₁, hSe₁] using h e₁

/-- The spatial numerical radius of `nilpotentShift2` is `1 / 2`, witnessing sharpness of the
constant `2` in `norm_le_two_mul_spatialNumericalRadius`. -/
@[simp] theorem spatialNumericalRadius_nilpotentShift2 :
    spatialNumericalRadius ℂ nilpotentShift2 = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rcases (spatialNumericalRange ℂ nilpotentShift2).eq_empty_or_nonempty with hemp | hne
    · rw [spatialNumericalRadius, hemp, Set.image_empty, Real.sSup_empty]; norm_num
    refine csSup_le (hne.image norm) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [spatialNumericalRange_eq_inner_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq x).symm.trans (by rw [hx, one_pow])
    simp only [PiLp.inner_apply, Fin.sum_univ_two, nilpotentShift2_apply_zero,
      nilpotentShift2_apply_one, RCLike.inner_apply, zero_mul, add_zero, norm_mul,
      RCLike.norm_conj]
    nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
  · have h := norm_le_two_mul_spatialNumericalRadius nilpotentShift2
    rw [norm_nilpotentShift2] at h; linarith
end Euclidean2Witnesses

section HermitianCalculus
variable {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
/-- The zero element of a unital seminormed `ℂ`-algebra is Vidav–Lumer Hermitian. -/
theorem IsVidavLumerHermitian.zero : IsVidavLumerHermitian (0 : A) := by
  rintro z ⟨φ, -, rfl⟩; dsimp only; rw [map_zero, Complex.zero_im]

/-- The identity element of a unital seminormed `ℂ`-algebra is Vidav–Lumer Hermitian. -/
theorem IsVidavLumerHermitian.one : IsVidavLumerHermitian (1 : A) := by
  rintro z ⟨φ, hφ, rfl⟩; dsimp only; rw [hφ.2, Complex.one_im]

/-- Vidav–Lumer Hermitian elements are closed under addition. -/
theorem IsVidavLumerHermitian.add {a b : A} (ha : IsVidavLumerHermitian a)
    (hb : IsVidavLumerHermitian b) : IsVidavLumerHermitian (a + b) := by
  rintro z ⟨φ, hφ, rfl⟩; dsimp only
  rw [map_add, Complex.add_im, ha (φ a) ⟨φ, hφ, rfl⟩, hb (φ b) ⟨φ, hφ, rfl⟩, add_zero]

/-- Vidav–Lumer Hermitian elements are closed under negation. -/
theorem IsVidavLumerHermitian.neg {a : A} (ha : IsVidavLumerHermitian a) :
    IsVidavLumerHermitian (-a) := by
  rintro z ⟨φ, hφ, rfl⟩; dsimp only; rw [map_neg, Complex.neg_im, ha (φ a) ⟨φ, hφ, rfl⟩, neg_zero]

/-- Vidav–Lumer Hermitian elements are closed under subtraction. -/
theorem IsVidavLumerHermitian.sub {a b : A} (ha : IsVidavLumerHermitian a)
    (hb : IsVidavLumerHermitian b) : IsVidavLumerHermitian (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

/-- Vidav–Lumer Hermitian elements are closed under real scalar multiplication. -/
theorem IsVidavLumerHermitian.real_smul {a : A} (ha : IsVidavLumerHermitian a) (r : ℝ) :
    IsVidavLumerHermitian (r • a) := by
  rintro z ⟨φ, hφ, rfl⟩; dsimp only
  rw [← Complex.coe_smul, map_smul, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, ha (φ a) ⟨φ, hφ, rfl⟩]; ring
end HermitianCalculus

section VidavLumerBanach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
/-- Every spectral value of a Vidav–Lumer Hermitian element has zero imaginary part. -/
theorem IsVidavLumerHermitian.im_eq_zero_of_mem_spectrum [HasSummableGeomSeries A] {a : A}
    (ha : IsVidavLumerHermitian a) {μ : ℂ} (hμ : μ ∈ spectrum ℂ a) : μ.im = 0 :=
  ha μ (spectrum_subset_algNumericalRange a hμ)

private lemma eventually_norm_one_add_smul_le [NormOneClass A] {c : A}
    (hc : ∀ φ ∈ algStateSpace ℂ A, (φ c).re ≤ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(1 : A) + h • c‖ ≤ 1 + ε * h := by
  by_contra hnot
  let K : ℕ → Set (WeakDual ℂ A) := fun n ↦
    WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 ∩ {w | ε ≤ (w c).re} ∩
      {w | 1 - ‖c‖ * (1 / ((n : ℝ) + 1)) ≤ (w 1).re}
  have hclosed : ∀ n, IsClosed (K n) := fun n ↦
    ((WeakDual.isClosed_closedBall 0 1).inter
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (WeakDual.continuous_eval continuous_id c)))).inter
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (WeakDual.continuous_eval continuous_id 1)))
  have hmono : ∀ n, K (n + 1) ⊆ K n := fun n w ⟨hw, hw1⟩ ↦ by
    refine ⟨hw, ?_⟩; simp only [Set.mem_ofPred_eq] at hw1 ⊢
    exact le_trans (by gcongr; linarith) hw1
  have hne : ∀ n, (K n).Nonempty := fun n ↦ by
    have hmem : Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
    obtain ⟨h, hh_not, hh0, hhn⟩ := ((Filter.not_eventually.mp hnot).and_eventually hmem).exists
    rw [not_le] at hh_not
    obtain ⟨g, hg_norm, hg_apply⟩ := exists_dual_vector'' ℂ ((1 : A) + h • c)
    have hg1_le : (g 1).re ≤ 1 := (Complex.re_le_norm _).trans
      (by simpa using (g.le_opNorm 1).trans (mul_le_of_le_one_left (norm_nonneg _) hg_norm))
    have hgc_le : (g c).re ≤ ‖c‖ := (Complex.re_le_norm _).trans
      ((g.le_opNorm c).trans (mul_le_of_le_one_left (norm_nonneg _) hg_norm))
    have hsum : (g 1).re + h * (g c).re = ‖(1 : A) + h • c‖ := by
      simpa [map_add, map_smul, ← Complex.coe_smul] using congrArg Complex.re hg_apply
    refine ⟨StrongDual.toWeakDual g, ⟨by simpa using hg_norm, ?_⟩, ?_⟩
    · exact le_of_lt (lt_of_mul_lt_mul_left (by linarith : h * ε < h * (g c).re) hh0.le)
    · have h2 := mul_comm h ‖c‖ ▸ mul_le_mul_of_nonneg_left hhn.le (norm_nonneg c)
      change 1 - ‖c‖ * (1 / ((n : ℝ) + 1)) ≤ (g 1).re; nlinarith
  have hcompact : IsCompact (K 0) :=
    (WeakDual.isCompact_closedBall 0 1).of_isClosed_subset (hclosed 0) (fun w hw ↦ hw.1.1)
  obtain ⟨w, hw⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hmono hne hcompact hclosed
  rw [Set.mem_iInter] at hw
  obtain ⟨⟨hw_norm, hw_c⟩, -⟩ := hw 0
  have hw_norm' : ‖WeakDual.toStrongDual w‖ ≤ 1 := by simpa using hw_norm
  have hw1_ge : 1 ≤ (w 1).re := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - ‖c‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖c‖)
    exact le_of_tendsto' hlim fun n ↦ (hw n).2
  have hw1_norm : ‖w 1‖ ≤ 1 := by
    simpa using (WeakDual.toStrongDual w).le_opNorm 1 |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) hw_norm')
  have hw1_re : (w 1).re = 1 := le_antisymm ((Complex.re_le_norm _).trans hw1_norm) hw1_ge
  have hw1_im : (w 1).im = 0 := Complex.abs_re_eq_norm.mp <| by
    rw [hw1_re, abs_one]
    exact le_antisymm (by simpa [hw1_re] using Complex.re_le_norm (w 1)) hw1_norm
  have hw_state : w ∈ algStateSpace ℂ A :=
    ⟨hw_norm', Complex.ext (by simp [hw1_re]) (by simp [hw1_im])⟩
  linarith [hc w hw_state, show ε ≤ (w c).re from hw_c]
variable [CompleteSpace A]
private lemma norm_exp_le_one_of_re_nonpos {c : A}
    (hev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(1 : A) + h • c‖ ≤ 1 + ε * h) :
    ‖exp c‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hbound : ∀ ε : ℝ, 0 < ε → ‖exp c‖ ≤ Real.exp (2 * ε) := fun ε hε ↦ by
    have hlo : (fun h : ℝ ↦ exp (h • c) - (1 + h • c)) =o[𝓝 0] fun h : ℝ ↦ h := by
      have hd : HasDerivAt (fun h : ℝ ↦ exp (h • c)) c 0 := by
        simpa only [zero_smul, exp_zero, one_mul] using hasDerivAt_exp_smul_const c (0 : ℝ)
      simpa [sub_sub] using hasDerivAt_iff_isLittleO_nhds_zero.mp hd
    have h2 : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖exp (h • c) - (1 + h • c)‖ ≤ ε * ‖h‖ :=
      (hlo.bound hε).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖exp (h • c)‖ ≤ Real.exp (2 * ε * h) := by
      filter_upwards [hev hε, h2, self_mem_nhdsWithin] with h hh1 hh2 (hh0 : 0 < h)
      rw [Real.norm_eq_abs, abs_of_pos hh0] at hh2
      have htri : ‖exp (h • c)‖ ≤ ‖(1 : A) + h • c‖ + ‖exp (h • c) - (1 + h • c)‖ := by
        simpa using norm_add_le ((1 : A) + h • c) (exp (h • c) - (1 + h • c))
      exact (htri.trans (by linarith : _ ≤ 2 * ε * h + 1)).trans (Real.add_one_le_exp _)
    have hseq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (Filter.Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity))
    obtain ⟨N, hN⟩ := (hseq.eventually h3).exists
    set m : ℕ := N + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    have hexp_pow : exp c = exp ((1 / (m : ℝ)) • c) ^ m := by
      rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel hm_pos.ne',
        one_smul]
    have hN' : ‖exp ((1 / (m : ℝ)) • c)‖ ≤ Real.exp (2 * ε * (1 / (m : ℝ))) := by simpa [m] using hN
    rw [hexp_pow]
    exact (norm_pow_le' _ (Nat.succ_pos N)).trans ((pow_le_pow_left₀ (norm_nonneg _) hN' m).trans_eq
      ((Real.exp_natCast_mul m _).symm.trans (by
        rw [mul_comm (m : ℝ), mul_assoc, one_div_mul_cancel hm_pos.ne', mul_one])))
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (2 * (1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (Real.exp (2 * 0))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2)
  rw [mul_zero, Real.exp_zero] at hlim
  exact ge_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ hbound (1 / ((n : ℝ) + 1)) (by positivity))

/-- If `‖exp ((Complex.I * t) • a)‖ ≤ 1` for all `t : ℝ`, then `a` is Vidav–Lumer Hermitian. -/
theorem isVidavLumerHermitian_of_norm_exp_le_one {a : A}
    (h : ∀ t : ℝ, ‖exp ((Complex.I * (t : ℂ)) • a)‖ ≤ 1) : IsVidavLumerHermitian a := by
  rintro z ⟨φ, ⟨hφn, hφ1⟩, rfl⟩
  let f : StrongDual ℂ A := WeakDual.toStrongDual φ
  let F : A →L[ℝ] ℝ := Complex.reCLM.comp (f.restrictScalars ℝ)
  have h0_deriv : HasDerivAt (fun t : ℝ ↦ exp (t • (Complex.I • a))) (Complex.I • a) 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (Complex.I • a) (0 : ℝ)
  have hf_re : HasDerivAt (fun t : ℝ ↦ F (exp (t • (Complex.I • a)))) (F (Complex.I • a)) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 h0_deriv
  have hmax : IsLocalMax (fun t : ℝ ↦ F (exp (t • (Complex.I • a)))) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    dsimp only
    rw [zero_smul, exp_zero, show F 1 = 1 by change (φ 1).re = 1; simp [hφ1],
      ← Complex.coe_smul (t : ℝ), smul_smul, mul_comm]
    exact (Complex.re_le_norm _).trans ((f.le_opNorm _).trans
      ((mul_le_mul hφn (h t) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)))
  have hzero := hmax.hasDerivAt_eq_zero hf_re
  have hfa : F (Complex.I • a) = -(φ a).im := by
    change (φ (Complex.I • a)).re = -(φ a).im
    rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  dsimp only; linarith

private lemma hasDerivAt_conj_exp_zero (a b : A) :
    HasDerivAt (fun t : ℝ ↦ exp (t • (Complex.I • a)) * b * exp (t • (-(Complex.I • a))))
      (Complex.I • (a * b - b * a)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ exp (t • (Complex.I • a))) (Complex.I • a) 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (Complex.I • a) (0 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ exp (t • (-(Complex.I • a)))) (-(Complex.I • a)) 0 := by
    simpa only [zero_smul, exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (-(Complex.I • a)) (0 : ℝ)
  convert (by simpa using h1.mul_const b :
    HasDerivAt (fun t : ℝ ↦ exp (t • (Complex.I • a)) * b) ((Complex.I • a) * b) 0).mul h2 using 1
  simp [sub_eq_add_neg]
variable [NormOneClass A]
/-- If `a` is Vidav–Lumer Hermitian in a unital Banach `ℂ`-algebra with `‖(1 : A)‖ = 1`, then
`‖exp ((Complex.I * t) • a)‖ ≤ 1` for every `t : ℝ`. -/
theorem IsVidavLumerHermitian.norm_exp_I_mul_smul_le_one {a : A} (ha : IsVidavLumerHermitian a)
    (t : ℝ) : ‖exp ((Complex.I * (t : ℂ)) • a)‖ ≤ 1 := by
  refine norm_exp_le_one_of_re_nonpos fun hε ↦ eventually_norm_one_add_smul_le ?_ hε
  intro φ hφ
  have him : (φ a).im = 0 := ha (φ a) ⟨φ, hφ, rfl⟩
  simp [map_smul, him]

/-- If `a` is Vidav–Lumer Hermitian in a unital Banach `ℂ`-algebra with `‖(1 : A)‖ = 1`, then
`‖exp ((Complex.I * t) • a)‖ = 1` for every `t : ℝ`. -/
theorem IsVidavLumerHermitian.norm_exp_I_mul_smul_eq_one {a : A} (ha : IsVidavLumerHermitian a)
    (t : ℝ) : ‖exp ((Complex.I * (t : ℂ)) • a)‖ = 1 := by
  refine le_antisymm (ha.norm_exp_I_mul_smul_le_one t) ?_
  have hle_neg := ha.norm_exp_I_mul_smul_le_one (-t)
  have hprod : exp ((Complex.I * (t : ℂ)) • a) * exp ((Complex.I * ((-t : ℝ) : ℂ)) • a) = 1 := by
    rw [← exp_add_smul]
    have : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, zero_smul, exp_zero]
  have h1 : (1 : ℝ) ≤ ‖exp ((Complex.I * (t : ℂ)) • a)‖ *
      ‖exp ((Complex.I * ((-t : ℝ) : ℂ)) • a)‖ := by
    calc (1 : ℝ) = ‖(1 : A)‖ := norm_one.symm
      _ = ‖exp ((Complex.I * (t : ℂ)) • a) * exp ((Complex.I * ((-t : ℝ) : ℂ)) • a)‖ :=
          congrArg norm hprod.symm
      _ ≤ _ := norm_mul_le _ _
  nlinarith [norm_nonneg (exp ((Complex.I * (t : ℂ)) • a))]

/-- Lumer's exponential characterization (`List.TFAE`): in a unital Banach `ℂ`-algebra `A` with
`‖(1 : A)‖ = 1`, `IsVidavLumerHermitian a`, `∀ t : ℝ, ‖exp ((I * t) • a)‖ ≤ 1`, and
`∀ t : ℝ, ‖exp ((I * t) • a)‖ = 1` are equivalent. -/
theorem IsVidavLumerHermitian.tfae_exp (a : A) :
    List.TFAE [IsVidavLumerHermitian a, ∀ t : ℝ, ‖exp ((Complex.I * (t : ℂ)) • a)‖ ≤ 1,
      ∀ t : ℝ, ‖exp ((Complex.I * (t : ℂ)) • a)‖ = 1] := by
  tfae_have 1 → 3 := fun ha t ↦ ha.norm_exp_I_mul_smul_eq_one t
  tfae_have 3 → 2 := fun h t ↦ (h t).le
  tfae_have 2 → 1 := isVidavLumerHermitian_of_norm_exp_le_one
  tfae_finish

/-- `IsVidavLumerHermitian a ↔ ∀ t : ℝ, ‖exp ((Complex.I * t) • a)‖ ≤ 1`. -/
theorem isVidavLumerHermitian_iff_norm_exp_le_one {a : A} :
    IsVidavLumerHermitian a ↔ ∀ t : ℝ, ‖exp ((Complex.I * (t : ℂ)) • a)‖ ≤ 1 :=
  ⟨fun ha t ↦ ha.norm_exp_I_mul_smul_le_one t, isVidavLumerHermitian_of_norm_exp_le_one⟩

/-- `IsVidavLumerHermitian a ↔ ∀ t : ℝ, ‖exp ((Complex.I * t) • a)‖ = 1`. -/
theorem isVidavLumerHermitian_iff_norm_exp_eq_one {a : A} :
    IsVidavLumerHermitian a ↔ ∀ t : ℝ, ‖exp ((Complex.I * (t : ℂ)) • a)‖ = 1 :=
  ⟨fun ha t ↦ ha.norm_exp_I_mul_smul_eq_one t,
    fun h ↦ isVidavLumerHermitian_of_norm_exp_le_one fun t ↦ (h t).le⟩

/-- Vidav's commutator theorem: if `a` and `b` are Vidav–Lumer Hermitian elements of a unital
Banach `ℂ`-algebra `A` with `‖(1 : A)‖ = 1`, then `Complex.I • (a * b - b * a)` is also
Vidav–Lumer Hermitian. -/
theorem IsVidavLumerHermitian.commutator {a b : A}
    (ha : IsVidavLumerHermitian a) (hb : IsVidavLumerHermitian b) :
    IsVidavLumerHermitian (Complex.I • (a * b - b * a)) := by
  rintro z ⟨φ, ⟨hφn, hφ1⟩, rfl⟩
  let f : StrongDual ℂ A := WeakDual.toStrongDual φ
  let F : A →L[ℝ] ℝ := Complex.imCLM.comp (f.restrictScalars ℝ)
  have hderiv : HasDerivAt
      (fun t : ℝ ↦ F (exp (t • (Complex.I • a)) * b * exp (t • (-(Complex.I • a)))))
      (F (Complex.I • (a * b - b * a))) 0 :=
    F.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_conj_exp_zero a b)
  have hconst : (fun t : ℝ ↦ F (exp (t • (Complex.I • a)) * b * exp (t • (-(Complex.I • a))))) =
      fun _ ↦ 0 := by
    ext t
    let u : A := exp (t • (Complex.I • a))
    let v : A := exp (t • (-(Complex.I • a)))
    have hu_eq : u = exp ((Complex.I * (t : ℂ)) • a) := by
      dsimp [u]; rw [← Complex.coe_smul (t : ℝ), smul_smul, mul_comm]
    have hv_eq : v = exp ((Complex.I * ((-t : ℝ) : ℂ)) • a) := by
      dsimp [v]; rw [smul_neg, ← neg_smul, ← Complex.coe_smul (-t : ℝ), smul_smul, mul_comm]
    have hu_norm : ‖u‖ ≤ 1 := hu_eq ▸ ha.norm_exp_I_mul_smul_le_one t
    have hv_norm : ‖v‖ ≤ 1 := hv_eq ▸ ha.norm_exp_I_mul_smul_le_one (-t)
    have huv : u * v = 1 := by
      rw [hu_eq, hv_eq, ← exp_add_smul]
      have : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, zero_smul, exp_zero]
    let gt : StrongDual ℂ A := f.comp (ContinuousLinearMap.mulLeftRight ℂ A u v)
    have hgt_norm : ‖gt‖ ≤ 1 := gt.opNorm_le_bound zero_le_one fun x ↦ by
      calc ‖f (u * x * v)‖ ≤ ‖f‖ * ‖u * x * v‖ := f.le_opNorm _
        _ ≤ 1 * (‖u‖ * ‖x‖ * ‖v‖) := by
            gcongr
            exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (1 * ‖x‖ * 1) := by gcongr
        _ = 1 * ‖x‖ := by ring
    have hgt_one : gt 1 = 1 := by change φ (u * 1 * v) = 1; rw [mul_one, huv, hφ1]
    exact hb (gt b) ⟨StrongDual.toWeakDual gt, ⟨by simpa using hgt_norm, hgt_one⟩, rfl⟩
  rw [hconst] at hderiv
  exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique hderiv).symm
end VidavLumerBanach

section HermitianWitnesses
private lemma exp_diagPauliZ2_apply (t : ℝ) (x : EuclideanSpace ℂ (Fin 2)) :
    exp ((Complex.I * (t : ℂ)) • diagPauliZ2) x =
      WithLp.toLp 2
        (![exp (Complex.I * (t : ℂ)) * x 0, exp (-(Complex.I * (t : ℂ))) * x 1] : Fin 2 → ℂ) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (![0, 1] : Fin 2 → ℂ)
  have hx : x = x 0 • e₀ + x 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have he₀ : ((Complex.I * (t : ℂ)) • diagPauliZ2) e₀ = (Complex.I * (t : ℂ)) • e₀ := by
    ext i; fin_cases i <;> simp [e₀]
  have he₁ : ((Complex.I * (t : ℂ)) • diagPauliZ2) e₁ = (-(Complex.I * (t : ℂ))) • e₁ := by
    ext i; fin_cases i <;> simp [e₁]
  have h0 := ContinuousLinearMap.exp_apply_of_apply_eq_smul
    ((Complex.I * (t : ℂ)) • diagPauliZ2) he₀
  have h1 := ContinuousLinearMap.exp_apply_of_apply_eq_smul
    ((Complex.I * (t : ℂ)) • diagPauliZ2) he₁
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h0, h1]
  ext i; fin_cases i <;> simp [e₀, e₁, mul_comm]

/-- The diagonal Pauli-`Z` operator `(z₀, z₁) ↦ (z₀, -z₁)` on `EuclideanSpace ℂ (Fin 2)` is
Vidav–Lumer Hermitian. -/
theorem isVidavLumerHermitian_diagPauliZ2 : IsVidavLumerHermitian diagPauliZ2 := by
  refine isVidavLumerHermitian_of_norm_exp_le_one fun t ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have h1 : ‖exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [← Complex.exp_eq_exp_ℂ, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
    rw [← Complex.exp_eq_exp_ℂ, show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, exp_diagPauliZ2_apply, h1, h2]

/-- The nilpotent shift operator `(z₀, z₁) ↦ (z₁, 0)` on `EuclideanSpace ℂ (Fin 2)` is not
Vidav–Lumer Hermitian. -/
theorem not_isVidavLumerHermitian_nilpotentShift2 : ¬ IsVidavLumerHermitian nilpotentShift2 := by
  intro hS
  let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (![r, -Complex.I * r] : Fin 2 → ℂ)
  have hr_norm : ‖r‖ ^ 2 = 1 / 2 := by simp [r, Complex.norm_real, sq_abs]
  have hy_sq : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖r‖ ^ 2 + ‖-Complex.I * r‖ ^ 2 = 1; simp [hr_norm]; ring
  have hy_norm : ‖y‖ = 1 := by nlinarith [norm_nonneg y]
  have hmem_sp : inner ℂ y (nilpotentShift2 y) ∈ spatialNumericalRange ℂ nilpotentShift2 := by
    rw [spatialNumericalRange_eq_inner_image]; exact ⟨y, hy_norm, rfl⟩
  have him_zero := hS _ (spatialNumericalRange_subset_algNumericalRange nilpotentShift2 hmem_sp)
  have hstar : star r * r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; push_cast; rfl
  have hinner : inner ℂ y (nilpotentShift2 y) = -Complex.I * (1 / 2 : ℂ) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, nilpotentShift2_apply_zero,
      nilpotentShift2_apply_one, RCLike.inner_apply, zero_mul, add_zero, ← RCLike.star_def]
    change (-Complex.I * r) * star r = -Complex.I * (1 / 2 : ℂ)
    rw [show (-Complex.I * r) * star r = -Complex.I * (star r * r) by ring, hstar, hr_norm]
    push_cast; ring
  have him_half : (inner ℂ y (nilpotentShift2 y)).im = -(1 / 2) := by rw [hinner]; simp
  linarith

/-- Non-vacuity and non-tautology witness on `EuclideanSpace ℂ (Fin 2)`: there exist both a
nonzero Vidav–Lumer Hermitian operator and a non-Hermitian operator. -/
theorem exists_isVidavLumerHermitian_and_not_isVidavLumerHermitian :
    (∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ IsVidavLumerHermitian T) ∧
    (∃ S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ¬ IsVidavLumerHermitian S) := by
  refine ⟨⟨diagPauliZ2, fun h0 ↦ ?_, isVidavLumerHermitian_diagPauliZ2⟩,
    ⟨nilpotentShift2, not_isVidavLumerHermitian_nilpotentShift2⟩⟩
  simpa using congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)) 0) h0
end HermitianWitnesses
end NormedSpace
end
