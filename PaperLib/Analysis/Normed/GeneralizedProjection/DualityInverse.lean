/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NormedSpace.UniformSmoothness
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.NormedSpace.DualityMap
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Duality Map Surjectivity, Inverse, and Uniform Continuity

This module develops surjectivity, bijectivity, the canonical inverse
`PaperLib.NormedSpace.dualityMapInv`, and norm-to-norm uniform continuity properties of the
normalized duality map `NormedSpace.dualityMap ℝ` on smooth, strictly convex, reflexive, uniformly
smooth, and uniformly convex real normed spaces, together with Hilbert-space specializations and
non-smoothness sharpness witnesses.

On a smooth, strictly convex, and reflexive real normed space `E`, Šmulian--Klee duality yields
smoothness of `StrongDual ℝ E`; pushing each functional `f : StrongDual ℝ E` into the bidual via
`dualityMap ℝ f` and pulling back along `NormedSpace.inclusionInDoubleDual ℝ E` produces a unique
preimage `x : E` with `dualityMap ℝ x = f`. On uniformly smooth real normed spaces, `dualityMap ℝ`
is uniformly continuous on every bounded set (and hence globally norm-to-norm continuous). Combining
this with Lindenstrauss duality `isUniformlySmooth_strongDual_iff` for uniformly convex Banach
spaces makes `PaperLib.NormedSpace.dualityMapInv` uniformly continuous on bounded sets and yields
the duality homeomorphism `PaperLib.NormedSpace.dualityMapHomeomorph : E ≃ₜ StrongDual ℝ E`.

## Main declarations

* `PaperLib.NormedSpace.surjective_dualityMap`, `PaperLib.NormedSpace.injective_dualityMap`,
  `PaperLib.NormedSpace.bijective_dualityMap`,
  `PaperLib.NormedSpace.surjective_dualityMap_of_uniformConvex`,
  `PaperLib.NormedSpace.bijective_dualityMap_of_uniformConvex`: surjectivity, injectivity, and
  bijectivity of `dualityMap ℝ` under smoothness, strict convexity, and reflexivity (in particular,
  uniform convexity with completeness).
* `PaperLib.NormedSpace.dualityMapInv`, `PaperLib.NormedSpace.dualityMapInv_def`,
  `PaperLib.NormedSpace.dualityMap_dualityMapInv`,
  `PaperLib.NormedSpace.dualityMapInv_dualityMap`, `PaperLib.NormedSpace.norm_dualityMapInv`,
  `PaperLib.NormedSpace.dualityMapInv_zero`, `PaperLib.NormedSpace.dualityMapInv_neg`,
  `PaperLib.NormedSpace.dualityMapInv_smul`, `PaperLib.NormedSpace.apply_dualityMapInv_self`,
  `PaperLib.NormedSpace.dualityMap_dualityMapInv_of_uniformConvex`,
  `PaperLib.NormedSpace.norm_dualityMapInv_of_uniformConvex`,
  `PaperLib.NormedSpace.apply_dualityMapInv_self_of_uniformConvex`: canonical inverse duality map
  and its inversion, norm, homogeneity, and pairing identities.
* `PaperLib.NormedSpace.uniformContinuousOn_dualityMap_closedBall`,
  `PaperLib.NormedSpace.uniformContinuousOn_dualityMap_of_isBounded`,
  `PaperLib.NormedSpace.continuous_dualityMap`: norm-to-norm uniform continuity on bounded sets and
  continuity of `dualityMap ℝ` on uniformly smooth spaces.
* `PaperLib.NormedSpace.uniformContinuousOn_dualityMapInv_closedBall`,
  `PaperLib.NormedSpace.uniformContinuousOn_dualityMapInv_of_isBounded`,
  `PaperLib.NormedSpace.continuous_dualityMapInv`, `PaperLib.NormedSpace.dualityMapHomeomorph`,
  `PaperLib.NormedSpace.dualityMapHomeomorph_apply`,
  `PaperLib.NormedSpace.dualityMapHomeomorph_symm_apply`: uniform continuity on bounded sets and
  continuity of `PaperLib.NormedSpace.dualityMapInv`, and the duality homeomorphism
  `E ≃ₜ StrongDual ℝ E`.
* `PaperLib.InnerProductSpace.dualityMapInv_eq_toDual_symm`,
  `PaperLib.NormedSpace.dualityMapInv_real`,
  `PaperLib.NormedSpace.dualityMapHomeomorph_euclidean_fin_two_apply`,
  `PaperLib.NormedSpace.dualityMapHomeomorph_euclidean_fin_two_symm_apply`,
  `PaperLib.NormedSpace.not_smooth_duality_pi_fin_two`,
  `PaperLib.NormedSpace.not_continuous_dualitySet_selector_pi_fin_two`: Hilbert-space
  specialization, concrete evaluations on `ℝ` and `EuclideanSpace ℝ (Fin 2)`, and non-smoothness /
  discontinuity sharpness witnesses on `Fin 2 → ℝ`.

## References

* F. E. Browder, *Multi-valued monotone nonlinear mappings and duality mappings in Banach spaces*,
  Transactions of the American Mathematical Society 118 (1965), 338–351,
  DOI `10.1090/s0002-9947-1965-0180884-9`.
* A. Beurling and A. E. Livingston, *A theorem on duality mappings in Banach spaces*,
  Arkiv för Matematik 4(5) (1962), 405–411, DOI `10.1007/bf02591622`.
* J. Li, *The generalized projection operator on reflexive Banach spaces and its applications*,
  Journal of Mathematical Analysis and Applications 306(1) (2005), 55–71,
  DOI `10.1016/j.jmaa.2004.11.007`.
* I. Cioranescu, *Geometry of Banach Spaces, Duality Mappings and Nonlinear Problems*,
  Springer, 1990, ISBN `9789401074544`, DOI `10.1007/978-94-009-2121-4`.
* R. E. Showalter, *Monotone Operators in Banach Space and Nonlinear Partial Differential
  Equations*, Mathematical Surveys and Monographs 49, American Mathematical Society, 2013,
  ISBN `9780821893975`, DOI `10.1090/surv/049`.
* Markjoe O. Uba, *A viscosity-Halpern hybrid scheme for countable families of equilibrium and
  variational inequality problems*, arXiv:2606.03088 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped InnerProductSpace Topology
open _root_.NormedSpace

namespace PaperLib

namespace NormedSpace

/-! ### Surjectivity and bijectivity of `dualityMap ℝ` -/

section Surjectivity

private lemma mem_dualitySet_of_inclusionInDoubleDual_eq_dualityMap
    {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm (StrongDual ℝ E)]
    {x : E} {f : StrongDual ℝ E} (hx : inclusionInDoubleDual ℝ E x = dualityMap ℝ f) :
    f ∈ TauCeti.dualitySet ℝ x := by
  rw [TauCeti.mem_dualitySet_iff]
  have hnorm : ‖f‖ = ‖x‖ := by
    calc
      ‖f‖ = ‖dualityMap (E := StrongDual ℝ E) ℝ f‖ := (norm_dualityMap f).symm
      _ = ‖inclusionInDoubleDual ℝ E x‖ := by rw [hx]
      _ = ‖x‖ := (inclusionInDoubleDualLi ℝ (E := E)).norm_map x
  have happ : f x = ‖x‖ ^ 2 := by
    calc
      f x = inclusionInDoubleDual ℝ E x f := (dual_def ℝ E x f).symm
      _ = dualityMap (E := StrongDual ℝ E) ℝ f f := by rw [hx]
      _ = ‖f‖ ^ 2 := dualityMap_apply_self f
      _ = ‖x‖ ^ 2 := by rw [hnorm]
  exact ⟨happ, hnorm⟩

section Reflexive

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- On a smooth, strictly convex, reflexive real normed space, the normalized duality map
`dualityMap ℝ` is surjective. -/
theorem surjective_dualityMap (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) :
    Function.Surjective (dualityMap (E := E) ℝ) := by
  have hsmooth : IsSmoothNorm (StrongDual ℝ E) :=
    (strictConvexSpace_iff_isSmoothNorm_strongDual h_refl).mp inferInstance
  intro f
  obtain ⟨x, hx⟩ := h_refl (dualityMap ℝ f)
  exact ⟨x, (eq_dualityMap_of_mem_dualitySet
    (mem_dualitySet_of_inclusionInDoubleDual_eq_dualityMap hx)).symm⟩

/-- On a smooth and strictly convex real normed space, the normalized duality map
`dualityMap ℝ` is injective. -/
theorem injective_dualityMap : Function.Injective (dualityMap (E := E) ℝ) := by
  intro x y hxy
  exact dualityMapP_injective one_lt_two (by simpa [dualityMapP_two] using hxy)

/-- On a smooth, strictly convex, reflexive real normed space, the normalized duality map
`dualityMap ℝ` is bijective. -/
theorem bijective_dualityMap (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) :
    Function.Bijective (dualityMap (E := E) ℝ) :=
  ⟨injective_dualityMap, surjective_dualityMap h_refl⟩

end Reflexive

section UniformConvex

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsSmoothNorm E] [UniformConvexSpace E]

/-- On a smooth uniformly convex real Banach space, `dualityMap ℝ` is surjective. -/
theorem surjective_dualityMap_of_uniformConvex :
    Function.Surjective (dualityMap (E := E) ℝ) :=
  surjective_dualityMap TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- On a smooth uniformly convex real Banach space, `dualityMap ℝ` is bijective. -/
theorem bijective_dualityMap_of_uniformConvex :
    Function.Bijective (dualityMap (E := E) ℝ) :=
  bijective_dualityMap TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end UniformConvex

end Surjectivity

/-! ### The inverse duality map `dualityMapInv` -/

section DualityMapInv

section DefAndZero

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]

/-- The **inverse duality map** on a smooth real normed space, returning the chosen preimage under
`dualityMap ℝ` when `f` lies in the range of `dualityMap ℝ`, and `0` otherwise. -/
noncomputable def dualityMapInv (f : StrongDual ℝ E) : E :=
  by classical exact if h : ∃ x : E, dualityMap ℝ x = f then h.choose else 0

/-- Defining choice formula for `PaperLib.NormedSpace.dualityMapInv`. -/
theorem dualityMapInv_def (f : StrongDual ℝ E) :
    dualityMapInv f =
      by classical exact if h : ∃ x : E, dualityMap ℝ x = f then h.choose else 0 := by
  rfl

/-- `dualityMapInv` sends `0` to `0`. -/
@[simp]
theorem dualityMapInv_zero : dualityMapInv (0 : StrongDual ℝ E) = 0 := by
  classical
  rw [dualityMapInv_def]
  split_ifs with h
  · have hnorm : ‖h.choose‖ = 0 := by
      rw [← norm_dualityMap (𝕜 := ℝ) h.choose, h.choose_spec, norm_zero]
    exact norm_eq_zero.mp hnorm
  · exact absurd ⟨0, dualityMap_zero⟩ h

end DefAndZero

section StrictConvexInv

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsSmoothNorm E]
  [StrictConvexSpace ℝ E]

/-- `dualityMapInv` is a left inverse to `dualityMap ℝ` on any smooth strictly convex space. -/
@[simp, grind =]
theorem dualityMapInv_dualityMap (x : E) : dualityMapInv (dualityMap ℝ x) = x := by
  classical
  rw [dualityMapInv_def]
  split_ifs with h
  · exact injective_dualityMap h.choose_spec
  · exact absurd ⟨x, rfl⟩ h

/-- `dualityMapInv` commutes with negation on any smooth strictly convex space. -/
@[simp]
theorem dualityMapInv_neg (f : StrongDual ℝ E) : dualityMapInv (-f) = -dualityMapInv f := by
  classical
  rw [dualityMapInv_def, dualityMapInv_def]
  split_ifs with h₁ h₂ h₂
  · exact injective_dualityMap (by rw [dualityMap_neg, h₂.choose_spec, h₁.choose_spec])
  · exact absurd ⟨-h₁.choose, by rw [dualityMap_neg, h₁.choose_spec, neg_neg]⟩ h₂
  · exact absurd ⟨-h₂.choose, by rw [dualityMap_neg, h₂.choose_spec]⟩ h₁
  · simp

/-- `dualityMapInv` is homogeneous under real scalar multiplication on any smooth strictly convex
space. -/
theorem dualityMapInv_smul (c : ℝ) (f : StrongDual ℝ E) :
    dualityMapInv (c • f) = c • dualityMapInv f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · classical
    rw [dualityMapInv_def, dualityMapInv_def]
    split_ifs with h₁ h₂ h₂
    · exact injective_dualityMap (by
        rw [dualityMap_smul, star_trivial, h₁.choose_spec, h₂.choose_spec])
    · exact absurd ⟨c⁻¹ • h₁.choose, by
        rw [dualityMap_smul, star_trivial, h₁.choose_spec, inv_smul_smul₀ hc]⟩ h₂
    · exact absurd ⟨c • h₂.choose, by
        rw [dualityMap_smul, star_trivial, h₂.choose_spec]⟩ h₁
    · simp

/-- `dualityMapInv` is a right inverse to `dualityMap ℝ` on a smooth, strictly convex, reflexive
real normed space. -/
@[simp, grind =]
theorem dualityMap_dualityMapInv
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) (f : StrongDual ℝ E) :
    dualityMap ℝ (dualityMapInv f) = f := by
  classical
  rw [dualityMapInv_def]
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (surjective_dualityMap h_refl f) h

/-- `dualityMapInv` preserves norms on a smooth, strictly convex, reflexive real normed space. -/
@[simp]
theorem norm_dualityMapInv
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) (f : StrongDual ℝ E) :
    ‖dualityMapInv f‖ = ‖f‖ := by
  rw [← norm_dualityMap (𝕜 := ℝ) (dualityMapInv f), dualityMap_dualityMapInv h_refl f]

/-- Pairing a functional `f` with `dualityMapInv f` yields `‖f‖ ^ 2` on a smooth, strictly convex,
reflexive real normed space. -/
theorem apply_dualityMapInv_self
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E)) (f : StrongDual ℝ E) :
    f (dualityMapInv f) = ‖f‖ ^ 2 := by
  calc
    f (dualityMapInv f) = dualityMap ℝ (dualityMapInv f) (dualityMapInv f) := by
      rw [dualityMap_dualityMapInv h_refl f]
    _ = ‖dualityMapInv f‖ ^ 2 := dualityMap_apply_self (dualityMapInv f)
    _ = ‖f‖ ^ 2 := by rw [norm_dualityMapInv h_refl f]

end StrictConvexInv

section UniformConvexInv

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsSmoothNorm E] [UniformConvexSpace E]

/-- `dualityMapInv` is a right inverse to `dualityMap ℝ` on a smooth uniformly convex real Banach
space. -/
@[simp, grind =]
theorem dualityMap_dualityMapInv_of_uniformConvex (f : StrongDual ℝ E) :
    dualityMap ℝ (dualityMapInv f) = f :=
  dualityMap_dualityMapInv TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace f

/-- `dualityMapInv` preserves norms on a smooth uniformly convex real Banach space. -/
@[simp]
theorem norm_dualityMapInv_of_uniformConvex (f : StrongDual ℝ E) :
    ‖dualityMapInv f‖ = ‖f‖ :=
  norm_dualityMapInv TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace f

/-- Pairing `f` with `dualityMapInv f` equals `‖f‖ ^ 2` on a smooth uniformly convex real Banach
space. -/
theorem apply_dualityMapInv_self_of_uniformConvex (f : StrongDual ℝ E) :
    f (dualityMapInv f) = ‖f‖ ^ 2 :=
  apply_dualityMapInv_self TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace f

end UniformConvexInv

end DualityMapInv

/-! ### Uniform continuity of `dualityMap ℝ` on bounded sets -/

section UniformContinuityDualityMap

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [IsUniformlySmooth E]

private lemma norm_dualityMap_sub_le_of_sphere {z y' : E} (hz : ‖z‖ = 1) (hy' : ‖y'‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ‖dualityMap ℝ z - dualityMap ℝ y'‖ ≤
      2 * (modulusOfSmoothness E τ / τ) + ‖y' - z‖ / τ := by
  let f₀ : StrongDual ℝ E := dualityMap ℝ z
  let g₀ : StrongDual ℝ E := dualityMap ℝ y'
  have hf₀_norm : ‖f₀‖ = 1 := by simp [f₀, hz]
  have hg₀_norm : ‖g₀‖ = 1 := by simp [g₀, hy']
  have hf₀z : f₀ z = 1 := by simp [f₀, hz]
  have hg₀y' : g₀ y' = 1 := by simp [g₀, hy']
  let B : ℝ := 2 * (modulusOfSmoothness E τ / τ) + ‖y' - z‖ / τ
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg zero_le_two (div_nonneg (modulusOfSmoothness_nonneg E τ) hτ.le))
    (div_nonneg (norm_nonneg _) hτ.le)
  have hunit : ∀ v : E, ‖v‖ ≤ 1 → f₀ v - g₀ v ≤ B := by
    intro v hv
    have hid : τ * (f₀ v - g₀ v) =
        (f₀ (z + τ • v) - 1) + (g₀ (z - τ • v) - 1) + g₀ (y' - z) := by
      have hz_eq : z - τ • v = y' - (y' - z) - τ • v := by abel
      rw [map_add, map_smul, smul_eq_mul, hf₀z]
      rw [hz_eq, map_sub, map_sub, map_smul, smul_eq_mul, hg₀y']
      ring
    have h1 : f₀ (z + τ • v) ≤ ‖z + τ • v‖ :=
      (le_abs_self _).trans (by simpa [hf₀_norm] using f₀.le_opNorm (z + τ • v))
    have h2 : g₀ (z - τ • v) ≤ ‖z - τ • v‖ :=
      (le_abs_self _).trans (by simpa [hg₀_norm] using g₀.le_opNorm (z - τ • v))
    have h3 : g₀ (y' - z) ≤ ‖y' - z‖ :=
      (le_abs_self _).trans (by simpa [hg₀_norm] using g₀.le_opNorm (y' - z))
    have hmod := le_modulusOfSmoothness E (τ := τ) hz.le hv
    have hmul : τ * (f₀ v - g₀ v) ≤ 2 * modulusOfSmoothness E τ + ‖y' - z‖ := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hτ.le
    rw [mul_div_cancel_left₀ _ hτ.ne', add_div, mul_div_assoc] at hdiv
    exact hdiv
  refine ContinuousLinearMap.opNorm_le_bound (f₀ - g₀) hB fun u ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u' : E := ‖u‖⁻¹ • u
    have hu' : ‖u'‖ = 1 := by
      dsimp [u']
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hpos : f₀ u' - g₀ u' ≤ B := hunit u' hu'.le
    have hneg : -(f₀ u' - g₀ u') ≤ B := by
      have h := hunit (-u') (by simpa [norm_neg] using hu'.le)
      rw [map_neg, map_neg] at h
      linarith
    have habs : ‖(f₀ - g₀) u'‖ ≤ B := by
      rw [Real.norm_eq_abs, sub_apply]
      exact abs_le.mpr ⟨by linarith, hpos⟩
    have hu_eq : u = ‖u‖ • u' := by
      dsimp [u']
      rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    calc
      ‖(f₀ - g₀) u‖ = ‖(f₀ - g₀) (‖u‖ • u')‖ := by rw [← hu_eq]
      _ = ‖u‖ * ‖(f₀ - g₀) u'‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hu_pos.le]
      _ ≤ ‖u‖ * B := mul_le_mul_of_nonneg_left habs hu_pos.le
      _ = B * ‖u‖ := mul_comm _ _

omit [IsUniformlySmooth E] in
private lemma norm_unit_sub_unit_le {x y : E} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
  have hmul : ‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x) = (y - x) + ((‖x‖ - ‖y‖) * ‖y‖⁻¹) • y := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul, sub_mul, sub_smul,
      mul_inv_cancel₀ hy.ne', one_smul]
    abel
  have hnorm : ‖x‖ * ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ ‖y - x‖ + |‖x‖ - ‖y‖| := by
    calc
      ‖x‖ * ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ = ‖‖x‖ • (‖y‖⁻¹ • y - ‖x‖⁻¹ • x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hx.le]
      _ = ‖(y - x) + ((‖x‖ - ‖y‖) * ‖y‖⁻¹) • y‖ := by rw [hmul]
      _ ≤ ‖y - x‖ + ‖((‖x‖ - ‖y‖) * ‖y‖⁻¹) • y‖ := norm_add_le _ _
      _ = ‖y - x‖ + |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hy), mul_assoc,
          inv_mul_cancel₀ hy.ne', mul_one]
  have hle2 : ‖y - x‖ + |‖x‖ - ‖y‖| ≤ 2 * ‖x - y‖ := by
    rw [norm_sub_rev y x]
    linarith [abs_norm_sub_norm_le x y]
  exact (le_div_iff₀' hx).mpr (hnorm.trans hle2)

/-- On a uniformly smooth real normed space, `dualityMap ℝ` is uniformly continuous on every
closed ball `Metric.closedBall 0 R`. -/
theorem uniformContinuousOn_dualityMap_closedBall (R : ℝ) :
    UniformContinuousOn (dualityMap (E := E) ℝ) (Metric.closedBall 0 R) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let η : ℝ := ε / (8 * M)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨τ₀, hτ₀, hmod⟩ := (isUniformlySmooth_iff E).mp inferInstance η hη
  let τ : ℝ := τ₀ / 2
  have hτ_pos : 0 < τ := half_pos hτ₀
  have hmod_τ : modulusOfSmoothness E τ ≤ η * τ := hmod τ hτ_pos (half_lt_self hτ₀)
  let δ : ℝ := min (ε / 3) (τ * ε ^ 2 / (24 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun x hx y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy ⊢
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  by_cases hx_small : ‖x‖ ≤ ε / 3
  · have hy_bound : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have hy_eq : y = x - (x - y) := by abel
      calc
        ‖y‖ = ‖x - (x - y)‖ := congrArg norm hy_eq
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    have hδ1 : δ ≤ ε / 3 := min_le_left _ _
    calc
      ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ ‖dualityMap ℝ x‖ + ‖dualityMap ℝ y‖ := norm_sub_le _ _
      _ = ‖x‖ + ‖y‖ := by rw [norm_dualityMap, norm_dualityMap]
      _ < ε := by linarith
  · by_cases hy_small : ‖y‖ ≤ ε / 3
    · have hx_bound : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
        have hx_eq : x = y + (x - y) := by abel
        calc
          ‖x‖ = ‖y + (x - y)‖ := congrArg norm hx_eq
          _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
      have hδ1 : δ ≤ ε / 3 := min_le_left _ _
      calc
        ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤ ‖dualityMap ℝ x‖ + ‖dualityMap ℝ y‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖y‖ := by rw [norm_dualityMap, norm_dualityMap]
        _ < ε := by linarith
    · push Not at hx_small hy_small
      have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx_small
      have hy_pos : 0 < ‖y‖ := lt_trans (by positivity) hy_small
      have hxM : ‖x‖ ≤ M := hx.trans (le_max_left R 1)
      let x' : E := ‖x‖⁻¹ • x
      let y' : E := ‖y‖⁻¹ • y
      have hx' : ‖x'‖ = 1 := by
        dsimp [x']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hy' : ‖y'‖ = 1 := by
        dsimp [y']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hdiff_unit : ‖y' - x'‖ ≤ τ * ε / (4 * M) := by
        have h1 : ‖y' - x'‖ ≤ 2 * ‖x - y‖ / ‖x‖ := norm_unit_sub_unit_le hx_pos hy_pos
        have h2 : 2 * ‖x - y‖ / ‖x‖ ≤ 2 * δ / (ε / 3) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hx_small.le
        have hδ2 : δ ≤ τ * ε ^ 2 / (24 * M) := min_le_right _ _
        have h3 : 2 * δ / (ε / 3) ≤ 2 * (τ * ε ^ 2 / (24 * M)) / (ε / 3) := by
          gcongr
        have h4 : 2 * (τ * ε ^ 2 / (24 * M)) / (ε / 3) = τ * ε / (4 * M) := by
          field_simp [hε.ne', hM_pos.ne']
          ring
        linarith
      have hJ_unit : ‖dualityMap ℝ x' - dualityMap ℝ y'‖ ≤ ε / (2 * M) := by
        have hsphere := norm_dualityMap_sub_le_of_sphere hx' hy' hτ_pos
        have hmod_div : modulusOfSmoothness E τ / τ ≤ η := (div_le_iff₀ hτ_pos).mpr hmod_τ
        have hdist_div : ‖y' - x'‖ / τ ≤ (τ * ε / (4 * M)) / τ :=
          div_le_div_of_nonneg_right hdiff_unit hτ_pos.le
        have hη_eq : 2 * η + (τ * ε / (4 * M)) / τ = ε / (2 * M) := by
          dsimp [η]
          field_simp [hM_pos.ne', hτ_pos.ne']
          ring
        linarith
      have hx_decomp : x = ‖x‖ • x' := by
        dsimp [x']
        rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      have hy_decomp : y = ‖y‖ • y' := by
        dsimp [y']
        rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
      have hJx : dualityMap ℝ x = ‖x‖ • dualityMap ℝ x' := by
        conv_lhs => rw [hx_decomp]
        rw [dualityMap_smul, star_trivial]
      have hJy : dualityMap ℝ y = ‖y‖ • dualityMap ℝ y' := by
        conv_lhs => rw [hy_decomp]
        rw [dualityMap_smul, star_trivial]
      have hJ_decomp : dualityMap ℝ x - dualityMap ℝ y =
          ‖x‖ • (dualityMap ℝ x' - dualityMap ℝ y') + (‖x‖ - ‖y‖) • dualityMap ℝ y' := by
        rw [hJx, hJy, smul_sub, sub_smul]
        abel
      have hnorm_Jy' : ‖dualityMap ℝ y'‖ = 1 := by
        rw [norm_dualityMap, hy']
      have hJ_bound : ‖dualityMap ℝ x - dualityMap ℝ y‖ ≤
          M * ‖dualityMap ℝ x' - dualityMap ℝ y'‖ + ‖x - y‖ := by
        calc
          ‖dualityMap ℝ x - dualityMap ℝ y‖
              = ‖‖x‖ • (dualityMap ℝ x' - dualityMap ℝ y') +
                  (‖x‖ - ‖y‖) • dualityMap ℝ y'‖ := by rw [hJ_decomp]
          _ ≤ ‖‖x‖ • (dualityMap ℝ x' - dualityMap ℝ y')‖ +
                ‖(‖x‖ - ‖y‖) • dualityMap ℝ y'‖ := norm_add_le _ _
          _ = ‖x‖ * ‖dualityMap ℝ x' - dualityMap ℝ y'‖ + |‖x‖ - ‖y‖| := by
            rw [norm_smul, Real.norm_of_nonneg hx_pos.le, norm_smul, Real.norm_eq_abs, hnorm_Jy',
              mul_one]
          _ ≤ M * ‖dualityMap ℝ x' - dualityMap ℝ y'‖ + ‖x - y‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hxM (norm_nonneg _)) (abs_norm_sub_norm_le x y)
      have hMJ : M * ‖dualityMap ℝ x' - dualityMap ℝ y'‖ ≤ M * (ε / (2 * M)) :=
        mul_le_mul_of_nonneg_left hJ_unit hM_pos.le
      have hMJ_eq : M * (ε / (2 * M)) = ε / 2 := by
        field_simp [hM_pos.ne']
      have hδ1 : δ ≤ ε / 3 := min_le_left _ _
      linarith

/-- On a uniformly smooth real normed space, `dualityMap ℝ` is uniformly continuous on every
bounded set. -/
theorem uniformContinuousOn_dualityMap_of_isBounded {s : Set E} (hs : Bornology.IsBounded s) :
    UniformContinuousOn (dualityMap (E := E) ℝ) s := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hs
  exact (uniformContinuousOn_dualityMap_closedBall R).mono hR

/-- On a uniformly smooth real normed space, `dualityMap ℝ` is continuous. -/
theorem continuous_dualityMap : Continuous (dualityMap (E := E) ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hmem : Metric.closedBall (0 : E) (‖x‖ + 1) ∈ 𝓝 x := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds x zero_lt_one) fun y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    calc
      ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 1 := by linarith
  exact (uniformContinuousOn_dualityMap_closedBall (‖x‖ + 1)).continuousOn.continuousAt hmem

end UniformContinuityDualityMap

/-! ### Uniform continuity of `dualityMapInv` and the duality homeomorphism -/

section UniformContinuityDualityMapInv

section UniformConvex

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsSmoothNorm E] [UniformConvexSpace E]

omit [CompleteSpace E] in
private lemma dualityMapInv_eq_doubleDual_symm_dualityMap
    [IsSmoothNorm (StrongDual ℝ E)]
    (h_refl : Function.Surjective (inclusionInDoubleDual ℝ E))
    (f : StrongDual ℝ E) :
    dualityMapInv f =
      (LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E)) h_refl).symm
        (dualityMap ℝ f) := by
  let e := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E)) h_refl
  let x : E := e.symm (dualityMap ℝ f)
  have hx : inclusionInDoubleDual ℝ E x = dualityMap ℝ f := by
    change (inclusionInDoubleDualLi ℝ (E := E)) x = dualityMap ℝ f
    rw [← LinearIsometryEquiv.coe_ofSurjective (inclusionInDoubleDualLi ℝ (E := E)) h_refl]
    exact e.apply_symm_apply (dualityMap ℝ f)
  have hJx : dualityMap ℝ x = f :=
    (eq_dualityMap_of_mem_dualitySet
      (mem_dualitySet_of_inclusionInDoubleDual_eq_dualityMap hx)).symm
  conv_lhs => rw [← hJx]
  rw [dualityMapInv_dualityMap]

/-- On a smooth uniformly convex real Banach space, `dualityMapInv` is uniformly continuous on
every closed ball `Metric.closedBall 0 R`. -/
theorem uniformContinuousOn_dualityMapInv_closedBall (R : ℝ) :
    UniformContinuousOn (dualityMapInv (E := E)) (Metric.closedBall 0 R) := by
  have h_refl : Function.Surjective (inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hsmooth_dual : IsUniformlySmooth (StrongDual ℝ E) :=
    (isUniformlySmooth_strongDual_iff (𝕜 := ℝ) (E := E)).mpr inferInstance
  let e := LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ (E := E)) h_refl
  have hcomp : UniformContinuousOn (fun f : StrongDual ℝ E ↦ e.symm (dualityMap ℝ f))
      (Metric.closedBall 0 R) :=
    e.symm.isometry.uniformContinuous.comp_uniformContinuousOn
      (uniformContinuousOn_dualityMap_closedBall (E := StrongDual ℝ E) R)
  refine hcomp.congr fun f _ ↦ ?_
  exact (dualityMapInv_eq_doubleDual_symm_dualityMap h_refl f).symm

/-- On a smooth uniformly convex real Banach space, `dualityMapInv` is uniformly continuous on
every bounded set. -/
theorem uniformContinuousOn_dualityMapInv_of_isBounded {s : Set (StrongDual ℝ E)}
    (hs : Bornology.IsBounded s) :
    UniformContinuousOn (dualityMapInv (E := E)) s := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ E)).mp hs
  exact (uniformContinuousOn_dualityMapInv_closedBall R).mono hR

/-- On a smooth uniformly convex real Banach space, `dualityMapInv` is continuous. -/
theorem continuous_dualityMapInv : Continuous (dualityMapInv (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hmem : Metric.closedBall (0 : StrongDual ℝ E) (‖f‖ + 1) ∈ 𝓝 f := by
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds f zero_lt_one) fun g hg ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hg
    calc
      ‖g‖ = ‖(g - f) + f‖ := by rw [sub_add_cancel]
      _ ≤ ‖g - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 1 := by linarith
  exact (uniformContinuousOn_dualityMapInv_closedBall (‖f‖ + 1)).continuousOn.continuousAt hmem

end UniformConvex

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [_root_.NormedSpace ℝ E] [CompleteSpace E]
  [IsUniformlySmooth E] [UniformConvexSpace E]

/-- On a uniformly smooth and uniformly convex real Banach space, `dualityMap ℝ` and
`dualityMapInv` form a homeomorphism `E ≃ₜ StrongDual ℝ E`. -/
noncomputable def dualityMapHomeomorph : E ≃ₜ StrongDual ℝ E where
  toFun := dualityMap ℝ
  invFun := dualityMapInv
  left_inv := dualityMapInv_dualityMap
  right_inv := dualityMap_dualityMapInv_of_uniformConvex
  continuous_toFun := continuous_dualityMap
  continuous_invFun := continuous_dualityMapInv

/-- Forward evaluation of `PaperLib.NormedSpace.dualityMapHomeomorph`. -/
@[simp]
theorem dualityMapHomeomorph_apply (x : E) :
    dualityMapHomeomorph x = dualityMap ℝ x := by
  rfl

/-- Inverse evaluation of `PaperLib.NormedSpace.dualityMapHomeomorph`. -/
@[simp]
theorem dualityMapHomeomorph_symm_apply (f : StrongDual ℝ E) :
    dualityMapHomeomorph.symm f = dualityMapInv f := by
  rfl

end Homeomorph

end UniformContinuityDualityMapInv

end NormedSpace

/-! ### Hilbert-space specialization and sharpness witnesses -/

namespace InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [_root_.InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space, `PaperLib.NormedSpace.dualityMapInv` coincides with the inverse
Fréchet--Riesz isometry `(_root_.InnerProductSpace.toDual ℝ H).symm`. -/
theorem dualityMapInv_eq_toDual_symm (f : StrongDual ℝ H) :
    NormedSpace.dualityMapInv f = (_root_.InnerProductSpace.toDual ℝ H).symm f := by
  have hduality :
      _root_.NormedSpace.dualityMap ℝ ((_root_.InnerProductSpace.toDual ℝ H).symm f) = f := by
    rw [← _root_.NormedSpace.dualityMapP_two, _root_.InnerProductSpace.dualityMapP_two_eq_toDual,
      LinearIsometryEquiv.apply_symm_apply]
  conv_lhs => rw [← hduality]
  rw [NormedSpace.dualityMapInv_dualityMap]

end InnerProductSpace

namespace NormedSpace

/-- On `ℝ`, `dualityMapInv f` evaluates `f` at `1`. -/
theorem dualityMapInv_real (f : StrongDual ℝ ℝ) : dualityMapInv f = f 1 := by
  rw [InnerProductSpace.dualityMapInv_eq_toDual_symm]
  have h := _root_.InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1) (y := f)
  simpa using h

/-- Concrete evaluation of `dualityMapHomeomorph` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dualityMapHomeomorph_euclidean_fin_two_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    dualityMapHomeomorph x y = ⟪x, y⟫_ℝ := by
  rw [dualityMapHomeomorph_apply, ← dualityMapP_two,
    _root_.InnerProductSpace.dualityMapP_two_eq_toDual, _root_.InnerProductSpace.toDual_apply_apply]

/-- Concrete inverse evaluation of `dualityMapHomeomorph` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dualityMapHomeomorph_euclidean_fin_two_symm_apply
    (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 2) :
    dualityMapHomeomorph.symm f i = f (EuclideanSpace.single i 1) := by
  rw [dualityMapHomeomorph_symm_apply, InnerProductSpace.dualityMapInv_eq_toDual_symm]
  have h := _root_.InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
    (x := EuclideanSpace.single i 1) (y := f)
  rw [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at h
  exact h

/-- Non-smoothness sharpness witness on `Fin 2 → ℝ` (supremum norm): neither smoothness nor uniform
smoothness holds, and at `(1, 1)` the two coordinate projections are distinct elements of
`TauCeti.dualitySet ℝ (fun _ ↦ 1)`. -/
theorem not_smooth_duality_pi_fin_two :
    ¬ IsSmoothNorm (Fin 2 → ℝ) ∧ ¬ IsUniformlySmooth (Fin 2 → ℝ) ∧
      ∃ f g : StrongDual ℝ (Fin 2 → ℝ),
        f ∈ TauCeti.dualitySet ℝ (fun _ : Fin 2 ↦ (1 : ℝ)) ∧
        g ∈ TauCeti.dualitySet ℝ (fun _ : Fin 2 ↦ (1 : ℝ)) ∧ f ≠ g := by
  refine ⟨not_isSmoothNorm_pi_fin_two, not_isUniformlySmooth_pi_fin_two, ?_⟩
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hx_norm : ‖x‖ = 1 := by simp [x]
  let f₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let f₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hf₀_norm : ‖f₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa [f₀] using norm_le_pi_norm y 0
  have hf₁_norm : ‖f₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    simpa [f₁] using norm_le_pi_norm y 1
  have hf₀ : f₀ ∈ TauCeti.dualitySet ℝ x :=
    TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨by simp [f₀, x, hx_norm], by simpa [hx_norm]⟩
  have hf₁ : f₁ ∈ TauCeti.dualitySet ℝ x :=
    TauCeti.mem_dualitySet_iff_norm_le.mpr ⟨by simp [f₁, x, hx_norm], by simpa [hx_norm]⟩
  have hne : f₀ ≠ f₁ := by
    intro heq
    have hval := DFunLike.congr_fun heq (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    simp [f₀, f₁] at hval
  exact ⟨f₀, f₁, hf₀, hf₁, hne⟩

/-- Discontinuity sharpness witness on `Fin 2 → ℝ` (supremum norm): no selector of
`TauCeti.dualitySet ℝ` on `Fin 2 → ℝ` can be continuous. -/
theorem not_continuous_dualitySet_selector_pi_fin_two
    (J : (Fin 2 → ℝ) → StrongDual ℝ (Fin 2 → ℝ))
    (hJ : ∀ x : Fin 2 → ℝ, J x ∈ TauCeti.dualitySet ℝ x) :
    ¬ Continuous J := by
  intro hcont
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  let f₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let f₁ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have h_eq_proj0 : ∀ {t : ℝ}, 0 < t → t < 1 → J ![1, t] = f₀ := by
    intro t ht0 ht1
    let xt : Fin 2 → ℝ := ![1, t]
    have hxt_norm : ‖xt‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [xt, abs_of_pos ht0, ht1.le]
      · simpa [xt] using norm_le_pi_norm xt 0
    obtain ⟨hval, hnorm⟩ := TauCeti.mem_dualitySet_iff.mp (hJ xt)
    rw [hxt_norm] at hval hnorm
    norm_num at hval hnorm
    have hle_pos : J xt (e₀ + e₁) ≤ 1 := by
      have hn : ‖e₀ + e₁‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [e₀, e₁]
      calc
        J xt (e₀ + e₁) ≤ ‖J xt (e₀ + e₁)‖ := le_abs_self _
        _ ≤ ‖J xt‖ * ‖e₀ + e₁‖ := (J xt).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hnorm.le hn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hle_neg : J xt (e₀ - e₁) ≤ 1 := by
      have hn : ‖e₀ - e₁‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [e₀, e₁]
      calc
        J xt (e₀ - e₁) ≤ ‖J xt (e₀ - e₁)‖ := le_abs_self _
        _ ≤ ‖J xt‖ * ‖e₀ - e₁‖ := (J xt).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hnorm.le hn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hxt_eq : xt = e₀ + t • e₁ := by
      ext i
      fin_cases i <;> simp [xt, e₀, e₁]
    nth_rw 2 [hxt_eq] at hval
    rw [map_add, map_smul, smul_eq_mul] at hval
    rw [map_add] at hle_pos
    rw [map_sub] at hle_neg
    have he₁ : J xt e₁ = 0 := by nlinarith
    have he₀ : J xt e₀ = 1 := by simpa [he₁] using hval
    ext y
    have hy_eq : y = y 0 • e₀ + y 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hy_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₀, he₁]
    simp [f₀]
  have h_eq_proj1 : ∀ {s : ℝ}, 0 < s → s < 1 → J ![s, 1] = f₁ := by
    intro s hs0 hs1
    let ys : Fin 2 → ℝ := ![s, 1]
    have hys_norm : ‖ys‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [ys, abs_of_pos hs0, hs1.le]
      · simpa [ys] using norm_le_pi_norm ys 1
    obtain ⟨hval, hnorm⟩ := TauCeti.mem_dualitySet_iff.mp (hJ ys)
    rw [hys_norm] at hval hnorm
    norm_num at hval hnorm
    have hle_pos : J ys (e₀ + e₁) ≤ 1 := by
      have hn : ‖e₀ + e₁‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [e₀, e₁]
      calc
        J ys (e₀ + e₁) ≤ ‖J ys (e₀ + e₁)‖ := le_abs_self _
        _ ≤ ‖J ys‖ * ‖e₀ + e₁‖ := (J ys).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hnorm.le hn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hle_neg : J ys (e₁ - e₀) ≤ 1 := by
      have hn : ‖e₁ - e₀‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
        fin_cases i <;> simp [e₀, e₁]
      calc
        J ys (e₁ - e₀) ≤ ‖J ys (e₁ - e₀)‖ := le_abs_self _
        _ ≤ ‖J ys‖ * ‖e₁ - e₀‖ := (J ys).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hnorm.le hn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hys_eq : ys = s • e₀ + e₁ := by
      ext i
      fin_cases i <;> simp [ys, e₀, e₁]
    nth_rw 2 [hys_eq] at hval
    rw [map_add, map_smul, smul_eq_mul] at hval
    rw [map_add] at hle_pos
    rw [map_sub] at hle_neg
    have he₀ : J ys e₀ = 0 := by nlinarith
    have he₁ : J ys e₁ = 1 := by simpa [he₀] using hval
    ext y
    have hy_eq : y = y 0 • e₀ + y 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hy_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he₀, he₁]
    simp [f₁]
  have hlim0 : Tendsto (fun n : ℕ ↦ J ![1, 1 - (1 : ℝ) / (n + 2)]) atTop (𝓝 (J ones)) := by
    refine (hcont.tendsto ones).comp ?_
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [ones]
    · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [ones] using tendsto_const_nhds.sub hinv
  have hlim1 : Tendsto (fun n : ℕ ↦ J ![1 - (1 : ℝ) / (n + 2), 1]) atTop (𝓝 (J ones)) := by
    refine (hcont.tendsto ones).comp ?_
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [ones] using tendsto_const_nhds.sub hinv
    · simp [ones]
  have hstep : ∀ n : ℕ,
      0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) ∧ 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := fun n ↦ by
    have hlt1 : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      linarith
    have hpos0 : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
      have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
        gcongr
        linarith
      linarith
    exact ⟨hpos0, hlt1⟩
  have hconst0 : (fun n : ℕ ↦ J ![1, 1 - (1 : ℝ) / (n + 2)]) = fun _ ↦ f₀ := by
    funext n
    exact h_eq_proj0 (hstep n).1 (hstep n).2
  have hconst1 : (fun n : ℕ ↦ J ![1 - (1 : ℝ) / (n + 2), 1]) = fun _ ↦ f₁ := by
    funext n
    exact h_eq_proj1 (hstep n).1 (hstep n).2
  rw [hconst0] at hlim0
  rw [hconst1] at hlim1
  have hf₀_eq : f₀ = J ones := tendsto_nhds_unique tendsto_const_nhds hlim0
  have hf₁_eq : f₁ = J ones := tendsto_nhds_unique tendsto_const_nhds hlim1
  have hval := DFunLike.congr_fun (hf₀_eq.trans hf₁_eq.symm) e₀
  simp [f₀, f₁, e₀] at hval

end NormedSpace

end PaperLib
