/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.OrientedGrassmannian
public import Mathlib.Analysis.Convex.Gauge
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass

/-!
# Comass and Mass Norms on Exterior Powers and Alternating Forms

This module develops the comass, Euclidean, and mass norms on `⋀[ℝ]^k E` and `E [⋀^Fin k]→L[ℝ] ℝ`
over a finite-dimensional real inner product space `E` under standard Lean axioms, establishing
isometric invariance, convex-hull and Minkowski gauge characterizations of mass, optimal
decomposable decompositions, norm comparisons, simplicity TFAE, dual supremum characterization of
comass over the unit mass ball, and four-dimensional sharpness witnesses.

## Main declarations

* `ContinuousAlternatingMap.opNorm_comp_linearIsometryEquiv`, `ContinuousAlternatingMap.euclidNorm`,
  `ContinuousAlternatingMap.massNorm`, `ContinuousAlternatingMap.opNorm_le_euclidNorm`,
  `ContinuousAlternatingMap.euclidNorm_le_massNorm`.
* `exteriorPower.comassNorm`, `exteriorPower.massNorm`,
  `exteriorPower.convexHull_orientedGrassmannian_eq_massBall`,
  `exteriorPower.gauge_convexHull_orientedGrassmannian`,
  `exteriorPower.exists_eq_sum_isSimple_massNorm_eq`, `exteriorPower.isSimple_tfae`,
  `exteriorPower.comassNorm_eq_sSup_inner_massBall`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/
public section
noncomputable section
open Module
open scoped RealInnerProductSpace Pointwise
namespace ContinuousAlternatingMap

/-- Precomposition with a linear isometric equivalence preserves the operator norm. -/
theorem opNorm_comp_linearIsometryEquiv {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [Fintype ι]
    (α : F [⋀^ι]→L[𝕜] G) (e : E ≃ₗᵢ[𝕜] F) :
    ‖α.compContinuousLinearMap (e : E →L[𝕜] F)‖ = ‖α‖ := by
  refine le_antisymm ((α.norm_compContinuousLinearMap_le (e : E →L[𝕜] F)).trans
    (mul_le_of_le_one_right (norm_nonneg α)
      (pow_le_one₀ (norm_nonneg _) e.toLinearIsometry.norm_toContinuousLinearMap_le))) ?_
  have hback : (α.compContinuousLinearMap (e : E →L[𝕜] F)).compContinuousLinearMap
      (e.symm : F →L[𝕜] E) = α := by ext v; simp
  conv_lhs => rw [← hback]
  exact ((α.compContinuousLinearMap (e : E →L[𝕜] F)).norm_compContinuousLinearMap_le
    (e.symm : F →L[𝕜] E)).trans (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) e.symm.toLinearIsometry.norm_toContinuousLinearMap_le))

end ContinuousAlternatingMap

namespace exteriorPower
section Norms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The *comass norm* of a $k$-vector `ξ : ⋀[ℝ]^k E`. -/
def comassNorm (ξ : ⋀[ℝ]^k E) : ℝ := ‖TauCeti.alternatingFormEquiv E k ξ‖

/-- Unfolding equation for `comassNorm`. -/
theorem comassNorm_def (ξ : ⋀[ℝ]^k E) :
    comassNorm ξ = ‖TauCeti.alternatingFormEquiv E k ξ‖ := by rfl

/-- Nonnegativity of `comassNorm`. -/
theorem comassNorm_nonneg (ξ : ⋀[ℝ]^k E) : 0 ≤ comassNorm ξ := norm_nonneg _

@[simp, grind =] theorem comassNorm_zero : comassNorm (0 : ⋀[ℝ]^k E) = 0 := by
  rw [comassNorm_def, map_zero, norm_zero]

@[simp, grind =] theorem comassNorm_neg (ξ : ⋀[ℝ]^k E) : comassNorm (-ξ) = comassNorm ξ := by
  rw [comassNorm_def, map_neg, norm_neg, comassNorm_def]

@[simp, grind =] theorem comassNorm_smul (c : ℝ) (ξ : ⋀[ℝ]^k E) :
    comassNorm (c • ξ) = |c| * comassNorm ξ := by
  rw [comassNorm_def, map_smul, norm_smul, Real.norm_eq_abs, comassNorm_def]

/-- Triangle inequality for `comassNorm`. -/
theorem comassNorm_add_le (ξ η : ⋀[ℝ]^k E) : comassNorm (ξ + η) ≤ comassNorm ξ + comassNorm η := by
  rw [comassNorm_def, comassNorm_def, comassNorm_def, map_add]; exact norm_add_le _ _

/-- Finite-sum triangle inequality for `comassNorm`. -/
theorem comassNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ⋀[ℝ]^k E) :
    comassNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, comassNorm (f i) := by
  rw [comassNorm_def, map_sum]; exact norm_sum_le _ _

@[simp, grind =] theorem comassNorm_eq_zero_iff {ξ : ⋀[ℝ]^k E} : comassNorm ξ = 0 ↔ ξ = 0 := by
  rw [comassNorm_def, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Continuity of `comassNorm` on `⋀[ℝ]^k E`. -/
@[fun_prop] theorem continuous_comassNorm : Continuous (comassNorm : ⋀[ℝ]^k E → ℝ) :=
  continuous_norm.comp
    (TauCeti.alternatingFormEquiv E k).toLinearMap.continuous_of_finiteDimensional

/-- The *mass norm* of a $k$-vector `ξ : ⋀[ℝ]^k E`. -/
def massNorm (ξ : ⋀[ℝ]^k E) : ℝ := ‖formDualEquiv ℝ E k ξ‖

/-- Unfolding equation for `massNorm`. -/
theorem massNorm_def (ξ : ⋀[ℝ]^k E) : massNorm ξ = ‖formDualEquiv ℝ E k ξ‖ := by rfl

/-- Nonnegativity of `massNorm`. -/
theorem massNorm_nonneg (ξ : ⋀[ℝ]^k E) : 0 ≤ massNorm ξ := ContinuousLinearMap.opNorm_nonneg _

@[simp, grind =] theorem massNorm_zero : massNorm (0 : ⋀[ℝ]^k E) = 0 := by
  rw [massNorm_def, map_zero, ContinuousLinearMap.opNorm_zero]

@[simp, grind =] theorem massNorm_neg (ξ : ⋀[ℝ]^k E) : massNorm (-ξ) = massNorm ξ := by
  rw [massNorm_def, map_neg, ContinuousLinearMap.opNorm_neg, massNorm_def]

@[simp, grind =] theorem massNorm_smul (c : ℝ) (ξ : ⋀[ℝ]^k E) :
    massNorm (c • ξ) = |c| * massNorm ξ := by
  by_cases hc : c = 0
  · simp [hc]
  · refine le_antisymm (by rw [massNorm_def, massNorm_def, map_smul, ← Real.norm_eq_abs]; exact
        ContinuousLinearMap.opNorm_smul_le c _) ?_
    have h := ContinuousLinearMap.opNorm_smul_le c⁻¹ (formDualEquiv ℝ E k (c • ξ))
    rw [← map_smul, inv_smul_smul₀ hc, Real.norm_eq_abs, abs_inv, ← massNorm_def,
      ← massNorm_def] at h
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h

/-- Triangle inequality for `massNorm`. -/
theorem massNorm_add_le (ξ η : ⋀[ℝ]^k E) : massNorm (ξ + η) ≤ massNorm ξ + massNorm η := by
  rw [massNorm_def, massNorm_def, massNorm_def, map_add]
  exact ContinuousLinearMap.opNorm_add_le _ _

/-- Finite-sum triangle inequality for `massNorm`. -/
theorem massNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ⋀[ℝ]^k E) :
    massNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, massNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (massNorm_add_le _ _).trans (by gcongr)

@[simp, grind =] theorem massNorm_eq_zero_iff {ξ : ⋀[ℝ]^k E} : massNorm ξ = 0 ↔ ξ = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (le_antisymm ((norm_le_norm_formDualEquiv ξ).trans h.le)
    (norm_nonneg ξ)), fun h ↦ by simp [h]⟩

@[simp] theorem massNorm_ιMulti (v : Fin k → E) : massNorm (ιMulti ℝ k v) = ‖ιMulti ℝ k v‖ :=
  norm_formDualEquiv_ιMulti v

/-- On a simple $k$-vector, the mass norm agrees with the Hilbert norm. -/
theorem massNorm_of_isSimple {ξ : ⋀[ℝ]^k E} (h : IsSimple ξ) : massNorm ξ = ‖ξ‖ :=
  norm_formDualEquiv_eq_of_isSimple h

/-- Continuity of `massNorm` on `⋀[ℝ]^k E`. -/
@[fun_prop] theorem continuous_massNorm : Continuous (massNorm : ⋀[ℝ]^k E → ℝ) :=
  (continuous_norm (E := StrongDual ℝ (E [⋀^Fin k]→L[ℝ] ℝ))).comp
    (formDualEquiv ℝ E k).toLinearMap.continuous_of_finiteDimensional

/-- The comass norm is bounded above by the Hilbert norm on `⋀[ℝ]^k E`. -/
theorem comassNorm_le_norm (ξ : ⋀[ℝ]^k E) : comassNorm ξ ≤ ‖ξ‖ :=
  TauCeti.norm_alternatingFormEquiv_le ξ

/-- The Hilbert norm is bounded above by the mass norm on `⋀[ℝ]^k E`. -/
theorem norm_le_massNorm (ξ : ⋀[ℝ]^k E) : ‖ξ‖ ≤ massNorm ξ := norm_le_norm_formDualEquiv ξ
end Norms

section Isometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ}
private lemma inner_map_lie (e : E ≃ₗᵢ[ℝ] F) (x y : ⋀[ℝ]^k E) :
    ⟪map k e.toLinearMap x, map k e.toLinearMap y⟫ = ⟪x, y⟫ := inner_map_map e.toLinearIsometry x y

private lemma alternatingFormEquiv_symm_comp_lie (e : E ≃ₗᵢ[ℝ] F) (α : F [⋀^Fin k]→L[ℝ] ℝ) :
    (TauCeti.alternatingFormEquiv E k).symm (α.compContinuousLinearMap (e : E →L[ℝ] F)) =
      map k e.symm.toLinearMap ((TauCeti.alternatingFormEquiv F k).symm α) := by
  apply (TauCeti.alternatingFormEquiv E k).injective; rw [LinearEquiv.apply_symm_apply]; ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, TauCeti.alternatingFormEquiv_apply,
    ← inner_map_lie e, ← LinearMap.comp_apply, ← map_comp,
    show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext x; simp,
    map_id, LinearMap.id_apply, map_apply_ιMulti, TauCeti.inner_alternatingFormEquiv_symm_ιMulti]
  rfl

/-- Pushforward along a linear isometric equivalence preserves the comass norm. -/
@[simp] theorem comassNorm_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (ξ : ⋀[ℝ]^k E) :
    comassNorm (map k e.toLinearMap ξ) = comassNorm ξ := by
  rw [comassNorm_def, comassNorm_def,
    ← LinearIsometry.alternatingFormEquiv_map e.toLinearIsometry ξ]
  exact (ContinuousAlternatingMap.opNorm_comp_linearIsometryEquiv
    (TauCeti.alternatingFormEquiv F k (map k e.toLinearMap ξ)) e).symm

private theorem formDualEquiv_map_lie (e : E ≃ₗᵢ[ℝ] F) (ξ : ⋀[ℝ]^k E) (ω : F [⋀^Fin k]→L[ℝ] ℝ) :
    formDualEquiv ℝ F k (map k e.toLinearMap ξ) ω =
      formDualEquiv ℝ E k ξ (ω.compContinuousLinearMap (e : E →L[ℝ] F)) := by
  obtain ⟨η, rfl⟩ := (TauCeti.alternatingFormEquiv F k).surjective ω
  have hinv := map_symm_map e.toLinearEquiv ξ
  rw [← LinearIsometryEquiv.toLinearEquiv_symm] at hinv
  rw [formDualEquiv_alternatingFormEquiv, ← inner_map_lie e.symm, hinv,
    ← formDualEquiv_alternatingFormEquiv]
  conv_lhs => rw [← (TauCeti.alternatingFormEquiv F k).symm_apply_apply η,
    ← alternatingFormEquiv_symm_comp_lie e, LinearEquiv.apply_symm_apply]

private lemma massNorm_map_le (e : E ≃ₗᵢ[ℝ] F) (ξ : ⋀[ℝ]^k E) :
    massNorm (map k e.toLinearMap ξ) ≤ massNorm ξ := by
  rw [massNorm_def, massNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun ω ↦ ?_
  rw [formDualEquiv_map_lie]
  exact ((formDualEquiv ℝ E k ξ).le_opNorm _).trans_eq
    (by rw [ContinuousAlternatingMap.opNorm_comp_linearIsometryEquiv])

/-- Pushforward along a linear isometric equivalence preserves the mass norm. -/
@[simp] theorem massNorm_map_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (ξ : ⋀[ℝ]^k E) :
    massNorm (map k e.toLinearMap ξ) = massNorm ξ := by
  refine le_antisymm (massNorm_map_le e ξ) ?_
  have h := massNorm_map_le e.symm (map k e.toLinearMap ξ)
  rwa [LinearIsometryEquiv.toLinearEquiv_symm, map_symm_map] at h
end Isometry
end exteriorPower

namespace ContinuousAlternatingMap
section FormNorms
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- The Euclidean norm of a continuous alternating $k$-form `α : E [⋀^Fin k]→L[ℝ] ℝ`. -/
def euclidNorm (α : E [⋀^Fin k]→L[ℝ] ℝ) : ℝ := ‖(TauCeti.alternatingFormEquiv E k).symm α‖

/-- Unfolding equation for `ContinuousAlternatingMap.euclidNorm`. -/
theorem euclidNorm_def (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    α.euclidNorm = ‖(TauCeti.alternatingFormEquiv E k).symm α‖ := by rfl

/-- The squared Euclidean norm of a form equals `TauCeti.alternatingFormInner E k α α`. -/
theorem euclidNorm_sq_eq_alternatingFormInner (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    α.euclidNorm ^ 2 = TauCeti.alternatingFormInner E k α α := by
  rw [euclidNorm_def, TauCeti.alternatingFormInner_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `ContinuousAlternatingMap.euclidNorm`. -/
theorem euclidNorm_nonneg (α : E [⋀^Fin k]→L[ℝ] ℝ) : 0 ≤ α.euclidNorm := norm_nonneg _

@[simp, grind =] theorem euclidNorm_zero : (0 : E [⋀^Fin k]→L[ℝ] ℝ).euclidNorm = 0 := by
  rw [euclidNorm_def, LinearEquiv.map_zero, norm_zero]

@[simp, grind =] theorem euclidNorm_neg (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    (-α).euclidNorm = α.euclidNorm := by rw [euclidNorm_def, map_neg, norm_neg, euclidNorm_def]

@[simp, grind =] theorem euclidNorm_smul (c : ℝ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    (c • α).euclidNorm = |c| * α.euclidNorm := by
  rw [euclidNorm_def, map_smul, norm_smul, Real.norm_eq_abs, euclidNorm_def]

/-- Triangle inequality for `ContinuousAlternatingMap.euclidNorm`. -/
theorem euclidNorm_add_le (α β : E [⋀^Fin k]→L[ℝ] ℝ) :
    (α + β).euclidNorm ≤ α.euclidNorm + β.euclidNorm := by
  rw [euclidNorm_def, euclidNorm_def, euclidNorm_def, map_add]; exact norm_add_le _ _

@[simp, grind =] theorem euclidNorm_eq_zero_iff {α : E [⋀^Fin k]→L[ℝ] ℝ} :
    α.euclidNorm = 0 ↔ α = 0 := by rw [euclidNorm_def, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

@[simp] theorem euclidNorm_alternatingFormEquiv (ξ : ⋀[ℝ]^k E) :
    (TauCeti.alternatingFormEquiv E k ξ).euclidNorm = ‖ξ‖ := by
  rw [euclidNorm_def, LinearEquiv.symm_apply_apply]

/-- Continuity of `ContinuousAlternatingMap.euclidNorm`. -/
@[fun_prop] theorem continuous_euclidNorm : Continuous (euclidNorm : (E [⋀^Fin k]→L[ℝ] ℝ) → ℝ) :=
  continuous_norm.comp
    (TauCeti.alternatingFormEquiv E k).symm.toLinearMap.continuous_of_finiteDimensional

/-- The mass norm of a continuous alternating $k$-form `α : E [⋀^Fin k]→L[ℝ] ℝ`. -/
def massNorm (α : E [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  exteriorPower.massNorm ((TauCeti.alternatingFormEquiv E k).symm α)

/-- Unfolding equation for `ContinuousAlternatingMap.massNorm`. -/
theorem massNorm_def (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    α.massNorm = exteriorPower.massNorm ((TauCeti.alternatingFormEquiv E k).symm α) := by rfl

/-- Nonnegativity of `ContinuousAlternatingMap.massNorm`. -/
theorem massNorm_nonneg (α : E [⋀^Fin k]→L[ℝ] ℝ) : 0 ≤ α.massNorm := exteriorPower.massNorm_nonneg _

@[simp, grind =] theorem massNorm_zero : (0 : E [⋀^Fin k]→L[ℝ] ℝ).massNorm = 0 := by
  rw [massNorm_def, LinearEquiv.map_zero, exteriorPower.massNorm_zero]

@[simp, grind =] theorem massNorm_neg (α : E [⋀^Fin k]→L[ℝ] ℝ) : (-α).massNorm = α.massNorm := by
  rw [massNorm_def, map_neg, exteriorPower.massNorm_neg, massNorm_def]

@[simp, grind =] theorem massNorm_smul (c : ℝ) (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    (c • α).massNorm = |c| * α.massNorm := by
  rw [massNorm_def, map_smul, exteriorPower.massNorm_smul, massNorm_def]

/-- Triangle inequality for `ContinuousAlternatingMap.massNorm`. -/
theorem massNorm_add_le (α β : E [⋀^Fin k]→L[ℝ] ℝ) :
    (α + β).massNorm ≤ α.massNorm + β.massNorm := by
  rw [massNorm_def, massNorm_def, massNorm_def, map_add]; exact exteriorPower.massNorm_add_le _ _

@[simp, grind =] theorem massNorm_eq_zero_iff {α : E [⋀^Fin k]→L[ℝ] ℝ} :
    α.massNorm = 0 ↔ α = 0 := by
  rw [massNorm_def, exteriorPower.massNorm_eq_zero_iff, LinearEquiv.map_eq_zero_iff]

@[simp] theorem massNorm_alternatingFormEquiv (ξ : ⋀[ℝ]^k E) :
    (TauCeti.alternatingFormEquiv E k ξ).massNorm = exteriorPower.massNorm ξ := by
  rw [massNorm_def, LinearEquiv.symm_apply_apply]

/-- Continuity of `ContinuousAlternatingMap.massNorm`. -/
@[fun_prop] theorem continuous_massNorm : Continuous (massNorm : (E [⋀^Fin k]→L[ℝ] ℝ) → ℝ) :=
  exteriorPower.continuous_massNorm.comp
    (TauCeti.alternatingFormEquiv E k).symm.toLinearMap.continuous_of_finiteDimensional

/-- The operator norm (comass) of an alternating form is bounded above by its Euclidean norm. -/
theorem opNorm_le_euclidNorm (α : E [⋀^Fin k]→L[ℝ] ℝ) : ‖α‖ ≤ α.euclidNorm := by
  obtain ⟨ξ, rfl⟩ := (TauCeti.alternatingFormEquiv E k).surjective α
  rw [euclidNorm_alternatingFormEquiv]; exact exteriorPower.comassNorm_le_norm ξ

/-- The Euclidean norm of an alternating form is bounded above by its mass norm. -/
theorem euclidNorm_le_massNorm (α : E [⋀^Fin k]→L[ℝ] ℝ) : α.euclidNorm ≤ α.massNorm :=
  exteriorPower.norm_le_massNorm ((TauCeti.alternatingFormEquiv E k).symm α)
end FormNorms

section FormIsometry
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {k : ℕ}
/-- Precomposition with a linear isometric equivalence preserves the Euclidean norm of forms. -/
@[simp] theorem euclidNorm_comp_linearIsometryEquiv (α : F [⋀^Fin k]→L[ℝ] ℝ) (e : E ≃ₗᵢ[ℝ] F) :
    (α.compContinuousLinearMap (e : E →L[ℝ] F)).euclidNorm = α.euclidNorm := by
  rw [euclidNorm_def, euclidNorm_def, exteriorPower.alternatingFormEquiv_symm_comp_lie,
    norm_eq_sqrt_real_inner, exteriorPower.inner_map_lie e.symm, ← norm_eq_sqrt_real_inner]

/-- Precomposition with a linear isometric equivalence preserves the mass norm of forms. -/
@[simp] theorem massNorm_comp_linearIsometryEquiv (α : F [⋀^Fin k]→L[ℝ] ℝ) (e : E ≃ₗᵢ[ℝ] F) :
    (α.compContinuousLinearMap (e : E →L[ℝ] F)).massNorm = α.massNorm := by
  rw [massNorm_def, massNorm_def, exteriorPower.alternatingFormEquiv_symm_comp_lie,
    exteriorPower.massNorm_map_linearIsometryEquiv]
end FormIsometry
end ContinuousAlternatingMap

namespace exteriorPower
section ConvexHullAndGauge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
/-- For `k ≤ finrank ℝ E`, `convexHull ℝ (orientedGrassmannian E k)` equals the unit mass ball. -/
theorem convexHull_orientedGrassmannian_eq_massBall (hk : k ≤ Module.finrank ℝ E) :
    convexHull ℝ (orientedGrassmannian E k) = {ξ : ⋀[ℝ]^k E | massNorm ξ ≤ 1} := by
  refine subset_antisymm (convexHull_min (fun ξ hξ ↦ ?_) fun ξ hξ η hη a b ha hb hab ↦ ?_) ?_
  · rw [Set.mem_ofPred_eq, massNorm_def, norm_formDualEquiv_eq_one_of_mem_orientedGrassmannian hξ]
  · rw [Set.mem_ofPred_eq] at hξ hη ⊢
    calc massNorm (a • ξ + b • η) ≤ massNorm (a • ξ) + massNorm (b • η) := massNorm_add_le _ _
      _ = a * massNorm ξ + b * massNorm η := by
          rw [massNorm_smul, massNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · intro ξ hξ; rw [Set.mem_ofPred_eq] at hξ; by_contra hnot
    obtain ⟨f, u, hfK, hfξ⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (orientedGrassmannian E k))
      isCompact_orientedGrassmannian.convexHull.isClosed hnot
    have hzero : (0 : ⋀[ℝ]^k E) ∈ convexHull ℝ (orientedGrassmannian E k) := by
      obtain ⟨η₀, hη₀⟩ := nonempty_orientedGrassmannian_iff.mpr hk
      rw [show (0 : ⋀[ℝ]^k E) = (2⁻¹ : ℝ) • η₀ + (2⁻¹ : ℝ) • (-η₀) by
        rw [← smul_add, add_neg_cancel, smul_zero]]
      exact (convex_convexHull ℝ (orientedGrassmannian E k)) (subset_convexHull ℝ _ hη₀)
        (subset_convexHull ℝ _ (neg_mem_orientedGrassmannian_iff.mpr hη₀))
        (by norm_num) (by norm_num) (by norm_num)
    have hu_pos : 0 < u := by simpa only [map_zero] using hfK 0 hzero
    let ω₀ : E [⋀^Fin k]→L[ℝ] ℝ :=
      (continuousAlternatingMapLinearEquiv ℝ E k ℝ).symm f.toLinearMap
    have hpair (ζ : ⋀[ℝ]^k E) : formDualEquiv ℝ E k ζ ω₀ = f ζ := by
      rw [formDualEquiv_apply, LinearEquiv.apply_symm_apply]; rfl
    have hω₀_le : ‖ω₀‖ ≤ u := by
      refine (ContinuousAlternatingMap.opNorm_le_iff_le_mul_norm_ιMulti hu_pos.le).mpr fun v ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hv0 : ιMulti ℝ k v = 0
      · rw [← formDualEquiv_ιMulti_apply, hv0, map_zero, zero_apply, abs_zero, norm_zero, mul_zero]
      · have hr_pos : 0 < ‖ιMulti ℝ k v‖ := norm_pos_iff.mpr hv0
        let η : ⋀[ℝ]^k E := ‖ιMulti ℝ k v‖⁻¹ • ιMulti ℝ k v
        have hη : η ∈ orientedGrassmannian E k := (mem_orientedGrassmannian_iff η).mpr
          ⟨(isSimple_ιMulti v).smul _, by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
              inv_mul_cancel₀ hr_pos.ne']⟩
        have hf_neg : -f η < u := by
          simpa only [map_neg] using
            hfK (-η) (subset_convexHull ℝ _ (neg_mem_orientedGrassmannian_iff.mpr hη))
        have habs : |f η| < u := abs_lt.mpr ⟨by linarith, hfK η (subset_convexHull ℝ _ hη)⟩
        rw [show f η = ‖ιMulti ℝ k v‖⁻¹ * ω₀ v by
          rw [← hpair, map_smul, smul_apply, smul_eq_mul, formDualEquiv_ιMulti_apply],
          abs_mul, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_lt_iff₀ hr_pos] at habs
        exact habs.le.trans_eq (mul_comm _ _)
    exact lt_irrefl u (calc u < f ξ := hfξ
      _ = formDualEquiv ℝ E k ξ ω₀ := (hpair ξ).symm
      _ ≤ |formDualEquiv ℝ E k ξ ω₀| := le_abs_self _
      _ ≤ massNorm ξ * ‖ω₀‖ := by
          rw [massNorm_def, ← Real.norm_eq_abs]; exact (formDualEquiv ℝ E k ξ).le_opNorm ω₀
      _ ≤ u := by simpa only [one_mul] using mul_le_mul hξ hω₀_le (norm_nonneg _) zero_le_one)

private lemma mem_smul_massBall_iff {c : ℝ} (hc : 0 ≤ c) (ξ : ⋀[ℝ]^k E) :
    ξ ∈ c • {ζ : ⋀[ℝ]^k E | massNorm ζ ≤ 1} ↔ massNorm ξ ≤ c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨by rintro ⟨ζ, -, rfl⟩; simp, fun hle ↦ ⟨0,
      by rw [Set.mem_ofPred_eq, massNorm_zero]; exact zero_le_one,
      by simp [massNorm_eq_zero_iff.mp (le_antisymm hle (massNorm_nonneg ξ))]⟩⟩
  · refine ⟨fun ⟨ζ, hζ, hζeq⟩ ↦ ?_, fun hle ↦ ⟨c⁻¹ • ξ, ?_, smul_inv_smul₀ hc_pos.ne' ξ⟩⟩
    · subst hζeq; rw [Set.mem_ofPred_eq] at hζ
      rw [massNorm_smul, abs_of_pos hc_pos]; exact mul_le_of_le_one_right hc_pos.le hζ
    · rwa [Set.mem_ofPred_eq, massNorm_smul, abs_of_pos (inv_pos.mpr hc_pos),
        inv_mul_le_one₀ hc_pos]

/-- Infimum characterization of `massNorm ξ` via `c • convexHull ℝ (orientedGrassmannian E k)`. -/
theorem massNorm_eq_sInf_convexHull (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    massNorm ξ = sInf {c : ℝ | 0 ≤ c ∧ ξ ∈ c • convexHull ℝ (orientedGrassmannian E k)} := by
  rw [convexHull_orientedGrassmannian_eq_massBall hk,
    show {c : ℝ | 0 ≤ c ∧ ξ ∈ c • {ζ : ⋀[ℝ]^k E | massNorm ζ ≤ 1}} = Set.Ici (massNorm ξ) by
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      exact ⟨fun ⟨hc, hmem⟩ ↦ (mem_smul_massBall_iff hc ξ).mp hmem, fun hle ↦
        ⟨(massNorm_nonneg ξ).trans hle,
          (mem_smul_massBall_iff ((massNorm_nonneg ξ).trans hle) ξ).mpr hle⟩⟩, csInf_Ici]

/-- Positive-scale infimum characterization of `massNorm ξ` for `ξ ≠ 0` and `k ≤ finrank ℝ E`. -/
theorem massNorm_eq_sInf_inv_smul_convexHull (hk : k ≤ Module.finrank ℝ E) {ξ : ⋀[ℝ]^k E}
    (hξ : ξ ≠ 0) :
    massNorm ξ = sInf {c : ℝ | 0 < c ∧ c⁻¹ • ξ ∈ convexHull ℝ (orientedGrassmannian E k)} := by
  rw [convexHull_orientedGrassmannian_eq_massBall hk]
  have hm_pos : 0 < massNorm ξ :=
    lt_of_le_of_ne (massNorm_nonneg ξ) (fun h ↦ hξ (massNorm_eq_zero_iff.mp h.symm))
  rw [show {c : ℝ | 0 < c ∧ c⁻¹ • ξ ∈ {ζ : ⋀[ℝ]^k E | massNorm ζ ≤ 1}} = Set.Ici (massNorm ξ) by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hc, hmem⟩ ↦ ?_, fun hle ↦ ⟨hm_pos.trans_le hle, ?_⟩⟩
    · rwa [massNorm_smul, abs_of_pos (inv_pos.mpr hc), inv_mul_le_one₀ hc] at hmem
    · rwa [massNorm_smul, abs_of_pos (inv_pos.mpr (hm_pos.trans_le hle)),
        inv_mul_le_one₀ (hm_pos.trans_le hle)], csInf_Ici]

/-- The Minkowski `gauge` of `convexHull ℝ (orientedGrassmannian E k)` equals `massNorm`. -/
theorem gauge_convexHull_orientedGrassmannian (hk : k ≤ Module.finrank ℝ E) (ξ : ⋀[ℝ]^k E) :
    gauge (convexHull ℝ (orientedGrassmannian E k)) ξ = massNorm ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [gauge_zero]
  · rw [gauge_def', massNorm_eq_sInf_inv_smul_convexHull hk hξ]; rfl
end ConvexHullAndGauge
section DecompositionAndSimplicity
private lemma opNorm_le_of_forall_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ w : Fin k → E, (∀ i, ‖w i‖ ≤ 1) → |α w| ≤ M) : ‖α‖ ≤ M := by
  refine α.opNorm_le_bound hM fun u ↦ ?_; rw [Real.norm_eq_abs]
  by_cases hu : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := hu; rw [α.map_coord_zero i hi, abs_zero]; positivity
  · push Not at hu; let w : Fin k → E := fun i ↦ ‖u i‖⁻¹ • u i
    have hw : ∀ i, ‖w i‖ ≤ 1 := fun i ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu i))]
    have hwu : α u = (∏ i, ‖u i‖) * α w := by
      conv_lhs => rw [show u = fun i ↦ ‖u i‖ • w i from funext fun i ↦ by
        simp [w, smul_inv_smul₀ (norm_ne_zero_iff.mpr (hu i))]]
      exact α.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ _ _
    rw [hwu, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax w hw) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
/-- Every `ξ : ⋀[ℝ]^k E` is a sum of simple $k$-vectors whose Hilbert norms sum to `massNorm ξ`. -/
theorem exists_eq_sum_isSimple_massNorm_eq (ξ : ⋀[ℝ]^k E) :
    ∃ (l : ℕ) (b : Fin l → ⋀[ℝ]^k E),
      (∀ i, IsSimple (b i)) ∧ ξ = ∑ i, b i ∧ massNorm ξ = ∑ i, ‖b i‖ := by
  by_cases hξ : ξ = 0
  · subst hξ; exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp, by simp⟩
  · have hk : k ≤ Module.finrank ℝ E := by
      by_contra! hlt; exact hξ (eq_zero_of_finrank_lt k hlt ξ)
    let r : ℝ := massNorm ξ
    have hr_pos : 0 < r :=
      lt_of_le_of_ne (massNorm_nonneg ξ) (fun h ↦ hξ (massNorm_eq_zero_iff.mp h.symm))
    have hmem : r⁻¹ • ξ ∈ convexHull ℝ (orientedGrassmannian E k) := by
      rw [convexHull_orientedGrassmannian_eq_massBall hk, Set.mem_ofPred_eq, massNorm_smul,
        abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨ι, _, z, w, hz, -, hw_pos, hw_sum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hmem
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let b : Fin (Fintype.card ι) → ⋀[ℝ]^k E := fun i ↦ (r * w (e i)) • z (e i)
    refine ⟨Fintype.card ι, b, fun i ↦ ((mem_orientedGrassmannian_iff _).mp
      (hz (Set.mem_range_self (e i)))).1.smul _, ?_, ?_⟩
    · have hsum_z : ∑ i, w (e i) • z (e i) = r⁻¹ • ξ :=
        (Fintype.sum_equiv e _ (fun j ↦ w j • z j) (fun _ ↦ rfl)).trans hcomb
      rw [← smul_inv_smul₀ hr_pos.ne' ξ, ← hsum_z, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    · have hsum_w : ∑ i, w (e i) = 1 := (Fintype.sum_equiv e _ w (fun _ ↦ rfl)).trans hw_sum
      calc massNorm ξ = ∑ i, (r * w (e i)) := by rw [← Finset.mul_sum, hsum_w, mul_one]
        _ = ∑ i, ‖b i‖ := Finset.sum_congr rfl fun i _ ↦ by
            have hze := (mem_orientedGrassmannian_iff _).mp (hz (Set.mem_range_self (e i)))
            rw [norm_smul, Real.norm_of_nonneg (mul_pos hr_pos (hw_pos (e i))).le, hze.2, mul_one]

/-- Any finite decomposition of `ξ` into simple $k$-vectors satisfies `massNorm ξ ≤ ∑ i, ‖c i‖`. -/
theorem massNorm_le_sum_norm_of_isSimple {m : ℕ} {c : Fin m → ⋀[ℝ]^k E}
    (hc : ∀ i, IsSimple (c i)) {ξ : ⋀[ℝ]^k E} (hξ : ξ = ∑ i, c i) : massNorm ξ ≤ ∑ i, ‖c i‖ := by
  rw [hξ]; exact (massNorm_sum_le Finset.univ c).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ massNorm_of_isSimple (hc i))

/-- On a simple $k$-vector, the comass norm agrees with the Hilbert norm. -/
theorem comassNorm_of_isSimple {ξ : ⋀[ℝ]^k E} (h : IsSimple ξ) : comassNorm ξ = ‖ξ‖ := by
  refine le_antisymm (comassNorm_le_norm ξ) ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rcases h with ⟨c, v, rfl⟩
    have hv : LinearIndependent ℝ v := (ιMulti_ne_zero_iff v).mp fun h0 ↦ hξ (by rw [h0, smul_zero])
    let W := Submodule.span ℝ (Set.range v)
    let b : OrthonormalBasis (Fin k) ℝ W := (stdOrthonormalBasis ℝ W).reindex
      (finCongr (by rw [finrank_span_eq_card hv, Fintype.card_fin]))
    let u : Fin k → E := fun i ↦ W.subtype (b i)
    have hu_ortho : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have hv_eq : ιMulti ℝ k v = b.toBasis.det
        (fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩) • ιMulti ℝ k u := by
      rw [show ιMulti ℝ k v = map k W.subtype
          (ιMulti ℝ k fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩) by
            rw [map_apply_ιMulti]; rfl,
        b.toBasis.exteriorPower_ιMulti_eq_det_smul, OrthonormalBasis.coe_toBasis, map_smul,
        map_apply_ιMulti]; rfl
    have hu_norm : ‖ιMulti ℝ k u‖ = 1 := by
      nlinarith [norm_nonneg (ιMulti ℝ k u), show ‖ιMulti ℝ k u‖ ^ 2 = 1 by
        rw [norm_ιMulti_sq, Matrix.gram_eq_one_iff_orthonormal.mpr hu_ortho, Matrix.det_one]]
    have hle := (TauCeti.alternatingFormEquiv E k (ιMulti ℝ k u)).le_opNorm u
    rw [TauCeti.alternatingFormEquiv_apply, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      norm_one] at hle
    rw [hv_eq, smul_smul, comassNorm_smul, norm_smul, hu_norm, mul_one]
    exact le_mul_of_one_le_right (abs_nonneg _) (by simpa [hu_ortho.1, comassNorm_def] using hle)

private lemma exists_norm_le_one_apply_eq_opNorm (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ v : Fin k → E, (∀ i, ‖v i‖ ≤ 1) ∧ |α v| = ‖α‖ := by
  let S : Set (Fin k → E) := Set.univ.pi fun _ ↦ Metric.closedBall 0 1
  obtain ⟨v, hvS, hvMax⟩ := (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0, fun i _ ↦ Metric.mem_closedBall_self zero_le_one⟩
    (continuous_abs.comp α.coe_continuous).continuousOn
  have hv_le : ∀ i, ‖v i‖ ≤ 1 := fun i ↦ by simpa [S, dist_zero_right] using hvS i (Set.mem_univ i)
  refine ⟨v, hv_le, le_antisymm ?_ (opNorm_le_of_forall_norm_le_one α (abs_nonneg (α v)) fun w hw ↦
    hvMax (fun i _ ↦ by simpa [S, dist_zero_right] using hw i))⟩
  calc |α v| = ‖α v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖α‖ * ∏ i, ‖v i‖ := α.le_opNorm v
    _ ≤ ‖α‖ := mul_le_of_le_one_right (norm_nonneg α)
        (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hv_le i)

/-- **Simplicity–norm equivalence**: `IsSimple ξ`, `‖ξ‖ = massNorm ξ`, and `comassNorm ξ = ‖ξ‖`. -/
theorem isSimple_tfae (ξ : ⋀[ℝ]^k E) :
    List.TFAE [IsSimple ξ, ‖ξ‖ = massNorm ξ, comassNorm ξ = ‖ξ‖] := by
  tfae_have 1 → 2 := fun h ↦ (massNorm_of_isSimple h).symm
  tfae_have 2 → 1 := fun hnorm ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; exact isSimple_zero
    · obtain ⟨l, b, hb_simp, hξ_sum, hmass_sum⟩ := exists_eq_sum_isSimple_massNorm_eq ξ
      obtain ⟨j, hj⟩ : ∃ j : Fin l, b j ≠ 0 := by
        by_contra! hall; exact hξ (hξ_sum.trans (Finset.sum_eq_zero fun i _ ↦ hall i))
      have hdiff_sum : ∑ i : Fin l, (‖ξ‖ * ‖b i‖ - ⟪ξ, b i⟫) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, ← hξ_sum, ← hmass_sum,
          ← hnorm, real_inner_self_eq_norm_sq, sq, sub_self]
      have hj_eq : ⟪ξ, b j⟫ = ‖ξ‖ * ‖b j‖ := by
        linarith [(Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sub_nonneg.mpr (real_inner_le_norm ξ (b i))).mp hdiff_sum j (Finset.mem_univ j)]
      have hbj_pos : 0 < ‖b j‖ := norm_pos_iff.mpr hj
      have hsq0 : ‖ξ - (‖ξ‖ / ‖b j‖) • b j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity), hj_eq]; field_simp [hbj_pos.ne']; ring
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))]; exact (hb_simp j).smul _
  tfae_have 1 → 3 := fun h ↦ comassNorm_of_isSimple h
  tfae_have 3 → 1 := fun hcomass ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; exact isSimple_zero
    · obtain ⟨v, hv_le, hv_eq⟩ :=
        exists_norm_le_one_apply_eq_opNorm (TauCeti.alternatingFormEquiv E k ξ)
      rw [TauCeti.alternatingFormEquiv_apply, ← comassNorm_def, hcomass] at hv_eq
      have hι_norm : ‖ιMulti ℝ k v‖ = 1 := le_antisymm ((norm_ιMulti_le_prod_norm v).trans
        (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hv_le i))
        (le_of_mul_le_mul_left (by
          simpa only [mul_one] using hv_eq.symm.le.trans (abs_real_inner_le_norm _ _))
          (norm_pos_iff.mpr hξ))
      have hsq0 : ‖ξ - ⟪ξ, ιMulti ℝ k v⟫ • ιMulti ℝ k v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hι_norm, mul_one,
          Real.norm_eq_abs, sq_abs]; nlinarith [show ⟪ξ, ιMulti ℝ k v⟫ ^ 2 = ‖ξ‖ ^ 2 by
            rw [← sq_abs, hv_eq]]
      rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))]
      exact (isSimple_ιMulti v).smul _
  tfae_finish

/-- **Dual characterization of the comass norm**: `comassNorm ξ` is the supremum of `⟪ξ, w⟫` over
the closed unit mass ball `{w : ⋀[ℝ]^k E | massNorm w ≤ 1}`, for all `k : ℕ`. -/
theorem comassNorm_eq_sSup_inner_massBall (ξ : ⋀[ℝ]^k E) :
    comassNorm ξ = sSup ((fun w : ⋀[ℝ]^k E ↦ ⟪ξ, w⟫) '' {w : ⋀[ℝ]^k E | massNorm w ≤ 1}) := by
  let S : Set ℝ := (fun w : ⋀[ℝ]^k E ↦ ⟪ξ, w⟫) '' {w : ⋀[ℝ]^k E | massNorm w ≤ 1}
  have hub : ∀ x ∈ S, x ≤ comassNorm ξ := by
    rintro _ ⟨w, hw, rfl⟩; rw [Set.mem_ofPred_eq] at hw
    calc ⟪ξ, w⟫ = formDualEquiv ℝ E k w (TauCeti.alternatingFormEquiv E k ξ) :=
          (formDualEquiv_alternatingFormEquiv w ξ).symm
      _ ≤ ‖formDualEquiv ℝ E k w‖ * ‖TauCeti.alternatingFormEquiv E k ξ‖ :=
          (Real.le_norm_self _).trans ((formDualEquiv ℝ E k w).le_opNorm _)
      _ = massNorm w * comassNorm ξ := by rw [← massNorm_def, ← comassNorm_def]
      _ ≤ comassNorm ξ := mul_le_of_le_one_left (comassNorm_nonneg ξ) hw
  have hbdd : BddAbove S := ⟨comassNorm ξ, hub⟩
  refine le_antisymm ?_ (csSup_le ⟨0, 0, by simp, inner_zero_right ξ⟩ hub)
  obtain ⟨v, hv_le, hv_eq⟩ :=
    exists_norm_le_one_apply_eq_opNorm (TauCeti.alternatingFormEquiv E k ξ)
  rw [TauCeti.alternatingFormEquiv_apply, ← comassNorm_def] at hv_eq
  let η : ⋀[ℝ]^k E := ιMulti ℝ k v
  have hη_mass : massNorm η ≤ 1 := (massNorm_ιMulti v).trans_le ((norm_ιMulti_le_prod_norm v).trans
    (Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hv_le i))
  rcases le_total 0 ⟪ξ, η⟫ with hpos | hneg
  · rw [← hv_eq, abs_of_nonneg hpos]; exact le_csSup hbdd ⟨η, hη_mass, rfl⟩
  · rw [← hv_eq, abs_of_nonpos hneg]
    exact le_csSup hbdd ⟨-η, by rw [Set.mem_ofPred_eq, massNorm_neg]; exact hη_mass,
      inner_neg_right ξ η⟩
end DecompositionAndSimplicity
section Witnesses
/-- Positive witness: on `e₀ ∧ e₁` in `ℝ⁴`, comass, Hilbert, and mass norms all equal `1`. -/
theorem norms_euclideanSingle_four :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := ιMulti ℝ 2 ![e 0, e 1]
    comassNorm ξ = 1 ∧ ‖ξ‖ = 1 ∧ massNorm ξ = 1 := by
  have hmem := (mem_orientedGrassmannian_iff _).mp euclideanSingle_mem_orientedGrassmannian_four
  exact ⟨(comassNorm_of_isSimple hmem.1).trans hmem.2, hmem.2,
    (massNorm_of_isSimple hmem.1).trans hmem.2⟩

/-- Sharpness witness: on `ξ = e₀ ∧ e₁ + e₂ ∧ e₃` in `⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))`,
`comassNorm ξ = 1 < ‖ξ‖ = √2 < massNorm ξ = 2`, and `ξ` is not simple. -/
theorem strict_norms_sum_euclideanSingle_four :
    let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
      ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]
    comassNorm ξ = 1 ∧ ‖ξ‖ = √2 ∧ massNorm ξ = 2 ∧
      comassNorm ξ < ‖ξ‖ ∧ ‖ξ‖ < massNorm ξ ∧ ¬ IsSimple ξ := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let ξ : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]
  have hb (i : Fin 4) : b i = e i := by ext j; simp [b, e, EuclideanSpace.basisFun_apply]
  have hmass : massNorm ξ = 2 := by
    simpa [ξ, massNorm_def, hb] using b.norm_formDualEquiv_ιMulti_add_ιMulti_finFour
  have hnorm : ‖ξ‖ = √2 := by simpa [ξ, hb] using b.norm_ιMulti_add_ιMulti_finFour
  let α := TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 4)) 2 ξ
  have hcomass : comassNorm ξ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [comassNorm_def]
      refine α.opNorm_le_bound zero_le_one fun v ↦ ?_
      let Ju : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![-(v 0 1), v 0 0, -(v 0 3), v 0 2]
      have hJu_norm : ‖Ju‖ = ‖v 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
          Fin.sum_univ_four]; simp [Ju, Real.norm_eq_abs, sq_abs]; ring)
      have heval : α v = ⟪Ju, v 1⟫ := by
        dsimp only [α]
        rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl,
          TauCeti.alternatingFormEquiv_apply, inner_add_left, inner_ιMulti_two, inner_ιMulti_two]
        simp only [e, EuclideanSpace.inner_single_left, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Ju, dotProduct, Fin.sum_univ_four]; ring
      rw [heval, Real.norm_eq_abs, Fin.prod_univ_two, one_mul, ← hJu_norm]
      exact abs_real_inner_le_norm Ju (v 1)
    · have hle := α.le_opNorm ![e 0, e 1]
      have heval : α ![e 0, e 1] = 1 := by
        dsimp only [α]
        rw [TauCeti.alternatingFormEquiv_apply, inner_add_left, inner_ιMulti_two, inner_ιMulti_two]
        simp [e, EuclideanSpace.inner_single_left]
      rw [heval, norm_one] at hle; simpa [α, comassNorm_def, e, Fin.prod_univ_two] using hle
  have h1_lt : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_lt : √2 < 2 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hcomass, hnorm, hmass, by linarith, by linarith, not_isSimple_sum_euclideanSingle_four⟩
end Witnesses
end exteriorPower
