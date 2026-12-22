module

public import TauCeti.Analysis.Holder.LowOrder
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction
import TauCeti.Analysis.PDE.Parabolic.Holder.Schauder

/-!
# Global Forward Variable-Coefficient Parabolic Schauder Estimates

This module proves the global variable-coefficient forward parabolic Schauder a priori estimates on
arbitrary closed Euclidean space-time slabs `ℝⁿ × [t₀, t₁]` (`EuclideanSpace ℝ ι`, `0 < α < 1`,
`t₀ < t₁`) in `TauCeti.ParabolicC2HolderSpace`:

1. **Uncoerced global Schauder estimate** (`exists_norm_le_euclideanParabolicOperatorL_add_valueL`
   and its max-norm `C2HolderSpace` trace companion `_c2`): transports
   `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add` from
   `[0, t₁ - t₀]` to an arbitrary slab `[t₀, t₁]` via two involutive time reversals, bounding `‖u‖`
   by `C * (‖P u‖ + ‖spatialTraceL ⟨t₀, _⟩ u‖ + ‖valueL u‖)` uniformly over the
   `(lam, Lam, M_coeff, T_max)` operator class.
2. **Forward Cauchy Schauder estimate**
   (`exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`, `_c2`, and the single-operator
   specialization `exists_norm_le_of_euclideanParabolicOperatorL`): transports
   `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL` to arbitrary slabs
   `[t₀, t₁]` (eliminating `‖valueL u‖`), and supplies the reusable fixed-coefficient bound helper
   `coeff_bounds_of_fixed`.

## Main declarations

* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_valueL`: uniform
  global variable-coefficient uncoerced parabolic Schauder estimate with `‖valueL u‖` remainder.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_add_valueL_c2`:
  `C2HolderSpace` initial-trace companion to the uncoerced estimate.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`:
  uniform global variable-coefficient forward Cauchy Schauder estimate eliminating `‖valueL u‖`.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL_c2`:
  `C2HolderSpace` initial-trace companion to the forward Cauchy estimate.
* `TauCeti.ParabolicC2HolderSpace.coeff_bounds_of_fixed`: derives uniform Hölder norm and upper
  ellipticity bounds `M_coeff`, `Lam` from a fixed tuple of Euclidean Hölder coefficients.
* `TauCeti.ParabolicC2HolderSpace.exists_norm_le_of_euclideanParabolicOperatorL`: single-operator
  forward Cauchy Schauder estimate with automatic upper ellipticity, coefficient, and horizon
  bounds.
-/

public section

noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Metric Set ParabolicSpaceTime
open scoped NNReal BoundedContinuousFunction

section ForwardSchauder

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_shift_to_zero_slab {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα1 : α ≤ 1)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    let T : ℝ≥0 := (t₁ - t₀).toNNReal
    ∃ (hT : (0 : ℝ) < T)
      (a' : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (b' : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (c' : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT),
      (∀ p, ∃ q, ∀ i j, a' i j p = a i j q) ∧
      (∀ i j, ‖a' i j‖ = ‖a i j‖) ∧
      (∀ i, ‖b' i‖ = ‖b i‖) ∧
      ‖c'‖ = ‖c‖ ∧
      ‖w‖ = ‖u‖ ∧
      ‖euclideanParabolicOperatorL hα1 a' b' c' w‖ =
        ‖euclideanParabolicOperatorL hα1 a b c u‖ ∧
      spatialTraceL ⟨0, left_mem_Icc.2 hT.le⟩ w =
        spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u ∧
      ‖valueL w‖ ≤ ‖valueL u‖ := by
  intro T
  have hT_coe : (T : ℝ) = t₁ - t₀ := Real.coe_toNNReal _ (sub_nonneg.2 ht.le)
  have hT_pos : (0 : ℝ) < T := by rw [hT_coe]; linarith
  have ha₁ : -t₁ = 0 - t₁ := by ring
  have hb₁ : -t₀ = 0 - t₀ := by ring
  have ha₂ : (0 : ℝ) = (T : ℝ) - t₁ - -t₀ := by rw [hT_coe]; ring
  have hb₂ : (T : ℝ) = (T : ℝ) - t₁ - -t₁ := by ring
  let shiftH (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
      HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ :=
    HolderSpace.slabTimeReverseLIE ((T : ℝ) - t₁) ha₂ hb₂
      (HolderSpace.slabTimeReverseLIE 0 ha₁ hb₁ f)
  let w : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT_pos :=
    timeReverseLIE ((T : ℝ) - t₁) ha₂ hb₂ (timeReverseLIE 0 ha₁ hb₁ u)
  refine ⟨hT_pos, fun i j ↦ shiftH (a i j), fun i ↦ shiftH (b i), shiftH c, w,
    fun p ↦ ⟨slabTimeReverse 0 ha₁ hb₁ (slabTimeReverse ((T : ℝ) - t₁) ha₂ hb₂ p),
      fun i j ↦ by simp only [shiftH, HolderSpace.slabTimeReverseLIE_apply]⟩,
    fun i j ↦ by simp only [shiftH, LinearIsometryEquiv.norm_map],
    fun i ↦ by simp only [shiftH, LinearIsometryEquiv.norm_map],
    by simp only [shiftH, LinearIsometryEquiv.norm_map],
    by simp only [w, LinearIsometryEquiv.norm_map], ?_, ?_, ?_⟩
  · have heq : euclideanParabolicOperatorL hα1 (fun i j ↦ shiftH (a i j))
        (fun i ↦ shiftH (b i)) (shiftH c) w =
        shiftH (euclideanParabolicOperatorL hα1 a b c u) := by
      apply HolderSpace.ext
      intro p
      simp only [w, shiftH, euclideanParabolicOperatorL_apply, timeDerivL_timeReverseLIE,
        spatialSecondFDerivL_timeReverseLIE, spatialFDerivL_timeReverseLIE,
        timeReverseLIE_apply, HolderSpace.slabTimeReverseLIE_apply]
      ring
    rw [heq]
    simp only [shiftH, LinearIsometryEquiv.norm_map]
  · ext x
    simp only [w, spatialTraceL_apply, timeReverseLIE_apply, slabTimeReverse_slabMk]
    congr 2
    ext
    simp [hT_coe]
  · refine (BoundedContinuousFunction.norm_le (norm_nonneg (valueL u))).mpr fun p ↦ ?_
    rw [valueL_apply, timeReverseLIE_apply, timeReverseLIE_apply]
    exact (valueL u).norm_coe_le_norm _

/-- **Global variable-coefficient uncoerced parabolic Schauder estimate.** For `0 < α < 1`,
ellipticity bounds `0 < lam` and `Lam`, coefficient Hölder bound `0 ≤ M_coeff`, and maximum
duration `0 ≤ T_max`, there exists `C > 0` depending only on `ι`, `α`, `lam`, `Lam`, `M_coeff`,
and `T_max` such that on every closed slab `ℝⁿ × [t₀, t₁]` (`t₀ < t₁`, `t₁ - t₀ ≤ T_max`), every
uniformly parabolic operator `P u = ∂ₜ u - aⁱʲ ∂ᵢ∂ⱼ u - bⁱ ∂ᵢ u - c u` in the class satisfies
`‖u‖ ≤ C * (‖P u‖ + ‖spatialTraceL ⟨t₀, _⟩ u‖ + ‖valueL u‖)`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_valueL
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) := by
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add (ι := ι) hα hα1 (Lam := Lam) hlam
      M_coeff.toNNReal T_max.toNNReal
  refine ⟨C + 1, by linarith,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u ↦ ?_⟩
  obtain ⟨hT_pos, a', b', c', w, hpt, ha', hb', hc', hw_norm, hP_norm, htr, hval⟩ :=
    exists_shift_to_zero_slab ht hα1.le a b c u
  have hTT₀ : (t₁ - t₀).toNNReal ≤ T_max.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 ht.le),
      Real.coe_toNNReal T_max hT_max]
    exact hT
  have hM_coe : (M_coeff.toNNReal : ℝ) = M_coeff := Real.coe_toNNReal M_coeff hM
  have hest := hC (t₁ - t₀).toNNReal hT_pos hTT₀ a' b' c'
    (fun p ξ ↦ by
      obtain ⟨q, hq⟩ := hpt p
      have hmat : (Matrix.of fun i j ↦ a' i j p) = (Matrix.of fun i j ↦ a i j q) := by
        ext i j; exact hq i j
      rw [hmat]; exact ha_low q ξ)
    (fun p ξ ↦ by
      obtain ⟨q, hq⟩ := hpt p
      have hmat : (Matrix.of fun i j ↦ a' i j p) = (Matrix.of fun i j ↦ a i j q) := by
        ext i j; exact hq i j
      rw [hmat]; exact ha_high q ξ)
    (fun i j ↦ by rw [ha', hM_coe]; exact ha_norm i j)
    (fun i ↦ by rw [hb', hM_coe]; exact hb_norm i)
    (by rw [hc', hM_coe]; exact hc_norm) w
  rw [hw_norm, hP_norm, htr] at hest
  have hsum : 0 ≤ ‖euclideanParabolicOperatorL hα1.le a b c u‖ +
      ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖ := by positivity
  calc ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL w‖) := hest
    _ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) := by gcongr
    _ ≤ (C + 1) * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ + ‖valueL u‖) := by nlinarith

/-- Max-norm `C2HolderSpace` initial-trace companion to
`exists_norm_le_euclideanParabolicOperatorL_add_valueL`: bounds `‖u‖` in terms of
`‖CkHolderSpace.equivC2HolderSpace (spatialTraceL ⟨t₀, _⟩ u)‖`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_add_valueL_c2
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖CkHolderSpace.equivC2HolderSpace (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u)‖ +
            ‖valueL u‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_add_valueL (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨3 * C₀, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n u ↦ ?_⟩
  have hest := hC₀ ht hT a b c ha_low ha_high ha_n hb_n hc_n u
  have htr := CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpace
    (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u)
  nlinarith [norm_nonneg (euclideanParabolicOperatorL hα1.le a b c u), norm_nonneg (valueL u)]

/-- **Global variable-coefficient forward Cauchy Schauder estimate.** Eliminates the lower-order
`‖valueL u‖` term via `TauCeti.ParabolicC2HolderSpace.exists_norm_le_euclideanParabolicOperatorL`
transported to arbitrary closed slabs `[t₀, t₁]`, yielding
`‖u‖ ≤ C_par * (‖P u‖ + ‖spatialTraceL ⟨t₀, _⟩ u‖)` uniformly across the
`(lam, Lam, M_coeff, T_max)` operator class. -/
theorem exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖) := by
  obtain ⟨C, hC_nonneg, hC⟩ :=
    exists_norm_le_euclideanParabolicOperatorL (ι := ι) hα hα1 (Lam := Lam) hlam
      M_coeff.toNNReal T_max.toNNReal
  refine ⟨C + 1, by linarith,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_norm hb_norm hc_norm u ↦ ?_⟩
  obtain ⟨hT_pos, a', b', c', w, hpt, ha', hb', hc', hw_norm, hP_norm, htr, -⟩ :=
    exists_shift_to_zero_slab ht hα1.le a b c u
  have hTT₀ : (t₁ - t₀).toNNReal ≤ T_max.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (sub_nonneg.2 ht.le),
      Real.coe_toNNReal T_max hT_max]
    exact hT
  have hM_coe : (M_coeff.toNNReal : ℝ) = M_coeff := Real.coe_toNNReal M_coeff hM
  have hest := hC (t₁ - t₀).toNNReal hT_pos hTT₀ a' b' c'
    (fun p ξ ↦ by
      obtain ⟨q, hq⟩ := hpt p
      have hmat : (Matrix.of fun i j ↦ a' i j p) = (Matrix.of fun i j ↦ a i j q) := by
        ext i j; exact hq i j
      rw [hmat]; exact ha_low q ξ)
    (fun p ξ ↦ by
      obtain ⟨q, hq⟩ := hpt p
      have hmat : (Matrix.of fun i j ↦ a' i j p) = (Matrix.of fun i j ↦ a i j q) := by
        ext i j; exact hq i j
      rw [hmat]; exact ha_high q ξ)
    (fun i j ↦ by rw [ha', hM_coe]; exact ha_norm i j)
    (fun i ↦ by rw [hb', hM_coe]; exact hb_norm i)
    (by rw [hc', hM_coe]; exact hc_norm) w
  rw [hw_norm, hP_norm, htr] at hest
  have hsum : 0 ≤ ‖euclideanParabolicOperatorL hα1.le a b c u‖ +
      ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖ := by positivity
  nlinarith

/-- Max-norm `C2HolderSpace` initial-trace companion to
`exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate`. -/
theorem exists_norm_le_euclideanParabolicOperatorL_c2
    (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) (Lam : ℝ)
    {M_coeff T_max : ℝ} (hM : 0 ≤ M_coeff) (hT_max : 0 ≤ T_max) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ {t₀ t₁ : ℝ} (ht : t₀ < t₁), t₁ - t₀ ≤ T_max →
      ∀ (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
        (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ),
        (∀ p (ξ : EuclideanSpace ℝ ι),
          lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) →
        (∀ p (ξ : EuclideanSpace ℝ ι),
          (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) →
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
          ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
            ‖CkHolderSpace.equivC2HolderSpace
              (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u)‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate (ι := ι) hα hα1 hlam Lam hM hT_max
  refine ⟨3 * C₀, by positivity,
    fun {t₀ t₁} ht hT a b c ha_low ha_high ha_n hb_n hc_n u ↦ ?_⟩
  have hest := hC₀ ht hT a b c ha_low ha_high ha_n hb_n hc_n u
  have htr := CkHolderSpace.norm_le_three_mul_norm_equivC2HolderSpace
    (spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u)
  nlinarith [norm_nonneg (euclideanParabolicOperatorL hα1.le a b c u)]

/-- Derives a uniform Hölder norm bound `M_coeff ≥ 0` and upper ellipticity constant `Lam` for a
fixed tuple `(a, b, c)` of Euclidean Hölder coefficients on `ℝⁿ × [t₀, t₁]`. -/
lemma coeff_bounds_of_fixed {t₀ t₁ : ℝ}
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    ∃ M_coeff Lam : ℝ, 0 ≤ M_coeff ∧
      (∀ p (ξ : EuclideanSpace ℝ ι),
        (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) ∧
      (∀ i j, ‖a i j‖ ≤ M_coeff) ∧
      (∀ i, ‖b i‖ ≤ M_coeff) ∧
      ‖c‖ ≤ M_coeff := by
  let M_coeff : ℝ := max (∑ i, ∑ j, ‖a i j‖) (max (∑ i, ‖b i‖) ‖c‖)
  have hM : 0 ≤ M_coeff :=
    (norm_nonneg c).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha_norm : ∀ i j, ‖a i j‖ ≤ M_coeff := fun i j ↦ by
    have h1 : ‖a i j‖ ≤ ∑ j', ‖a i j'‖ :=
      Finset.single_le_sum (fun k _ ↦ norm_nonneg (a i k)) (Finset.mem_univ j)
    have h2 : ∑ j', ‖a i j'‖ ≤ ∑ i', ∑ j', ‖a i' j'‖ :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg (a i' k))
        (Finset.mem_univ i)
    exact (h1.trans h2).trans (le_max_left _ _)
  have hb_norm : ∀ i, ‖b i‖ ≤ M_coeff := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (b k)) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hc_norm : ‖c‖ ≤ M_coeff := (le_max_right _ _).trans (le_max_right _ _)
  let Lam : ℝ := (Fintype.card ι : ℝ) ^ 2 * M_coeff
  have ha_high : ∀ p (ξ : EuclideanSpace ℝ ι),
      (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2 := by
    intro p ξ
    let A_p := Matrix.of fun i j ↦ a i j p
    have hsum : ∑ i, ∑ j, |A_p i j| ≤ Lam := by
      calc ∑ i : ι, ∑ j : ι, |A_p i j|
          ≤ ∑ _i : ι, ∑ _j : ι, M_coeff :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              simpa [A_p, Real.norm_eq_abs] using ((a i j).norm_apply_le p).trans (ha_norm i j)
        _ = Lam := by simp only [Lam, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    exact (PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq A_p ξ).trans
      (mul_le_mul_of_nonneg_right
        ((PDE.norm_matrixBilinearForm_le_sum_abs A_p).trans hsum) (sq_nonneg ‖ξ‖))
  exact ⟨M_coeff, Lam, hM, ha_high, ha_norm, hb_norm, hc_norm⟩

/-- **Single-operator global forward Cauchy Schauder estimate.** Given fixed Hölder coefficients
`a, b, c` on `ℝⁿ × [t₀, t₁]` (`t₀ < t₁`) whose principal part satisfies the lower ellipticity
bound `lam * ‖ξ‖ ^ 2 ≤ (a p).toQuadraticForm' ξ` with `0 < lam`, there exists `C_par > 0` such that
`‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ + ‖spatialTraceL ⟨t₀, _⟩ u‖)` for all
`u`. -/
theorem exists_norm_le_of_euclideanParabolicOperatorL
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 0 < α) (hα1 : α < 1)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) :
    ∃ C_par : ℝ, 0 < C_par ∧
      ∀ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht,
        ‖u‖ ≤ C_par * (‖euclideanParabolicOperatorL hα1.le a b c u‖ +
          ‖spatialTraceL ⟨t₀, left_mem_Icc.2 ht.le⟩ u‖) := by
  obtain ⟨M_coeff, Lam, hM, ha_high, ha_norm, hb_norm, hc_norm⟩ := coeff_bounds_of_fixed a b c
  obtain ⟨C_par, hC_pos, hC⟩ := exists_norm_le_euclideanParabolicOperatorL_parabolic_estimate
    (ι := ι) hα hα1 hlam Lam hM (sub_nonneg.2 ht.le)
  exact ⟨C_par, hC_pos, hC ht le_rfl a b c ha_low ha_high ha_norm hb_norm hc_norm⟩

end ForwardSchauder

end TauCeti.ParabolicC2HolderSpace
