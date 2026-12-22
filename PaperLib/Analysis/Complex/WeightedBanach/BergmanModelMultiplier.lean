/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.BergmanMultiplier
public import PaperLib.Analysis.Complex.WeightedBanach.BergmanParseval
public import PaperLib.Analysis.Complex.WeightedBanach.Bergman

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Model Bergman Multiplier Bound for $(1 - z^2)^{-(\beta - \alpha)/2}$

This module establishes the sharp multiplier-norm upper bound for the model multiplier
$g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ from $A_\alpha^2(\mathbb{D})$ into
$A_\beta^2(\mathbb{D})$ (`-1 < α < β`) using Legendre Gamma duplication and Gauss's
hypergeometric summation theorem.

## Main declarations

* `Complex.bergmanModelMultiplierExponent`, `Complex.bergmanModelMultiplierExponent_def`.
* `Complex.isBergmanMultiplier_one_sub_sq_cpow`.
* `Complex.bergmanMultiplierNorm_one_sub_sq_cpow_sq_le`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (_root_.norm_nonneg z) 2]

private lemma ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [normalizedWeightedDiskAreaMeasure_def,
    ae_withDensity_iff (measurable_normalizedWeightedDiskAreaDensity α)]
  exact Eventually.of_forall fun z hz ↦ by
    by_contra hnot; exact hz (normalizedWeightedDiskAreaDensity_of_notMem α hnot)

private lemma measurable_ball_indicator_enorm_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2)) := by
  classical
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) (ball (0 : ℂ) 1) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((continuous_norm.comp_continuousOn hf).pow 2) (Set.mapsTo_univ _ _)
  have heq : (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2) =
      (ball (0 : ℂ) 1).piecewise (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) 0 := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, indicator_of_mem, piecewise_eq_of_mem, enorm_sq_eq_ofReal_norm_sq]
    · simp [hz]
  rw [heq]; exact hc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma one_sub_sq_cpow_differentiableOn (δ : ℝ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ))) (ball (0 : ℂ) 1) := by
  intro z hz
  have hre : 0 < (1 - z ^ 2).re := by
    have hz1 : ‖z ^ 2‖ < 1 := by
      rw [norm_pow]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have := Complex.re_le_norm (z ^ 2); simp only [Complex.sub_re, Complex.one_re]; linarith
  exact (((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.pow 2)).cpow_const
    (Or.inl hre)).differentiableWithinAt

private lemma taylorCoeff_of_hasSum_pow {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : Summable fun n ↦ ‖c n‖ * R ^ n)
    (hf : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) =ᶠ[𝓝 (0 : ℂ)] f) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = c n := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm (by
    simpa [p, FormalMultilinearSeries.ofScalars_norm, show (r : ℝ) = R from rfl] using hc)
  have hp_at : HasFPowerSeriesAt p.sum p 0 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.coe_pos.mpr hR) hrad)).hasFPowerSeriesAt
  have hsum_eq : p.sum = fun z : ℂ ↦ ∑' k : ℕ, c k * z ^ k := by
    ext z; exact tsum_congr fun k ↦ by
      simp [p]; ring
  have hf_at : HasFPowerSeriesAt f p 0 := by rw [hsum_eq] at hp_at; exact hp_at.congr hf
  have h1 := hf_at.analyticAt.hasFPowerSeriesAt
  have heq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n fun _ ↦ (1 : ℂ))
    (h1.eq_formalMultilinearSeries hf_at)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, div_eq_inv_mul] using heq

/-! ### Model Multiplier Upper Bound for $(1 - z^2)^{-(\beta - \alpha)/2}$ -/

section ModelMultiplier

/-- Explicit sharp squared-norm bound for the model multiplier
$g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ from $A_\alpha^2(\mathbb{D})$ into
$A_\beta^2(\mathbb{D})$:
`(1 / 2 ^ (β - α)) * (Γ(β + 2) / Γ(α + 2)) * (Γ(1 + α / 2) / Γ(1 + β / 2)) ^ 2`. -/
def bergmanModelMultiplierExponent (α β : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (β - α)) * (Real.Gamma (β + 2) / Real.Gamma (α + 2)) *
    (Real.Gamma (1 + α / 2) / Real.Gamma (1 + β / 2)) ^ 2

/-- Definitional formula for `Complex.bergmanModelMultiplierExponent`. -/
theorem bergmanModelMultiplierExponent_def (α β : ℝ) :
    bergmanModelMultiplierExponent α β =
      (1 / (2 : ℝ) ^ (β - α)) * (Real.Gamma (β + 2) / Real.Gamma (α + 2)) *
        (Real.Gamma (1 + α / 2) / Real.Gamma (1 + β / 2)) ^ 2 := by
  rw [bergmanModelMultiplierExponent]

private lemma risingCoeff_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    risingCoeff a n = Real.Gamma (a + n) / (Real.Gamma a * (n.factorial : ℝ)) := by
  rw [risingCoeff_def, ← Real.Gamma_add_nat_div ha n]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma even_bergman_prod_eq {η : ℝ} (hη : -1 < η) (n : ℕ) :
    bergmanMonomialNormSq η (2 * n) * risingCoeff (1 + η / 2) n =
      (2 : ℝ) ^ (-(η + 1)) * (Real.Gamma (η + 2) / Real.Gamma (1 + η / 2)) *
        (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 3 / 2 + η / 2)) := by
  have hη1 : 0 < 1 + η / 2 := by linarith
  have h1 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [show (n : ℝ) + 1 / 2 + 1 / 2 = (n : ℝ) + 1 by ring,
    show 2 * ((n : ℝ) + 1 / 2) = ((2 * n : ℕ) : ℝ) + 1 by push_cast; ring,
    show 1 - (((2 * n : ℕ) : ℝ) + 1) = -(2 * n : ℝ) by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h1
  have h2 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1 + η / 2)
  rw [show (n : ℝ) + 1 + η / 2 + 1 / 2 = (n : ℝ) + 3 / 2 + η / 2 by ring,
    show 2 * ((n : ℝ) + 1 + η / 2) = ((2 * n : ℕ) : ℝ) + η + 2 by push_cast; ring,
    show 1 - (((2 * n : ℕ) : ℝ) + η + 2) = -(2 * n : ℝ) - (η + 1) by push_cast; ring,
    sub_eq_add_neg, Real.rpow_add zero_lt_two] at h2
  set G1 := Real.Gamma (1 + η / 2)
  set G2 := Real.Gamma (((2 * n : ℕ) : ℝ) + η + 2)
  set G3 := Real.Gamma ((n : ℝ) + 3 / 2 + η / 2)
  set G4 := Real.Gamma ((n : ℝ) + 1 + η / 2)
  set G5 := Real.Gamma ((n : ℝ) + 1 / 2)
  have hG1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos hη1).ne'
  have hG2 : G2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])).ne'
  have hG3 : G3 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2n : (2 : ℝ) ^ (-(2 * n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [bergmanMonomialNormSq_def, risingCoeff_eq_gamma_div hη1 n,
    show 1 + η / 2 + (n : ℝ) = (n : ℝ) + 1 + η / 2 by ring]
  change ((2 * n).factorial : ℝ) * Real.Gamma (η + 2) / G2 * (G4 / (G1 * n.factorial)) =
    (2 : ℝ) ^ (-(η + 1)) * (Real.Gamma (η + 2) / G1) * (G5 / G3)
  field_simp [hG1, hG2, hG3, hnf]
  have hprod : ((2 * n).factorial : ℝ) * G4 * G3 =
      (2 : ℝ) ^ (-(η + 1)) * G5 * G2 * (n.factorial : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero h2n hpi) (by
      have hmul : (G5 * (n.factorial : ℝ)) * (G2 * (2 ^ (-(2 * n : ℝ)) * 2 ^ (-(η + 1))) *
            Real.sqrt Real.pi) =
          (((2 * n).factorial : ℝ) * 2 ^ (-(2 * n : ℝ)) * Real.sqrt Real.pi) * (G4 * G3) := by
        rw [h1, h2]
      linear_combination -hmul)
  linear_combination Real.Gamma (η + 2) * hprod

private lemma odd_bergman_prod_eq {η : ℝ} (hη : -1 < η) (n : ℕ) :
    bergmanMonomialNormSq η (2 * n + 1) * risingCoeff (1 + η / 2) n =
      (2 : ℝ) ^ (-(η + 1)) * (Real.Gamma (η + 2) / Real.Gamma (1 + η / 2)) *
        (((n : ℝ) + 3 / 2 + η / 2) / ((n : ℝ) + 1 + η / 2)) *
        (Real.Gamma ((n : ℝ) + 3 / 2) / Real.Gamma ((n : ℝ) + 5 / 2 + η / 2)) := by
  have hη1 : 0 < 1 + η / 2 := by linarith
  have h1 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 1)
  rw [show (n : ℝ) + 1 + 1 / 2 = (n : ℝ) + 3 / 2 by ring,
    show 2 * ((n : ℝ) + 1) = ((2 * n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    show 1 - (((2 * n + 1 : ℕ) : ℝ) + 1) = -(2 * n : ℝ) - 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at h1
  have h2 := Real.Gamma_mul_Gamma_add_half ((n : ℝ) + 3 / 2 + η / 2)
  rw [show (n : ℝ) + 3 / 2 + η / 2 + 1 / 2 = ((n : ℝ) + 1 + η / 2) + 1 by ring,
    Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    show 2 * ((n : ℝ) + 3 / 2 + η / 2) = ((2 * n + 1 : ℕ) : ℝ) + η + 2 by push_cast; ring,
    show 1 - (((2 * n + 1 : ℕ) : ℝ) + η + 2) = -(2 * n : ℝ) - 1 - (η + 1) by push_cast; ring,
    sub_eq_add_neg, Real.rpow_add zero_lt_two] at h2
  have hrec2 : Real.Gamma ((n : ℝ) + 5 / 2 + η / 2) =
      ((n : ℝ) + 3 / 2 + η / 2) * Real.Gamma ((n : ℝ) + 3 / 2 + η / 2) := by
    rw [show (n : ℝ) + 5 / 2 + η / 2 = ((n : ℝ) + 3 / 2 + η / 2) + 1 by ring]
    exact Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
  set G1 := Real.Gamma (1 + η / 2)
  set G2 := Real.Gamma (((2 * n + 1 : ℕ) : ℝ) + η + 2)
  set G3 := Real.Gamma ((n : ℝ) + 3 / 2 + η / 2)
  set G4 := Real.Gamma ((n : ℝ) + 1 + η / 2)
  set G5 := Real.Gamma ((n : ℝ) + 3 / 2)
  have hG1 : G1 ≠ 0 := (Real.Gamma_pos_of_pos hη1).ne'
  have hG2 : G2 ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n + 1)])).ne'
  have hG3 : G3 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hx1 : (n : ℝ) + 1 + η / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx2 : (n : ℝ) + 3 / 2 + η / 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2n : (2 : ℝ) ^ (-(2 * n : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  rw [bergmanMonomialNormSq_def, risingCoeff_eq_gamma_div hη1 n,
    show 1 + η / 2 + (n : ℝ) = (n : ℝ) + 1 + η / 2 by ring, hrec2]
  change ((2 * n + 1).factorial : ℝ) * Real.Gamma (η + 2) / G2 * (G4 / (G1 * n.factorial)) =
    (2 : ℝ) ^ (-(η + 1)) * (Real.Gamma (η + 2) / G1) * (((n : ℝ) + 3 / 2 + η / 2) /
      ((n : ℝ) + 1 + η / 2)) * (G5 / (((n : ℝ) + 3 / 2 + η / 2) * G3))
  have h1_rw :
      ((2 * n + 1).factorial : ℝ) * Real.Gamma (η + 2) / G2 * (G4 / (G1 * n.factorial)) =
      (((2 * n + 1).factorial : ℝ) * Real.Gamma (η + 2) * G4) / (G2 * G1 * n.factorial) := by
    field_simp [hG2, hG1, hnf]
  have h2_rw :
      (2 : ℝ) ^ (-(η + 1)) * (Real.Gamma (η + 2) / G1) * (((n : ℝ) + 3 / 2 + η / 2) /
        ((n : ℝ) + 1 + η / 2)) * (G5 / (((n : ℝ) + 3 / 2 + η / 2) * G3)) =
      ((2 : ℝ) ^ (-(η + 1)) * Real.Gamma (η + 2) * G5) / (G1 * ((n : ℝ) + 1 + η / 2) * G3) := by
    have hx2' : 2 * (n : ℝ) + 3 + η ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [hG1, hx1, hx2, hx2', hG3]
  rw [h1_rw, h2_rw, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hG2 hG1) hnf) (mul_ne_zero (mul_ne_zero hG1 hx1) hG3)]
  have hprod : ((2 * n + 1).factorial : ℝ) * ((n : ℝ) + 1 + η / 2) * G4 * G3 =
      (2 : ℝ) ^ (-(η + 1)) * G5 * G2 * (n.factorial : ℝ) :=
    mul_left_cancel₀ (mul_ne_zero h2n hpi) (by
      have hmul : ((n.factorial : ℝ) * G5) * (G2 * (2 ^ (-(2 * n : ℝ) - 1) * 2 ^ (-(η + 1))) *
            Real.sqrt Real.pi) =
          (((2 * n + 1).factorial : ℝ) * 2 ^ (-(2 * n : ℝ) - 1) * Real.sqrt Real.pi) *
            (G3 * (((n : ℝ) + 1 + η / 2) * G4)) := by rw [h1, h2]
      linear_combination -hmul)
  linear_combination (Real.Gamma (η + 2) * G1) * hprod

private lemma sum_convolution_sq_bound {δ : ℝ} (hδ : 0 < δ) {u w : ℕ → ℝ}
    (hu : ∀ i, 0 < u i) (hw : ∀ j, 0 ≤ w j) {N : ℕ} {b : ℕ → ℂ}
    (hb : ∀ i, N ≤ i → b i = 0)
    (hsum_k : ∀ i, Summable fun k : ℕ ↦
      w (i + k) * (∑ r ∈ Finset.range (i + k + 1), risingCoeff δ (i + k - r) * u r) *
        risingCoeff δ k) :
    Summable (fun j ↦ w j *
        ‖∑ i ∈ Finset.range (j + 1), (risingCoeff δ (j - i) : ℂ) * b i‖ ^ 2) ∧
      ∑' j : ℕ, w j * ‖∑ i ∈ Finset.range (j + 1), (risingCoeff δ (j - i) : ℂ) * b i‖ ^ 2 ≤
        ∑ i ∈ Finset.range N, (∑' k : ℕ, w (i + k) *
            (∑ r ∈ Finset.range (i + k + 1), risingCoeff δ (i + k - r) * u r) *
            risingCoeff δ k) * (‖b i‖ ^ 2 / u i) := by
  let c : ℕ → ℂ := fun j ↦ ∑ i ∈ Finset.range (j + 1), (risingCoeff δ (j - i) : ℂ) * b i
  let U : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range (j + 1), risingCoeff δ (j - i) * u i
  let K : ℕ → ℝ := fun i ↦ ∑' k : ℕ, w (i + k) * U (i + k) * risingCoeff δ k
  let term : ℕ → ℕ → ℝ := fun i j ↦
    if i ≤ j then w j * U j * risingCoeff δ (j - i) * (‖b i‖ ^ 2 / u i) else 0
  have hpt : ∀ j : ℕ, w j * ‖c j‖ ^ 2 ≤ ∑ i ∈ Finset.range N, term i j := fun j ↦ by
    have hc_le : ‖c j‖ ≤ ∑ i ∈ Finset.range (j + 1), risingCoeff δ (j - i) * ‖b i‖ :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, Complex.norm_of_nonneg (risingCoeff_nonneg hδ.le _)]
    have hc_eq : (∑ i ∈ Finset.range (j + 1), risingCoeff δ (j - i) * ‖b i‖) =
        ∑ i ∈ Finset.range (j + 1), Real.sqrt (risingCoeff δ (j - i) * u i) *
          (Real.sqrt (risingCoeff δ (j - i) / u i) * ‖b i‖) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hd := risingCoeff_nonneg hδ.le (j - i)
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg hd (hu i).le), mul_assoc,
          mul_div_cancel₀ _ (hu i).ne', ← sq, Real.sqrt_sq hd]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (j + 1))
      (fun i ↦ Real.sqrt (risingCoeff δ (j - i) * u i))
      (fun i ↦ Real.sqrt (risingCoeff δ (j - i) / u i) * ‖b i‖)
    have hsq1 : (∑ i ∈ Finset.range (j + 1),
        (Real.sqrt (risingCoeff δ (j - i) * u i)) ^ 2) = U j :=
      Finset.sum_congr rfl fun i _ ↦
        Real.sq_sqrt (mul_nonneg (risingCoeff_nonneg hδ.le _) (hu i).le)
    have hsq2 : (∑ i ∈ Finset.range (j + 1),
        (Real.sqrt (risingCoeff δ (j - i) / u i) * ‖b i‖) ^ 2) =
        ∑ i ∈ Finset.range (j + 1), risingCoeff δ (j - i) * (‖b i‖ ^ 2 / u i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (risingCoeff_nonneg hδ.le _) (hu i).le)]; ring
    rw [hsq1, hsq2, ← hc_eq] at hcs
    have hsum_eq : ∑ i ∈ Finset.range (j + 1), w j * U j * risingCoeff δ (j - i) *
          (‖b i‖ ^ 2 / u i) = ∑ i ∈ Finset.range N, term i j :=
      (Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_left (j + 1) N))
        (fun i hi ↦ by
          have := (Finset.mem_sdiff.mp hi).2; simp only [Finset.mem_range, not_lt] at this
          simp [term, show ¬(i ≤ j) by omega])
        (fun i hi ↦ by simp [term, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)])).trans
      (Finset.sum_subset_zero_on_sdiff (Finset.range_mono (le_max_right (j + 1) N))
        (fun i hi ↦ by
          have := (Finset.mem_sdiff.mp hi).2; simp only [Finset.mem_range, not_lt] at this
          simp [term, hb i this]) (fun _ _ ↦ rfl)).symm
    calc w j * ‖c j‖ ^ 2
        ≤ w j * (U j * ∑ i ∈ Finset.range (j + 1), risingCoeff δ (j - i) * (‖b i‖ ^ 2 / u i)) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hc_le 2).trans hcs) (hw j)
      _ = ∑ i ∈ Finset.range (j + 1), w j * U j * risingCoeff δ (j - i) * (‖b i‖ ^ 2 / u i) := by
          rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ Finset.range N, term i j := hsum_eq
  have hhas : ∀ i ∈ Finset.range N, HasSum (term i) (K i * (‖b i‖ ^ 2 / u i)) := fun i _ ↦ by
    have hshift : HasSum (fun k ↦ term i (k + i)) (K i * (‖b i‖ ^ 2 / u i)) := by
      have hcongr : (fun k ↦ term i (k + i)) =
          fun k ↦ w (i + k) * U (i + k) * risingCoeff δ k * (‖b i‖ ^ 2 / u i) := by
        ext k; dsimp only [term]
        simp [add_comm k i]
      rw [hcongr]; exact (hsum_k i).hasSum.mul_right (‖b i‖ ^ 2 / u i)
    have hinit : ∑ j ∈ Finset.range i, term i j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [term, Nat.not_le.mpr (Finset.mem_range.mp hj)]
    have h := (hasSum_nat_add_iff i).mp hshift
    rwa [hinit, add_zero] at h
  have htot := hasSum_sum hhas
  have hsum_c : Summable (fun j ↦ w j * ‖c j‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hw j) (sq_nonneg _)) hpt htot.summable
  exact ⟨hsum_c, htot.tsum_eq ▸ hsum_c.tsum_le_tsum hpt htot.summable⟩

private lemma taylorCoeff_one_sub_sq_cpow (δ : ℝ) :
    (∀ j : ℕ, ((2 * j).factorial : ℂ)⁻¹ *
        iteratedDeriv (2 * j) (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ))) 0 =
        (risingCoeff δ j : ℂ)) ∧
      (∀ j : ℕ, ((2 * j + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (2 * j + 1) (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ))) 0 = 0) := by
  let c : ℕ → ℂ := fun n ↦ if Even n then (risingCoeff δ (n / 2) : ℂ) else 0
  have hsum_u : Summable (fun m : ℕ ↦ ‖(risingCoeff δ m : ℂ)‖ * (1 / 4 : ℝ) ^ m) :=
    ((hasSum_one_sub_mul_cpow (c := ((1 / 4 : ℝ) : ℂ)) (z := 1)
      (by norm_num) (by simp) δ).summable.norm).congr fun m ↦ by
      simp only [one_pow, mul_one, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hc_sum : Summable (fun n : ℕ ↦ ‖c n‖ * (1 / 2 : ℝ) ^ n) := by
    refine Summable.even_add_odd ?_ ?_
    · exact hsum_u.congr fun m ↦ by
        simp only [c, even_two, Even.mul_right, ↓reduceIte,
          show (2 * m) / 2 = m by omega, pow_mul]; norm_num
    · simp only [c, show ∀ m : ℕ, ¬ Even (2 * m + 1) from fun m ⟨t, ht⟩ ↦ by omega,
        ↓reduceIte, norm_zero, zero_mul]; exact summable_zero
  have heq : (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ n) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ)) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))]
      with w hw
    have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
    have hw2 : ‖w ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg w]
    have hs : HasSum (fun m : ℕ ↦ (risingCoeff δ m : ℂ) * w ^ (2 * m))
        ((1 - w ^ 2) ^ (-((δ : ℝ) : ℂ))) := by
      have hs0 := Complex.hasSum_one_sub_mul_cpow (c := w ^ 2) (z := 1) hw2 (by simp) δ
      simp only [mul_one, Complex.ofReal_neg] at hs0
      exact hs0.congr_fun fun m ↦ by simp only [one_pow, mul_one, ← pow_mul]
    have hsw : Summable (fun n : ℕ ↦ c n * w ^ n) :=
      Summable.of_norm_bounded hc_sum fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hw_lt.le n) (norm_nonneg _)
    have he : Summable fun m : ℕ ↦ c (2 * m) * w ^ (2 * m) :=
      hsw.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have ho : Summable fun m : ℕ ↦ c (2 * m + 1) * w ^ (2 * m + 1) :=
      hsw.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
    rw [← tsum_even_add_odd he ho]
    have h0 : ∑' m : ℕ, c (2 * m + 1) * w ^ (2 * m + 1) = 0 := by
      simp [c, show ∀ m : ℕ, ¬ Even (2 * m + 1) from fun m ⟨t, ht⟩ ↦ by omega]
    rw [h0, add_zero, ← hs.tsum_eq]
    refine tsum_congr fun m ↦ by simp [c]
  exact ⟨fun j ↦ by simpa [c] using taylorCoeff_of_hasSum_pow (by norm_num) hc_sum heq (2 * j),
    fun j ↦ by
      simpa [c, show ¬ Even (2 * j + 1) from fun ⟨t, ht⟩ ↦ by omega] using
        taylorCoeff_of_hasSum_pow (by norm_num) hc_sum heq (2 * j + 1)⟩

private lemma sum_range_even_ite (f : ℕ → ℂ) : ∀ m : ℕ,
    (∑ k ∈ Finset.range (2 * m + 1), if Even k then f (k / 2) else 0) =
      ∑ r ∈ Finset.range (m + 1), f r
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ (n := m + 1)]
      have hodd : ¬ Even (2 * m + 1) := by intro ⟨t, ht⟩; omega
      have heven : Even (2 * m + 2) := ⟨m + 1, by ring⟩
      simp [hodd, heven, show (2 * m + 2) / 2 = m + 1 by omega, sum_range_even_ite f m]

private lemma taylorCoeff_one_sub_sq_mul_poly (δ : ℝ) (a : ℕ → ℂ) (N : ℕ) :
    (∀ j : ℕ, ((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j)
        (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ)) * ∑ m ∈ Finset.range N, a m * z ^ m) 0 =
        ∑ i ∈ Finset.range (j + 1),
          (risingCoeff δ (j - i) : ℂ) * (if 2 * i < N then a (2 * i) else 0)) ∧
      (∀ j : ℕ, ((2 * j + 1).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j + 1)
        (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ)) * ∑ m ∈ Finset.range N, a m * z ^ m) 0 =
        ∑ i ∈ Finset.range (j + 1),
          (risingCoeff δ (j - i) : ℂ) * (if 2 * i + 1 < N then a (2 * i + 1) else 0)) := by
  let g₀ : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-((δ : ℝ) : ℂ))
  let φN : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range N, a m * z ^ m
  let a' : ℕ → ℂ := fun m ↦ if m < N then a m else 0
  have hg₀_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) := one_sub_sq_cpow_differentiableOn δ
  have hφN_coeff : ∀ m : ℕ, iteratedDeriv m φN 0 = (m.factorial : ℂ) * a' m := fun m ↦ by
    have heq : φN = ∑ k ∈ Finset.range N, fun z : ℂ ↦ a k * z ^ k := by ext z; simp [φN]
    rw [heq, iteratedDeriv_sum fun k _ ↦ by fun_prop]
    simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    by_cases hm : m < N
    · rw [Finset.sum_eq_single m (fun k _ hk ↦ by simp [hk.symm])
        (fun h ↦ False.elim (h (Finset.mem_range.mpr hm)))]; simp [a', hm, mul_comm]
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        simp [show m ≠ k from fun h ↦ hm (h ▸ Finset.mem_range.mp hk)]]; simp [a', hm]
  obtain ⟨hce, hco⟩ := taylorCoeff_one_sub_sq_cpow δ
  have hcg : ∀ k : ℕ, iteratedDeriv k g₀ 0 =
      (k.factorial : ℂ) * (if Even k then (risingCoeff δ (k / 2) : ℂ) else 0) := fun k ↦ by
    rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
    · simp only [show (2 * r) / 2 = r by omega, even_two, Even.mul_right, ↓reduceIte, ← hce r]
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
    · have hodd : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
      simp only [hodd, ↓reduceIte, mul_zero]
      rw [← one_mul (iteratedDeriv (2 * r + 1) g₀ 0),
        ← mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * r + 1))),
        mul_assoc, hco r, mul_zero]
  have hmul_coeff : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun z ↦ g₀ z * φN z) 0) =
      ∑ k ∈ Finset.range (n + 1),
        (if Even k then (risingCoeff δ (k / 2) : ℂ) else 0) * a' (n - k) := fun n ↦ by
    have hg0 : ContDiffAt ℂ n g₀ 0 :=
      ((hg₀_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt).of_le
        le_top
    have hφ0 : ContDiffAt ℂ n φN 0 := by dsimp only [φN]; fun_prop
    rw [iteratedDeriv_fun_mul hg0 hφ0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.factorial : ℂ) =
        (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
    rw [hcg k, hφN_coeff (n - k), hch]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  have hcollapse : ∀ j p : ℕ, p < 2 →
      (∑ k ∈ Finset.range (2 * j + 1),
        (if Even k then (risingCoeff δ (k / 2) : ℂ) else 0) * a' (2 * j + p - k)) =
      ∑ i ∈ Finset.range (j + 1), (risingCoeff δ (j - i) : ℂ) * a' (2 * i + p) := by
    intro j p _
    have heq : (∑ k ∈ Finset.range (2 * j + 1),
        (if Even k then (risingCoeff δ (k / 2) : ℂ) else 0) * a' (2 * j + p - k)) =
        ∑ k ∈ Finset.range (2 * j + 1),
          if Even k then (risingCoeff δ (k / 2) : ℂ) * a' (2 * (j - k / 2) + p) else 0 :=
      Finset.sum_congr rfl fun k hk ↦ by
        split_ifs with he
        · rcases he with ⟨r, rfl⟩
          have hrj : r ≤ j := by have := Finset.mem_range.mp hk; omega
          rw [show (r + r) / 2 = r by omega, show 2 * j + p - (r + r) = 2 * (j - r) + p by omega]
        · rw [zero_mul]
    rw [heq, sum_range_even_ite (fun r ↦ (risingCoeff δ r : ℂ) * a' (2 * (j - r) + p)) j,
      ← Finset.sum_range_reflect (fun i ↦ (risingCoeff δ (j - i) : ℂ) * a' (2 * i + p)) (j + 1)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.add_sub_cancel, show j - (j - r) = r by omega]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · have h := (hmul_coeff (2 * j)).trans (hcollapse j 0 (by omega))
    dsimp only [g₀, φN, a'] at h
    simpa only [add_zero] using h
  · rw [hmul_coeff (2 * j + 1), Finset.sum_range_succ]
    have hodd : ¬ Even (2 * j + 1) := by intro ⟨t, ht⟩; omega
    simp only [hodd, ↓reduceIte, zero_mul, add_zero]
    have h := hcollapse j 1 (by omega)
    dsimp only [g₀, φN, a'] at h
    exact h

private lemma bergmanModelMultiplierExponent_nonneg {α β : ℝ} (hα : -1 < α) (hαβ : α < β) :
    0 ≤ bergmanModelMultiplierExponent α β := by
  rw [bergmanModelMultiplierExponent_def]
  exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg zero_le_two _))
    (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le)) (sq_nonneg _)

private lemma risingCoeff_conv_eq (α β : ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1),
        risingCoeff ((β - α) / 2) (j - i) * risingCoeff (1 + α / 2) i =
      risingCoeff (1 + β / 2) j := by
  have hsum := risingCoeff_add (1 + α / 2) ((β - α) / 2) j
  rw [show (1 + α / 2) + (β - α) / 2 = 1 + β / 2 by ring,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ risingCoeff (1 + α / 2) x * risingCoeff ((β - α) / 2) y) j] at hsum
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma even_bergman_series_hasSum {α β : ℝ} (hα : -1 < α) (hαβ : α < β) (i : ℕ) :
    HasSum (fun k : ℕ ↦ bergmanMonomialNormSq β (2 * (i + k)) *
      (∑ r ∈ Finset.range (i + k + 1),
        risingCoeff ((β - α) / 2) (i + k - r) * risingCoeff (1 + α / 2) r) *
      risingCoeff ((β - α) / 2) k)
      (bergmanModelMultiplierExponent α β * bergmanMonomialNormSq α (2 * i) *
        risingCoeff (1 + α / 2) i) := by
  have hβ : -1 < β := hα.trans hαβ
  set δ : ℝ := (β - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hα1 : 0 < 1 + α / 2 := by linarith
  have hβ1 : 0 < 1 + β / 2 := by linarith
  let C_e : ℝ :=
    (2 : ℝ) ^ (-(β + 1)) * Real.Gamma (β + 2) / (Real.Gamma (1 + β / 2) * Real.Gamma δ)
  have hhg := (Real.hasSum_gaussHypergeom_one (a := (i : ℝ) + 1 / 2) (b := δ)
    (c := (i : ℝ) + 3 / 2 + β / 2) (by positivity) hδ (by dsimp only [δ]; linarith)).mul_left C_e
  have hcongr : (fun k : ℕ ↦ C_e * (Real.Gamma (((i : ℝ) + 1 / 2) + k) *
        Real.Gamma (δ + k) / ((k.factorial : ℝ) * Real.Gamma (((i : ℝ) + 3 / 2 + β / 2) + k)))) =
      fun k : ℕ ↦ bergmanMonomialNormSq β (2 * (i + k)) *
        (∑ r ∈ Finset.range (i + k + 1),
          risingCoeff δ (i + k - r) * risingCoeff (1 + α / 2) r) *
        risingCoeff δ k := by
    ext k
    rw [risingCoeff_conv_eq α β (i + k), even_bergman_prod_eq hβ (i + k),
      risingCoeff_eq_gamma_div hδ k,
      show (((i + k : ℕ) : ℝ) + 1 / 2) = ((i : ℝ) + 1 / 2) + k by push_cast; ring,
      show (((i + k : ℕ) : ℝ) + 3 / 2 + β / 2) = ((i : ℝ) + 3 / 2 + β / 2) + k by
        push_cast; ring]
    dsimp only [C_e]; ring
  rw [hcongr] at hhg
  have h2eq : (2 : ℝ) ^ (-(β + 1)) * (2 : ℝ) ^ (α + 1) = 1 / (2 : ℝ) ^ (β - α) := by
    rw [one_div, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have h2inv : (2 : ℝ) ^ (-(α + 1)) * (2 : ℝ) ^ (α + 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hsum_even_eq : C_e * (Real.Gamma ((i : ℝ) + 1 / 2) * Real.Gamma δ *
        Real.Gamma (((i : ℝ) + 3 / 2 + β / 2) - ((i : ℝ) + 1 / 2) - δ) /
        (Real.Gamma (((i : ℝ) + 3 / 2 + β / 2) - ((i : ℝ) + 1 / 2)) *
          Real.Gamma (((i : ℝ) + 3 / 2 + β / 2) - δ))) =
      bergmanModelMultiplierExponent α β * bergmanMonomialNormSq α (2 * i) *
        risingCoeff (1 + α / 2) i := by
    rw [show (i : ℝ) + 3 / 2 + β / 2 - ((i : ℝ) + 1 / 2) = 1 + β / 2 by ring,
      show (i : ℝ) + 3 / 2 + β / 2 - δ = (i : ℝ) + 3 / 2 + α / 2 by dsimp only [δ]; ring,
      show 1 + β / 2 - δ = 1 + α / 2 by dsimp only [δ]; ring,
      bergmanModelMultiplierExponent_def, mul_assoc _ (bergmanMonomialNormSq α (2 * i)),
      even_bergman_prod_eq hα i, ← h2eq]
    dsimp only [C_e]
    set Ga2 := Real.Gamma (α + 2)
    set Gb2 := Real.Gamma (β + 2)
    set Ga1 := Real.Gamma (1 + α / 2)
    set Gb1 := Real.Gamma (1 + β / 2)
    set Gd := Real.Gamma δ
    set Gi1 := Real.Gamma ((i : ℝ) + 1 / 2)
    set Gi3 := Real.Gamma ((i : ℝ) + 3 / 2 + α / 2)
    have hGa2 : Ga2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGb2 : Gb2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGa1 : Ga1 ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    have hGb1 : Gb1 ≠ 0 := (Real.Gamma_pos_of_pos hβ1).ne'
    have hGd : Gd ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
    have hGi1 : Gi1 ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGi3 : Gi3 ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])).ne'
    field_simp [hGa2, hGb2, hGa1, hGb1, hGd, hGi1, hGi3]
    rw [mul_comm, h2inv]
  rwa [hsum_even_eq] at hhg

private lemma odd_bergman_series_hasSum_le {α β : ℝ} (hα : -1 < α) (hαβ : α < β) (i : ℕ) :
    ∃ S : ℝ, HasSum (fun k : ℕ ↦ bergmanMonomialNormSq β (2 * (i + k) + 1) *
      (∑ r ∈ Finset.range (i + k + 1),
        risingCoeff ((β - α) / 2) (i + k - r) * risingCoeff (1 + α / 2) r) *
      risingCoeff ((β - α) / 2) k) S ∧
      S ≤ bergmanModelMultiplierExponent α β * bergmanMonomialNormSq α (2 * i + 1) *
        risingCoeff (1 + α / 2) i := by
  have hβ : -1 < β := hα.trans hαβ
  set δ : ℝ := (β - α) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hα1 : 0 < 1 + α / 2 := by linarith
  have hβ1 : 0 < 1 + β / 2 := by linarith
  have hu_pos : ∀ r : ℕ, 0 < risingCoeff (1 + α / 2) r := fun r ↦ by
    rw [risingCoeff_eq_gamma_div hα1 r]; positivity
  let C_e : ℝ :=
    (2 : ℝ) ^ (-(β + 1)) * Real.Gamma (β + 2) / (Real.Gamma (1 + β / 2) * Real.Gamma δ)
  let Y : ℝ := (i : ℝ) + 1 + β / 2
  let X : ℝ := (i : ℝ) + 1 + α / 2
  have hX_pos : 0 < X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hXY : X ≤ Y := by dsimp only [X, Y]; linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le hX_pos hXY
  let maj : ℕ → ℝ := fun k ↦ (C_e * ((Y + 1 / 2) / Y)) *
    (Real.Gamma (((i : ℝ) + 3 / 2) + k) * Real.Gamma (δ + k) /
      ((k.factorial : ℝ) * Real.Gamma (((i : ℝ) + 5 / 2 + β / 2) + k)))
  have hmaj_sum : HasSum maj ((C_e * ((Y + 1 / 2) / Y)) *
      (Real.Gamma ((i : ℝ) + 3 / 2) * Real.Gamma δ * Real.Gamma (1 + α / 2) /
        (Real.Gamma (1 + β / 2) * Real.Gamma ((i : ℝ) + 5 / 2 + α / 2)))) := by
    simpa only [show (i : ℝ) + 5 / 2 + β / 2 - ((i : ℝ) + 3 / 2) = 1 + β / 2 by ring,
      show (i : ℝ) + 5 / 2 + β / 2 - δ = (i : ℝ) + 5 / 2 + α / 2 by dsimp only [δ]; ring,
      show 1 + β / 2 - δ = 1 + α / 2 by dsimp only [δ]; ring]
      using (Real.hasSum_gaussHypergeom_one (a := (i : ℝ) + 3 / 2) (b := δ)
        (c := (i : ℝ) + 5 / 2 + β / 2) (by positivity) hδ
        (by dsimp only [δ]; linarith)).mul_left (C_e * ((Y + 1 / 2) / Y))
  let f_odd : ℕ → ℝ := fun k ↦ bergmanMonomialNormSq β (2 * (i + k) + 1) *
    (∑ r ∈ Finset.range (i + k + 1), risingCoeff δ (i + k - r) * risingCoeff (1 + α / 2) r) *
    risingCoeff δ k
  have hf_le : ∀ k : ℕ, f_odd k ≤ maj k := fun k ↦ by
    dsimp only [f_odd, maj]
    rw [risingCoeff_conv_eq α β (i + k), odd_bergman_prod_eq hβ (i + k),
      risingCoeff_eq_gamma_div hδ k,
      show (((i + k : ℕ) : ℝ) + 3 / 2) = ((i : ℝ) + 3 / 2) + k by push_cast; ring,
      show (((i + k : ℕ) : ℝ) + 5 / 2 + β / 2) = ((i : ℝ) + 5 / 2 + β / 2) + k by
        push_cast; ring]
    have hrat : ((((i + k : ℕ) : ℝ) + 3 / 2 + β / 2) / (((i + k : ℕ) : ℝ) + 1 + β / 2)) ≤
        (Y + 1 / 2) / Y := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [show (((i + k : ℕ) : ℝ) + 1 + β / 2) = Y + k by dsimp only [Y]; push_cast; ring,
        show (((i + k : ℕ) : ℝ) + 3 / 2 + β / 2) = (Y + k) + 1 / 2 by
          dsimp only [Y]; push_cast; ring, div_le_div_iff₀ (by positivity) hY_pos]
      nlinarith
    have hk_den_pos : 0 < ((i : ℝ) + 5 / 2 + β / 2 + k) := by
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hG_num1 : 0 ≤ Real.Gamma (((i : ℝ) + 3 / 2) + k) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    have hG_den1 : 0 ≤ Real.Gamma (((i : ℝ) + 5 / 2 + β / 2) + k) :=
      (Real.Gamma_pos_of_pos hk_den_pos).le
    have hG_num2 : 0 ≤ Real.Gamma (δ + k) := (Real.Gamma_pos_of_pos (by positivity)).le
    have hrest_nn : 0 ≤ (2 : ℝ) ^ (-(β + 1)) * (Real.Gamma (β + 2) / Real.Gamma (1 + β / 2)) *
        (Real.Gamma (((i : ℝ) + 3 / 2) + k) / Real.Gamma (((i : ℝ) + 5 / 2 + β / 2) + k)) *
        (Real.Gamma (δ + k) / (Real.Gamma δ * (k.factorial : ℝ))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos hβ1).le))
        (div_nonneg hG_num1 hG_den1))
        (div_nonneg hG_num2 (mul_nonneg (Real.Gamma_pos_of_pos hδ).le (Nat.cast_nonneg _)))
    calc _ = ((((i + k : ℕ) : ℝ) + 3 / 2 + β / 2) / (((i + k : ℕ) : ℝ) + 1 + β / 2)) *
          ((2 : ℝ) ^ (-(β + 1)) * (Real.Gamma (β + 2) / Real.Gamma (1 + β / 2)) *
            (Real.Gamma (((i : ℝ) + 3 / 2) + k) / Real.Gamma (((i : ℝ) + 5 / 2 + β / 2) + k)) *
            (Real.Gamma (δ + k) / (Real.Gamma δ * (k.factorial : ℝ)))) := by push_cast; ring
      _ ≤ ((Y + 1 / 2) / Y) * _ := mul_le_mul_of_nonneg_right hrat hrest_nn
      _ = _ := by dsimp only [C_e]; ring
  have hf_sum : Summable f_odd := Summable.of_nonneg_of_le (fun k ↦
    mul_nonneg (mul_nonneg (bergmanMonomialNormSq_pos hβ _).le
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (risingCoeff_nonneg hδ.le _) (hu_pos r).le))
      (risingCoeff_nonneg hδ.le k)) hf_le hmaj_sum.summable
  refine ⟨∑' k, f_odd k, hf_sum.hasSum, (hf_sum.tsum_le_tsum hf_le hmaj_sum.summable).trans ?_⟩
  rw [hmaj_sum.tsum_eq]
  have h2eq : (2 : ℝ) ^ (-(β + 1)) * (2 : ℝ) ^ (α + 1) = 1 / (2 : ℝ) ^ (β - α) := by
    rw [one_div, ← Real.rpow_neg zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have h2inv : (2 : ℝ) ^ (-(α + 1)) * (2 : ℝ) ^ (α + 1) = 1 := by
    rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
  have hfac_eq : C_e * ((Y + 1 / 2) / Y) *
        (Real.Gamma ((i : ℝ) + 3 / 2) * Real.Gamma δ * Real.Gamma (1 + α / 2) /
          (Real.Gamma (1 + β / 2) * Real.Gamma ((i : ℝ) + 5 / 2 + α / 2))) =
      (((Y + 1 / 2) / Y) * (X / (X + 1 / 2))) *
        (bergmanModelMultiplierExponent α β * bergmanMonomialNormSq α (2 * i + 1) *
          risingCoeff (1 + α / 2) i) := by
    have ho_a := odd_bergman_prod_eq hα i
    rw [show (i : ℝ) + 1 + α / 2 = X by rfl,
      show (i : ℝ) + 3 / 2 + α / 2 = X + 1 / 2 by dsimp only [X]; ring] at ho_a
    rw [bergmanModelMultiplierExponent_def, mul_assoc _ (bergmanMonomialNormSq α (2 * i + 1)),
      ho_a, ← h2eq]
    dsimp only [C_e]
    set Ga2 := Real.Gamma (α + 2)
    set Gb2 := Real.Gamma (β + 2)
    set Ga1 := Real.Gamma (1 + α / 2)
    set Gb1 := Real.Gamma (1 + β / 2)
    set Gd := Real.Gamma δ
    set Gi3 := Real.Gamma ((i : ℝ) + 3 / 2)
    set Gi5 := Real.Gamma ((i : ℝ) + 5 / 2 + α / 2)
    have hGa2 : Ga2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGb2 : Gb2 ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGa1 : Ga1 ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    have hGb1 : Gb1 ≠ 0 := (Real.Gamma_pos_of_pos hβ1).ne'
    have hGd : Gd ≠ 0 := (Real.Gamma_pos_of_pos hδ).ne'
    have hGi3 : Gi3 ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGi5 : Gi5 ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) i])).ne'
    field_simp [hGa2, hGb2, hGa1, hGb1, hGd, hGi3, hGi5, hY_pos.ne', hX_pos.ne',
      (show X + 1 / 2 ≠ 0 by linarith)]
    rw [mul_comm, h2inv]
  rw [hfac_eq]
  have hratio_le : ((Y + 1 / 2) / Y) * (X / (X + 1 / 2)) ≤ 1 := by
    rw [← mul_div_mul_comm, div_le_one (mul_pos hY_pos (by linarith))]; nlinarith
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (bergmanModelMultiplierExponent_nonneg
    hα hαβ) (bergmanMonomialNormSq_pos hα _).le) (hu_pos i).le) hratio_le

private lemma lintegral_one_sub_sq_cpow_partialSum_le {α β : ℝ} (hα : -1 < α) (hαβ : α < β)
    (φ : NormalizedWeightedBergmanSpace 2 α) (N : ℕ) :
    ∫⁻ z, (ball (0 : ℂ) 1).indicator
        (fun z ↦ ‖(1 - z ^ 2) ^ (-((β - α) / 2 : ℂ)) * ∑ m ∈ Finset.range N,
          NormalizedWeightedBergmanSpace.taylorCoeff φ m * z ^ m‖ₑ ^ 2) z
      ∂normalizedWeightedDiskAreaMeasure β ≤
    ENNReal.ofReal (bergmanModelMultiplierExponent α β * ‖φ‖ ^ 2) := by
  have hβ : -1 < β := hα.trans hαβ
  have hδ : 0 < (β - α) / 2 := by linarith
  have hα1 : 0 < 1 + α / 2 := by linarith
  have hu_pos : ∀ i : ℕ, 0 < risingCoeff (1 + α / 2) i := fun i ↦ by
    rw [risingCoeff_eq_gamma_div hα1 i]; positivity
  let φN : ℂ → ℂ := fun z ↦ ∑ m ∈ Finset.range N,
    NormalizedWeightedBergmanSpace.taylorCoeff φ m * z ^ m
  let a' : ℕ → ℂ := fun m ↦
    if m < N then NormalizedWeightedBergmanSpace.taylorCoeff φ m else 0
  let F_fun : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-(((β - α) / 2 : ℝ) : ℂ)) * φN z
  have hcpow_eq : (-((β - α) / 2 : ℂ)) = (-(((β - α) / 2 : ℝ) : ℂ)) := by simp
  have hae_N : (∫⁻ z, (ball (0 : ℂ) 1).indicator
        (fun z ↦ ‖(1 - z ^ 2) ^ (-((β - α) / 2 : ℂ)) * φN z‖ₑ ^ 2) z
        ∂normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ z, ‖F_fun z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β := by
    refine lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun z hz ↦ ?_)
    simp only [F_fun, hcpow_eq, indicator_of_mem hz]
  have hg₀_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z ^ 2) ^ (-(((β - α) / 2 : ℝ) : ℂ)))
      (ball (0 : ℂ) 1) := one_sub_sq_cpow_differentiableOn ((β - α) / 2)
  have hφN_diff : DifferentiableOn ℂ φN (ball (0 : ℂ) 1) :=
    (Differentiable.fun_sum fun m _ ↦ (differentiable_pow m).const_mul _).differentiableOn
  rw [hae_N, lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hβ
    (g := F_fun) (fun z hz ↦ (hg₀_diff z hz).mul (hφN_diff z hz))]
  obtain ⟨hce, hco⟩ := taylorCoeff_one_sub_sq_mul_poly ((β - α) / 2)
    (NormalizedWeightedBergmanSpace.taylorCoeff φ) N
  have heven_sum := even_bergman_series_hasSum hα hαβ
  have hodd_sum := odd_bergman_series_hasSum_le hα hαβ
  have hbe := sum_convolution_sq_bound hδ (u := risingCoeff (1 + α / 2))
    (w := fun j ↦ bergmanMonomialNormSq β (2 * j))
    hu_pos (fun j ↦ (bergmanMonomialNormSq_pos hβ _).le)
    (N := N) (b := fun i ↦ a' (2 * i)) (fun i hi ↦ by simp [a', show ¬(2 * i < N) by omega])
    (fun i ↦ (heven_sum i).summable)
  have hbo := sum_convolution_sq_bound hδ (u := risingCoeff (1 + α / 2))
    (w := fun j ↦ bergmanMonomialNormSq β (2 * j + 1))
    hu_pos (fun j ↦ (bergmanMonomialNormSq_pos hβ _).le)
    (N := N) (b := fun i ↦ a' (2 * i + 1)) (fun i hi ↦ by simp [a', show ¬(2 * i + 1 < N) by omega])
    (fun i ↦ (hodd_sum i).choose_spec.1.summable)
  have hce_fn : (fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j) *
        ‖((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j) F_fun 0‖ ^ 2) =
      fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i)‖ ^ 2 := by
    ext j; dsimp only [F_fun, φN, a']; rw [hce j]
  have hco_fn : (fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j + 1) *
        ‖((2 * j + 1).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j + 1) F_fun 0‖ ^ 2) =
      fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j + 1) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i + 1)‖ ^ 2 := by
    ext j; dsimp only [F_fun, φN, a']; rw [hco j]
  have hsum_e : Summable (fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j) *
      ‖((2 * j).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j) F_fun 0‖ ^ 2) := by
    rw [hce_fn]; exact hbe.1
  have hsum_o : Summable (fun j : ℕ ↦ bergmanMonomialNormSq β (2 * j + 1) *
      ‖((2 * j + 1).factorial : ℂ)⁻¹ * iteratedDeriv (2 * j + 1) F_fun 0‖ ^ 2) := by
    rw [hco_fn]; exact hbo.1
  have hsum_all : Summable (fun n : ℕ ↦ bergmanMonomialNormSq β n *
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F_fun 0‖ ^ 2) :=
    hsum_e.even_add_odd (f := fun n : ℕ ↦ bergmanMonomialNormSq β n *
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F_fun 0‖ ^ 2) hsum_o
  have htsum_split : (∑' n : ℕ, bergmanMonomialNormSq β n *
        ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F_fun 0‖ ^ 2) =
      (∑' j : ℕ, bergmanMonomialNormSq β (2 * j) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i)‖ ^ 2) +
      (∑' j : ℕ, bergmanMonomialNormSq β (2 * j + 1) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i + 1)‖ ^ 2) := by
    rw [← tsum_even_add_odd (f := fun n : ℕ ↦ bergmanMonomialNormSq β n *
      ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n F_fun 0‖ ^ 2) hsum_e hsum_o, hce_fn, hco_fn]
  have he_le : (∑' j : ℕ, bergmanMonomialNormSq β (2 * j) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i)‖ ^ 2) ≤
      bergmanModelMultiplierExponent α β *
        ∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i) * ‖a' (2 * i)‖ ^ 2 := by
    refine hbe.2.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [(heven_sum i).tsum_eq]
    set ui : ℝ := risingCoeff (1 + α / 2) i
    have hui : ui ≠ 0 := (hu_pos i).ne'
    exact le_of_eq (by field_simp [hui])
  have ho_le : (∑' j : ℕ, bergmanMonomialNormSq β (2 * j + 1) *
        ‖∑ i ∈ Finset.range (j + 1),
          (risingCoeff ((β - α) / 2) (j - i) : ℂ) * a' (2 * i + 1)‖ ^ 2) ≤
      bergmanModelMultiplierExponent α β *
        ∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i + 1) * ‖a' (2 * i + 1)‖ ^ 2 := by
    refine hbo.2.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨S, hS, hSle⟩ := hodd_sum i; rw [hS.tsum_eq]
    refine (mul_le_mul_of_nonneg_right hSle (div_nonneg (sq_nonneg _) (hu_pos i).le)).trans_eq ?_
    set ui : ℝ := risingCoeff (1 + α / 2) i
    have hui : ui ≠ 0 := (hu_pos i).ne'
    field_simp [hui]
  have hparseval_φ :=
    NormalizedWeightedBergmanSpace.hasSum_bergmanMonomialNormSq_mul_norm_sq_taylorCoeff hα φ
  have hφ_e : Summable fun i : ℕ ↦ bergmanMonomialNormSq α (2 * i) *
      ‖NormalizedWeightedBergmanSpace.taylorCoeff φ (2 * i)‖ ^ 2 :=
    hparseval_φ.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hφ_o : Summable fun i : ℕ ↦ bergmanMonomialNormSq α (2 * i + 1) *
      ‖NormalizedWeightedBergmanSpace.taylorCoeff φ (2 * i + 1)‖ ^ 2 :=
    hparseval_φ.summable.comp_injective (i := fun i : ℕ ↦ 2 * i + 1) (fun i j h ↦ by
      dsimp only at h; omega)
  have hsum_φ : (∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i) * ‖a' (2 * i)‖ ^ 2) +
        (∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i + 1) * ‖a' (2 * i + 1)‖ ^ 2) ≤
      ‖φ‖ ^ 2 := by
    have ha'_le : ∀ m : ℕ, ‖a' m‖ ^ 2 ≤
        ‖NormalizedWeightedBergmanSpace.taylorCoeff φ m‖ ^ 2 := fun m ↦ by
      dsimp only [a']; split_ifs <;> simp
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦
      mul_le_mul_of_nonneg_left (ha'_le (2 * i)) (bergmanMonomialNormSq_pos hα (2 * i)).le
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range N) ↦
      mul_le_mul_of_nonneg_left (ha'_le (2 * i + 1)) (bergmanMonomialNormSq_pos hα (2 * i + 1)).le
    have ht1 := hφ_e.sum_le_tsum (Finset.range N) fun i _ ↦
      mul_nonneg (bergmanMonomialNormSq_pos hα (2 * i)).le (sq_nonneg _)
    have ht2 := hφ_o.sum_le_tsum (Finset.range N) fun i _ ↦
      mul_nonneg (bergmanMonomialNormSq_pos hα (2 * i + 1)).le (sq_nonneg _)
    calc (∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i) * ‖a' (2 * i)‖ ^ 2) +
          (∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i + 1) * ‖a' (2 * i + 1)‖ ^ 2)
        ≤ (∑' i : ℕ, bergmanMonomialNormSq α (2 * i) *
            ‖NormalizedWeightedBergmanSpace.taylorCoeff φ (2 * i)‖ ^ 2) +
          (∑' i : ℕ, bergmanMonomialNormSq α (2 * i + 1) *
            ‖NormalizedWeightedBergmanSpace.taylorCoeff φ (2 * i + 1)‖ ^ 2) :=
          add_le_add (hs1.trans ht1) (hs2.trans ht2)
      _ = ‖φ‖ ^ 2 := (tsum_even_add_odd (f := fun n : ℕ ↦ bergmanMonomialNormSq α n *
            ‖NormalizedWeightedBergmanSpace.taylorCoeff φ n‖ ^ 2)
            hφ_e hφ_o).trans hparseval_φ.tsum_eq
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (bergmanMonomialNormSq_pos hβ n).le
    (sq_nonneg _)) hsum_all]
  refine ENNReal.ofReal_le_ofReal ?_; rw [htsum_split]
  calc _ ≤ bergmanModelMultiplierExponent α β *
          ((∑ i ∈ Finset.range N, bergmanMonomialNormSq α (2 * i) * ‖a' (2 * i)‖ ^ 2) +
            (∑ i ∈ Finset.range N,
              bergmanMonomialNormSq α (2 * i + 1) * ‖a' (2 * i + 1)‖ ^ 2)) := by
        rw [mul_add]; exact add_le_add he_le ho_le
    _ ≤ bergmanModelMultiplierExponent α β * ‖φ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_φ (bergmanModelMultiplierExponent_nonneg hα hαβ)

private lemma lintegral_one_sub_sq_cpow_mul_le {α β : ℝ} (hα : -1 < α) (hαβ : α < β)
    (φ : NormalizedWeightedBergmanSpace 2 α) :
    ∫⁻ z, ‖(1 - z ^ 2) ^ (-((β - α) / 2 : ℂ)) * φ z‖ₑ ^ 2
        ∂normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal (bergmanModelMultiplierExponent α β * ‖φ‖ ^ 2) := by
  let g₀ : ℂ → ℂ := fun z ↦ (1 - z ^ 2) ^ (-(((β - α) / 2 : ℝ) : ℂ))
  have hg₀_eq : ∀ z : ℂ, (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ)) = g₀ z := fun z ↦ by simp [g₀]
  simp_rw [hg₀_eq]
  have hg₀_diff : DifferentiableOn ℂ g₀ (ball (0 : ℂ) 1) :=
    one_sub_sq_cpow_differentiableOn ((β - α) / 2)
  let F_seq : ℕ → ℂ → ℝ≥0∞ := fun N z ↦ (ball (0 : ℂ) 1).indicator (fun z ↦
    ‖g₀ z * ∑ m ∈ Finset.range N, NormalizedWeightedBergmanSpace.taylorCoeff φ m * z ^ m‖ₑ ^ 2) z
  let F_lim : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ‖g₀ z * φ z‖ₑ ^ 2)
  have hF_meas : ∀ N : ℕ, AEMeasurable (F_seq N) (normalizedWeightedDiskAreaMeasure β) := fun N ↦
    (measurable_ball_indicator_enorm_sq (hg₀_diff.continuousOn.mul
      (by fun_prop : Continuous fun z : ℂ ↦ ∑ m ∈ Finset.range N,
        NormalizedWeightedBergmanSpace.taylorCoeff φ m * z ^ m).continuousOn)).aemeasurable
  have hF_tend : ∀ z : ℂ, Tendsto (fun N ↦ F_seq N z) atTop (𝓝 (F_lim z)) := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [F_seq, F_lim, indicator_of_mem hz, enorm_sq_eq_ofReal_norm_sq]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_norm.continuousAt.tendsto.comp ((tendsto_const_nhds (x := g₀ z)).mul
          (NormalizedWeightedBergmanSpace.hasSum_taylorCoeff_mul_pow φ hz
            ).tendsto_sum_nat)).pow 2)
    · simp [F_seq, F_lim, indicator_of_notMem hz]
  have hliminf : ∫⁻ z, F_lim z ∂normalizedWeightedDiskAreaMeasure β ≤
      liminf (fun N ↦ ∫⁻ z, F_seq N z ∂normalizedWeightedDiskAreaMeasure β) atTop := by
    have heq_lim : F_lim = fun z ↦ liminf (fun N ↦ F_seq N z) atTop := by
      ext z; exact (hF_tend z).liminf_eq.symm
    rw [heq_lim]; exact MeasureTheory.lintegral_liminf_le' hF_meas
  have hae_lim : (∫⁻ z, ‖g₀ z * φ z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β) =
      ∫⁻ z, F_lim z ∂normalizedWeightedDiskAreaMeasure β :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure β).mono fun z hz ↦ by
      simp [F_lim, hz])
  rw [hae_lim]
  have hN_bound : ∀ N : ℕ, ∫⁻ z, F_seq N z ∂normalizedWeightedDiskAreaMeasure β ≤
      ENNReal.ofReal (bergmanModelMultiplierExponent α β * ‖φ‖ ^ 2) := fun N ↦ by
    simpa only [F_seq, hg₀_eq] using lintegral_one_sub_sq_cpow_partialSum_le hα hαβ φ N
  exact hliminf.trans (liminf_le_of_frequently_le (Eventually.of_forall hN_bound).frequently)

/-- The model function $g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ is a Bergman multiplier
from $A_\alpha^2(\mathbb{D})$ into $A_\beta^2(\mathbb{D})$ for `-1 < α < β`. -/
theorem isBergmanMultiplier_one_sub_sq_cpow {α β : ℝ} (hα : -1 < α) (hαβ : α < β) :
    IsBergmanMultiplier α β (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) := by
  rw [isBergmanMultiplier_def]
  refine ⟨by simpa using one_sub_sq_cpow_differentiableOn ((β - α) / 2),
    Real.sqrt (bergmanModelMultiplierExponent α β), Real.sqrt_nonneg _, fun φ ↦ ?_⟩
  rw [mul_pow, Real.sq_sqrt (bergmanModelMultiplierExponent_nonneg hα hαβ)]
  exact lintegral_one_sub_sq_cpow_mul_le hα hαβ φ

/-- Sharp squared-norm upper bound for the model multiplier
$g_0(z) = (1 - z^2)^{-(\beta - \alpha)/2}$ in $M_{\alpha,\beta}$ (`-1 < α < β`):
`bergmanMultiplierNorm α β g₀ ^ 2 ≤ bergmanModelMultiplierExponent α β`. -/
theorem bergmanMultiplierNorm_one_sub_sq_cpow_sq_le {α β : ℝ} (hα : -1 < α) (hαβ : α < β) :
    bergmanMultiplierNorm α β (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) ^ 2 ≤
      bergmanModelMultiplierExponent α β := by
  have hE_nn := bergmanModelMultiplierExponent_nonneg hα hαβ
  have hnorm_le : bergmanMultiplierNorm α β
      (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) ≤
      Real.sqrt (bergmanModelMultiplierExponent α β) := by
    refine bergmanMultiplierNorm_le_of_forall (Real.sqrt_nonneg _) fun φ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hE_nn]
    exact lintegral_one_sub_sq_cpow_mul_le hα hαβ φ
  calc bergmanMultiplierNorm α β (fun z : ℂ ↦ (1 - z ^ 2) ^ (-((β - α) / 2 : ℂ))) ^ 2
      ≤ (Real.sqrt (bergmanModelMultiplierExponent α β)) ^ 2 :=
        pow_le_pow_left₀ (bergmanMultiplierNorm_nonneg _ _ _) hnorm_le 2
    _ = bergmanModelMultiplierExponent α β := Real.sq_sqrt hE_nn

end ModelMultiplier

end Complex
