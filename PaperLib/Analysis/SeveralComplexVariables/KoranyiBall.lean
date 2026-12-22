/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Korányi Non-Isotropic Triangle Inequality and Boundary Ball Volume Bounds

This module develops the non-isotropic Korányi metric geometry on the closed unit ball and unit
sphere of complex inner product spaces:

* The Korányi–Rudin non-isotropic triangle inequality on the closed unit ball of any complex inner
  product space (`Complex.koranyi_triangle_ineq`) and its quadratic quasi-triangle corollary
  (`Complex.norm_one_sub_inner_le_two_mul_add`).
* Two-sided volume bounds `≍ δ ^ n` (`0 < δ ≤ 2`) for non-isotropic Korányi balls
  `Q(ζ, δ) = {ξ ∈ S_n : ‖1 - ⟪ζ, ξ⟫_ℂ‖ ≤ δ}` on the complex unit sphere `S_n`
  (`Complex.koranyiBall_measure_bounds`).

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Complex

private lemma one_sub_norm_le_norm_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma integrable_sum_range {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : ℕ → α → F} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) → Integrable (fun x ↦ ∑ k ∈ Finset.range N, f k x) μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add
      (hf N (Nat.lt_succ_self N))

private lemma integral_sum_range {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → α → F} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) →
      ∫ x, (∑ k ∈ Finset.range N, f k x) ∂μ = ∑ k ∈ Finset.range N, ∫ x, f k x ∂μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
        (hf N (Nat.lt_succ_self N)),
      integral_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

/-! ### 1. Korányi–Rudin non-isotropic triangle inequality -/

section KoranyiTriangle

/-- The Korányi–Rudin non-isotropic triangle inequality on the closed unit ball of any complex
inner product space: `√‖1 - ⟪x, y⟫_ℂ‖ ≤ √‖1 - ⟪x, z⟫_ℂ‖ + √‖1 - ⟪z, y⟫_ℂ‖`. -/
theorem koranyi_triangle_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    Real.sqrt ‖1 - ⟪x, y⟫_ℂ‖ ≤ Real.sqrt ‖1 - ⟪x, z⟫_ℂ‖ + Real.sqrt ‖1 - ⟪z, y⟫_ℂ‖ := by
  set a : ℂ := 1 - ⟪x, z⟫_ℂ
  set b : ℂ := 1 - ⟪z, y⟫_ℂ
  set c : ℂ := 1 - ⟪x, y⟫_ℂ
  set t : ℝ := 1 - ‖z‖ ^ 2
  have ht : 0 ≤ t := by dsimp only [t]; nlinarith [norm_nonneg z]
  have hid : a + b - c = ⟪x - z, y - z⟫_ℂ + (t : ℂ) := by
    dsimp only [a, b, c, t]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      RCLike.ofReal_eq_complex_ofReal]
    ring
  have hxz : ‖x - z‖ ^ 2 + t ≤ 2 * ‖a‖ := by
    have hns : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, z⟫_ℂ).re + ‖z‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) x z
    have hre : 1 - (⟪x, z⟫_ℂ).re ≤ ‖a‖ := by simpa [a] using Complex.re_le_norm a
    dsimp only [t]; nlinarith [norm_nonneg x]
  have hyz : ‖y - z‖ ^ 2 + t ≤ 2 * ‖b‖ := by
    have hns : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * RCLike.re ⟪y, z⟫_ℂ + ‖z‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) y z
    have hsym : RCLike.re ⟪y, z⟫_ℂ = (⟪z, y⟫_ℂ).re := by
      simpa using inner_re_symm (𝕜 := ℂ) y z
    have hre : 1 - (⟪z, y⟫_ℂ).re ≤ ‖b‖ := by simpa [b] using Complex.re_le_norm b
    rw [hsym] at hns; dsimp only [t]; nlinarith [norm_nonneg y]
  have hcs : ‖a + b - c‖ ≤ 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by
    have h1 : ‖a + b - c‖ ≤ ‖x - z‖ * ‖y - z‖ + t := by
      rw [hid]
      have htri := norm_add_le ⟪x - z, y - z⟫_ℂ (t : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ht] at htri
      linarith [norm_inner_le_norm (𝕜 := ℂ) (x - z) (y - z)]
    have h2 : (‖x - z‖ * ‖y - z‖ + t) ^ 2 ≤ (2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖)) ^ 2 := by
      have hsq : (‖x - z‖ * ‖y - z‖ + t) ^ 2 ≤ (‖x - z‖ ^ 2 + t) * (‖y - z‖ ^ 2 + t) := by
        nlinarith [sq_nonneg (‖x - z‖ - ‖y - z‖), ht]
      have hprod : (‖x - z‖ ^ 2 + t) * (‖y - z‖ ^ 2 + t) ≤ (2 * ‖a‖) * (2 * ‖b‖) :=
        mul_le_mul hxz hyz (by positivity) (by positivity)
      have hrhs : (2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖)) ^ 2 = (2 * ‖a‖) * (2 * ‖b‖) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b)]; ring
      linarith
    have hnn : 0 ≤ 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by positivity
    have h3 : ‖x - z‖ * ‖y - z‖ + t ≤ 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by
      nlinarith [mul_nonneg (norm_nonneg (x - z)) (norm_nonneg (y - z)), ht]
    exact h1.trans h3
  have hc_le : ‖c‖ ≤ (Real.sqrt ‖a‖ + Real.sqrt ‖b‖) ^ 2 := by
    have h1 : ‖c‖ ≤ ‖a + b‖ + ‖a + b - c‖ := by
      simpa [sub_sub_cancel] using norm_sub_le (a + b) (a + b - c)
    have hsq : (Real.sqrt ‖a‖ + Real.sqrt ‖b‖) ^ 2 =
        ‖a‖ + ‖b‖ + 2 * (Real.sqrt ‖a‖ * Real.sqrt ‖b‖) := by
      rw [add_sq, Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b)]; ring
    linarith [norm_add_le a b]
  calc Real.sqrt ‖c‖
      ≤ Real.sqrt ((Real.sqrt ‖a‖ + Real.sqrt ‖b‖) ^ 2) := Real.sqrt_le_sqrt hc_le
    _ = Real.sqrt ‖a‖ + Real.sqrt ‖b‖ :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Quadratic quasi-triangle inequality for the non-isotropic Korányi pseudo-distance on the closed
unit ball of any complex inner product space:
`‖1 - ⟪x, y⟫_ℂ‖ ≤ 2 * (‖1 - ⟪x, z⟫_ℂ‖ + ‖1 - ⟪z, y⟫_ℂ‖)`. -/
theorem norm_one_sub_inner_le_two_mul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y z : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖1 - ⟪x, y⟫_ℂ‖ ≤ 2 * (‖1 - ⟪x, z⟫_ℂ‖ + ‖1 - ⟪z, y⟫_ℂ‖) := by
  have hsq : (Real.sqrt ‖1 - ⟪x, y⟫_ℂ‖) ^ 2 ≤
      (Real.sqrt ‖1 - ⟪x, z⟫_ℂ‖ + Real.sqrt ‖1 - ⟪z, y⟫_ℂ‖) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (koranyi_triangle_ineq hx hy hz) 2
  rw [Real.sq_sqrt (norm_nonneg _), add_sq, Real.sq_sqrt (norm_nonneg _),
    Real.sq_sqrt (norm_nonneg _)] at hsq
  nlinarith [sq_nonneg (Real.sqrt ‖1 - ⟪x, z⟫_ℂ‖ - Real.sqrt ‖1 - ⟪z, y⟫_ℂ‖),
    Real.sq_sqrt (norm_nonneg (1 - ⟪x, z⟫_ℂ)), Real.sq_sqrt (norm_nonneg (1 - ⟪z, y⟫_ℂ))]

end KoranyiTriangle

/-! ### 2. Korányi ball measure bounds on `S_n` -/

section KoranyiBallMeasure

private lemma sum_half_pow_le_two (N : ℕ) : ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k ≤ 2 := by
  have hsum : ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k = 2 - 2 * ((2 : ℝ)⁻¹) ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hsum]
  have hnn : (0 : ℝ) ≤ 2 * ((2 : ℝ)⁻¹) ^ N := by positivity
  linarith

private lemma inv_pow_succ_eq_rpow_neg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (n + 1))⁻¹ = x ^ (-((n : ℝ) + 1)) := by
  rw [Real.rpow_neg hx, ← Real.rpow_natCast x (n + 1), Nat.cast_add, Nat.cast_one]

/-- Two-sided volume bounds `≍ δ ^ n` for non-isotropic Korányi balls on `S_n` (`n ≠ 0`). -/
theorem koranyiBall_measure_bounds {n : ℕ} [NeZero n] :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ ζ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) 2,
        C₁ * δ ^ n ≤
          (unitSphereMeasure n).real
            {ξ | ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ δ} ∧
        (unitSphereMeasure n).real
            {ξ | ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ δ} ≤
          C₂ * δ ^ n := by
  obtain ⟨A₁, hA₁, A₂, hA₂, hSph⟩ := forelliRudin_sphere_pos (n := n) (c := 1) one_pos
  set Q : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ →
      Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    fun ζ t ↦ {ξ | ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t}
  have hQ_meas : ∀ ζ t, MeasurableSet (Q ζ t) := fun ζ t ↦
    (isClosed_le (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
      continuous_const).measurableSet
  have hkern_int : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))) (unitSphereMeasure n) := by
    intro w hw
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (by simpa [mem_ball_zero_iff] using hw)
    refine Continuous.integrable_of_hasCompactSupport
      (Continuous.rpow_const
        (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
        fun ξ ↦ Or.inl (h1w.trans_le
          (one_sub_norm_le_norm_one_sub_inner (norm_eq_of_mem_sphere ξ).le)).ne')
      (HasCompactSupport.of_compactSpace _)
  -- Step 1: Upper bound `(unitSphereMeasure n).real (Q ζ t) ≤ C₂ * t ^ n` for ALL `t > 0`.
  set C₂ : ℝ := max 1 (A₂ * (2 : ℝ) ^ (n + 1))
  have hC₂ : 0 < C₂ := lt_max_of_lt_left one_pos
  have hupper : ∀ ζ, ∀ t : ℝ, 0 < t → (unitSphereMeasure n).real (Q ζ t) ≤ C₂ * t ^ n := by
    intro ζ t ht
    by_cases ht1 : 1 ≤ t
    · have hm1 : (unitSphereMeasure n).real (Q ζ t) ≤ 1 := by
        simpa [Measure.real_def] using
          ENNReal.toReal_mono (measure_ne_top (unitSphereMeasure n) univ)
            (measure_mono (subset_univ (Q ζ t)))
      have htn : (1 : ℝ) ≤ t ^ n := one_le_pow₀ ht1
      calc (unitSphereMeasure n).real (Q ζ t)
          ≤ 1 := hm1
        _ ≤ 1 * t ^ n := by linarith
        _ ≤ C₂ * t ^ n := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le n)
    · push Not at ht1
      set w : EuclideanSpace ℂ (Fin n) := ((1 - t : ℝ) : ℂ) • (ζ : EuclideanSpace ℂ (Fin n))
      have hw_norm : ‖w‖ = 1 - t := by
        dsimp only [w]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          norm_eq_of_mem_sphere ζ, mul_one]
      have hw_ball : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_ball_zero_iff, hw_norm]; linarith
      have h1w2 : t ≤ 1 - ‖w‖ ^ 2 := by rw [hw_norm]; nlinarith
      have hSph_w := (hSph w hw_ball).2
      have hbound_w : ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
          ∂(unitSphereMeasure n) ≤ A₂ * t⁻¹ := by
        have hinv : (1 - ‖w‖ ^ 2) ^ (-1 : ℝ) ≤ t⁻¹ := by
          rw [Real.rpow_neg_one]; exact inv_anti₀ ht h1w2
        exact hSph_w.trans (mul_le_mul_of_nonneg_left hinv hA₂.le)
      have hpt : ∀ ξ ∈ Q ζ t,
          ((2 * t) ^ (n + 1))⁻¹ ≤
            ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1)) := by
        intro ξ hξ
        have hdiff : 1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
            (1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ) +
              (t : ℂ) * ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          dsimp only [w]
          rw [inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hnorm_le : ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 2 * t := by
          rw [hdiff]
          have htri := norm_add_le
            (1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ)
            ((t : ℂ) * ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ)
          have hcs : ‖⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 1 := by
            have h := norm_inner_le_norm (𝕜 := ℂ) (ζ : EuclideanSpace ℂ (Fin n))
              (ξ : EuclideanSpace ℂ (Fin n))
            rw [norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere ξ, mul_one] at h; exact h
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at htri
          have hξ' : ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)),
              (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t := hξ
          nlinarith
        have hpos : 0 < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ :=
          lt_of_lt_of_le (by linarith : 0 < 1 - ‖w‖)
            (one_sub_norm_le_norm_one_sub_inner (norm_eq_of_mem_sphere ξ).le)
        have h2t_pos : 0 ≤ 2 * t := by linarith
        rw [inv_pow_succ_eq_rpow_neg h2t_pos n]
        exact Real.rpow_le_rpow_of_nonpos hpos hnorm_le (by linarith)
      have hmarkov : ((2 * t) ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ t) ≤ A₂ * t⁻¹ := by
        have h1 : ∫ _ in Q ζ t, ((2 * t) ^ (n + 1))⁻¹ ∂(unitSphereMeasure n) ≤
            ∫ ξ in Q ζ t, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
              ∂(unitSphereMeasure n) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (hkern_int w hw_ball).integrableOn (hQ_meas ζ t) hpt
        have h2 : ∫ ξ in Q ζ t, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
              ∂(unitSphereMeasure n) ≤
            ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
              ∂(unitSphereMeasure n) := by
          calc ∫ ξ in Q ζ t, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
                ∂(unitSphereMeasure n)
              ≤ ∫ ξ in univ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
                ∂(unitSphereMeasure n) :=
                setIntegral_mono_set (hkern_int w hw_ball).integrableOn
                  (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  (Eventually.of_forall (subset_univ _))
            _ = ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
                ∂(unitSphereMeasure n) := setIntegral_univ
        rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
        exact (h1.trans h2).trans hbound_w
      have h2tn : 0 < (2 * t) ^ (n + 1) := pow_pos (by linarith) (n + 1)
      have hmul := mul_le_mul_of_nonneg_left hmarkov h2tn.le
      have hcancel : (2 * t) ^ (n + 1) *
          (((2 * t) ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ t)) =
          (unitSphereMeasure n).real (Q ζ t) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2tn.ne', one_mul]
      have hrhs : (2 * t) ^ (n + 1) * (A₂ * t⁻¹) = (A₂ * (2 : ℝ) ^ (n + 1)) * t ^ n := by
        rw [mul_pow, pow_succ t n]; field_simp [ht.ne']
      rw [hcancel, hrhs] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht.le n))
  -- Step 2: Lower bound via dyadic shell decomposition of `(Q ζ δ)ᶜ`.
  set ε : ℝ := min (4 : ℝ)⁻¹ (A₁ / (4 * C₂ * (4 : ℝ) ^ (n + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le4 : ε ≤ (4 : ℝ)⁻¹ := min_le_left _ _
  have hε_leA : ε ≤ A₁ / (4 * C₂ * (4 : ℝ) ^ (n + 1)) := min_le_right _ _
  refine ⟨A₁ * ε ^ n / 4, by positivity, C₂, hC₂, fun ζ δ hδ ↦ ?_⟩
  refine ⟨?_, hupper ζ δ hδ.1⟩
  set t : ℝ := ε * δ
  have ht_pos : 0 < t := mul_pos hε_pos hδ.1
  have ht_le_half : t ≤ (2 : ℝ)⁻¹ := by dsimp only [t]; nlinarith [hδ.1, hδ.2]
  set w : EuclideanSpace ℂ (Fin n) := ((1 - t : ℝ) : ℂ) • (ζ : EuclideanSpace ℂ (Fin n))
  have hw_norm : ‖w‖ = 1 - t := by
    dsimp only [w]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      norm_eq_of_mem_sphere ζ, mul_one]
  have hw_ball : w ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, hw_norm]; linarith
  set g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ := fun ξ ↦
    ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) + 1))
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hg_int : Integrable g (unitSphereMeasure n) := hkern_int w hw_ball
  have htotal_low : A₁ / (2 * t) ≤ ∫ ξ, g ξ ∂(unitSphereMeasure n) := by
    have h1w2_le : 1 - ‖w‖ ^ 2 ≤ 2 * t := by rw [hw_norm]; nlinarith
    have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by rw [hw_norm]; nlinarith
    have hinv : (2 * t)⁻¹ ≤ (1 - ‖w‖ ^ 2) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; exact inv_anti₀ h1w2_pos h1w2_le
    calc A₁ / (2 * t) = A₁ * (2 * t)⁻¹ := div_eq_mul_inv _ _
      _ ≤ A₁ * (1 - ‖w‖ ^ 2) ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hinv hA₁.le
      _ ≤ ∫ ξ, g ξ ∂(unitSphereMeasure n) := (hSph w hw_ball).1
  have hsplit := (integral_add_compl (hQ_meas ζ δ) hg_int).symm
  have hQ_up : ∫ ξ in Q ζ δ, g ξ ∂(unitSphereMeasure n) ≤
      (t ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ δ) := by
    have hpt : ∀ ξ ∈ Q ζ δ, g ξ ≤ (t ^ (n + 1))⁻¹ := fun ξ _ ↦ by
      have hge : t ≤ ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        have h := one_sub_norm_le_norm_one_sub_inner (x := w)
          (y := (ξ : EuclideanSpace ℂ (Fin n))) (norm_eq_of_mem_sphere ξ).le
        rw [hw_norm] at h; linarith
      rw [inv_pow_succ_eq_rpow_neg ht_pos.le n]
      exact Real.rpow_le_rpow_of_nonpos ht_pos hge (by linarith)
    have hmono := setIntegral_mono_on hg_int.integrableOn
      (integrableOn_const (measure_ne_top _ _)) (hQ_meas ζ δ) hpt
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  -- Bound the tail integral over `(Q ζ δ)ᶜ` by finitely many dyadic shells.
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have h2N : 2 / δ < (2 : ℝ) ^ N := by
    have hnat : (N : ℝ) < (2 : ℝ) ^ N := by
      have : N < 2 ^ N := Nat.lt_two_pow_self
      exact_mod_cast this
    exact hN.trans hnat
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero] at h2N
    have : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ.1]; linarith [hδ.2]
    linarith
  set S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := fun k ↦
    {ξ | (2 : ℝ) ^ k * δ < ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)),
        (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
      ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
        (2 : ℝ) ^ (k + 1) * δ}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (isOpen_lt continuous_const
      (continuous_const.sub (continuous_const.inner
        continuous_subtypeVal)).norm).measurableSet.inter
    (isClosed_le (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
      continuous_const).measurableSet
  have hcover : ∀ ξ ∈ (Q ζ δ)ᶜ, ∃ k ∈ Finset.range N, ξ ∈ S k := by
    intro ξ hξ
    set d : ℝ := ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
    have hd_gt : δ < d := not_le.mp hξ
    have hd_le2 : d ≤ 2 := by
      have htri := norm_sub_le (1 : ℂ)
        ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (ζ : EuclideanSpace ℂ (Fin n))
        (ξ : EuclideanSpace ℂ (Fin n))
      rw [norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere ξ, mul_one] at hcs
      rw [norm_one] at htri; linarith
    have hd_ltN : d < (2 : ℝ) ^ N * δ := by
      have h2lt : 2 < (2 : ℝ) ^ N * δ := (div_lt_iff₀ hδ.1).mp h2N
      linarith
    set T : Finset ℕ := (Finset.range N).filter fun k ↦ (2 : ℝ) ^ k * δ < d
    have hT_ne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hN_pos, by simpa using hd_gt⟩⟩
    set k := T.max' hT_ne
    have hk_mem : k ∈ T := Finset.max'_mem T hT_ne
    have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_gt : (2 : ℝ) ^ k * δ < d := (Finset.mem_filter.mp hk_mem).2
    refine ⟨k, Finset.mem_range.mpr hk_lt, hk_gt, ?_⟩
    by_cases hkn : k + 1 < N
    · by_contra hgt
      have hmem1 : k + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, not_le.mp hgt⟩
      have hle := Finset.le_max' T (k + 1) hmem1
      omega
    · have hkeq : k + 1 = N := by omega
      rw [hkeq]; exact hd_ltN.le
  have hshell_bound : ∀ k,
      ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) ≤
        C₂ * (2 : ℝ) ^ (2 * n + 1) * δ⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
    intro k
    have hpt : ∀ ξ ∈ S k, g ξ ≤ (2 : ℝ) ^ (n + 1) * (((2 : ℝ) ^ k * δ) ^ (n + 1))⁻¹ := by
      intro ξ hξ
      have hdiff : 1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
          (1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ) -
            (t : ℂ) * ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
        dsimp only [w]
        rw [inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]; ring
      have hcs : ‖⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 1 := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (ζ : EuclideanSpace ℂ (Fin n))
          (ξ : EuclideanSpace ℂ (Fin n))
        rw [norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere ξ, mul_one] at h; exact h
      have htri := norm_sub_le (1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ)
        ((t : ℂ) * ⟪(ζ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ)
      rw [← hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at htri
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hge : ((2 : ℝ) ^ k * δ) / 2 ≤ ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        have ht_le : t ≤ δ / 4 := by dsimp only [t]; nlinarith [hδ.1]
        have hgt : (2 : ℝ) ^ k * δ < ‖1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)),
            (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := hξ.1
        nlinarith [ht_le, h2k_ge, hδ.1, hcs]
      have hhalf_pos : 0 < ((2 : ℝ) ^ k * δ) / 2 :=
        div_pos (mul_pos (pow_pos two_pos k) hδ.1) two_pos
      have hexp : (((2 : ℝ) ^ k * δ) / 2) ^ (-((n : ℝ) + 1)) =
          (2 : ℝ) ^ (n + 1) * (((2 : ℝ) ^ k * δ) ^ (n + 1))⁻¹ := by
        rw [← inv_pow_succ_eq_rpow_neg hhalf_pos.le n, div_pow, inv_div, div_eq_mul_inv]
      rw [← hexp]
      exact Real.rpow_le_rpow_of_nonpos hhalf_pos hge (by linarith)
    have hmono := setIntegral_mono_on hg_int.integrableOn
      (integrableOn_const (measure_ne_top _ _)) (hS_meas k) hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have h2kd_pos : 0 < (2 : ℝ) ^ (k + 1) * δ := mul_pos (pow_pos two_pos (k + 1)) hδ.1
    have hmeas_Sk : (unitSphereMeasure n).real (S k) ≤ C₂ * ((2 : ℝ) ^ (k + 1) * δ) ^ n := by
      have hsub : S k ⊆ Q ζ ((2 : ℝ) ^ (k + 1) * δ) := fun ξ hξ ↦ hξ.2
      have hle : (unitSphereMeasure n).real (S k) ≤
          (unitSphereMeasure n).real (Q ζ ((2 : ℝ) ^ (k + 1) * δ)) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      exact hle.trans (hupper ζ ((2 : ℝ) ^ (k + 1) * δ) h2kd_pos)
    have hpref_nn : 0 ≤ (2 : ℝ) ^ (n + 1) * (((2 : ℝ) ^ k * δ) ^ (n + 1))⁻¹ :=
      mul_nonneg (pow_nonneg two_pos.le _)
        (inv_nonneg.mpr (pow_nonneg (mul_nonneg (pow_nonneg two_pos.le k) hδ.1.le) _))
    refine hmono.trans ((mul_le_mul_of_nonneg_left hmeas_Sk hpref_nn).trans_eq ?_)
    have h2k : (2 : ℝ) ^ k ≠ 0 := (pow_pos two_pos k).ne'
    rw [mul_pow, mul_pow, pow_succ (2 : ℝ) k, mul_pow, pow_succ (2 : ℝ) n,
      pow_succ ((2 : ℝ) ^ k) n, pow_succ δ n, inv_pow, show 2 * n + 1 = n + 1 + n by omega,
      pow_add (2 : ℝ) (n + 1) n, pow_succ (2 : ℝ) n]
    field_simp [h2k, hδ.1.ne', two_ne_zero]
  have htail_up : ∫ ξ in (Q ζ δ)ᶜ, g ξ ∂(unitSphereMeasure n) ≤
      C₂ * (4 : ℝ) ^ (n + 1) * δ⁻¹ := by
    have hind_le : ∀ ξ, (Q ζ δ)ᶜ.indicator g ξ ≤ ∑ k ∈ Finset.range N, (S k).indicator g ξ := by
      intro ξ
      by_cases hξ : ξ ∈ (Q ζ δ)ᶜ
      · rw [indicator_of_mem hξ]
        obtain ⟨k, hk, hξk⟩ := hcover ξ hξ
        have hsingle : (S k).indicator g ξ ≤ ∑ j ∈ Finset.range N, (S j).indicator g ξ :=
          Finset.single_le_sum (f := fun j ↦ (S j).indicator g ξ)
            (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _) hk
        rwa [indicator_of_mem hξk] at hsingle
      · rw [indicator_of_notMem hξ]
        exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _
    have hsum_le : ∫ ξ in (Q ζ δ)ᶜ, g ξ ∂(unitSphereMeasure n) ≤
        ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) := by
      rw [← integral_indicator (hQ_meas ζ δ).compl]
      have hsum_int : ∀ M : ℕ, Integrable (fun ξ ↦ ∑ k ∈ Finset.range M, (S k).indicator g ξ)
          (unitSphereMeasure n) := fun M ↦ by
        induction M with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact integrable_zero _ _ _
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hg_int.indicator (hS_meas m))
      calc ∫ ξ, (Q ζ δ)ᶜ.indicator g ξ ∂(unitSphereMeasure n)
          ≤ ∫ ξ, (∑ k ∈ Finset.range N, (S k).indicator g ξ) ∂(unitSphereMeasure n) :=
            integral_mono (hg_int.indicator (hQ_meas ζ δ).compl) (hsum_int N) hind_le
        _ = ∑ k ∈ Finset.range N, ∫ ξ, (S k).indicator g ξ ∂(unitSphereMeasure n) :=
            integral_sum_range N fun k _ ↦ hg_int.indicator (hS_meas k)
        _ = ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) := by
            refine Finset.sum_congr rfl fun k _ ↦ integral_indicator (hS_meas k)
    have hcoeff_nn : 0 ≤ C₂ * (2 : ℝ) ^ (2 * n + 1) * δ⁻¹ :=
      mul_nonneg (mul_nonneg hC₂.le (pow_nonneg two_pos.le _)) (inv_nonneg.mpr hδ.1.le)
    calc ∫ ξ in (Q ζ δ)ᶜ, g ξ ∂(unitSphereMeasure n)
        ≤ ∑ k ∈ Finset.range N, C₂ * (2 : ℝ) ^ (2 * n + 1) * δ⁻¹ * ((2 : ℝ)⁻¹) ^ k :=
          hsum_le.trans (Finset.sum_le_sum fun k _ ↦ hshell_bound k)
      _ = C₂ * (2 : ℝ) ^ (2 * n + 1) * δ⁻¹ * ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * (2 : ℝ) ^ (2 * n + 1) * δ⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two N) hcoeff_nn
      _ = C₂ * (4 : ℝ) ^ (n + 1) * δ⁻¹ := by
          have h4 : (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 1) * 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
              show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ]
          rw [h4]; ring
  have htail_le_quarter : C₂ * (4 : ℝ) ^ (n + 1) * δ⁻¹ ≤ A₁ / (4 * t) := by
    have h1 : ε * (4 * C₂ * (4 : ℝ) ^ (n + 1)) ≤ A₁ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C₂ * (4 : ℝ) ^ (n + 1))).mp hε_leA
    have h2 : C₂ * (4 : ℝ) ^ (n + 1) * (4 * t) ≤ A₁ * δ := by
      dsimp only [t]; nlinarith [hδ.1]
    rw [mul_comm, ← div_eq_inv_mul, div_le_div_iff₀ hδ.1 (by positivity)]
    linarith
  have hrem : A₁ / (4 * t) ≤ (t ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ δ) := by
    have hmid : A₁ / (2 * t) ≤
        (t ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ δ) + A₁ / (4 * t) := by
      linarith [htotal_low, hsplit, hQ_up, htail_up, htail_le_quarter]
    linarith [show A₁ / (2 * t) - A₁ / (4 * t) = A₁ / (4 * t) by field_simp [ht_pos.ne']; ring]
  have hfinal := mul_le_mul_of_nonneg_left hrem (pow_nonneg ht_pos.le (n + 1))
  have hlhs : t ^ (n + 1) * (A₁ / (4 * t)) = (A₁ * ε ^ n / 4) * δ ^ n := by
    dsimp only [t]; rw [pow_succ, mul_pow]; field_simp [hε_pos.ne', hδ.1.ne']
  have hrhs : t ^ (n + 1) * ((t ^ (n + 1))⁻¹ * (unitSphereMeasure n).real (Q ζ δ)) =
      (unitSphereMeasure n).real (Q ζ δ) := by
    rw [← mul_assoc, mul_inv_cancel₀ (pow_pos ht_pos (n + 1)).ne', one_mul]
  rwa [hlhs, hrhs] at hfinal

end KoranyiBallMeasure

end Complex
