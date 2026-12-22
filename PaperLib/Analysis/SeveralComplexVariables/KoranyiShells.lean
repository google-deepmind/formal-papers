/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.KoranyiBall
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Korányi Shells and Dyadic Spherical Estimates on the Complex Unit Sphere

This module provides the automorphism transformation identity, dyadic Korányi shell and exterior
estimates, and annular lower bounds on `S_n = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`
(`n ≥ 1`) with normalized surface probability measure `Complex.unitSphereMeasure n`:

* `Complex.twoPointIntegral_ballAutomorphism_eq`: Möbius change of variables transforming a
  two-point Forelli–Rudin integral on `S_n`.
* `Complex.setIntegral_inner_rpow_le_of_lt`: subcritical (`0 ≤ s < n`) Korányi ball integral
  bound `≲ R ^ (n - s)`.
* `Complex.setIntegral_inner_rpow_gt_of_eq`: critical (`s = n`) exterior Korányi integral bound
  `≲ log (exp 1 / R)`.
* `Complex.setIntegral_inner_rpow_gt_of_gt`: supercritical (`n < s`) exterior Korányi integral
  bound `≲ R ^ (n - s)`.
* `Complex.integral_twoPoint_split_le`: Korányi-ball splitting bound for two-point kernels.
* `Complex.exists_koranyiAnnuli_lower`: Korányi-annulus logarithmic lower bound criterion.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Complex

/-! ### 1. Private algebraic, norm, and integrability helpers -/

section Helpers

private lemma norm_one_sub_inner_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) :
    ‖1 - ⟪x, y⟫_ℂ‖ = ‖1 - ⟪y, x⟫_ℂ‖ := by
  have h := Complex.norm_conj (1 - ⟪x, y⟫_ℂ)
  rw [map_sub, map_one, inner_conj_symm] at h
  exact h.symm

private lemma one_sub_norm_le_norm_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_one_sub_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner hy)

private lemma norm_one_sub_inner_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖1 - ⟪x, y⟫_ℂ‖ ≤ 2 := by
  have htri := norm_sub_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma rpow_neg_mul_rpow_neg_le_add {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ (-a) * y ^ (-b) ≤ x ^ (-(a + b)) + y ^ (-(a + b)) := by
  rcases le_total x y with hxy | hyx
  · have hyb : y ^ (-b) ≤ x ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hb)
    have hmul : x ^ (-a) * y ^ (-b) ≤ x ^ (-a) * x ^ (-b) :=
      mul_le_mul_of_nonneg_left hyb (Real.rpow_nonneg hx.le _)
    rw [← Real.rpow_add hx, show -a + -b = -(a + b) by ring] at hmul
    exact hmul.trans (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))
  · have hxa : x ^ (-a) ≤ y ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos hy hyx (neg_nonpos.mpr ha)
    have hmul : x ^ (-a) * y ^ (-b) ≤ y ^ (-a) * y ^ (-b) :=
      mul_le_mul_of_nonneg_right hxa (Real.rpow_nonneg hy.le _)
    rw [← Real.rpow_add hy, show -a + -b = -(a + b) by ring] at hmul
    exact hmul.trans (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsum : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  rw [← one_div, le_div_iff₀ h1r, mul_comm]
  linarith

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) → Integrable (fun x ↦ ∑ k ∈ Finset.range N, f k x) μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add
      (hf N (Nat.lt_succ_self N))

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} :
    ∀ N : ℕ, (∀ k < N, Integrable (f k) μ) →
      ∫ x, (∑ k ∈ Finset.range N, f k x) ∂μ = ∑ k ∈ Finset.range N, ∫ x, f k x ∂μ
  | 0, _ => by simp
  | N + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
        (hf N (Nat.lt_succ_self N)),
      integral_sum_range N fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

private lemma continuous_norm_one_sub_inner_rpow {n : ℕ} {w : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (s : ℝ) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ s) :=
  Continuous.rpow_const
    (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
    fun ξ ↦ Or.inl (norm_one_sub_inner_pos hw (norm_eq_of_mem_sphere ξ).le).ne'

private lemma integrable_inner_rpow {n : ℕ} [NeZero n] {w : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (s : ℝ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ s) (unitSphereMeasure n) :=
  (continuous_norm_one_sub_inner_rpow hw s).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_twoPoint {n : ℕ} [NeZero n] {w u : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (hu : ‖u‖ < 1) (a b : ℝ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ a *
        ‖1 - ⟪u, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ b) (unitSphereMeasure n) :=
  ((continuous_norm_one_sub_inner_rpow hw a).mul
    (continuous_norm_one_sub_inner_rpow hu b)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_norm_one_sub_inner {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖) :=
  (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm

private lemma measurableSet_inner_le {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    MeasurableSet {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ r} :=
  (isClosed_le (continuous_norm_one_sub_inner w) continuous_const).measurableSet

private lemma measurableSet_inner_lt {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    MeasurableSet {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      r < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖} :=
  (isOpen_lt continuous_const (continuous_norm_one_sub_inner w)).measurableSet

private lemma measurableSet_inner_Ioc {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (a b : ℝ) :
    MeasurableSet {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      a < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ b} :=
  (measurableSet_inner_lt w a).inter (measurableSet_inner_le w b)

end Helpers

/-! ### 2. Automorphism transformation identity -/

section AutomorphismTransform

/-- **Automorphism change-of-variables identity** for two-point Forelli–Rudin integrals on `S_n`
(`n ≥ 1`): substituting `η = ballAutomorphism w ζ` expresses the `(δ, l)` two-point integral at
`(w, u)` in terms of `(2n - δ - l, l)` at `(w, ballAutomorphism w u)`. -/
theorem twoPointIntegral_ballAutomorphism_eq {n : ℕ} [NeZero n]
    {w u : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (δ l : ℝ) :
    ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
        ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) =
      ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) *
        ∫ ζ, ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (δ + l - 2 * (n : ℝ)) *
            ‖1 - ⟪ballAutomorphism w u, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l)
          ∂(unitSphereMeasure n) := by
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hwu_pos : 0 < ‖1 - ⟪w, u⟫_ℂ‖ := norm_one_sub_inner_pos hw_norm hu_norm.le
  set v : EuclideanSpace ℂ (Fin n) := ballAutomorphism w u
  have hv : v ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mapsTo_ballAutomorphism hw hu
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  let g : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦
    ‖1 - ⟪x, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪x, u⟫_ℂ‖ ^ (-l)
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ g (ballAutomorphism w x)
  have hcov := integral_unitSphereMeasure_comp_ballAutomorphism (n := n) hw f
  have hlhs : ∫ ξ, f (ballAutomorphism w (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫ η, g (η : EuclideanSpace ℂ (Fin n)) ∂(unitSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [f]
    rw [ballAutomorphism_invol hw_norm (norm_eq_of_mem_sphere ξ).le]
  rw [hlhs] at hcov
  rw [hcov, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have hζ_norm : ‖(ζ : EuclideanSpace ℂ (Fin n))‖ ≤ 1 := (norm_eq_of_mem_sphere ζ).le
  have hζw_pos : 0 < ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ :=
    norm_one_sub_inner_pos hw_norm hζ_norm
  have hvζ_pos : 0 < ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ :=
    norm_one_sub_inner_pos hv_norm hζ_norm
  have hid1 : ‖1 - ⟪ballAutomorphism w (ζ : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ =
      (1 - ‖w‖ ^ 2) / ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
    rw [norm_one_sub_inner_comm, one_sub_inner_ballAutomorphism_self hw_norm hζ_norm, norm_div,
      Complex.norm_real, Real.norm_of_nonneg h1w_pos.le]
  have hid2 : ‖1 - ⟪ballAutomorphism w (ζ : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ =
      ‖1 - ⟪w, u⟫_ℂ‖ * ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ /
        ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
    have hu_eq : u = ballAutomorphism w v := (ballAutomorphism_invol hw_norm hu_norm.le).symm
    have h1 := one_sub_inner_ballAutomorphism hw_norm hζ_norm hv_norm.le
    have h2 : 1 - ⟪w, v⟫_ℂ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪w, u⟫_ℂ) :=
      one_sub_inner_ballAutomorphism_self hw_norm hu_norm.le
    have hnum : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1w_pos.ne'
    have hwu_ne : 1 - ⟪w, u⟫_ℂ ≠ 0 := by
      simpa only [norm_ne_zero_iff] using hwu_pos.ne'
    have hwζ_ne : 1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), w⟫_ℂ ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_one_sub_inner_comm]
      exact hζw_pos.ne'
    conv_lhs => rw [hu_eq]
    rw [h1, h2]
    have hsimp :
        ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), v⟫_ℂ) /
            ((1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), w⟫_ℂ) *
              (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪w, u⟫_ℂ))) =
          (1 - ⟪w, u⟫_ℂ) * (1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), v⟫_ℂ) /
            (1 - ⟪(ζ : EuclideanSpace ℂ (Fin n)), w⟫_ℂ) := by
      field_simp [hnum, hwu_ne, hwζ_ne]
    rw [hsimp, norm_div, norm_mul, norm_one_sub_inner_comm (ζ : EuclideanSpace ℂ (Fin n)) v,
      norm_one_sub_inner_comm (ζ : EuclideanSpace ℂ (Fin n)) w]
  set a : ℝ := 1 - ‖w‖ ^ 2
  set b : ℝ := ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
  set c : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  set d : ℝ := ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
  change (a / b ^ 2) ^ n •
      (‖1 - ⟪ballAutomorphism w (ζ : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
        ‖1 - ⟪ballAutomorphism w (ζ : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)) =
    (a ^ ((n : ℝ) - δ) / c ^ l) * (b ^ (δ + l - 2 * (n : ℝ)) * d ^ (-l))
  rw [smul_eq_mul, hid1, hid2]
  have hjac : (a / b ^ 2) ^ n = a ^ (n : ℝ) * b ^ (-2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast (a / b ^ 2) n, Real.div_rpow h1w_pos.le (sq_nonneg b),
      div_eq_mul_inv, ← Real.rpow_natCast b 2, ← Real.rpow_mul hζw_pos.le,
      ← Real.rpow_neg hζw_pos.le]
    congr 1; ring_nf
  have hterm1 : (a / b) ^ (-δ) = a ^ (-δ) * b ^ δ := by
    rw [Real.div_rpow h1w_pos.le hζw_pos.le, div_eq_mul_inv, ← Real.rpow_neg hζw_pos.le, neg_neg]
  have hterm2 : (c * d / b) ^ (-l) = c ^ (-l) * (b ^ l * d ^ (-l)) := by
    rw [Real.div_rpow (mul_pos hwu_pos hvζ_pos).le hζw_pos.le,
      Real.mul_rpow hwu_pos.le hvζ_pos.le, div_eq_mul_inv, ← Real.rpow_neg hζw_pos.le, neg_neg]
    ring
  rw [hjac, hterm1, hterm2]
  have ha_pow : a ^ (n : ℝ) * a ^ (-δ) = a ^ ((n : ℝ) - δ) := by
    rw [← Real.rpow_add h1w_pos]; ring_nf
  have hb_pow : b ^ (-2 * (n : ℝ)) * b ^ δ * b ^ l = b ^ (δ + l - 2 * (n : ℝ)) := by
    rw [← Real.rpow_add hζw_pos, ← Real.rpow_add hζw_pos]; ring_nf
  have hc_pow : c ^ (-l) = (c ^ l)⁻¹ := Real.rpow_neg hwu_pos.le l
  calc a ^ (n : ℝ) * b ^ (-2 * (n : ℝ)) * (a ^ (-δ) * b ^ δ * (c ^ (-l) * (b ^ l * d ^ (-l))))
      = (a ^ (n : ℝ) * a ^ (-δ)) * c ^ (-l) *
          ((b ^ (-2 * (n : ℝ)) * b ^ δ * b ^ l) * d ^ (-l)) := by ring
    _ = (a ^ ((n : ℝ) - δ) / c ^ l) * (b ^ (δ + l - 2 * (n : ℝ)) * d ^ (-l)) := by
        rw [ha_pow, hb_pow, hc_pow, div_eq_mul_inv]

end AutomorphismTransform

/-! ### 3. Korányi measure bounds, dyadic shell estimates, and annular lower bounds -/

section KoranyiShells

private lemma exists_measure_inner_le_const {n : ℕ} [NeZero n] :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ t : ℝ, 0 < t →
      (unitSphereMeasure n).real
          {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
            ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t} ≤ C * t ^ n := by
  obtain ⟨_, _, K₂, hK₂, hK⟩ := koranyiBall_measure_bounds (n := n)
  refine ⟨max ((2 : ℝ) ^ n) ((4 : ℝ) ^ n * K₂), lt_max_of_lt_left (by positivity),
    fun w hw t ht ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t}
  by_cases ht_half : 1 / 2 ≤ t
  · have hm1 : (unitSphereMeasure n).real E ≤ 1 := by
      simpa [Measure.real_def] using
        ENNReal.toReal_mono (measure_ne_top (unitSphereMeasure n) univ)
          (measure_mono (subset_univ E))
    have htn : (1 : ℝ) ≤ (2 : ℝ) ^ n * t ^ n := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    exact hm1.trans (htn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le n)))
  · push Not at ht_half
    by_cases hE : E.Nonempty
    · obtain ⟨ξ₀, hξ₀⟩ := hE
      have hsub : E ⊆ {ξ | ‖1 - ⟪(ξ₀ : EuclideanSpace ℂ (Fin n)),
          (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 4 * t} := fun ξ hξ ↦ by
        have htri := norm_one_sub_inner_le_two_mul_add
          (x := (ξ₀ : EuclideanSpace ℂ (Fin n))) (y := (ξ : EuclideanSpace ℂ (Fin n))) (z := w)
          (norm_eq_of_mem_sphere ξ₀).le (norm_eq_of_mem_sphere ξ).le hw_norm.le
        rw [norm_one_sub_inner_comm (ξ₀ : EuclideanSpace ℂ (Fin n)) w] at htri
        have h1 : ‖1 - ⟪w, (ξ₀ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t := hξ₀
        have h2 : ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t := hξ
        exact htri.trans (by linarith)
      have hm_le : (unitSphereMeasure n).real E ≤
          (unitSphereMeasure n).real {ξ | ‖1 - ⟪(ξ₀ : EuclideanSpace ℂ (Fin n)),
            (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 4 * t} :=
        ENNReal.toReal_mono (measure_ne_top (unitSphereMeasure n) _) (measure_mono hsub)
      have hK_le := (hK ξ₀ (4 * t) ⟨by linarith, by linarith⟩).2
      have hpow : K₂ * (4 * t) ^ n = ((4 : ℝ) ^ n * K₂) * t ^ n := by
        rw [mul_pow]; ring
      rw [hpow] at hK_le
      exact hm_le.trans (hK_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (pow_nonneg ht.le n)))
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, measureReal_empty]
      positivity

private lemma setIntegral_le_sum_of_cover {n : ℕ}
    {E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)} (hE : MeasurableSet E)
    {g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hg_int : Integrable g (unitSphereMeasure n)) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    {N : ℕ} {S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)}
    (hS : ∀ k, MeasurableSet (S k))
    (hcover : ∀ ξ ∈ E, ∃ k ∈ Finset.range N, ξ ∈ S k)
    {f : ℕ → ℝ} (hf : ∀ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) ≤ f k) :
    ∫ ξ in E, g ξ ∂(unitSphereMeasure n) ≤ ∑ k ∈ Finset.range N, f k := by
  have hind_le : ∀ ξ, E.indicator g ξ ≤ ∑ k ∈ Finset.range N, (S k).indicator g ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · rw [indicator_of_mem hξ]
      obtain ⟨k, hk, hξk⟩ := hcover ξ hξ
      have h1 := Finset.single_le_sum (f := fun j ↦ (S j).indicator g ξ)
        (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _) hk
      rwa [indicator_of_mem hξk] at h1
    · rw [indicator_of_notMem hξ]
      exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _
  have hsum_le : ∫ ξ in E, g ξ ∂(unitSphereMeasure n) ≤
      ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) := by
    rw [← integral_indicator hE]
    calc ∫ ξ, E.indicator g ξ ∂(unitSphereMeasure n)
        ≤ ∫ ξ, (∑ k ∈ Finset.range N, (S k).indicator g ξ) ∂(unitSphereMeasure n) :=
          integral_mono (hg_int.indicator hE)
            (integrable_sum_range N fun k _ ↦ hg_int.indicator (hS k)) hind_le
      _ = ∑ k ∈ Finset.range N, ∫ ξ, (S k).indicator g ξ ∂(unitSphereMeasure n) :=
          integral_sum_range N fun k _ ↦ hg_int.indicator (hS k)
      _ = ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) :=
          Finset.sum_congr rfl fun k _ ↦ integral_indicator (hS k)
  exact hsum_le.trans (Finset.sum_le_sum hf)

/-- **Subcritical Korányi ball integral bound**: for `0 ≤ s < n`, the integral of
`‖1 - ⟪w, ξ⟫‖ ^ (-s)` over the Korányi ball `{ξ ∈ S_n : ‖1 - ⟪w, ξ⟫‖ ≤ R}` is bounded by
`C * R ^ (n - s)` uniformly in `w ∈ B_n` and `R > 0`. -/
theorem setIntegral_inner_rpow_le_of_lt {n : ℕ} [NeZero n] {s : ℝ}
    (hs0 : 0 ≤ s) (hsn : s < n) :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ R : ℝ, 0 < R →
      ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R},
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ≤
      C * R ^ ((n : ℝ) - s) := by
  obtain ⟨C_K, hCK, hmeas⟩ := exists_measure_inner_le_const (n := n)
  rcases hs0.eq_or_lt with rfl | hs_pos
  · refine ⟨C_K, hCK, fun w hw R hR ↦ ?_⟩
    simp only [neg_zero, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one, sub_zero,
      Real.rpow_natCast]
    exact hmeas w hw R hR
  · set r : ℝ := (2 : ℝ) ^ (-((n : ℝ) - s))
    have hr_pos : 0 < r := by positivity
    have hr_lt : r < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sub_pos.mpr hsn))
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    set C : ℝ := (2 : ℝ) ^ s * C_K * (1 - r)⁻¹
    refine ⟨C, by positivity, fun w hw R hR ↦ ?_⟩
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
    set E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R}
    by_cases hE_ne : E.Nonempty
    · obtain ⟨N, hN⟩ := exists_nat_gt (R / (1 - ‖w‖))
      have h2N : R / (1 - ‖w‖) < (2 : ℝ) ^ N :=
        hN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N))
      have hRN : R / (2 : ℝ) ^ N < 1 - ‖w‖ := by
        rw [div_lt_iff₀ (pow_pos two_pos N)]
        have h1 := (div_lt_iff₀ h1w_pos).mp h2N
        linarith
      have hN_pos : 0 < N := by
        by_contra h0
        have hN0 : N = 0 := by omega
        rw [hN0, pow_zero, div_one] at hRN
        obtain ⟨ξ, hξ⟩ := hE_ne
        have hle := one_sub_norm_le_norm_one_sub_inner (x := w)
          (y := (ξ : EuclideanSpace ℂ (Fin n))) (norm_eq_of_mem_sphere ξ).le
        have hξ' : ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R := hξ
        linarith
      set S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := fun k ↦
        {ξ | R / (2 : ℝ) ^ (k + 1) < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R / (2 : ℝ) ^ k}
      have hcover : ∀ ξ ∈ E, ∃ k ∈ Finset.range N, ξ ∈ S k := by
        intro ξ hξ
        set d : ℝ := ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
        have hd_gt : R / (2 : ℝ) ^ N < d :=
          hRN.trans_le (one_sub_norm_le_norm_one_sub_inner (norm_eq_of_mem_sphere ξ).le)
        set T : Finset ℕ := (Finset.range N).filter fun k ↦ R / (2 : ℝ) ^ (k + 1) < d
        have hT_ne : T.Nonempty := ⟨N - 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hN_pos]; exact hd_gt⟩⟩
        set k := T.min' hT_ne
        have hk_mem : k ∈ T := Finset.min'_mem T hT_ne
        refine ⟨k, Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1),
          (Finset.mem_filter.mp hk_mem).2, ?_⟩
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, pow_zero, div_one]; exact hξ
        · by_contra hgt
          have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
          have hmem : k - 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
            rw [Nat.sub_add_cancel hk_pos]; exact not_le.mp hgt⟩
          have hle := Finset.min'_le T (k - 1) hmem
          omega
      have hshell : ∀ k ∈ Finset.range N,
          ∫ ξ in S k, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s)
              ∂(unitSphereMeasure n) ≤
            (2 : ℝ) ^ s * C_K * R ^ ((n : ℝ) - s) * r ^ k := by
        intro k _
        have hbase_pos : 0 < R / (2 : ℝ) ^ (k + 1) := div_pos hR (pow_pos two_pos _)
        have hmono := setIntegral_mono_on (integrable_inner_rpow hw_norm (-s)).integrableOn
          (integrable_const ((R / (2 : ℝ) ^ (k + 1)) ^ (-s))).integrableOn
          (measurableSet_inner_Ioc w (R / (2 : ℝ) ^ (k + 1)) (R / (2 : ℝ) ^ k)) fun ξ hξ ↦
          Real.rpow_le_rpow_of_nonpos hbase_pos hξ.1.le (neg_nonpos.mpr hs_pos.le)
        rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
        have hmeas_Sk : (unitSphereMeasure n).real (S k) ≤ C_K * (R / (2 : ℝ) ^ k) ^ n :=
          (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono fun _ (hξ : _ ∈ S k) ↦ hξ.2)).trans
            (hmeas w hw (R / (2 : ℝ) ^ k) (div_pos hR (pow_pos two_pos k)))
        refine (hmono.trans (mul_le_mul_of_nonneg_left hmeas_Sk
          (Real.rpow_nonneg hbase_pos.le _))).trans_eq ?_
        have h2k1 : 0 < (2 : ℝ) ^ (k + 1) := pow_pos two_pos _
        have hleft : (R / (2 : ℝ) ^ (k + 1)) ^ (-s) =
            (2 : ℝ) ^ s * R ^ (-s) * ((2 : ℝ) ^ s) ^ k := by
          rw [Real.div_rpow hR.le h2k1.le, div_eq_mul_inv, Real.rpow_neg h2k1.le, inv_inv,
            pow_succ, Real.mul_rpow (pow_nonneg two_pos.le k) two_pos.le,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ s) k, ← Real.rpow_mul two_pos.le,
            mul_comm (k : ℝ) s]
          ring
        have hright : (R / (2 : ℝ) ^ k) ^ n = R ^ (n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ))) ^ k := by
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast R n, ← pow_mul, mul_comm k n,
            pow_mul, ← inv_pow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_neg two_pos.le]
        have hrpow_mul : ((2 : ℝ) ^ s) ^ k * ((2 : ℝ) ^ (-(n : ℝ))) ^ k = r ^ k := by
          rw [← mul_pow, ← Real.rpow_add two_pos]; congr 1; dsimp only [r]; congr 1; ring
        have hR_pow : R ^ (-s) * R ^ (n : ℝ) = R ^ ((n : ℝ) - s) := by
          rw [← Real.rpow_add hR]; congr 1; ring
        rw [hleft, hright]
        calc ((2 : ℝ) ^ s * R ^ (-s) * ((2 : ℝ) ^ s) ^ k) *
              (C_K * (R ^ (n : ℝ) * ((2 : ℝ) ^ (-(n : ℝ))) ^ k))
            = (2 : ℝ) ^ s * C_K * (R ^ (-s) * R ^ (n : ℝ)) *
                (((2 : ℝ) ^ s) ^ k * ((2 : ℝ) ^ (-(n : ℝ))) ^ k) := by ring
          _ = (2 : ℝ) ^ s * C_K * R ^ ((n : ℝ) - s) * r ^ k := by rw [hrpow_mul, hR_pow]
      have hsum := setIntegral_le_sum_of_cover (measurableSet_inner_le w R)
        (integrable_inner_rpow hw_norm (-s)) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (fun k ↦ measurableSet_inner_Ioc w _ _) hcover hshell
      calc ∫ ξ in E, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s)
            ∂(unitSphereMeasure n)
          ≤ (2 : ℝ) ^ s * C_K * R ^ ((n : ℝ) - s) * ∑ k ∈ Finset.range N, r ^ k := by
            rwa [← Finset.mul_sum] at hsum
        _ ≤ (2 : ℝ) ^ s * C_K * R ^ ((n : ℝ) - s) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv hr_pos.le hr_lt N) (by positivity)
        _ = C * R ^ ((n : ℝ) - s) := by dsimp only [C]; ring
    · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
      rw [hE_ne, setIntegral_empty]; positivity

private lemma exists_dyadic_cutoff {R : ℝ} (hR : 0 < R) (hR2 : R < 2) :
    ∃ N : ℕ, 0 < N ∧ (2 : ℝ) ^ (N - 1) * R < 2 ∧ 2 ≤ (2 : ℝ) ^ N * R := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / R)
  have h2M : 2 / R < (2 : ℝ) ^ M :=
    hM.trans (by exact_mod_cast Nat.lt_two_pow_self (n := M))
  set T : Finset ℕ := (Finset.range (M + 1)).filter fun m ↦ 2 ≤ (2 : ℝ) ^ m * R
  have hT_ne : T.Nonempty := ⟨M, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), ((div_lt_iff₀ hR).mp h2M).le⟩⟩
  set N := T.min' hT_ne
  have hN_mem : N ∈ T := Finset.min'_mem T hT_ne
  have h2NR : 2 ≤ (2 : ℝ) ^ N * R := (Finset.mem_filter.mp hN_mem).2
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero, one_mul] at h2NR
    linarith
  refine ⟨N, hN_pos, ?_, h2NR⟩
  by_contra hge
  push Not at hge
  have hN_lt : N < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1
  have hle := Finset.min'_le T (N - 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
  omega

private lemma setIntegral_inner_rpow_gt_dyadic {n : ℕ} [NeZero n] {C_K : ℝ}
    (hmeas : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ t : ℝ, 0 < t →
      (unitSphereMeasure n).real {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t} ≤ C_K * t ^ n)
    {s : ℝ} (hs : 0 ≤ s) {w : EuclideanSpace ℂ (Fin n)}
    (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN_pos : 0 < N) (h2NR : 2 ≤ (2 : ℝ) ^ N * R) :
    ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
        R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ≤
      (2 : ℝ) ^ n * C_K * R ^ ((n : ℝ) - s) *
        ∑ k ∈ Finset.range N, ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  set E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖}
  set S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := fun k ↦
    {ξ | (2 : ℝ) ^ k * R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ (2 : ℝ) ^ (k + 1) * R}
  have hcover : ∀ ξ ∈ E, ∃ k ∈ Finset.range N, ξ ∈ S k := by
    intro ξ hξ
    set d : ℝ := ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
    have hd_gt : R < d := hξ
    have hd_leN : d ≤ (2 : ℝ) ^ N * R :=
      (norm_one_sub_inner_le_two hw_norm.le (norm_eq_of_mem_sphere ξ).le).trans h2NR
    set T : Finset ℕ := (Finset.range N).filter fun k ↦ (2 : ℝ) ^ k * R < d
    have hT_ne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hN_pos, by simpa using hd_gt⟩⟩
    set k := T.max' hT_ne
    have hk_mem : k ∈ T := Finset.max'_mem T hT_ne
    have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    refine ⟨k, Finset.mem_range.mpr hk_lt, (Finset.mem_filter.mp hk_mem).2, ?_⟩
    by_cases hkn : k + 1 < N
    · by_contra hgt
      have hle := Finset.le_max' T (k + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, not_le.mp hgt⟩)
      omega
    · have hkeq : k + 1 = N := by omega
      rw [hkeq]; exact hd_leN
  have hshell : ∀ k ∈ Finset.range N,
      ∫ ξ in S k, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ≤
        (2 : ℝ) ^ n * C_K * R ^ ((n : ℝ) - s) * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
    intro k _
    have hbase_pos : 0 < (2 : ℝ) ^ k * R := mul_pos (pow_pos two_pos k) hR
    have hmono := setIntegral_mono_on (integrable_inner_rpow hw_norm (-s)).integrableOn
      (integrable_const (((2 : ℝ) ^ k * R) ^ (-s))).integrableOn
      (measurableSet_inner_Ioc w ((2 : ℝ) ^ k * R) ((2 : ℝ) ^ (k + 1) * R)) fun ξ hξ ↦
      Real.rpow_le_rpow_of_nonpos hbase_pos hξ.1.le (neg_nonpos.mpr hs)
    rw [setIntegral_const, smul_eq_mul, mul_comm ((unitSphereMeasure n).real _)] at hmono
    have hmeas_Sk : (unitSphereMeasure n).real (S k) ≤ C_K * ((2 : ℝ) ^ (k + 1) * R) ^ n :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun _ (hξ : _ ∈ S k) ↦ hξ.2)).trans
        (hmeas w hw ((2 : ℝ) ^ (k + 1) * R) (mul_pos (pow_pos two_pos _) hR))
    have hmul : ((2 : ℝ) ^ k * R) ^ (-s) * (unitSphereMeasure n).real (S k) ≤
        ((2 : ℝ) ^ k * R) ^ (-s) * (C_K * ((2 : ℝ) ^ (k + 1) * R) ^ n) :=
      mul_le_mul_of_nonneg_left hmeas_Sk (Real.rpow_nonneg hbase_pos.le (-s))
    refine (hmono.trans hmul).trans_eq ?_
    have hleft : ((2 : ℝ) ^ k * R) ^ (-s) = ((2 : ℝ) ^ (-s)) ^ k * R ^ (-s) := by
      rw [Real.mul_rpow (pow_nonneg two_pos.le k) hR.le, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k,
        ← Real.rpow_mul two_pos.le]
      congr 2; ring
    have hright : ((2 : ℝ) ^ (k + 1) * R) ^ n =
        (2 : ℝ) ^ n * ((2 : ℝ) ^ (n : ℝ)) ^ k * R ^ (n : ℝ) := by
      rw [mul_pow, pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k n, pow_mul,
        Real.rpow_natCast (2 : ℝ) n, Real.rpow_natCast R n]
      ring
    have hr_pow : ((2 : ℝ) ^ (-s)) ^ k * ((2 : ℝ) ^ (n : ℝ)) ^ k =
        ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
      rw [← mul_pow, ← Real.rpow_add two_pos]; congr 2; ring
    have hR_pow : R ^ (-s) * R ^ (n : ℝ) = R ^ ((n : ℝ) - s) := by
      rw [← Real.rpow_add hR]; congr 1; ring
    rw [hleft, hright]
    calc ((2 : ℝ) ^ (-s)) ^ k * R ^ (-s) *
          (C_K * ((2 : ℝ) ^ n * ((2 : ℝ) ^ (n : ℝ)) ^ k * R ^ (n : ℝ)))
        = (2 : ℝ) ^ n * C_K * (R ^ (-s) * R ^ (n : ℝ)) *
            (((2 : ℝ) ^ (-s)) ^ k * ((2 : ℝ) ^ (n : ℝ)) ^ k) := by ring
      _ = (2 : ℝ) ^ n * C_K * R ^ ((n : ℝ) - s) * ((2 : ℝ) ^ ((n : ℝ) - s)) ^ k := by
          rw [hr_pow, hR_pow]
  have hsum := setIntegral_le_sum_of_cover (measurableSet_inner_lt w R)
    (integrable_inner_rpow hw_norm (-s)) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun k ↦ measurableSet_inner_Ioc w _ _) hcover hshell
  rwa [← Finset.mul_sum] at hsum

/-- **Critical exterior Korányi bound**: for `s = n`, the integral of `‖1 - ⟪w, ξ⟫‖ ^ (-n)`
over `{ξ ∈ S_n : R < ‖1 - ⟪w, ξ⟫‖}` is bounded by `C * log (exp 1 / R)` uniformly for
`w ∈ B_n` and `R ∈ (0, 2]`. -/
theorem setIntegral_inner_rpow_gt_of_eq {n : ℕ} [NeZero n] :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ R ∈ Set.Ioc (0 : ℝ) 2,
      ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
          R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) ≤
      C * Real.log (Real.exp 1 / R) := by
  obtain ⟨C_K, hCK, hmeas⟩ := exists_measure_inner_le_const (n := n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1log2_pos : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  set C : ℝ := (2 : ℝ) ^ n * C_K * ((1 - Real.log 2)⁻¹ + (Real.log 2)⁻¹)
  refine ⟨C, by positivity, fun w hw R hR ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hR_pos : 0 < R := hR.1
  have heR_ge : 1 ≤ Real.exp 1 / R := by
    rw [one_le_div hR_pos]
    linarith [Real.exp_one_gt_d9, hR.2]
  have hlog_eR_nn : 0 ≤ Real.log (Real.exp 1 / R) := Real.log_nonneg heR_ge
  rcases hR.2.eq_or_lt with rfl | hR_lt2
  · have hE_empty : {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
        2 < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact norm_one_sub_inner_le_two hw_norm.le (norm_eq_of_mem_sphere ξ).le
    rw [hE_empty, setIntegral_empty]; positivity
  · obtain ⟨N, hN_pos, hprev_lt, h2NR⟩ := exists_dyadic_cutoff hR_pos hR_lt2
    have hdy := setIntegral_inner_rpow_gt_dyadic hmeas (Nat.cast_nonneg n) hw hR_pos hN_pos h2NR
    simp only [sub_self, Real.rpow_zero, mul_one, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hdy
    have h1log_le : 1 - Real.log 2 ≤ Real.log (Real.exp 1 / R) := by
      have h := Real.log_le_log hR_pos hR_lt2.le
      have h2 : Real.log (Real.exp 1 / R) = 1 - Real.log R := by
        rw [Real.log_div (Real.exp_pos 1).ne' hR_pos.ne', Real.log_exp]
      linarith
    have hlog_pow : ((N - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (2 / R) := by
      rw [← Real.log_pow 2 (N - 1)]
      exact Real.log_lt_log (pow_pos two_pos _) ((lt_div_iff₀ hR_pos).mpr hprev_lt)
    have hlog_rel : Real.log (2 / R) = Real.log (Real.exp 1 / R) - (1 - Real.log 2) := by
      rw [Real.log_div two_ne_zero hR_pos.ne', Real.log_div (Real.exp_pos 1).ne' hR_pos.ne',
        Real.log_exp]
      ring
    have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (Real.exp 1 / R) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hlog2_pos]
      linarith
    have h1_le : (1 : ℝ) ≤ (1 - Real.log 2)⁻¹ * Real.log (Real.exp 1 / R) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h1log2_pos]; linarith
    have hN_eq : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel hN_pos).symm
    have hN_bound : (N : ℝ) ≤ ((1 - Real.log 2)⁻¹ + (Real.log 2)⁻¹) *
        Real.log (Real.exp 1 / R) := by
      rw [hN_eq]; linarith
    calc ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
            R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n)
        ≤ (2 : ℝ) ^ n * C_K * (N : ℝ) := hdy
      _ ≤ (2 : ℝ) ^ n * C_K * (((1 - Real.log 2)⁻¹ + (Real.log 2)⁻¹) *
            Real.log (Real.exp 1 / R)) := mul_le_mul_of_nonneg_left hN_bound (by positivity)
      _ = C * Real.log (Real.exp 1 / R) := by dsimp only [C]; ring

/-- **Supercritical exterior Korányi bound**: for `s > n`, the integral of `‖1 - ⟪w, ξ⟫‖ ^ (-s)`
over `{ξ ∈ S_n : R < ‖1 - ⟪w, ξ⟫‖}` is bounded by `C * R ^ (n - s)` uniformly in `w ∈ B_n` and
`R > 0`. -/
theorem setIntegral_inner_rpow_gt_of_gt {n : ℕ} [NeZero n] {s : ℝ} (hs : (n : ℝ) < s) :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ R : ℝ, 0 < R →
      ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
          R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n) ≤
      C * R ^ ((n : ℝ) - s) := by
  obtain ⟨C_K, hCK, hmeas⟩ := exists_measure_inner_le_const (n := n)
  set r : ℝ := (2 : ℝ) ^ ((n : ℝ) - s)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hs)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  set C : ℝ := (2 : ℝ) ^ n * C_K * (1 - r)⁻¹
  refine ⟨C, by positivity, fun w hw R hR ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg n) hs
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  by_cases hR2 : 2 ≤ R
  · have hE_empty : {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
        R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (norm_one_sub_inner_le_two hw_norm.le (norm_eq_of_mem_sphere ξ).le).trans hR2
    rw [hE_empty, setIntegral_empty]; positivity
  · push Not at hR2
    obtain ⟨N, hN_pos, _, h2NR⟩ := exists_dyadic_cutoff hR hR2
    have hdy := setIntegral_inner_rpow_gt_dyadic hmeas hs_pos.le hw hR hN_pos h2NR
    calc ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
            R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-s) ∂(unitSphereMeasure n)
        ≤ (2 : ℝ) ^ n * C_K * R ^ ((n : ℝ) - s) * ∑ k ∈ Finset.range N, r ^ k := hdy
      _ ≤ (2 : ℝ) ^ n * C_K * R ^ ((n : ℝ) - s) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv hr_pos.le hr_lt N) (by positivity)
      _ = C * R ^ ((n : ℝ) - s) := by dsimp only [C]; ring

/-- **Korányi splitting bound** for two-point Forelli–Rudin kernels on `S_n` with cutoff radius
`R = ‖1 - ⟪w, v⟫‖ / 4`. -/
theorem integral_twoPoint_split_le {n : ℕ} [NeZero n]
    {w v : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let R : ℝ := ‖1 - ⟪w, v⟫_ℂ‖ / 4
    ∫ ξ, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-α) *
        ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-β) ∂(unitSphereMeasure n) ≤
      R ^ (-β) * ∫ ξ in {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R},
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-α) ∂(unitSphereMeasure n) +
        R ^ (-α) * ∫ ξ in {ξ | ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R},
          ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-β) ∂(unitSphereMeasure n) +
        ∫ ξ in {ξ | R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(α + β)) ∂(unitSphereMeasure n) +
        ∫ ξ in {ξ | R < ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖},
          ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(α + β)) ∂(unitSphereMeasure n) := by
  intro R
  have hR_pos : 0 < R := div_pos (norm_one_sub_inner_pos hw hv.le) (by norm_num)
  set B₁ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R}
  set B₂ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R}
  set C₁ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | R < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖}
  set C₂ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | R < ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖}
  have hB₁_m : MeasurableSet B₁ := measurableSet_inner_le w R
  have hB₂_m : MeasurableSet B₂ := measurableSet_inner_le v R
  have hC₁_m : MeasurableSet C₁ := measurableSet_inner_lt w R
  have hC₂_m : MeasurableSet C₂ := measurableSet_inner_lt v R
  let f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ := fun ξ ↦
    ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-α) *
      ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-β)
  let gw : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ := fun ξ ↦
    ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(α + β))
  let gv : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ := fun ξ ↦
    ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(α + β))
  have hf_nn : ∀ ξ, 0 ≤ f ξ := fun ξ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgw_nn : ∀ ξ, 0 ≤ gw ξ := fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hgv_nn : ∀ ξ, 0 ≤ gv ξ := fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hf_int : Integrable f (unitSphereMeasure n) := integrable_twoPoint hw hv (-α) (-β)
  have hgw_int : Integrable gw (unitSphereMeasure n) := integrable_inner_rpow hw (-(α + β))
  have hgv_int : Integrable gv (unitSphereMeasure n) := integrable_inner_rpow hv (-(α + β))
  have hpt : ∀ ξ, f ξ ≤
      B₁.indicator f ξ + B₂.indicator f ξ + C₁.indicator gw ξ + C₂.indicator gv ξ := fun ξ ↦ by
    have h1 : 0 ≤ B₁.indicator f ξ := indicator_nonneg (fun _ _ ↦ hf_nn _) _
    have h2 : 0 ≤ B₂.indicator f ξ := indicator_nonneg (fun _ _ ↦ hf_nn _) _
    have h3 : 0 ≤ C₁.indicator gw ξ := indicator_nonneg (fun _ _ ↦ hgw_nn _) _
    have h4 : 0 ≤ C₂.indicator gv ξ := indicator_nonneg (fun _ _ ↦ hgv_nn _) _
    by_cases hξ1 : ξ ∈ B₁
    · rw [indicator_of_mem hξ1]; linarith
    · by_cases hξ2 : ξ ∈ B₂
      · rw [indicator_of_mem hξ2]; linarith
      · have hc1 : ξ ∈ C₁ := by simpa only [C₁, Set.mem_ofPred_eq] using not_le.mp hξ1
        have hc2 : ξ ∈ C₂ := by simpa only [C₂, Set.mem_ofPred_eq] using not_le.mp hξ2
        rw [indicator_of_mem hc1, indicator_of_mem hc2]
        have hadd := rpow_neg_mul_rpow_neg_le_add
          (norm_one_sub_inner_pos hw (norm_eq_of_mem_sphere ξ).le)
          (norm_one_sub_inner_pos hv (norm_eq_of_mem_sphere ξ).le) hα hβ
        linarith
  have hmono := integral_mono hf_int
    (((hf_int.indicator hB₁_m).add (hf_int.indicator hB₂_m)).add
      (hgw_int.indicator hC₁_m) |>.add (hgv_int.indicator hC₂_m)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add (f := fun ξ ↦ B₁.indicator f ξ + B₂.indicator f ξ + C₁.indicator gw ξ)
      (g := C₂.indicator gv)
      (((hf_int.indicator hB₁_m).add (hf_int.indicator hB₂_m)).add (hgw_int.indicator hC₁_m))
      (hgv_int.indicator hC₂_m),
    integral_add (f := fun ξ ↦ B₁.indicator f ξ + B₂.indicator f ξ) (g := C₁.indicator gw)
      ((hf_int.indicator hB₁_m).add (hf_int.indicator hB₂_m)) (hgw_int.indicator hC₁_m),
    integral_add (hf_int.indicator hB₁_m) (hf_int.indicator hB₂_m),
    integral_indicator hB₁_m, integral_indicator hB₂_m,
    integral_indicator hC₁_m, integral_indicator hC₂_m] at hmono
  have hB₁_le : ∫ ξ in B₁, f ξ ∂(unitSphereMeasure n) ≤
      R ^ (-β) * ∫ ξ in B₁, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-α)
        ∂(unitSphereMeasure n) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int.integrableOn
      ((integrable_inner_rpow hw (-α)).const_mul _).integrableOn hB₁_m fun ξ hξ ↦ ?_
    have htri := norm_one_sub_inner_le_two_mul_add hw.le hv.le (norm_eq_of_mem_sphere ξ).le
    rw [norm_one_sub_inner_comm (ξ : EuclideanSpace ℂ (Fin n)) v] at htri
    have hξ' : ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R := hξ
    have hge : R ≤ ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by dsimp only [R] at *; linarith
    have hrpow : ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-β) ≤ R ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hR_pos hge (neg_nonpos.mpr hβ)
    rw [mul_comm (R ^ (-β))]
    exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg (norm_nonneg _) _)
  have hB₂_le : ∫ ξ in B₂, f ξ ∂(unitSphereMeasure n) ≤
      R ^ (-α) * ∫ ξ in B₂, ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-β)
        ∂(unitSphereMeasure n) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hf_int.integrableOn
      ((integrable_inner_rpow hv (-β)).const_mul _).integrableOn hB₂_m fun ξ hξ ↦ ?_
    have htri := norm_one_sub_inner_le_two_mul_add hw.le hv.le (norm_eq_of_mem_sphere ξ).le
    rw [norm_one_sub_inner_comm (ξ : EuclideanSpace ℂ (Fin n)) v] at htri
    have hξ' : ‖1 - ⟪v, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R := hξ
    have hge : R ≤ ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by dsimp only [R] at *; linarith
    have hrpow : ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-α) ≤ R ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hR_pos hge (neg_nonpos.mpr hα)
    exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

/-- **Korányi-annulus logarithmic lower bound**: there exist an integer shell ratio `M ≥ 8` and
`A > 0` such that any nonnegative integrable function `g` on `S_n` bounded below by
`c₀ * (M ^ k * ρ) ^ (-n)` on each Korányi annulus `{M^k ρ < ‖1 - ⟪ζ₀, ξ⟫‖ ≤ M^{k+1} ρ}`
satisfies `c₀ * A * log (exp 1 / ρ) ≤ ∫ ξ, g ξ ∂σ`. -/
theorem exists_koranyiAnnuli_lower {n : ℕ} [NeZero n] :
    ∃ M : ℕ, ∃ A > 0, 8 ≤ M ∧
      ∀ (ζ₀ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) {ρ c₀ : ℝ},
        0 < ρ → ρ ≤ 2 / (M : ℝ) ^ 4 → ρ ≤ 2 / Real.exp 1 → 0 < c₀ →
        ∀ {g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ},
          Integrable g (unitSphereMeasure n) → (∀ ξ, 0 ≤ g ξ) →
          (∀ k : ℕ, 1 ≤ k → (M : ℝ) ^ (k + 1) * ρ ≤ 2 →
            ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              (M : ℝ) ^ k * ρ < ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)),
                (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ →
              ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
                (M : ℝ) ^ (k + 1) * ρ →
              c₀ * ((M : ℝ) ^ k * ρ) ^ (-(n : ℝ)) ≤ g ξ) →
          c₀ * A * Real.log (Real.exp 1 / ρ) ≤ ∫ ξ, g ξ ∂(unitSphereMeasure n) := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hK⟩ := koranyiBall_measure_bounds (n := n)
  set M : ℕ := Nat.ceil (2 * K₂ / K₁) + 8
  have hM8 : 8 ≤ M := Nat.le_add_left 8 _
  have hM_real : (2 * K₂ / K₁) ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 8)
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  have hMn_ge : (M : ℝ) ≤ (M : ℝ) ^ n :=
    le_self_pow₀ hM_ge1 (NeZero.ne n)
  have hdiff_ge : (K₁ / 2) * (M : ℝ) ^ n ≤ K₁ * (M : ℝ) ^ n - K₂ := by
    have hK2_le : K₂ ≤ (K₁ / 2) * (M : ℝ) := by
      have := mul_le_mul_of_nonneg_left hM_real hK₁.le
      rw [div_eq_mul_inv, mul_comm (2 * K₂), ← mul_assoc, mul_inv_cancel₀ hK₁.ne', one_mul]
        at this
      linarith
    have h1 : K₂ ≤ (K₁ / 2) * (M : ℝ) ^ n :=
      hK2_le.trans (mul_le_mul_of_nonneg_left hMn_ge (by positivity))
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set A : ℝ := K₁ * (M : ℝ) ^ n / (8 * Real.log (M : ℝ))
  refine ⟨M, A, by positivity, hM8,
    fun ζ₀ {ρ c₀} hρ0 hρM hρe hc₀ {g} hg_int hg_nn hg_low ↦ ?_⟩
  have hM4 : (M : ℝ) ^ 4 * ρ ≤ 2 := by
    have := (le_div_iff₀' (pow_pos hM_pos 4)).mp hρM
    linarith
  obtain ⟨L, hL⟩ := exists_nat_gt (2 / ρ)
  have hML : 2 / ρ < (M : ℝ) ^ L := by
    have hL2 : (L : ℝ) < (2 : ℝ) ^ L := by
      have : L < 2 ^ L := Nat.lt_two_pow_self
      exact_mod_cast this
    have h2M : (2 : ℝ) ^ L ≤ (M : ℝ) ^ L := pow_le_pow_left₀ two_pos.le hM_ge2 L
    exact (hL.trans hL2).trans_le h2M
  have hMLρ : 2 < (M : ℝ) ^ L * ρ := (div_lt_iff₀ hρ0).mp hML
  set T : Finset ℕ := (Finset.range (L + 1)).filter fun m ↦ (M : ℝ) ^ m * ρ ≤ 2
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ L), by
      have hM8_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ hM_ge1
      rw [pow_zero, one_mul]
      nlinarith⟩⟩
  set N := T.max' hT_ne
  have hN_mem : N ∈ T := Finset.max'_mem T hT_ne
  have hN_lt : N < L + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1
  have hN_le : (M : ℝ) ^ N * ρ ≤ 2 := (Finset.mem_filter.mp hN_mem).2
  have h4_mem : 4 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hM4⟩
    by_contra hL4
    push Not at hL4
    have hML_le : (M : ℝ) ^ L ≤ (M : ℝ) ^ 4 :=
      pow_le_pow_right₀ hM_ge1 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right hML_le hρ0.le]
  have hN_ge4 : 4 ≤ N := Finset.le_max' T 4 h4_mem
  have hN1_gt : 2 < (M : ℝ) ^ (N + 1) * ρ := by
    by_contra hle
    push Not at hle
    have hN1_lt : N + 1 < L + 1 := by
      by_contra hge
      have hNL : L ≤ N := by omega
      have h1 : (M : ℝ) ^ L * ρ ≤ (M : ℝ) ^ N * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hNL) hρ0.le
      linarith
    have hmem : N + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN1_lt, hle⟩
    have hleN := Finset.le_max' T (N + 1) hmem
    omega
  set S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := fun k ↦
    {ξ | (M : ℝ) ^ k * ρ < ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)),
        (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
      ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
        (M : ℝ) ^ (k + 1) * ρ}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_inner_Ioc (ζ₀ : EuclideanSpace ℂ (Fin n)) _ _
  have hS_disj : Set.PairwiseDisjoint (Finset.range (N - 1) : Set ℕ) (fun j ↦ S (j + 1)) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro ξ hξi hξj
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have hpow : (M : ℝ) ^ (i + 1 + 1) * ρ ≤ (M : ℝ) ^ (j + 1) * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 (by omega)) hρ0.le
      linarith [hξi.2, hξj.1]
    · have hpow : (M : ℝ) ^ (j + 1 + 1) * ρ ≤ (M : ℝ) ^ (i + 1) * ρ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 (by omega)) hρ0.le
      linarith [hξj.2, hξi.1]
  have hshell_low : ∀ j ∈ Finset.range (N - 1),
      c₀ * (K₁ * (M : ℝ) ^ n / 2) ≤ ∫ ξ in S (j + 1), g ξ ∂(unitSphereMeasure n) := by
    intro j hj
    set k := j + 1
    have hk1 : 1 ≤ k := by omega
    have hkN : k < N := by
      have := Finset.mem_range.mp hj
      omega
    have hk1_le : (M : ℝ) ^ (k + 1) * ρ ≤ 2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 hkN) hρ0.le).trans hN_le
    have hk_le : (M : ℝ) ^ k * ρ ≤ 2 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 (Nat.le_succ k)) hρ0.le).trans hk1_le
    have hk_pos : 0 < (M : ℝ) ^ k * ρ := mul_pos (pow_pos hM_pos k) hρ0
    have hk1_pos : 0 < (M : ℝ) ^ (k + 1) * ρ := mul_pos (pow_pos hM_pos (k + 1)) hρ0
    set Q₁ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      {ξ | ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
        (M : ℝ) ^ k * ρ}
    set Q₂ : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      {ξ | ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
        (M : ℝ) ^ (k + 1) * ρ}
    have hQ₁_m : MeasurableSet Q₁ :=
      (isClosed_le (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
        continuous_const).measurableSet
    have hQ₂_sub : Q₁ ⊆ Q₂ := fun ξ hξ ↦
      hξ.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM_ge1 (Nat.le_succ k)) hρ0.le)
    have hS_eq : S k = Q₂ \ Q₁ := by
      ext ξ
      simp only [S, Q₁, Q₂, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
      exact and_comm
    have hmeas_Sk : (K₁ / 2) * (M : ℝ) ^ n * ((M : ℝ) ^ k * ρ) ^ n ≤
        (unitSphereMeasure n).real (S k) := by
      rw [hS_eq, measureReal_sdiff hQ₂_sub hQ₁_m (measure_ne_top _ _)]
      have hlow := (hK ζ₀ ((M : ℝ) ^ (k + 1) * ρ) ⟨hk1_pos, hk1_le⟩).1
      have hhigh := (hK ζ₀ ((M : ℝ) ^ k * ρ) ⟨hk_pos, hk_le⟩).2
      have hpow_eq : ((M : ℝ) ^ (k + 1) * ρ) ^ n = (M : ℝ) ^ n * ((M : ℝ) ^ k * ρ) ^ n := by
        rw [mul_pow, pow_succ (M : ℝ) k, mul_pow]; ring
      rw [hpow_eq] at hlow
      have hcomb : (K₁ * (M : ℝ) ^ n - K₂) * ((M : ℝ) ^ k * ρ) ^ n ≤
          (unitSphereMeasure n).real Q₂ - (unitSphereMeasure n).real Q₁ := by
        linarith
      exact (mul_le_mul_of_nonneg_right hdiff_ge (pow_nonneg hk_pos.le n)).trans hcomb
    have hpt : ∀ ξ ∈ S k, c₀ * ((M : ℝ) ^ k * ρ) ^ (-(n : ℝ)) ≤ g ξ := fun ξ hξ ↦
      hg_low k hk1 hk1_le ξ hξ.1 hξ.2
    have hmono := setIntegral_mono_on
      (integrable_const (c₀ * ((M : ℝ) ^ k * ρ) ^ (-(n : ℝ)))).integrableOn
      hg_int.integrableOn (hS_meas k) hpt
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmeas_Sk
      (mul_nonneg hc₀.le (Real.rpow_nonneg hk_pos.le (-(n : ℝ))))
    have hcancel : c₀ * ((M : ℝ) ^ k * ρ) ^ (-(n : ℝ)) *
        ((K₁ / 2) * (M : ℝ) ^ n * ((M : ℝ) ^ k * ρ) ^ n) =
        c₀ * (K₁ * (M : ℝ) ^ n / 2) := by
      rw [Real.rpow_neg hk_pos.le, Real.rpow_natCast]
      have hnz : ((M : ℝ) ^ k * ρ) ^ n ≠ 0 := (pow_pos hk_pos n).ne'
      field_simp [hnz]
    rw [hcancel] at hmul
    exact hmul.trans hmono
  have hsum_le : ∑ j ∈ Finset.range (N - 1), ∫ ξ in S (j + 1), g ξ ∂(unitSphereMeasure n) ≤
      ∫ ξ, g ξ ∂(unitSphereMeasure n) := by
    have hind_le : ∀ ξ, ∑ j ∈ Finset.range (N - 1), (S (j + 1)).indicator g ξ ≤ g ξ := by
      intro ξ
      by_cases hex : ∃ j ∈ Finset.range (N - 1), ξ ∈ S (j + 1)
      · obtain ⟨j, hj, hξj⟩ := hex
        rw [Finset.sum_eq_single j]
        · rw [indicator_of_mem hξj]
        · intro i hi hij
          have hnot : ξ ∉ S (i + 1) := fun hξi ↦
            Set.disjoint_left.mp (hS_disj hj hi hij.symm) hξj hξi
          rw [indicator_of_notMem hnot]
        · intro hjn; exact absurd hj hjn
      · push Not at hex
        have hzero : ∑ j ∈ Finset.range (N - 1), (S (j + 1)).indicator g ξ = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) g
        rw [hzero]
        exact hg_nn ξ
    have hint_sum : Integrable (fun ξ ↦ ∑ j ∈ Finset.range (N - 1), (S (j + 1)).indicator g ξ)
        (unitSphereMeasure n) :=
      integrable_sum_range (N - 1) fun j _ ↦ hg_int.indicator (hS_meas (j + 1))
    have hmono := integral_mono hint_sum hg_int hind_le
    rw [integral_sum_range (N - 1) fun j _ ↦ hg_int.indicator (hS_meas (j + 1))] at hmono
    simpa only [integral_indicator (hS_meas _)] using hmono
  have hN1_bound : Real.log (Real.exp 1 / ρ) / (4 * Real.log (M : ℝ)) ≤
      ((N - 1 : ℕ) : ℝ) := by
    have hgt : 2 / ρ < (M : ℝ) ^ (N + 1) := (div_lt_iff₀ hρ0).mpr hN1_gt
    have hlog_lt : Real.log (2 / ρ) < ((N + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
      rw [← Real.log_pow (M : ℝ) (N + 1)]
      exact Real.log_lt_log (div_pos two_pos hρ0) hgt
    have hlog2_ge : 1 ≤ Real.log (2 / ρ) := by
      have he_le : Real.exp 1 ≤ 2 / ρ := (le_div_iff₀ hρ0).mpr (by
        have := (le_div_iff₀ (Real.exp_pos 1)).mp hρe
        linarith)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le
    have hlog_e_le : Real.log (Real.exp 1 / ρ) ≤ 2 * Real.log (2 / ρ) := by
      have h1 : Real.log (Real.exp 1 / ρ) = 1 - Real.log 2 + Real.log (2 / ρ) := by
        rw [Real.log_div (Real.exp_pos 1).ne' hρ0.ne', Real.log_div two_ne_zero hρ0.ne',
          Real.log_exp]
        ring
      have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      linarith
    have hN1_twice : ((N + 1 : ℕ) : ℝ) ≤ 2 * ((N - 1 : ℕ) : ℝ) := by
      have : N + 1 ≤ 2 * (N - 1) := by omega
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (M : ℝ))]
    calc Real.log (Real.exp 1 / ρ)
        ≤ 2 * Real.log (2 / ρ) := hlog_e_le
      _ ≤ 2 * (((N + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) := by linarith
      _ ≤ 2 * ((2 * ((N - 1 : ℕ) : ℝ)) * Real.log (M : ℝ)) := by gcongr
      _ = ((N - 1 : ℕ) : ℝ) * (4 * Real.log (M : ℝ)) := by ring
  have hsum_card : ((N - 1 : ℕ) : ℝ) * (c₀ * (K₁ * (M : ℝ) ^ n / 2)) ≤
      ∑ j ∈ Finset.range (N - 1), ∫ ξ in S (j + 1), g ξ ∂(unitSphereMeasure n) := by
    have h := Finset.sum_le_sum hshell_low
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact h
  have hconst_eq : (Real.log (Real.exp 1 / ρ) / (4 * Real.log (M : ℝ))) *
      (c₀ * (K₁ * (M : ℝ) ^ n / 2)) = c₀ * A * Real.log (Real.exp 1 / ρ) := by
    dsimp only [A]; ring
  calc c₀ * A * Real.log (Real.exp 1 / ρ)
      = (Real.log (Real.exp 1 / ρ) / (4 * Real.log (M : ℝ))) *
          (c₀ * (K₁ * (M : ℝ) ^ n / 2)) := hconst_eq.symm
    _ ≤ ((N - 1 : ℕ) : ℝ) * (c₀ * (K₁ * (M : ℝ) ^ n / 2)) :=
        mul_le_mul_of_nonneg_right hN1_bound (by positivity)
    _ ≤ ∑ j ∈ Finset.range (N - 1), ∫ ξ in S (j + 1), g ξ ∂(unitSphereMeasure n) := hsum_card
    _ ≤ ∫ ξ, g ξ ∂(unitSphereMeasure n) := hsum_le

end KoranyiShells

end Complex
