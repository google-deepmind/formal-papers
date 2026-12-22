module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Topology.ContinuousOn
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import PaperLib.Analysis.InnerProductSpace.NumericalRange
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.TietzeExtension

/-!
# Jensen–CFC Quadratic-Form Inequalities, Refined Young Bounds, and Buzano Quadratic Inequalities

This module develops scalar convexity and refined Young inequalities, two-vector Buzano-type
quadratic inner-product bounds, and Mond–Pečarić / Jensen quadratic-form inequalities via the
real continuous functional calculus on Hilbert spaces, together with negative-exponent
Hölder–McCarthy inequalities and a two-dimensional strict-inequality witness:

1. **Scalar convexity, negative-power tangents, and Kittaneh–Manasrah / Manasrah–Kittaneh Young
   refinements** (`Real.continuousOn_Ici_of_monotoneOn_convexOn`, `Real.rpow_tangent_le_of_neg`,
   `Real.convexOn_rpow_of_nonpos`, `Real.rpow_mul_rpow_add_min_sq_le`,
   `Real.rpow_mul_rpow_sq_add_min_sq_le`, `Real.rpow_mul_rpow_pow_add_min_pow_sq_le`,
   `Real.holderConjugate_rpow_pow_add_min_pow_sq_le`).
2. **Buzano-type quadratic inner-product and operator inequalities**
   (`InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le`,
   `InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le_max`,
   `ContinuousLinearMap.norm_inner_sq_add_norm_inner_sq_le`,
   `ContinuousLinearMap.norm_inner_sq_le_half_mul_add_inner_sq`,
   `ContinuousLinearMap.norm_inner_sq_le_quarter_add_half_inner_sq`).
3. **Mond–Pečarić / Jensen–CFC quadratic-form inequalities and negative-exponent Hölder–McCarthy**
   (`ContinuousLinearMap.re_inner_pos_of_isStrictlyPositive`,
   `ContinuousLinearMap.map_re_inner_le_re_inner_cfc`,
   `ContinuousLinearMap.re_inner_cfc_le_map_re_inner`,
   `ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_nonneg`,
   `ContinuousLinearMap.re_inner_cfc_le_map_re_inner_of_nonneg`,
   `ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_isStrictlyPositive`,
   `ContinuousLinearMap.re_inner_cfc_le_map_re_inner_of_isStrictlyPositive`,
   `ContinuousLinearMap.map_re_inner_weightedAdd_le`,
   `ContinuousLinearMap.le_map_re_inner_weightedAdd`,
   `ContinuousLinearMap.re_inner_rpow_le_of_neg`,
   `ContinuousLinearMap.re_inner_rpow_mul_norm_le_of_neg`,
   `ContinuousLinearMap.exists_re_inner_rpow_lt_of_neg_finTwo`).

## Main declarations

* `Real.continuousOn_Ici_of_monotoneOn_convexOn`
* `Real.rpow_tangent_le_of_neg`, `Real.convexOn_rpow_of_nonpos`
* `Real.rpow_mul_rpow_add_min_sq_le`, `Real.rpow_mul_rpow_sq_add_min_sq_le`
* `Real.rpow_mul_rpow_pow_add_min_pow_sq_le`, `Real.holderConjugate_rpow_pow_add_min_pow_sq_le`
* `InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le`,
  `InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le_max`
* `ContinuousLinearMap.norm_inner_sq_add_norm_inner_sq_le`,
  `ContinuousLinearMap.norm_inner_sq_le_half_mul_add_inner_sq`,
  `ContinuousLinearMap.norm_inner_sq_le_quarter_add_half_inner_sq`
* `ContinuousLinearMap.re_inner_pos_of_isStrictlyPositive`
* `ContinuousLinearMap.map_re_inner_le_re_inner_cfc`,
  `ContinuousLinearMap.re_inner_cfc_le_map_re_inner`,
  `ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_nonneg`,
  `ContinuousLinearMap.re_inner_cfc_le_map_re_inner_of_nonneg`,
  `ContinuousLinearMap.map_re_inner_le_re_inner_cfc_of_isStrictlyPositive`,
  `ContinuousLinearMap.re_inner_cfc_le_map_re_inner_of_isStrictlyPositive`
* `ContinuousLinearMap.map_re_inner_weightedAdd_le`,
  `ContinuousLinearMap.le_map_re_inner_weightedAdd`
* `ContinuousLinearMap.re_inner_rpow_le_of_neg`,
  `ContinuousLinearMap.re_inner_rpow_mul_norm_le_of_neg`,
  `ContinuousLinearMap.exists_re_inner_rpow_lt_of_neg_finTwo`

## References

* M. H. M Rashid, Feras Bani-Ahmad, *An estimate for the numerical radius of the Hilbert space
  operators and a numerical radius inequality*, arXiv:2307.11135 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProduct InnerProductSpace ComplexConjugate NNReal

/-! ### 1. Scalar Convexity, Negative-Power Tangents, and Refined Young Inequalities -/

namespace Real

/-- Every nondecreasing convex function `f : ℝ → ℝ` on `[0, ∞)` is continuous on `[0, ∞)`
(in particular right-continuous at `0` without an extra boundary hypothesis). -/
theorem continuousOn_Ici_of_monotoneOn_convexOn {f : ℝ → ℝ}
    (hmono : MonotoneOn f (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) f) :
    ContinuousOn f (Set.Ici 0) := by
  refine hconv.continuousOn_Ici ?_
  rw [ContinuousWithinAt]
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
    rw [← Set.Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  have hlo : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ), f 0 ≤ f t :=
    Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 ≤ t) ↦
      hmono (Set.mem_Ici.mpr le_rfl) ht ht
  have hhi : ∀ᶠ t in 𝓝[Set.Ici 0] (0 : ℝ), f t ≤ f 0 + t * (f 1 - f 0) :=
    Filter.Eventually.mono hmem fun t ht ↦ by
      have h := hconv.2 (Set.mem_Ici.mpr le_rfl) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
      linarith
  have htend_hi : Tendsto (fun t : ℝ ↦ f 0 + t * (f 1 - f 0)) (𝓝[Set.Ici 0] 0) (𝓝 (f 0)) := by
    have hc : Continuous (fun t : ℝ ↦ f 0 + t * (f 1 - f 0)) :=
      continuous_const.add (continuous_id.mul continuous_const)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlo hhi

/-- Supporting-line minorant for negative real powers: for `r < 0`, `0 < c`, and `0 < t`,
`(1 - r) * c ^ r + r * c ^ (r - 1) * t ≤ t ^ r`. -/
theorem rpow_tangent_le_of_neg {r c t : ℝ} (hr : r < 0) (hc : 0 < c) (ht : 0 < t) :
    (1 - r) * c ^ r + r * c ^ (r - 1) * t ≤ t ^ r := by
  set u : ℝ := t / c
  have hu : 0 < u := div_pos ht hc
  have h1r : 0 < 1 - r := by linarith
  have hw_sum : 1 / (1 - r) + (-r) / (1 - r) = 1 := by
    field_simp [h1r.ne']
    ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity)
    (div_nonneg (neg_nonneg.mpr hr.le) h1r.le) (Real.rpow_nonneg hu.le r) hu.le hw_sum
  have hprod : (u ^ r) ^ (1 / (1 - r)) * u ^ ((-r) / (1 - r)) = 1 := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    have hexp : r * (1 / (1 - r)) + (-r) / (1 - r) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hprod] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm h1r.le
  have hbase : 1 - r + r * u ≤ u ^ r := by
    have hrhs : (1 - r) * (1 / (1 - r) * u ^ r + (-r) / (1 - r) * u) = u ^ r - r * u := by
      field_simp [h1r.ne']; ring
    linarith
  have hscale := mul_le_mul_of_nonneg_left hbase (Real.rpow_pos_of_pos hc r).le
  have hlhs_eq : c ^ r * (1 - r + r * u) = (1 - r) * c ^ r + r * c ^ (r - 1) * t := by
    have hsplit : c ^ r * c⁻¹ = c ^ (r - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hc, sub_eq_add_neg]
    calc c ^ r * (1 - r + r * u)
        = (1 - r) * c ^ r + r * (c ^ r * c⁻¹) * t := by dsimp [u]; field_simp [hc.ne']
      _ = (1 - r) * c ^ r + r * c ^ (r - 1) * t := by rw [hsplit]
  have hrhs_eq : c ^ r * u ^ r = t ^ r := by
    rw [← Real.mul_rpow hc.le hu.le, show c * u = t by dsimp [u]; field_simp [hc.ne']]
  linarith

/-- For every nonpositive exponent `r ≤ 0`, `t ↦ t ^ r` is convex on `(0, ∞)`. -/
theorem convexOn_rpow_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
  refine ⟨convex_Ioi 0, ?_⟩
  rcases hr.eq_or_lt with rfl | hr_neg
  · intro x _ y _ a b _ _ hab; simp only [Real.rpow_zero, smul_eq_mul, mul_one]; linarith
  · intro x (hx : 0 < x) y (hy : 0 < y) a b ha hb hab
    set z : ℝ := a * x + b * y
    have hz : 0 < z := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa [z, show b = 1 by linarith] using hy
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)
    have hx_le := mul_le_mul_of_nonneg_left (rpow_tangent_le_of_neg hr_neg hz hx) ha
    have hy_le := mul_le_mul_of_nonneg_left (rpow_tangent_le_of_neg hr_neg hz hy) hb
    have hsum : a * ((1 - r) * z ^ r + r * z ^ (r - 1) * x) +
        b * ((1 - r) * z ^ r + r * z ^ (r - 1) * y) = z ^ r := by
      have hzpow : z ^ (r - 1) * z = z ^ r := by rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
      calc a * ((1 - r) * z ^ r + r * z ^ (r - 1) * x) +
            b * ((1 - r) * z ^ r + r * z ^ (r - 1) * y)
          = (a + b) * (1 - r) * z ^ r + r * (z ^ (r - 1) * (a * x + b * y)) := by ring
        _ = (1 - r) * z ^ r + r * z ^ r := by rw [hab, one_mul, hzpow]
        _ = z ^ r := by ring
    simp only [smul_eq_mul]; linarith

private lemma rpow_geom_arith_two_weighted {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    a ^ (1 - t) * b ^ t + t * (√a - √b) ^ 2 ≤ (1 - t) * a + t * b := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - 2 * t)
    (by linarith : 0 ≤ 2 * t) ha (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
    (by ring : (1 - 2 * t) + 2 * t = 1)
  have hlhs_eq : a ^ (1 - 2 * t) * (√a * √b) ^ (2 * t) = a ^ (1 - t) * b ^ t := by
    rw [Real.mul_rpow (Real.sqrt_nonneg a) (Real.sqrt_nonneg b), Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ha, ← Real.rpow_mul hb,
      show (1 / 2 : ℝ) * (2 * t) = t by ring, ← mul_assoc]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · by_cases ht0' : t = 0
      · simp [ht0']
      · rcases eq_or_ne (1 - 2 * t) 0 with hz | hnz
        · simp [hz, (by linarith : 1 - t ≠ 0), ht0']
        · simp [Real.zero_rpow hnz, Real.zero_rpow (by linarith : 1 - t ≠ 0)]
    · rw [← Real.rpow_add ha_pos, show (1 - 2 * t) + t = 1 - t by ring]
  have hrhs_eq : (1 - 2 * t) * a + 2 * t * (√a * √b) =
      (1 - t) * a + t * b - t * (√a - √b) ^ 2 := by
    have hsq : (√a - √b) ^ 2 = a - 2 * (√a * √b) + b := by
      calc (√a - √b) ^ 2 = √a ^ 2 - 2 * (√a * √b) + √b ^ 2 := by ring
        _ = a - 2 * (√a * √b) + b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    rw [hsq]
    ring
  linarith

/-- **Kittaneh–Manasrah refined Young inequality**: for `0 ≤ a`, `0 ≤ b`, and `t ∈ [0, 1]`,
`a ^ (1 - t) * b ^ t + min (1 - t) t * (√a - √b) ^ 2 ≤ (1 - t) * a + t * b`. -/
theorem rpow_mul_rpow_add_min_sq_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a ^ (1 - t) * b ^ t + min (1 - t) t * (√a - √b) ^ 2 ≤ (1 - t) * a + t * b := by
  rcases le_total t (1 / 2) with ht_le | ht_ge
  · rw [min_eq_right (by linarith)]; exact rpow_geom_arith_two_weighted ha hb ht.1 ht_le
  · rw [min_eq_left (by linarith)]
    have hbase := rpow_geom_arith_two_weighted hb ha (sub_nonneg.mpr ht.2) (by linarith)
    rw [sub_sub_cancel] at hbase
    linarith [show (√b - √a) ^ 2 = (√a - √b) ^ 2 by ring]

private lemma rpow_sq_geom_arith_two_weighted {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (a ^ (1 - t) * b ^ t) ^ 2 + t ^ 2 * (a - b) ^ 2 ≤ ((1 - t) * a + t * b) ^ 2 := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - 2 * t)
    (by linarith : 0 ≤ 2 * t) (sq_nonneg a) (mul_nonneg ha hb) (by ring : (1 - 2 * t) + 2 * t = 1)
  have hlhs_eq : (a ^ 2) ^ (1 - 2 * t) * (a * b) ^ (2 * t) = (a ^ (1 - t) * b ^ t) ^ 2 := by
    rw [mul_pow, ← Real.rpow_two a, ← Real.rpow_mul ha, Real.mul_rpow ha hb,
      ← Real.rpow_two (a ^ (1 - t)), ← Real.rpow_mul ha,
      ← Real.rpow_two (b ^ t), ← Real.rpow_mul hb, ← mul_assoc]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · by_cases ht0' : t = 0
      · simp [ht0']
      · rcases eq_or_ne (1 - 2 * t) 0 with hz | hnz
        · have ht_half : t = 1 / 2 := by linarith
          rw [ht_half]
          norm_num
        · have h2nz : 2 * (1 - 2 * t) ≠ 0 := mul_ne_zero two_ne_zero hnz
          simp [Real.zero_rpow h2nz, Real.zero_rpow (by linarith : (1 - t) * 2 ≠ 0)]
    · rw [← Real.rpow_add ha_pos, show 2 * (1 - 2 * t) + 2 * t = (1 - t) * 2 by ring,
        show t * 2 = 2 * t by ring]
  have hrhs_eq : (1 - 2 * t) * a ^ 2 + 2 * t * (a * b) =
      ((1 - t) * a + t * b) ^ 2 - t ^ 2 * (a - b) ^ 2 := by ring
  linarith

/-- **Kittaneh–Manasrah squared Young inequality**: for `0 ≤ a`, `0 ≤ b`, and `t ∈ [0, 1]`,
`(a ^ (1 - t) * b ^ t) ^ 2 + min (1 - t) t ^ 2 * (a - b) ^ 2 ≤ ((1 - t) * a + t * b) ^ 2`. -/
theorem rpow_mul_rpow_sq_add_min_sq_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (a ^ (1 - t) * b ^ t) ^ 2 + min (1 - t) t ^ 2 * (a - b) ^ 2 ≤ ((1 - t) * a + t * b) ^ 2 := by
  rcases le_total t (1 / 2) with ht_le | ht_ge
  · rw [min_eq_right (by linarith)]; exact rpow_sq_geom_arith_two_weighted ha hb ht.1 ht_le
  · rw [min_eq_left (by linarith)]
    have hbase := rpow_sq_geom_arith_two_weighted hb ha (sub_nonneg.mpr ht.2) (by linarith)
    rw [sub_sub_cancel] at hbase
    linarith [show (b - a) ^ 2 = (a - b) ^ 2 by ring]

private lemma sq_rpow_half_nat {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    (x ^ ((m : ℝ) / 2)) ^ 2 = x ^ m := by
  rw [← Real.rpow_two (x ^ ((m : ℝ) / 2)), ← Real.rpow_mul hx, div_mul_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

private lemma sum_binomial_weight (t : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (1 - t) ^ (m - k) * t ^ k = 1 := by
  have h := add_pow t (1 - t) m
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm

private lemma sum_binomial_weight_mul_index (t : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2),
      ((n + 1).choose k : ℝ) * (1 - t) ^ (n + 1 - k) * t ^ k * (k : ℝ) =
        ((n + 1 : ℕ) : ℝ) * t := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have hcongr : ∀ j ∈ Finset.range (n + 1),
      ((n + 1).choose (j + 1) : ℝ) * (1 - t) ^ (n + 1 - (j + 1)) * t ^ (j + 1) *
          ((j + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * t * ((n.choose j : ℝ) * (1 - t) ^ (n - j) * t ^ j) := by
    intro j _
    have hch : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
    rw [Nat.succ_sub_succ_eq_sub, pow_succ]
    calc ((n + 1).choose (j + 1) : ℝ) * (1 - t) ^ (n - j) * (t ^ j * t) * ((j + 1 : ℕ) : ℝ)
        = (((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            (t * ((1 - t) ^ (n - j) * t ^ j)) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * t * ((n.choose j : ℝ) * (1 - t) ^ (n - j) * t ^ j) := by
            rw [hch]; ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_binomial_weight t n, mul_one]

private lemma sum_range_succ_two_diff (n : ℕ) (f g : ℕ → ℝ)
    (hmid : ∀ j ∈ Finset.range n, f (j + 1) = g (j + 1)) :
    ∑ k ∈ Finset.range (n + 2), f k =
      (∑ k ∈ Finset.range (n + 2), g k) + ((f 0 + f (n + 1)) - (g 0 + g (n + 1))) := by
  rw [Finset.sum_range_succ f (n + 1), Finset.sum_range_succ' f n,
    Finset.sum_range_succ g (n + 1), Finset.sum_range_succ' g n, Finset.sum_congr rfl hmid]
  ring

private lemma rpow_pow_geom_arith_weighted {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 - t) * b ^ t) ^ m + t ^ m * (a ^ ((m : ℝ) / 2) - b ^ ((m : ℝ) / 2)) ^ 2 ≤
      ((1 - t) * a + t * b) ^ m := by
  have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  have hm_half_ne : ((m : ℝ) / 2) ≠ 0 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [zero_pow hm_ne]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow (by linarith : 1 - t ≠ 0), zero_mul, zero_pow hm_ne, zero_add,
      Real.zero_rpow hm_half_ne, zero_sub, neg_sq, sq_rpow_half_nat hb m, mul_zero, zero_add,
      mul_pow]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [Real.zero_rpow ht_pos.ne', mul_zero, zero_pow hm_ne, zero_add,
      Real.zero_rpow hm_half_ne, sub_zero, sq_rpow_half_nat ha m, mul_zero, add_zero, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0 (by linarith) m) (pow_nonneg ha m)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let bw : ℕ → ℝ := fun k ↦ ((n + 1).choose k : ℝ) * (1 - t) ^ (n + 1 - k) * t ^ k
  let w : ℕ → ℝ := fun k ↦
    if k = 0 then (1 - t) ^ (n + 1) - t ^ (n + 1)
    else if k = n + 1 then 2 * t ^ (n + 1)
    else bw k
  let z : ℕ → ℝ := fun k ↦
    if k = 0 then a ^ (n + 1)
    else if k = n + 1 then a ^ (((n + 1 : ℕ) : ℝ) / 2) * b ^ (((n + 1 : ℕ) : ℝ) / 2)
    else a ^ (n + 1 - k) * b ^ k
  have hw_nonneg : ∀ k ∈ Finset.range (n + 2), 0 ≤ w k := by
    intro k _
    dsimp only [w, bw]
    split_ifs with hk0 hkn
    · exact sub_nonneg.mpr (pow_le_pow_left₀ ht0 (by linarith) (n + 1))
    · positivity
    · have h1t : 0 ≤ 1 - t := by linarith
      positivity
  have hz_nonneg : ∀ k ∈ Finset.range (n + 2), 0 ≤ z k := by
    intro k _
    dsimp only [z]
    split_ifs <;> positivity
  have hw_sum : ∑ k ∈ Finset.range (n + 2), w k = 1 := by
    rw [sum_range_succ_two_diff n w bw (fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [w, show j ≠ n by omega])]
    rw [sum_binomial_weight t (n + 1)]
    have hbw0 : bw 0 = (1 - t) ^ (n + 1) := by simp [bw]
    have hbwn : bw (n + 1) = t ^ (n + 1) := by simp [bw]
    have hw0 : w 0 = (1 - t) ^ (n + 1) - t ^ (n + 1) := by simp [w]
    have hwn : w (n + 1) = 2 * t ^ (n + 1) := by simp [w]
    linarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range (n + 2)) w z hw_nonneg hw_sum
    hz_nonneg
  let B : ℕ → ℝ := fun k ↦
    ((n + 1).choose k : ℝ) * ((1 - t) * a) ^ (n + 1 - k) * (t * b) ^ k
  have hB_sum : ∑ k ∈ Finset.range (n + 2), B k = ((1 - t) * a + t * b) ^ (n + 1) := by
    rw [add_comm ((1 - t) * a) (t * b), add_pow (t * b) ((1 - t) * a) (n + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [B]; ring
  have harith : ∑ k ∈ Finset.range (n + 2), w k * z k =
      ((1 - t) * a + t * b) ^ (n + 1) -
        t ^ (n + 1) * (a ^ (((n + 1 : ℕ) : ℝ) / 2) - b ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 := by
    rw [sum_range_succ_two_diff n (fun k ↦ w k * z k) B (fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      have hjne : j + 1 ≠ n + 1 := by omega
      simp only [w, z, bw, B, Nat.succ_ne_zero, hjne, ↓reduceIte, mul_pow]
      ring)]
    rw [hB_sum]
    have hB0 : B 0 = (1 - t) ^ (n + 1) * a ^ (n + 1) := by simp [B, mul_pow]
    have hBn : B (n + 1) = t ^ (n + 1) * b ^ (n + 1) := by simp [B, mul_pow]
    have hwz0 : w 0 * z 0 = ((1 - t) ^ (n + 1) - t ^ (n + 1)) * a ^ (n + 1) := by simp [w, z]
    have hwzn : w (n + 1) * z (n + 1) =
        2 * t ^ (n + 1) * (a ^ (((n + 1 : ℕ) : ℝ) / 2) * b ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
      simp [w, z]
    have hsq_exp : (a ^ (((n + 1 : ℕ) : ℝ) / 2) - b ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 =
        a ^ (n + 1) - 2 * (a ^ (((n + 1 : ℕ) : ℝ) / 2) * b ^ (((n + 1 : ℕ) : ℝ) / 2)) +
          b ^ (n + 1) := by
      calc (a ^ (((n + 1 : ℕ) : ℝ) / 2) - b ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2
          = (a ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 -
              2 * (a ^ (((n + 1 : ℕ) : ℝ) / 2) * b ^ (((n + 1 : ℕ) : ℝ) / 2)) +
              (b ^ (((n + 1 : ℕ) : ℝ) / 2)) ^ 2 := by ring
        _ = a ^ (n + 1) - 2 * (a ^ (((n + 1 : ℕ) : ℝ) / 2) * b ^ (((n + 1 : ℕ) : ℝ) / 2)) +
              b ^ (n + 1) := by rw [sq_rpow_half_nat ha (n + 1), sq_rpow_half_nat hb (n + 1)]
    rw [hB0, hBn, hwz0, hwzn, hsq_exp]
    ring
  let ea : ℕ → ℝ := fun k ↦
    if k = 0 then w 0 * ((n + 1 : ℕ) : ℝ)
    else if k = n + 1 then w (n + 1) * (((n + 1 : ℕ) : ℝ) / 2)
    else bw k * ((n + 1 - k : ℕ) : ℝ)
  let eb : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if k = n + 1 then w (n + 1) * (((n + 1 : ℕ) : ℝ) / 2)
    else bw k * (k : ℝ)
  have hzw : ∀ k ∈ Finset.range (n + 2), z k ^ w k = a ^ ea k * b ^ eb k := by
    intro k _
    dsimp only [z, ea, eb]
    split_ifs with hk0 hkn
    · subst hk0
      rw [← Real.rpow_natCast a (n + 1), ← Real.rpow_mul ha_pos.le, mul_comm, Real.rpow_zero,
        mul_one]
    · subst hkn
      rw [Real.mul_rpow (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _),
        ← Real.rpow_mul ha_pos.le, ← Real.rpow_mul hb_pos.le,
        mul_comm (((n + 1 : ℕ) : ℝ) / 2) (w (n + 1))]
    · have hwk : w k = bw k := by simp [w, hk0, hkn]
      rw [hwk, Real.mul_rpow (pow_nonneg ha_pos.le _) (pow_nonneg hb_pos.le _),
        ← Real.rpow_natCast a, ← Real.rpow_natCast b, ← Real.rpow_mul ha_pos.le,
        ← Real.rpow_mul hb_pos.le, mul_comm ((n + 1 - k : ℕ) : ℝ), mul_comm (k : ℝ)]
  have hea_sum : ∑ k ∈ Finset.range (n + 2), ea k = ((n + 1 : ℕ) : ℝ) * (1 - t) := by
    rw [sum_range_succ_two_diff n ea (fun k ↦ bw k * ((n + 1 - k : ℕ) : ℝ)) (fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [ea, show j ≠ n by omega])]
    have hbw_a : ∑ k ∈ Finset.range (n + 2), bw k * ((n + 1 - k : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (1 - t) := by
      have hcongr : ∀ k ∈ Finset.range (n + 2),
          bw k * ((n + 1 - k : ℕ) : ℝ) =
            bw k * ((n + 1 : ℕ) : ℝ) - bw k * (k : ℝ) := fun k hk ↦ by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_binomial_weight t (n + 1), sum_binomial_weight_mul_index t n]
      ring
    rw [hbw_a]
    have hea0 : ea 0 = ((1 - t) ^ (n + 1) - t ^ (n + 1)) * ((n + 1 : ℕ) : ℝ) := by simp [ea, w]
    have hean : ea (n + 1) = 2 * t ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / 2) := by
      simp [ea, w]
    have hbwa0 : bw 0 * ((n + 1 - 0 : ℕ) : ℝ) = (1 - t) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) := by
      simp [bw]
    have hbwan : bw (n + 1) * ((n + 1 - (n + 1) : ℕ) : ℝ) = 0 := by simp [bw]
    rw [hea0, hean, hbwa0, hbwan]
    ring
  have heb_sum : ∑ k ∈ Finset.range (n + 2), eb k = ((n + 1 : ℕ) : ℝ) * t := by
    rw [sum_range_succ_two_diff n eb (fun k ↦ bw k * (k : ℝ)) (fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [eb, show j ≠ n by omega])]
    rw [sum_binomial_weight_mul_index t n]
    have heb0 : eb 0 = 0 := by simp [eb]
    have hebn : eb (n + 1) = 2 * t ^ (n + 1) * (((n + 1 : ℕ) : ℝ) / 2) := by
      simp [eb, w]
    have hbwbn : bw (n + 1) * ((n + 1 : ℕ) : ℝ) = t ^ (n + 1) * ((n + 1 : ℕ) : ℝ) := by
      simp [bw]
    rw [heb0, hebn, Nat.cast_zero, mul_zero, hbwbn]
    ring
  have hprod_pow : ∀ (x : ℝ) (hx : 0 < x) (e : ℕ → ℝ) (s : Finset ℕ),
      ∏ k ∈ s, x ^ e k = x ^ (∑ k ∈ s, e k) := by
    intro x hx e s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hks ih => rw [Finset.prod_cons, Finset.sum_cons, ih, ← Real.rpow_add hx]
  have hgeom : ∏ k ∈ Finset.range (n + 2), z k ^ w k = (a ^ (1 - t) * b ^ t) ^ (n + 1) := by
    rw [Finset.prod_congr rfl hzw, Finset.prod_mul_distrib, hprod_pow a ha_pos ea,
      hprod_pow b hb_pos eb, hea_sum, heb_sum, mul_comm ((n + 1 : ℕ) : ℝ) (1 - t),
      mul_comm ((n + 1 : ℕ) : ℝ) t, Real.rpow_mul ha_pos.le, Real.rpow_mul hb_pos.le,
      Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]
  linarith

/-- **Manasrah–Kittaneh `m`-th power Young inequality**: for `0 ≤ a`, `0 ≤ b`, `t ∈ [0, 1]`, and
`1 ≤ m`, `(a ^ (1 - t) * b ^ t) ^ m + min (1 - t) t ^ m * (a ^ (m / 2) - b ^ (m / 2)) ^ 2 ≤`
`((1 - t) * a + t * b) ^ m`. -/
theorem rpow_mul_rpow_pow_add_min_pow_sq_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 - t) * b ^ t) ^ m +
      min (1 - t) t ^ m * (a ^ ((m : ℝ) / 2) - b ^ ((m : ℝ) / 2)) ^ 2 ≤
        ((1 - t) * a + t * b) ^ m := by
  rcases le_total t (1 / 2) with ht_le | ht_ge
  · rw [min_eq_right (by linarith)]
    exact rpow_pow_geom_arith_weighted ha hb ht.1 ht_le hm
  · rw [min_eq_left (by linarith)]
    have hbase := rpow_pow_geom_arith_weighted hb ha (sub_nonneg.mpr ht.2) (by linarith) hm
    rw [sub_sub_cancel, mul_comm (b ^ t), add_comm (t * b)] at hbase
    linarith [show (b ^ ((m : ℝ) / 2) - a ^ ((m : ℝ) / 2)) ^ 2 =
      (a ^ ((m : ℝ) / 2) - b ^ ((m : ℝ) / 2)) ^ 2 by ring]

/-- **Hölder-conjugate `m`-th power Young inequality**: for conjugate exponents
`p.HolderConjugate q`, nonnegative reals `0 ≤ σ`, `0 ≤ τ`, integer `1 ≤ m`, and real `1 ≤ r`,
`(σ ^ (1 / p) * τ ^ (1 / q)) ^ m + min (1 / p) (1 / q) ^ m * (σ ^ (m / 2) - τ ^ (m / 2)) ^ 2 ≤`
`(σ ^ r / p + τ ^ r / q) ^ (m / r)`. -/
theorem holderConjugate_rpow_pow_add_min_pow_sq_le {p q σ τ r : ℝ}
    (hpq : p.HolderConjugate q) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) {m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (σ ^ (1 / p) * τ ^ (1 / q)) ^ m +
      min (1 / p) (1 / q) ^ m * (σ ^ ((m : ℝ) / 2) - τ ^ ((m : ℝ) / 2)) ^ 2 ≤
        (σ ^ r / p + τ ^ r / q) ^ ((m : ℝ) / r) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hsum_inv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
  have h1t : 1 - 1 / q = 1 / p := by linarith
  have hq_mem : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [show 0 ≤ 1 / p by positivity]⟩
  have hbase := rpow_mul_rpow_pow_add_min_pow_sq_le hσ hτ hq_mem hm
  rw [h1t, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul] at hbase
  have hconv := (convexOn_rpow hr).2 hσ hτ (by positivity : 0 ≤ 1 / p)
    (by positivity : 0 ≤ 1 / q) hsum_inv
  simp only [smul_eq_mul, div_mul_eq_mul_div, one_mul] at hconv
  have hpow := Real.rpow_le_rpow (by positivity) hconv (by positivity : 0 ≤ (m : ℝ) / r)
  rw [← Real.rpow_mul (by positivity : 0 ≤ σ / p + τ / q), mul_div_cancel₀ _ hr_pos.ne',
    Real.rpow_natCast] at hpow
  exact hbase.trans hpow

end Real

/-! ### 2. Buzano-Type Two-Vector Quadratic Inner-Product Inequalities -/

namespace InnerProductSpace

private lemma real_quad_sum_le_eigen {A B C r s : ℝ} :
    A * r ^ 2 + B * s ^ 2 + 2 * C * r * s ≤
      (1 / 2 : ℝ) * (A + B + √((A - B) ^ 2 + 4 * C ^ 2)) * (r ^ 2 + s ^ 2) := by
  set Λ : ℝ := (1 / 2 : ℝ) * (A + B + √((A - B) ^ 2 + 4 * C ^ 2))
  have hsqrt_ge : |A - B| ≤ √((A - B) ^ 2 + 4 * C ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg C])
  have hΛ_ge_A : 0 ≤ Λ - A := by
    have := (le_abs_self (A - B)).trans hsqrt_ge; dsimp [Λ]; linarith
  have hΛ_ge_B : 0 ≤ Λ - B := by
    have := (neg_sub A B ▸ neg_le_abs (A - B)).trans hsqrt_ge; dsimp [Λ]; linarith
  have hprod : (Λ - A) * (Λ - B) = C ^ 2 := by
    have hsq : (2 * Λ - A - B) ^ 2 = (A - B) ^ 2 + 4 * C ^ 2 := by
      rw [show 2 * Λ - A - B = √((A - B) ^ 2 + 4 * C ^ 2) by dsimp [Λ]; ring,
        Real.sq_sqrt (by positivity)]
    linarith
  have hdiff : Λ * (r ^ 2 + s ^ 2) - (A * r ^ 2 + B * s ^ 2 + 2 * C * r * s) =
      (Λ - A) * r ^ 2 - 2 * C * r * s + (Λ - B) * s ^ 2 := by ring
  rcases hΛ_ge_A.eq_or_lt with hzero | hpos
  · have hc0 : C = 0 := sq_eq_zero_iff.mp (by rw [← hprod, ← hzero, zero_mul])
    have hquad : 0 ≤ (Λ - A) * r ^ 2 - 2 * C * r * s + (Λ - B) * s ^ 2 := by
      rw [← hzero, hc0]; nlinarith [sq_nonneg s]
    linarith
  · have hid : (Λ - A) * ((Λ - A) * r ^ 2 - 2 * C * r * s + (Λ - B) * s ^ 2) =
        ((Λ - A) * r - C * s) ^ 2 := by
      calc (Λ - A) * ((Λ - A) * r ^ 2 - 2 * C * r * s + (Λ - B) * s ^ 2)
          = ((Λ - A) * r) ^ 2 - 2 * ((Λ - A) * r) * (C * s) + ((Λ - A) * (Λ - B)) * s ^ 2 := by
              ring
        _ = ((Λ - A) * r - C * s) ^ 2 := by rw [hprod]; ring
    linarith [nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg _) hpos]

/-- **Buzano-type two-vector quadratic inner-product inequality**: for all vectors `a, b, x` in an
inner product space over `RCLike 𝕜`,
`‖⟪a, x⟫_𝕜‖ ^ 2 + ‖⟪b, x⟫_𝕜‖ ^ 2 ≤`
`‖x‖ ^ 2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 + √((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + 4 * ‖⟪a, b⟫_𝕜‖ ^ 2)) / 2)`. -/
theorem norm_inner_sq_add_norm_inner_sq_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b x : E) :
    ‖⟪a, x⟫_𝕜‖ ^ 2 + ‖⟪b, x⟫_𝕜‖ ^ 2 ≤
      ‖x‖ ^ 2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 +
        √((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + 4 * ‖⟪a, b⟫_𝕜‖ ^ 2)) / 2) := by
  set u : 𝕜 := ⟪a, x⟫_𝕜
  set v : 𝕜 := ⟪b, x⟫_𝕜
  set w : E := u • a + v • b
  have hsq_K : ∀ z : 𝕜, conj z * z = ((‖z‖ ^ 2 : ℝ) : 𝕜) := fun z ↦ by
    rw [RCLike.conj_mul, RCLike.ofReal_pow]
  have hsum_inner : ⟪x, w⟫_𝕜 = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : 𝕜) := by
    calc ⟪x, w⟫_𝕜 = u * ⟪x, a⟫_𝕜 + v * ⟪x, b⟫_𝕜 := by
          simp only [w, inner_add_right, inner_smul_right]
      _ = conj u * u + conj v * v := by
          rw [← inner_conj_symm x a, ← inner_conj_symm x b]
          ring
      _ = ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : 𝕜) := by rw [hsq_K u, hsq_K v, RCLike.ofReal_add]
  set S : ℝ := ‖u‖ ^ 2 + ‖v‖ ^ 2
  have hS_nn : 0 ≤ S := by positivity
  have hcs : S ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    have hnorm_in : ‖⟪x, w⟫_𝕜‖ = S := by rw [hsum_inner, RCLike.norm_ofReal, abs_of_nonneg hS_nn]
    calc S ^ 2 ≤ (‖x‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ hS_nn (hnorm_in ▸ norm_inner_le_norm x w) 2
      _ = ‖x‖ ^ 2 * ‖w‖ ^ 2 := by ring
  have hw_sq : ‖w‖ ^ 2 =
      ‖u‖ ^ 2 * ‖a‖ ^ 2 + ‖v‖ ^ 2 * ‖b‖ ^ 2 + 2 * RCLike.re (conj u * v * ⟪a, b⟫_𝕜) := by
    have hw_in : ⟪w, w⟫_𝕜 =
        ((‖u‖ ^ 2 * ‖a‖ ^ 2 + ‖v‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : 𝕜) +
          conj u * v * ⟪a, b⟫_𝕜 + conj (conj u * v * ⟪a, b⟫_𝕜) := by
      dsimp only [w]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
      rw [inner_self_eq_norm_sq_to_K a, inner_self_eq_norm_sq_to_K b,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← inner_conj_symm b a]
      simp only [RingHom.map_mul, RCLike.conj_conj]
      have hu_sq := hsq_K u
      have hv_sq := hsq_K v
      push_cast at hu_sq hv_sq ⊢
      linear_combination (‖a‖ : 𝕜) ^ 2 * hu_sq + (‖b‖ : 𝕜) ^ 2 * hv_sq
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) w, hw_in, map_add, map_add, RCLike.ofReal_re,
      RCLike.conj_re]
    ring
  have hre_le : RCLike.re (conj u * v * ⟪a, b⟫_𝕜) ≤ ‖u‖ * ‖v‖ * ‖⟪a, b⟫_𝕜‖ :=
    (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, norm_mul, RCLike.norm_conj])
  set Λ : ℝ :=
    (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2 + √((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + 4 * ‖⟪a, b⟫_𝕜‖ ^ 2))
  have hquad := real_quad_sum_le_eigen (A := ‖a‖ ^ 2) (B := ‖b‖ ^ 2) (C := ‖⟪a, b⟫_𝕜‖)
    (r := ‖u‖) (s := ‖v‖)
  have hS_sq : S ^ 2 ≤ (‖x‖ ^ 2 * Λ) * S := by
    calc S ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := hcs
      _ ≤ ‖x‖ ^ 2 * (‖a‖ ^ 2 * ‖u‖ ^ 2 + ‖b‖ ^ 2 * ‖v‖ ^ 2 + 2 * ‖⟪a, b⟫_𝕜‖ * ‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ ‖x‖ ^ 2 * (Λ * S) := mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
      _ = (‖x‖ ^ 2 * Λ) * S := by ring
  have hS_bound : S ≤ ‖x‖ ^ 2 * Λ := by
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · rw [← hS0]; positivity
    · rw [sq] at hS_sq
      exact le_of_mul_le_mul_right hS_sq hS_pos
  have hΛ_eq : Λ = (‖a‖ ^ 2 + ‖b‖ ^ 2 + √((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + 4 * ‖⟪a, b⟫_𝕜‖ ^ 2)) / 2 := by
    dsimp [Λ]; ring
  rwa [← hΛ_eq]

/-- Coarse maximum form of `norm_inner_sq_add_norm_inner_sq_le`:
`‖⟪a, x⟫_𝕜‖ ^ 2 + ‖⟪b, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 * (max (‖a‖ ^ 2) (‖b‖ ^ 2) + ‖⟪a, b⟫_𝕜‖)`. -/
theorem norm_inner_sq_add_norm_inner_sq_le_max {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (a b x : E) :
    ‖⟪a, x⟫_𝕜‖ ^ 2 + ‖⟪b, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 * (max (‖a‖ ^ 2) (‖b‖ ^ 2) + ‖⟪a, b⟫_𝕜‖) := by
  have hsqrt : √((‖a‖ ^ 2 - ‖b‖ ^ 2) ^ 2 + 4 * ‖⟪a, b⟫_𝕜‖ ^ 2) ≤
      |‖a‖ ^ 2 - ‖b‖ ^ 2| + 2 * ‖⟪a, b⟫_𝕜‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |‖a‖ ^ 2 - ‖b‖ ^ 2| + 2 * ‖⟪a, b⟫_𝕜‖)]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_abs (‖a‖ ^ 2 - ‖b‖ ^ 2),
      mul_nonneg (abs_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2)) (norm_nonneg ⟪a, b⟫_𝕜)]
  have hmax : ‖a‖ ^ 2 + ‖b‖ ^ 2 + |‖a‖ ^ 2 - ‖b‖ ^ 2| = 2 * max (‖a‖ ^ 2) (‖b‖ ^ 2) := by
    rcases le_total (‖a‖ ^ 2) (‖b‖ ^ 2) with hab | hba
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  exact (norm_inner_sq_add_norm_inner_sq_le (𝕜 := 𝕜) a b x).trans
    (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

end InnerProductSpace

namespace ContinuousLinearMap

section BuzanoOperator

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- Operator-symmetric Buzano quadratic bound: for `T : E →L[𝕜] E` and `x, y : E`,
`‖⟪T x, y⟫_𝕜‖ ^ 2 + ‖⟪x, T y⟫_𝕜‖ ^ 2 ≤`
`‖y‖ ^ 2 * ((‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 +`
`√((‖T x‖ ^ 2 - ‖(T†) x‖ ^ 2) ^ 2 + 4 * ‖⟪x, (T ^ 2) x⟫_𝕜‖ ^ 2)) / 2)`. -/
theorem norm_inner_sq_add_norm_inner_sq_le (T : E →L[𝕜] E) (x y : E) :
    ‖⟪T x, y⟫_𝕜‖ ^ 2 + ‖⟪x, T y⟫_𝕜‖ ^ 2 ≤
      ‖y‖ ^ 2 * ((‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 +
        √((‖T x‖ ^ 2 - ‖(T†) x‖ ^ 2) ^ 2 + 4 * ‖⟪x, (T ^ 2) x⟫_𝕜‖ ^ 2)) / 2) := by
  have h := InnerProductSpace.norm_inner_sq_add_norm_inner_sq_le (𝕜 := 𝕜) (T x) ((T†) x) y
  rwa [adjoint_inner_left, adjoint_inner_right, ← comp_apply, ← mul_def, ← pow_two,
    norm_inner_symm ((T ^ 2) x) x] at h

/-- **Buzano–Kittaneh quadratic-form bound**: for any bounded operator `T : E →L[𝕜] E` and
`x : E`, `‖⟪x, T x⟫_𝕜‖ ^ 2 ≤ (1 / 2) * (‖T x‖ * ‖(T†) x‖ + ‖⟪x, (T ^ 2) x⟫_𝕜‖) * ‖x‖ ^ 2`. -/
theorem norm_inner_sq_le_half_mul_add_inner_sq (T : E →L[𝕜] E) (x : E) :
    ‖⟪x, T x⟫_𝕜‖ ^ 2 ≤
      (1 / 2 : ℝ) * (‖T x‖ * ‖(T†) x‖ + ‖⟪x, (T ^ 2) x⟫_𝕜‖) * ‖x‖ ^ 2 := by
  have hbuz := InnerProductSpace.norm_inner_mul_inner_le (𝕜 := 𝕜) (T x) ((T†) x) x
  have hprod : ‖⟪T x, x⟫_𝕜 * ⟪x, (T†) x⟫_𝕜‖ = ‖⟪x, T x⟫_𝕜‖ ^ 2 := by
    rw [norm_mul, norm_inner_symm (T x) x, adjoint_inner_right, norm_inner_symm (T x) x, sq]
  have hTTadj : ‖⟪T x, (T†) x⟫_𝕜‖ = ‖⟪x, (T ^ 2) x⟫_𝕜‖ := by
    rw [adjoint_inner_right, ← comp_apply, ← mul_def, ← pow_two, norm_inner_symm]
  rw [hprod, hTTadj] at hbuz
  linarith

/-- Additive quadratic-form bound from `norm_inner_sq_le_half_mul_add_inner_sq`:
`‖⟪x, T x⟫_𝕜‖ ^ 2 ≤`
`((1 / 4) * RCLike.re ⟪(T† ∘L T + T ∘L T†) x, x⟫_𝕜 + (1 / 2) * ‖⟪x, (T ^ 2) x⟫_𝕜‖) * ‖x‖ ^ 2`. -/
theorem norm_inner_sq_le_quarter_add_half_inner_sq (T : E →L[𝕜] E) (x : E) :
    ‖⟪x, T x⟫_𝕜‖ ^ 2 ≤
      ((1 / 4 : ℝ) * RCLike.re ⟪(T† ∘L T + T ∘L T†) x, x⟫_𝕜 +
        (1 / 2 : ℝ) * ‖⟪x, (T ^ 2) x⟫_𝕜‖) * ‖x‖ ^ 2 := by
  have h1 := norm_inner_sq_le_half_mul_add_inner_sq T x
  have ham : ‖T x‖ * ‖(T†) x‖ ≤ (1 / 2 : ℝ) * (‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2) := by
    nlinarith [sq_nonneg (‖T x‖ - ‖(T†) x‖)]
  have hre : ‖T x‖ ^ 2 + ‖(T†) x‖ ^ 2 = RCLike.re ⟪(T† ∘L T + T ∘L T†) x, x⟫_𝕜 := by
    rw [add_apply, inner_add_left, map_add, norm_sq_eq_re_inner (𝕜 := 𝕜) (T x),
      norm_sq_eq_re_inner (𝕜 := 𝕜) ((T†) x), comp_apply, comp_apply,
      adjoint_inner_left T x (T x), adjoint_inner_right T ((T†) x) x]
  rw [hre] at ham
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end BuzanoOperator

/-! ### 3. Mond–Pečarić / Jensen–CFC Bounds and Negative-Exponent Hölder–McCarthy -/

private lemma exists_affine_le_of_mem_interior {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {c : ℝ} (hc : c ∈ interior I) :
    ∃ m : ℝ, ∀ y ∈ I, f c + m * (y - c) ≤ f y := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have ha_mem : c - ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show c - ε / 2 - c = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith)
  have hb_mem : c + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show c + ε / 2 - c = ε / 2 by ring,
      abs_of_pos (half_pos hε)]
    linarith)
  have hslope := (convexOn_iff_slope_mono_adjacent.mp hf).2
  let S : Set ℝ := (fun x : ℝ ↦ (f c - f x) / (c - x)) '' {x ∈ I | x < c}
  have hS_ne : S.Nonempty := ⟨(f c - f (c - ε / 2)) / (c - (c - ε / 2)),
    ⟨c - ε / 2, ⟨ha_mem, by linarith⟩, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨(f (c + ε / 2) - f c) / (c + ε / 2 - c), by
    rintro _ ⟨x, ⟨hxI, hxc⟩, rfl⟩
    exact hslope hxI hb_mem hxc (by linarith)⟩
  refine ⟨sSup S, fun y hyI ↦ ?_⟩
  rcases lt_trichotomy y c with hyc | rfl | hcy
  · have hle : (f c - f y) / (c - y) ≤ sSup S :=
      le_csSup hS_bdd ⟨y, ⟨hyI, hyc⟩, rfl⟩
    have hmul := (div_le_iff₀ (sub_pos.mpr hyc)).mp hle
    linarith
  · simp
  · have hge : sSup S ≤ (f y - f c) / (y - c) := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨x, ⟨hxI, hxc⟩, rfl⟩
      exact hslope hxI hyI hxc hcy
    have hmul := (le_div_iff₀ (sub_pos.mpr hcy)).mp hge
    linarith

section JensenCFC

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

omit [CompleteSpace E] in
private lemma algebraMap_apply_eq_ofReal_smul (r : ℝ) (x : E) :
    algebraMap ℝ (E →L[𝕜] E) r x = (r : 𝕜) • x := by
  rw [IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E), Algebra.algebraMap_eq_smul_one,
    RCLike.algebraMap_eq_ofReal, smul_apply, one_def, id_apply]

omit [CompleteSpace E] in
private lemma re_inner_real_smul_right' (a : ℝ) (T : E →L[𝕜] E) (x : E) :
    RCLike.re ⟪x, (a • T) x⟫_𝕜 = a * RCLike.re ⟪x, T x⟫_𝕜 := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 a T, RCLike.algebraMap_eq_ofReal, smul_apply,
    inner_smul_right, RCLike.re_ofReal_mul]

omit [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma re_inner_le_of_le' {A B : E →L[𝕜] E} (hab : A ≤ B) (x : E) :
    RCLike.re ⟪x, A x⟫_𝕜 ≤ RCLike.re ⟪x, B x⟫_𝕜 := by
  have h := (le_def.mp hab).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, map_sub] at h; linarith

omit [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
private lemma re_inner_unit_normalize' (A : E →L[𝕜] E) {x : E} (hx : x ≠ 0) :
    RCLike.re ⟪x, A x⟫_𝕜 =
      ‖x‖ ^ 2 * RCLike.re ⟪((‖x‖ : 𝕜)⁻¹) • x, A (((‖x‖ : 𝕜)⁻¹) • x)⟫_𝕜 := by
  have hne : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hxu : (‖x‖ : 𝕜) • (((‖x‖ : 𝕜)⁻¹) • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
  conv_lhs => rw [← hxu]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
    ← RCLike.ofReal_mul, ← sq, RCLike.re_ofReal_mul]

private lemma abs_le_norm_of_mem_spectrum {P : E →L[𝕜] E} {r : ℝ} (hr : r ∈ spectrum ℝ P) :
    |r| ≤ ‖P‖ := by
  by_contra! hlt
  have hr_ne : r ≠ 0 := fun h0 ↦ by simp [h0] at hlt; linarith [norm_nonneg P]
  have hlt1 : ‖r⁻¹ • P‖ < 1 := by
    rw [← IsScalarTower.algebraMap_smul 𝕜 r⁻¹ P, RCLike.algebraMap_eq_ofReal, norm_smul,
      RCLike.norm_ofReal, abs_inv, inv_mul_lt_iff₀ (abs_pos.mpr hr_ne), mul_one]
    exact hlt
  have hEq : algebraMap ℝ (E →L[𝕜] E) r - P = algebraMap ℝ (E →L[𝕜] E) r * (1 - r⁻¹ • P) := by
    rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ hr_ne, one_smul]
  rw [spectrum.mem_iff, hEq] at hr
  exact hr (((IsUnit.mk0 r hr_ne).map (algebraMap ℝ (E →L[𝕜] E))).mul
    (isUnit_one_sub_of_norm_lt_one hlt1))

private lemma opNorm_le_of_abs_spectrum_le {B : E →L[𝕜] E} (hB : IsSelfAdjoint B)
    {δ : ℝ} (hδ : 0 ≤ δ) (hlo : -(algebraMap ℝ (E →L[𝕜] E) δ) ≤ B)
    (hhi : B ≤ algebraMap ℝ (E →L[𝕜] E) δ) : ‖B‖ ≤ δ := by
  rw [← hB.numericalRadius_eq_opNorm, numericalRadius_le_iff hδ]
  intro y hy
  have halg_re : RCLike.re ⟪y, algebraMap ℝ (E →L[𝕜] E) δ y⟫_𝕜 = δ := by
    rw [algebraMap_apply_eq_ofReal_smul, inner_smul_right, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq, hy, one_pow, mul_one]
  have hre_hi := halg_re ▸ re_inner_le_of_le' hhi y
  have hre_lo := (show RCLike.re ⟪y, (-(algebraMap ℝ (E →L[𝕜] E) δ)) y⟫_𝕜 = -δ by
    rw [neg_apply, inner_neg_right, map_neg, halg_re]) ▸ re_inner_le_of_le' hlo y
  have hreal : ((RCLike.re ⟪y, B y⟫_𝕜 : ℝ) : 𝕜) = ⟪y, B y⟫_𝕜 :=
    RCLike.conj_eq_iff_re.mp (by rw [inner_conj_symm (B y) y, hB.isSymmetric.apply_clm y y])
  rw [← hreal, RCLike.norm_ofReal, abs_le]
  exact ⟨hre_lo, hre_hi⟩

private lemma cfc_apply_eq_smul_of_apply_eq_smul {P : E →L[𝕜] E} (hP : IsSelfAdjoint P)
    {a : ℝ} {x : E} (hx_ne : x ≠ 0) (hPx : P x = algebraMap ℝ (E →L[𝕜] E) a x)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ P)) :
    cfc f P x = algebraMap ℝ (E →L[𝕜] E) (f a) x := by
  have ha_spec : a ∈ spectrum ℝ P := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have h0 : (algebraMap ℝ (E →L[𝕜] E) a - P) x = 0 := by rw [sub_apply, hPx, sub_self]
    exact hx_ne (by
      calc x = ((↑u⁻¹ * ↑u : E →L[𝕜] E)) x := by simp
        _ = (↑u⁻¹ : E →L[𝕜] E) ((algebraMap ℝ (E →L[𝕜] E) a - P) x) := by
            rw [mul_def, comp_apply, hu]
        _ = 0 := by rw [h0, map_zero])
  have hpow : ∀ k : ℕ, (P ^ k) x = algebraMap ℝ (E →L[𝕜] E) (a ^ k) x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ', mul_def, comp_apply, hk, algebraMap_apply_eq_ofReal_smul, map_smul, hPx,
        algebraMap_apply_eq_ofReal_smul, smul_smul, ← RCLike.ofReal_mul, mul_comm (a ^ k) a,
        ← pow_succ', algebraMap_apply_eq_ofReal_smul]
  have hpoly : ∀ p : Polynomial ℝ,
      Polynomial.aeval P p x = algebraMap ℝ (E →L[𝕜] E) (p.eval a) x := fun p ↦ by
    rw [Polynomial.aeval_eq_sum_range, sum_apply,
      Polynomial.eval_eq_sum_range, algebraMap_apply_eq_ofReal_smul]
    have hterm : ∀ i : ℕ, (p.coeff i • P ^ i) x = ((p.coeff i * a ^ i : ℝ) : 𝕜) • x := fun i ↦ by
      rw [← IsScalarTower.algebraMap_smul 𝕜 (p.coeff i) (P ^ i), RCLike.algebraMap_eq_ofReal,
        smul_apply, hpow i, algebraMap_apply_eq_ofReal_smul, smul_smul, ← RCLike.ofReal_mul]
    simp_rw [hterm, ← Finset.sum_smul, RCLike.ofReal_sum]
  let fS : C((spectrum ℝ P : Set ℝ), ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (ContinuousFunctionalCalculus.isCompact_spectrum P).isClosed fS
  have hg_eq : ∀ r ∈ spectrum ℝ P, g r = f r := fun r hr ↦
    congrFun (congrArg DFunLike.coe hg) ⟨r, hr⟩
  rw [cfc_congr (g := g) fun r hr ↦ (hg_eq r hr).symm, ← hg_eq a ha_spec]
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  set δ : ℝ := ε / (2 * (‖x‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(‖P‖ + 1)) (‖P‖ + 1) g
    g.continuous.continuousOn δ hδ
  have hsub : ∀ r ∈ spectrum ℝ P, r ∈ Set.Icc (-(‖P‖ + 1)) (‖P‖ + 1) := fun r hr ↦
    abs_le.mp ((abs_le_norm_of_mem_spectrum hr).trans (le_add_of_nonneg_right zero_le_one))
  have hgp_cont : ContinuousOn (fun r : ℝ ↦ g r - p.eval r) (spectrum ℝ P) :=
    g.continuous.continuousOn.sub p.continuous.continuousOn
  set B : E →L[𝕜] E := cfc (fun r : ℝ ↦ g r - p.eval r) P
  have hB_sub : B x = cfc g P x - algebraMap ℝ (E →L[𝕜] E) (p.eval a) x := by
    dsimp only [B]
    rw [cfc_sub (fun r ↦ g r) (fun r ↦ p.eval r) P g.continuous.continuousOn
      p.continuous.continuousOn, cfc_polynomial p P hP, sub_apply, hpoly p]
  have hB_lo : -(algebraMap ℝ (E →L[𝕜] E) δ) ≤ B := by
    rw [← cfc_const δ P hP, ← cfc_neg]
    exact cfc_mono (fun r hr ↦ by linarith [(abs_lt.mp (hp r (hsub r hr))).2])
      (by fun_prop) hgp_cont
  have hB_hi : B ≤ algebraMap ℝ (E →L[𝕜] E) δ :=
    cfc_le_algebraMap _ δ P (fun r hr ↦ by linarith [(abs_lt.mp (hp r (hsub r hr))).1])
      hgp_cont hP
  have hB_norm : ‖B‖ ≤ δ := opNorm_le_of_abs_spectrum_le IsSelfAdjoint.cfc hδ.le hB_lo hB_hi
  have hdiff_pt :
      ‖algebraMap ℝ (E →L[𝕜] E) (p.eval a) x - algebraMap ℝ (E →L[𝕜] E) (g a) x‖ ≤ δ * ‖x‖ := by
    rw [algebraMap_apply_eq_ofReal_smul, algebraMap_apply_eq_ofReal_smul, ← sub_smul,
      ← RCLike.ofReal_sub, norm_smul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (hp a (hsub a ha_spec)).le (norm_nonneg x)
  have hsplit : cfc g P x - algebraMap ℝ (E →L[𝕜] E) (g a) x =
      B x + (algebraMap ℝ (E →L[𝕜] E) (p.eval a) x - algebraMap ℝ (E →L[𝕜] E) (g a) x) := by
    rw [hB_sub, sub_add_sub_cancel]
  calc ‖cfc g P x - algebraMap ℝ (E →L[𝕜] E) (g a) x‖
      = ‖B x + (algebraMap ℝ (E →L[𝕜] E) (p.eval a) x - algebraMap ℝ (E →L[𝕜] E) (g a) x)‖ := by
          rw [hsplit]
    _ ≤ ‖B‖ * ‖x‖ + δ * ‖x‖ := (norm_add_le _ _).trans (add_le_add (B.le_opNorm x) hdiff_pt)
    _ ≤ δ * ‖x‖ + δ * ‖x‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right hB_norm (norm_nonneg x)) _
    _ ≤ 2 * (‖x‖ + 1) * δ := by linarith
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma re_inner_cfc_eq_of_le_endpoint {P : E →L[𝕜] E} (hP : IsSelfAdjoint P)
    {a : ℝ} (ha_le : algebraMap ℝ (E →L[𝕜] E) a ≤ P)
    {x : E} (hx : ‖x‖ = 1) (hre : RCLike.re ⟪x, P x⟫_𝕜 = a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ P)) :
    RCLike.re ⟪x, cfc f P x⟫_𝕜 = f a := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  set Q : E →L[𝕜] E := P - algebraMap ℝ (E →L[𝕜] E) a
  have hQ : 0 ≤ Q := sub_nonneg.mpr ha_le
  have hQ_re : RCLike.re ⟪x, Q x⟫_𝕜 = 0 := by
    rw [sub_apply, inner_sub_right, map_sub, hre, algebraMap_apply_eq_ofReal_smul,
      inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hx, one_pow, mul_one,
      sub_self]
  set S : E →L[𝕜] E := CFC.sqrt Q
  have hS_symm : (S : E →ₗ[𝕜] E).IsSymmetric :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Q)).isSymmetric
  have hSx0 : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), hS_symm.apply_clm x (S x), ← comp_apply, ← mul_def,
      show S = CFC.sqrt Q from rfl, CFC.sqrt_mul_sqrt_self Q hQ, hQ_re]))
  have hPx : P x = algebraMap ℝ (E →L[𝕜] E) a x := sub_eq_zero.mp (by
    calc Q x = (S * S) x := by rw [show S = CFC.sqrt Q from rfl, CFC.sqrt_mul_sqrt_self Q hQ]
      _ = 0 := by rw [mul_def, comp_apply, hSx0, map_zero])
  rw [cfc_apply_eq_smul_of_apply_eq_smul hP hx_ne hPx hf, algebraMap_apply_eq_ofReal_smul,
    inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq, hx, one_pow, mul_one]

private lemma re_inner_cfc_eq_of_ge_endpoint {P : E →L[𝕜] E} (hP : IsSelfAdjoint P)
    {b : ℝ} (hb_ge : P ≤ algebraMap ℝ (E →L[𝕜] E) b)
    {x : E} (hx : ‖x‖ = 1) (hre : RCLike.re ⟪x, P x⟫_𝕜 = b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ P)) :
    RCLike.re ⟪x, cfc f P x⟫_𝕜 = f b := by
  have hspec_neg : ContinuousOn (fun t : ℝ ↦ f (-t)) (spectrum ℝ (-P)) :=
    hf.comp continuous_neg.continuousOn fun t ht ↦ by
      rw [← spectrum.neg_eq, Set.mem_neg] at ht
      exact ht
  have hres := re_inner_cfc_eq_of_le_endpoint hP.neg
    (by rw [map_neg, neg_le_neg_iff]; exact hb_ge)
    hx (by rw [neg_apply, inner_neg_right, map_neg, hre]) hspec_neg
  have hcfc_neg : cfc (fun t : ℝ ↦ f (-t)) (-P) = cfc f P := by
    have hcont_im : ContinuousOn f ((fun x : ℝ ↦ -x) '' spectrum ℝ (-P)) := by
      refine hf.mono ?_
      rintro _ ⟨t, ht, rfl⟩
      rw [← spectrum.neg_eq, Set.mem_neg] at ht
      exact ht
    rw [cfc_comp_neg f (-P) hcont_im hP.neg, neg_neg]
  rw [hcfc_neg] at hres
  simpa using hres

/-- For a strictly positive bounded operator `P` and `x ≠ 0`, `0 < RCLike.re ⟪x, P x⟫_𝕜`. -/
theorem re_inner_pos_of_isStrictlyPositive {P : E →L[𝕜] E} (hP : IsStrictlyPositive P)
    {x : E} (hx : x ≠ 0) : 0 < RCLike.re ⟪x, P x⟫_𝕜 := by
  set S : E →L[𝕜] E := CFC.sqrt P
  have hSx_ne : S x ≠ 0 := fun h0 ↦ hx (by
    obtain ⟨u, hu⟩ := hP.isUnit_cfcSqrt
    calc x = ((↑u⁻¹ * ↑u : E →L[𝕜] E)) x := by simp
      _ = (↑u⁻¹ : E →L[𝕜] E) (S x) := by rw [mul_def, comp_apply, hu]
      _ = 0 := by rw [h0, map_zero])
  have hS_symm : (S : E →ₗ[𝕜] E).IsSymmetric :=
    (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg P)).isSymmetric
  have hre : RCLike.re ⟪x, P x⟫_𝕜 = ‖S x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), hS_symm.apply_clm x (S x), ← comp_apply, ← mul_def,
      show S = CFC.sqrt P from rfl, CFC.sqrt_mul_sqrt_self P hP.nonneg]
  exact hre ▸ sq_pos_of_pos (norm_pos_iff.mpr hSx_ne)

/-- **Jensen–CFC inequality for convex functions**: for a self-adjoint operator `P : E →L[𝕜] E`
whose real spectrum lies in a convex set `I : Set ℝ`, a convex function `f : ℝ → ℝ` on `I` that
is continuous on `spectrum ℝ P`, and a unit vector `‖x‖ = 1`,
`f (RCLike.re ⟪x, P x⟫_𝕜) ≤ RCLike.re ⟪x, cfc f P x⟫_𝕜`. -/
theorem map_re_inner_le_re_inner_cfc {I : Set ℝ} {f : ℝ → ℝ} {P : E →L[𝕜] E}
    (hP : IsSelfAdjoint P) (hspec : spectrum ℝ P ⊆ I) (hf : ConvexOn ℝ I f)
    (hf_cont : ContinuousOn f (spectrum ℝ P)) {x : E} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪x, P x⟫_𝕜) ≤ RCLike.re ⟪x, cfc f P x⟫_𝕜 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hE_nontriv : Nontrivial E := ⟨⟨x, 0, hx_ne⟩⟩
  have hOp_nontriv : Nontrivial (E →L[𝕜] E) := inferInstance
  have hne : (spectrum ℝ P).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty P hP
  have hcpct : IsCompact (spectrum ℝ P) := ContinuousFunctionalCalculus.isCompact_spectrum P
  set a : ℝ := sInf (spectrum ℝ P)
  set b : ℝ := sSup (spectrum ℝ P)
  have ha_le : algebraMap ℝ (E →L[𝕜] E) a ≤ P :=
    (algebraMap_le_iff_le_spectrum hP).mpr fun r hr ↦ csInf_le hcpct.bddBelow hr
  have hb_ge : P ≤ algebraMap ℝ (E →L[𝕜] E) b :=
    (le_algebraMap_iff_spectrum_le hP).mpr fun r hr ↦ le_csSup hcpct.bddAbove hr
  set c : ℝ := RCLike.re ⟪x, P x⟫_𝕜
  have halg_re : ∀ r : ℝ, RCLike.re ⟪x, algebraMap ℝ (E →L[𝕜] E) r x⟫_𝕜 = r := fun r ↦ by
    rw [algebraMap_apply_eq_ofReal_smul, inner_smul_right, RCLike.re_ofReal_mul,
      inner_self_eq_norm_sq, hx, one_pow, mul_one]
  have hac : a ≤ c := halg_re a ▸ re_inner_le_of_le' ha_le x
  have hcb : c ≤ b := halg_re b ▸ re_inner_le_of_le' hb_ge x
  rcases hac.eq_or_lt with hac_eq | hac_lt
  · rw [← hac_eq, re_inner_cfc_eq_of_le_endpoint hP ha_le hx hac_eq.symm hf_cont]
  rcases hcb.eq_or_lt with hcb_eq | hcb_lt
  · rw [hcb_eq, re_inner_cfc_eq_of_ge_endpoint hP hb_ge hx hcb_eq hf_cont]
  have hc_int : c ∈ interior I := mem_interior.mpr ⟨Set.Ioo a b,
    Set.Ioo_subset_Icc_self.trans (hf.1.ordConnected.out (hspec (hcpct.sInf_mem hne))
      (hspec (hcpct.sSup_mem hne))), isOpen_Ioo, ⟨hac_lt, hcb_lt⟩⟩
  obtain ⟨m, hm⟩ := exists_affine_le_of_mem_interior hf hc_int
  have hloew : cfc (fun y : ℝ ↦ (f c - m * c) + m * y) P ≤ cfc f P :=
    cfc_mono (fun y hy ↦ by linarith [hm y (hspec hy)]) (by fun_prop) hf_cont
  rw [cfc_const_add (f c - m * c) (fun y : ℝ ↦ m * y) P (by fun_prop) hP,
    cfc_const_mul_id m P hP, Algebra.algebraMap_eq_smul_one] at hloew
  have hre_le := re_inner_le_of_le' hloew x
  rw [add_apply, inner_add_right, map_add, re_inner_real_smul_right', re_inner_real_smul_right',
    one_def, id_apply, inner_self_eq_norm_sq, hx, one_pow, mul_one] at hre_le
  linarith

/-- **Jensen–CFC inequality for concave functions**: for a self-adjoint operator `P : E →L[𝕜] E`
whose real spectrum lies in a convex set `I : Set ℝ`, a concave function `f : ℝ → ℝ` on `I` that
is continuous on `spectrum ℝ P`, and a unit vector `‖x‖ = 1`,
`RCLike.re ⟪x, cfc f P x⟫_𝕜 ≤ f (RCLike.re ⟪x, P x⟫_𝕜)`. -/
theorem re_inner_cfc_le_map_re_inner {I : Set ℝ} {f : ℝ → ℝ} {P : E →L[𝕜] E}
    (hP : IsSelfAdjoint P) (hspec : spectrum ℝ P ⊆ I) (hf : ConcaveOn ℝ I f)
    (hf_cont : ContinuousOn f (spectrum ℝ P)) {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, cfc f P x⟫_𝕜 ≤ f (RCLike.re ⟪x, P x⟫_𝕜) := by
  have hconv := map_re_inner_le_re_inner_cfc hP hspec hf.neg hf_cont.neg hx
  rw [show -f = fun t : ℝ ↦ -f t from rfl, cfc_neg f P, neg_apply, inner_neg_right,
    map_neg] at hconv
  linarith

/-- Jensen–CFC inequality specialized to positive operators `0 ≤ P` and convex functions on
`[0, ∞)` that are right-continuous at `0`. -/
theorem map_re_inner_le_re_inner_cfc_of_nonneg {f : ℝ → ℝ} {P : E →L[𝕜] E} (hP : 0 ≤ P)
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    {x : E} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪x, P x⟫_𝕜) ≤ RCLike.re ⟪x, cfc f P x⟫_𝕜 :=
  map_re_inner_le_re_inner_cfc (nonneg_iff_isPositive.mp hP).isSelfAdjoint
    (fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr) hf
    ((hf.continuousOn_Ici hf_cont).mono fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr) hx

/-- Concave Jensen–CFC inequality specialized to positive operators `0 ≤ P` and concave functions
on `[0, ∞)` that are right-continuous at `0`. -/
theorem re_inner_cfc_le_map_re_inner_of_nonneg {f : ℝ → ℝ} {P : E →L[𝕜] E} (hP : 0 ≤ P)
    (hf : ConcaveOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, cfc f P x⟫_𝕜 ≤ f (RCLike.re ⟪x, P x⟫_𝕜) :=
  re_inner_cfc_le_map_re_inner (nonneg_iff_isPositive.mp hP).isSelfAdjoint
    (fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr) hf
    ((hf.continuousOn_Ici hf_cont).mono fun _ hr ↦ spectrum_nonneg_of_nonneg hP hr) hx

/-- Jensen–CFC inequality specialized to strictly positive operators `IsStrictlyPositive P` and
convex functions on `(0, ∞)` (automatic interior continuity, no boundary hypothesis required). -/
theorem map_re_inner_le_re_inner_cfc_of_isStrictlyPositive {f : ℝ → ℝ} {P : E →L[𝕜] E}
    (hP : IsStrictlyPositive P) (hf : ConvexOn ℝ (Set.Ioi 0) f) {x : E} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪x, P x⟫_𝕜) ≤ RCLike.re ⟪x, cfc f P x⟫_𝕜 :=
  map_re_inner_le_re_inner_cfc hP.isSelfAdjoint (fun _ hr ↦ hP.spectrum_pos hr) hf
    ((hf.continuousOn isOpen_Ioi).mono fun _ hr ↦ hP.spectrum_pos hr) hx

/-- Concave Jensen–CFC inequality specialized to strictly positive operators
`IsStrictlyPositive P` and concave functions on `(0, ∞)`. -/
theorem re_inner_cfc_le_map_re_inner_of_isStrictlyPositive {f : ℝ → ℝ} {P : E →L[𝕜] E}
    (hP : IsStrictlyPositive P) (hf : ConcaveOn ℝ (Set.Ioi 0) f) {x : E} (hx : ‖x‖ = 1) :
    RCLike.re ⟪x, cfc f P x⟫_𝕜 ≤ f (RCLike.re ⟪x, P x⟫_𝕜) :=
  re_inner_cfc_le_map_re_inner hP.isSelfAdjoint (fun _ hr ↦ hP.spectrum_pos hr) hf
    ((hf.continuousOn isOpen_Ioi).mono fun _ hr ↦ hP.spectrum_pos hr) hx

/-- **Quadratic-form Jensen bound for operator convex combinations**: for `0 ≤ A, B`,
`t ∈ [0, 1]`, `f` convex on `[0, ∞)` and right-continuous at `0`, and `‖x‖ = 1`,
`f (RCLike.re ⟪x, ((1 - t) • A + t • B) x⟫_𝕜) ≤`
`(1 - t) * RCLike.re ⟪x, cfc f A x⟫_𝕜 + t * RCLike.re ⟪x, cfc f B x⟫_𝕜`. -/
theorem map_re_inner_weightedAdd_le {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    {x : E} (hx : ‖x‖ = 1) :
    f (RCLike.re ⟪x, ((1 - t) • A + t • B) x⟫_𝕜) ≤
      (1 - t) * RCLike.re ⟪x, cfc f A x⟫_𝕜 + t * RCLike.re ⟪x, cfc f B x⟫_𝕜 := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [add_apply, inner_add_right, map_add, re_inner_real_smul_right', re_inner_real_smul_right']
  calc f ((1 - t) * RCLike.re ⟪x, A x⟫_𝕜 + t * RCLike.re ⟪x, B x⟫_𝕜)
      ≤ (1 - t) * f (RCLike.re ⟪x, A x⟫_𝕜) + t * f (RCLike.re ⟪x, B x⟫_𝕜) :=
          hf_conv.2 ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x)
            ((nonneg_iff_isPositive.mp hB).re_inner_nonneg_right x) h1t ht.1 (by ring)
    _ ≤ (1 - t) * RCLike.re ⟪x, cfc f A x⟫_𝕜 + t * RCLike.re ⟪x, cfc f B x⟫_𝕜 :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (map_re_inner_le_re_inner_cfc_of_nonneg hA hf_conv hf_cont hx) h1t)
            (mul_le_mul_of_nonneg_left
              (map_re_inner_le_re_inner_cfc_of_nonneg hB hf_conv hf_cont hx) ht.1)

/-- Concave counterpart of `map_re_inner_weightedAdd_le`: for `0 ≤ A, B`, `t ∈ [0, 1]`,
`f` concave on `[0, ∞)` and right-continuous at `0`, and `‖x‖ = 1`,
`(1 - t) * RCLike.re ⟪x, cfc f A x⟫_𝕜 + t * RCLike.re ⟪x, cfc f B x⟫_𝕜 ≤`
`f (RCLike.re ⟪x, ((1 - t) • A + t • B) x⟫_𝕜)`. -/
theorem le_map_re_inner_weightedAdd {A B : E →L[𝕜] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0)
    {x : E} (hx : ‖x‖ = 1) :
    (1 - t) * RCLike.re ⟪x, cfc f A x⟫_𝕜 + t * RCLike.re ⟪x, cfc f B x⟫_𝕜 ≤
      f (RCLike.re ⟪x, ((1 - t) • A + t • B) x⟫_𝕜) := by
  have h := map_re_inner_weightedAdd_le hA hB ht hf_conc.neg hf_cont.neg hx
  rw [show -f = fun u : ℝ ↦ -f u from rfl, cfc_neg f A, cfc_neg f B, neg_apply, neg_apply,
    inner_neg_right, inner_neg_right, map_neg, map_neg] at h
  linarith

/-- **Negative-exponent Hölder–McCarthy inequality**: for a strictly positive operator
`P : E →L[𝕜] E`, `r < 0`, and unit vector `‖x‖ = 1`,
`(RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜`. -/
theorem re_inner_rpow_le_of_neg {P : E →L[𝕜] E} (hP : IsStrictlyPositive P) {r : ℝ} (hr : r < 0)
    {x : E} (hx : ‖x‖ = 1) :
    (RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 := by
  rw [CFC.rpow_eq_cfc_real hP.nonneg]
  exact map_re_inner_le_re_inner_cfc_of_isStrictlyPositive hP (Real.convexOn_rpow_of_nonpos hr.le)
    hx

/-- Homogeneous **negative-exponent Hölder–McCarthy inequality**: for `IsStrictlyPositive P`,
`r < 0`, and any `x : E`,
`(RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 * ‖x‖ ^ (2 * (r - 1))`. -/
theorem re_inner_rpow_mul_norm_le_of_neg {P : E →L[𝕜] E} (hP : IsStrictlyPositive P) {r : ℝ}
    (hr : r < 0) (x : E) :
    (RCLike.re ⟪x, P x⟫_𝕜) ^ r ≤ RCLike.re ⟪x, (P ^ r) x⟫_𝕜 * ‖x‖ ^ (2 * (r - 1)) := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hr.ne]
  · set u : E := ((‖x‖ : 𝕜)⁻¹) • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hx_pos.ne']
    have hu_pos : 0 < RCLike.re ⟪u, P u⟫_𝕜 :=
      re_inner_pos_of_isStrictlyPositive hP (fun h0 ↦ by simp [h0] at hu)
    have hpow_norm : (‖x‖ ^ 2) ^ r = ‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1)) := by
      calc (‖x‖ ^ 2) ^ r = (‖x‖ ^ (2 : ℝ)) ^ r := by rw [Real.rpow_two]
        _ = ‖x‖ ^ ((2 : ℝ) * r) := (Real.rpow_mul hx_pos.le 2 r).symm
        _ = ‖x‖ ^ ((2 : ℝ) + 2 * (r - 1)) := by congr 1; ring
        _ = ‖x‖ ^ (2 : ℝ) * ‖x‖ ^ (2 * (r - 1)) := Real.rpow_add hx_pos 2 (2 * (r - 1))
        _ = ‖x‖ ^ 2 * ‖x‖ ^ (2 * (r - 1)) := by rw [Real.rpow_two]
    rw [re_inner_unit_normalize' P hx, re_inner_unit_normalize' (P ^ r) hx,
      show (((‖x‖ : 𝕜)⁻¹) • x) = u from rfl,
      Real.mul_rpow (sq_nonneg _) hu_pos.le, hpow_norm, mul_assoc,
      mul_comm (‖x‖ ^ (2 * (r - 1))), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (re_inner_rpow_le_of_neg hP hr hu) (sq_nonneg ‖x‖))
      (Real.rpow_nonneg (norm_nonneg x) _)

end JensenCFC

/-! ### 4. Two-Dimensional Strictness Witness -/

section Witnesses

/-- Strict-inequality witness for `re_inner_rpow_le_of_neg` on `EuclideanSpace ℂ (Fin 2)`:
there exist a strictly positive operator `P` and a unit vector `x` such that
`(RCLike.re ⟪x, P x⟫_ℂ) ^ (-1 : ℝ) < RCLike.re ⟪x, (P ^ (-1 : ℝ)) x⟫_ℂ`. -/
theorem exists_re_inner_rpow_lt_of_neg_finTwo :
    ∃ (P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (x : EuclideanSpace ℂ (Fin 2)),
      IsStrictlyPositive P ∧ ‖x‖ = 1 ∧
        (RCLike.re ⟪x, P x⟫_ℂ) ^ (-1 : ℝ) < RCLike.re ⟪x, (P ^ (-1 : ℝ)) x⟫_ℂ := by
  set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₀, RCLike.ofReal_one, one_pow]
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he₁, RCLike.ofReal_one, one_pow]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  set P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hP₀_nn : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP₀_idem : P₀ * P₀ = P₀ := by
    ext v
    rw [mul_def, comp_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_right, he₀₀, mul_one]
  set P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 + P₀
  set Q : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1 - (1 / 2 : ℝ) • P₀
  have hP_ge : 1 ≤ P := le_add_of_nonneg_right hP₀_nn
  have hP_sp : IsStrictlyPositive P := isStrictlyPositive_one.of_le hP_ge
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [add_mul, one_mul, mul_sub, mul_one, mul_smul_comm, hP₀_idem]
    module
  have hQP : Q * P = 1 := by
    dsimp only [P, Q]
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hP₀_idem]
    module
  have hPr_eq : P ^ (-1 : ℝ) = Q :=
    CFC.rpow_neg_one_eq_inv (⟨P, Q, hPQ, hQP⟩ :
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ) hP_sp.nonneg
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  set x : EuclideanSpace ℂ (Fin 2) := (s : ℂ) • (e₀ + e₁)
  have hx_norm : ‖x‖ = 1 := by
    have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      have hinner : ⟪e₀ + e₁, e₀ + e₁⟫_ℂ = 2 := by
        simp only [inner_add_left, inner_add_right, he₀₀, he₁₁, he₀₁, he₁₀]
        norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner]
      norm_num
    have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg (e₀ + e₁)), hsum_sq]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos, hsum_norm]
    exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hxP₀x : RCLike.re ⟪x, P₀ x⟫_ℂ = 1 / 2 := by
    have hP₀x : P₀ x = (s : ℂ) • e₀ := by
      simp only [P₀, x, InnerProductSpace.rankOne_apply, inner_smul_right, inner_add_right,
        he₀₀, he₀₁, add_zero, mul_one]
    have hinner : ⟪x, P₀ x⟫_ℂ = ((s ^ 2 : ℝ) : ℂ) := by
      rw [hP₀x, show x = (s : ℂ) • (e₀ + e₁) from rfl, inner_smul_left, inner_smul_right,
        inner_add_left, Complex.conj_ofReal, he₀₀, he₁₀, add_zero, mul_one, ← Complex.ofReal_mul,
        ← sq]
    rw [hinner, RCLike.re_to_complex, Complex.ofReal_re, hs_sq]
  have hxx : RCLike.re ⟪x, x⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq, hx_norm, one_pow]
  have hxPx : RCLike.re ⟪x, P x⟫_ℂ = 3 / 2 := by
    dsimp only [P]
    rw [add_apply, one_def, id_apply, inner_add_right, map_add, hxx, hxP₀x]
    norm_num
  have hxQx : RCLike.re ⟪x, Q x⟫_ℂ = 3 / 4 := by
    dsimp only [Q]
    rw [sub_apply, one_def, id_apply, inner_sub_right, map_sub, hxx,
      ← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ) P₀, RCLike.algebraMap_eq_ofReal,
      smul_apply, inner_smul_right, RCLike.re_ofReal_mul, hxP₀x]
    norm_num
  refine ⟨P, x, hP_sp, hx_norm, ?_⟩
  rw [hPr_eq, hxPx, hxQx, Real.rpow_neg_one]
  norm_num

end Witnesses

end ContinuousLinearMap
