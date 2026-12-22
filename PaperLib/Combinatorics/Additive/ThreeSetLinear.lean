module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lev–Pinchasi Three-Set Linear Equation Bound

This module develops the real-variable extremizer `Real.threeSetPhi`, the concave normalized
profile `Real.oneSubPosSq`, and the Lev–Pinchasi upper bound on the number of solutions to
three-variable linear equations `x + y + z = 0` in linearly ordered abelian groups and
`α * x + β * y + γ * z = δ` in `ℤ`:

1. **The three-set quadratic bound function (`Real.threeSetPhi`)**: for `u v w : ℝ`, sorting
   `(u, v, w)` into `a ≤ b ≤ c` gives `a * b` when `c ≥ a + b` and
   `(2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2)) / 4` otherwise. We establish full
   permutation symmetry (`threeSetPhi_comm₁₂`, `threeSetPhi_comm₂₃`, `threeSetPhi_comm₁₃`),
   nonnegativity on `ℝ≥0³`, the positive-part formula `threeSetPhi_eq_posPart`, boundary and
   pairwise-product bounds (`threeSetPhi_eq_mul_of_add_le`, `threeSetPhi_le_mul_left`,
   `threeSetPhi_le_mul_right`, `threeSetPhi_le_mul_outer`), the midpoint shift identity
   `threeSetPhi_mid_shift`, the midpoint inequality `threeSetPhi_mid_le`, and the pairwise
   balancing inequality `threeSetPhi_balance_pair`.
2. **Normalized concave profile (`Real.oneSubPosSq`)**: defines
   `oneSubPosSq t = 1 - (max (1 - t) 0) ^ 2` with boundary evaluations, `[0, 1]` bounds,
   monotonicity on `[0, ∞)`, weighted Jensen inequality `Real.sum_mul_oneSubPosSq_le`, and the
   comparison `Real.threeSetPhi_le_mul_oneSubPosSq`.
3. **Lev–Pinchasi linear equation bounds (`Finset.card_add_add_eq_zero_le`,
   `Finset.card_threeSetLinear_le`)**: via an L-shaped chain decomposition of `Fin u × Fin v`
   (`u ≤ v`), proves that any finite subsets `A, B, C` of a linearly ordered abelian group satisfy
   `|{(x, y, z) ∈ A × B × C : x + y + z = 0}| ≤ Real.threeSetPhi |A| |B| |C| + 1 / 4`, deduces
   the general integer linear equation bound for `α * x + β * y + γ * z = δ` (`α, β, γ ≠ 0`),
   and exhibits the concrete tightness witness `Finset.card_add_add_eq_zero_tight_witness` on `ℤ`.

## Main declarations

* `Real.threeSetPhi`, `Real.threeSetPhi_def`, `Real.threeSetPhi_comm₁₂`,
  `Real.threeSetPhi_comm₂₃`, `Real.threeSetPhi_comm₁₃`, `Real.threeSetPhi_nonneg`,
  `Real.threeSetPhi_eq_posPart`, `Real.threeSetPhi_eq_mul_of_add_le`,
  `Real.threeSetPhi_le_mul_left`, `Real.threeSetPhi_le_mul_right`, `Real.threeSetPhi_le_mul_outer`,
  `Real.threeSetPhi_mid_shift`, `Real.threeSetPhi_mid_le`, `Real.threeSetPhi_balance_pair`:
  three-set quadratic bound function and its algebraic and convexity properties.
* `Real.oneSubPosSq`, `Real.oneSubPosSq_def`, `Real.oneSubPosSq_zero`,
  `Real.oneSubPosSq_of_le_one`, `Real.oneSubPosSq_of_one_le`, `Real.oneSubPosSq_nonneg`,
  `Real.oneSubPosSq_le_one`, `Real.oneSubPosSq_mono_on`, `Real.sum_mul_oneSubPosSq_le`,
  `Real.threeSetPhi_le_mul_oneSubPosSq`: normalized concave profile, Jensen inequality, and
  comparison with `Real.threeSetPhi`.
* `Finset.card_add_add_eq_zero_le`, `Finset.card_threeSetLinear_le`,
  `Finset.card_add_add_eq_zero_tight_witness`: Lev–Pinchasi three-set linear equation upper bounds
  and integer tightness witness.

## References

* Samuel Korsky, *Affine Copies of Three-Point Patterns in Sets of Integers*, arXiv:2609.02308
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### 1. The Three-Set Quadratic Bound Function `Real.threeSetPhi` -/

/-- The Lev–Pinchasi three-set quadratic bound function `Φ(u, v, w)`: letting `a ≤ b ≤ c` be the
sorted order of `u, v, w`, it equals `a * b` when `c ≥ a + b`, and
`(2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2)) / 4` otherwise. -/
noncomputable def threeSetPhi (u v w : ℝ) : ℝ :=
  let a := min u (min v w)
  let c := max u (max v w)
  let b := u + v + w - a - c
  if c ≥ a + b then a * b
  else (2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2)) / 4

/-- Definitional expansion of `Real.threeSetPhi`. -/
theorem threeSetPhi_def (u v w : ℝ) :
    threeSetPhi u v w =
      let a := min u (min v w)
      let c := max u (max v w)
      let b := u + v + w - a - c
      if c ≥ a + b then a * b
      else (2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2)) / 4 :=
  rfl

/-- `Real.threeSetPhi` is symmetric in its first two arguments. -/
theorem threeSetPhi_comm₁₂ (u v w : ℝ) : threeSetPhi u v w = threeSetPhi v u w := by
  simp only [threeSetPhi]
  have hmin : min u (min v w) = min v (min u w) := min_left_comm u v w
  have hmax : max u (max v w) = max v (max u w) := max_left_comm u v w
  have hsum : u + v + w = v + u + w := by ring
  have hquad : 2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2) =
      2 * (v * u + v * w + u * w) - (v ^ 2 + u ^ 2 + w ^ 2) := by ring
  rw [hmin, hmax, hsum, hquad]

/-- `Real.threeSetPhi` is symmetric in its last two arguments. -/
theorem threeSetPhi_comm₂₃ (u v w : ℝ) : threeSetPhi u v w = threeSetPhi u w v := by
  simp only [threeSetPhi]
  have hmin : min u (min v w) = min u (min w v) := by rw [min_comm v w]
  have hmax : max u (max v w) = max u (max w v) := by rw [max_comm v w]
  have hsum : u + v + w = u + w + v := by ring
  have hquad : 2 * (u * v + u * w + v * w) - (u ^ 2 + v ^ 2 + w ^ 2) =
      2 * (u * w + u * v + w * v) - (u ^ 2 + w ^ 2 + v ^ 2) := by ring
  rw [hmin, hmax, hsum, hquad]

/-- `Real.threeSetPhi` is symmetric in its first and third arguments. -/
theorem threeSetPhi_comm₁₃ (u v w : ℝ) : threeSetPhi u v w = threeSetPhi w v u := by
  rw [threeSetPhi_comm₁₂, threeSetPhi_comm₂₃, threeSetPhi_comm₁₂]

private lemma threeSetPhi_of_le_of_le {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
    threeSetPhi u v w = if u + v ≤ w then u * v else u * v - (u + v - w) ^ 2 / 4 := by
  have hmin : min u (min v w) = u := by rw [min_eq_left hvw, min_eq_left huv]
  have hmax : max u (max v w) = w := by rw [max_eq_right hvw, max_eq_right (huv.trans hvw)]
  simp only [threeSetPhi, hmin, hmax, ge_iff_le]
  have hb : u + v + w - u - w = v := by ring
  rw [hb]
  split_ifs
  · rfl
  · ring

/-- `Real.threeSetPhi` is nonnegative on nonnegative real inputs. -/
theorem threeSetPhi_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ threeSetPhi u v w := by
  wlog huv : u ≤ v
  · rw [threeSetPhi_comm₁₂]
    exact this hv hu hw (le_of_not_ge huv)
  wlog hvw : v ≤ w
  · rcases le_total u w with huw | hwu
    · rw [threeSetPhi_comm₂₃]
      exact this hu hw hv huw (le_of_not_ge hvw)
    · rw [threeSetPhi_comm₁₃, threeSetPhi_comm₂₃]
      exact this hw hu hv hwu huv
  rw [threeSetPhi_of_le_of_le huv hvw]
  split_ifs with h
  · positivity
  · have h1 : 0 ≤ u + v - w := by linarith
    have h2 : u + v - w ≤ u := by linarith
    have hsq : (u + v - w) ^ 2 ≤ u ^ 2 := by nlinarith
    have hmul : u ^ 2 ≤ 4 * (u * v) := by nlinarith
    linarith

/-- Positive-part representation of `Real.threeSetPhi` on nonnegative real inputs. -/
theorem threeSetPhi_eq_posPart {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    threeSetPhi u v w =
      u * v - (max (u + v - w) 0) ^ 2 / 4 +
        (max (u - v - w) 0) ^ 2 / 4 + (max (v - u - w) 0) ^ 2 / 4 := by
  wlog huv : u ≤ v
  · rw [threeSetPhi_comm₁₂, this hv hu hw (le_of_not_ge huv)]
    have hadd : v + u - w = u + v - w := by ring
    rw [hadd, mul_comm v u]
    ring
  · rcases le_total v w with hvw | hwv
    · rw [threeSetPhi_of_le_of_le huv hvw]
      have hz1 : max (u - v - w) 0 = 0 := max_eq_right (by linarith)
      have hz2 : max (v - u - w) 0 = 0 := max_eq_right (by linarith)
      rw [hz1, hz2]
      split_ifs with h
      · have hz3 : max (u + v - w) 0 = 0 := max_eq_right (by linarith)
        rw [hz3]
        ring
      · have hl3 : max (u + v - w) 0 = u + v - w := max_eq_left (by linarith)
        rw [hl3]
        ring
    · have hz1 : max (u - v - w) 0 = 0 := max_eq_right (by linarith)
      have hl2 : max (u + v - w) 0 = u + v - w := max_eq_left (by linarith)
      rw [hz1, hl2]
      rcases le_total u w with huw | hwu
      · rw [threeSetPhi_comm₂₃, threeSetPhi_of_le_of_le huw hwv]
        split_ifs with h
        · have hl3 : max (v - u - w) 0 = v - u - w := max_eq_left (by linarith)
          rw [hl3]
          ring
        · have hz3 : max (v - u - w) 0 = 0 := max_eq_right (by linarith)
          rw [hz3]
          ring
      · rw [threeSetPhi_comm₁₃, threeSetPhi_comm₂₃, threeSetPhi_of_le_of_le hwu huv]
        split_ifs with h
        · have hl3 : max (v - u - w) 0 = v - u - w := max_eq_left (by linarith)
          rw [hl3]
          ring
        · have hz3 : max (v - u - w) 0 = 0 := max_eq_right (by linarith)
          rw [hz3]
          ring

/-- When `0 ≤ u`, `0 ≤ v`, and `u + v ≤ w`, `Real.threeSetPhi u v w` equals `u * v`. -/
theorem threeSetPhi_eq_mul_of_add_le {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u + v ≤ w) :
    threeSetPhi u v w = u * v := by
  rw [threeSetPhi_eq_posPart hu hv (by linarith)]
  have hz1 : max (u + v - w) 0 = 0 := max_eq_right (by linarith)
  have hz2 : max (u - v - w) 0 = 0 := max_eq_right (by linarith)
  have hz3 : max (v - u - w) 0 = 0 := max_eq_right (by linarith)
  rw [hz1, hz2, hz3]
  ring

/-- `Real.threeSetPhi u v w` is at most `u * v` whenever `0 ≤ u` and `0 ≤ v`. -/
theorem threeSetPhi_le_mul_left {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    threeSetPhi u v w ≤ u * v := by
  by_cases hw : 0 ≤ w
  · wlog huv : u ≤ v
    · rw [threeSetPhi_comm₁₂, mul_comm]
      exact this hv hu hw (le_of_not_ge huv)
    rcases le_total v w with hvw | hwv
    · rw [threeSetPhi_of_le_of_le huv hvw]
      split_ifs
      · exact le_rfl
      · have hsq : 0 ≤ (u + v - w) ^ 2 / 4 := by positivity
        linarith
    · rcases le_total u w with huw | hwu
      · rw [threeSetPhi_comm₂₃, threeSetPhi_of_le_of_le huw hwv]
        split_ifs
        · exact mul_le_mul_of_nonneg_left hwv hu
        · have hmul : u * w ≤ u * v := mul_le_mul_of_nonneg_left hwv hu
          have hsq : 0 ≤ (u + w - v) ^ 2 / 4 := by positivity
          linarith
      · rw [threeSetPhi_comm₁₃, threeSetPhi_comm₂₃, threeSetPhi_of_le_of_le hwu huv]
        split_ifs
        · nlinarith
        · have hsq : 0 ≤ (w + u - v) ^ 2 / 4 := by positivity
          nlinarith
  · push Not at hw
    have hmin : min u (min v w) = w := by
      rw [min_eq_right (hw.le.trans hv), min_eq_right (hw.le.trans hu)]
    have hmax : max u (max v w) = max u v := by rw [max_eq_left (hw.le.trans hv)]
    simp only [threeSetPhi, hmin, hmax, ge_iff_le]
    have hle : w + (u + v + w - w - max u v) ≤ max u v := by
      rcases le_total u v with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hb : 0 ≤ u + v + w - w - max u v := by
      rcases le_total u v with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
    exact (mul_nonpos_of_nonpos_of_nonneg hw.le hb).trans (mul_nonneg hu hv)

/-- `Real.threeSetPhi u v w` is at most `v * w` whenever `0 ≤ v` and `0 ≤ w`. -/
theorem threeSetPhi_le_mul_right {u v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    threeSetPhi u v w ≤ v * w := by
  rw [threeSetPhi_comm₁₃, mul_comm v w]
  exact threeSetPhi_le_mul_left hw hv

/-- `Real.threeSetPhi u v w` is at most `u * w` whenever `0 ≤ u` and `0 ≤ w`. -/
theorem threeSetPhi_le_mul_outer {u v w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) :
    threeSetPhi u v w ≤ u * w := by
  rw [threeSetPhi_comm₂₃]
  exact threeSetPhi_le_mul_left hu hw

/-- Exact shift identity comparing `Real.threeSetPhi (m + t) (m - t) w` with
`Real.threeSetPhi m m w`. -/
theorem threeSetPhi_mid_shift {m t w : ℝ} (hm : 0 ≤ m) (ht : |t| ≤ m) (hw : 0 ≤ w) :
    threeSetPhi (m + t) (m - t) w - threeSetPhi m m w =
      -t ^ 2 + (max (2 * |t| - w) 0) ^ 2 / 4 := by
  have hmt1 : 0 ≤ m + t := by linarith [neg_abs_le t]
  have hmt2 : 0 ≤ m - t := by linarith [le_abs_self t]
  rw [threeSetPhi_eq_posPart hmt1 hmt2 hw, threeSetPhi_eq_posPart hm hm hw]
  have hm1 : (m + t) + (m - t) - w = 2 * m - w := by ring
  have hm2 : m + m - w = 2 * m - w := by ring
  have hm3 : m - m - w = -w := by ring
  have hmw : max (-w) 0 = 0 := max_eq_right (neg_nonpos.mpr hw)
  rw [hm1, hm2, hm3, hmw]
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0]
    have h1 : (m + t) - (m - t) - w = 2 * t - w := by ring
    have h2 : (m - t) - (m + t) - w = -2 * t - w := by ring
    have hz : max (-2 * t - w) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2, hz]
    ring
  · rw [abs_of_nonpos ht0]
    have h1 : (m + t) - (m - t) - w = 2 * t - w := by ring
    have h2 : (m - t) - (m + t) - w = 2 * -t - w := by ring
    have hz : max (2 * t - w) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2, hz]
    ring

private lemma threeSetPhi_nonpos_of_lt_zero {u v w : ℝ} (hu : 0 ≤ u) (hv : v < 0)
    (hw : 0 ≤ w) : threeSetPhi u v w ≤ 0 := by
  have hmin : min u (min v w) = v := by
    rw [min_eq_left (hv.le.trans hw), min_eq_right (hv.le.trans hu)]
  have hmax : max u (max v w) = max u w := by rw [max_eq_right (hv.le.trans hw)]
  simp only [threeSetPhi, hmin, hmax, ge_iff_le]
  have hle : v + (u + v + w - v - max u w) ≤ max u w := by
    rcases le_total u w with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hb : 0 ≤ u + v + w - v - max u w := by
    rcases le_total u w with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hle hc]
  exact mul_nonpos_of_nonpos_of_nonneg hv.le hb

/-- Balancing the first two arguments toward their average never decreases `Real.threeSetPhi`. -/
theorem threeSetPhi_mid_le {m t w : ℝ} (hm : 0 ≤ m) (hw : 0 ≤ w) :
    threeSetPhi (m + t) (m - t) w ≤ threeSetPhi m m w := by
  by_cases ht : |t| ≤ m
  · have hshift := threeSetPhi_mid_shift hm ht hw
    have h1 : max (2 * |t| - w) 0 ≤ 2 * |t| := max_le (by linarith) (by positivity)
    have h2 : (max (2 * |t| - w) 0) ^ 2 ≤ (2 * |t|) ^ 2 := by
      nlinarith [le_max_right (2 * |t| - w) 0]
    have h3 : (2 * |t|) ^ 2 = 4 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
    linarith
  · push Not at ht
    have hnonneg : 0 ≤ threeSetPhi m m w := threeSetPhi_nonneg hm hm hw
    have hle : threeSetPhi (m + t) (m - t) w ≤ 0 := by
      rcases lt_trichotomy t 0 with ht0 | rfl | ht0
      · rw [abs_of_neg ht0] at ht
        rw [threeSetPhi_comm₁₂]
        exact threeSetPhi_nonpos_of_lt_zero (by linarith) (by linarith) hw
      · rw [abs_zero] at ht
        linarith
      · rw [abs_of_pos ht0] at ht
        exact threeSetPhi_nonpos_of_lt_zero (by linarith) (by linarith) hw
    exact hle.trans hnonneg

private def posDiffSq (d u : ℝ) : ℝ :=
  (max u 0) ^ 2 - (max (u - d) 0) ^ 2

private def truncSlope (d u : ℝ) : ℝ :=
  min (max u 0) d

private lemma posDiffSq_of_le_zero {d u : ℝ} (hd : 0 ≤ d) (hu : u ≤ 0) :
    posDiffSq d u = 0 ∧ truncSlope d u = 0 := by
  simp only [posDiffSq, truncSlope]
  rw [max_eq_right hu, max_eq_right (by linarith), min_eq_left hd]
  norm_num

private lemma posDiffSq_of_nonneg_le {d u : ℝ} (hu0 : 0 ≤ u) (hud : u ≤ d) :
    posDiffSq d u = u ^ 2 ∧ truncSlope d u = u := by
  simp only [posDiffSq, truncSlope]
  rw [max_eq_left hu0, max_eq_right (by linarith), min_eq_left hud]
  norm_num

private lemma posDiffSq_of_le {d u : ℝ} (hd : 0 ≤ d) (hdu : d ≤ u) :
    posDiffSq d u = 2 * d * u - d ^ 2 ∧ truncSlope d u = d := by
  simp only [posDiffSq, truncSlope]
  rw [max_eq_left (hd.trans hdu), max_eq_left (by linarith), min_eq_right hdu]
  constructor <;> ring

private lemma posDiffSq_sub_lower {d a b : ℝ} (hd : 0 ≤ d) (hab : a ≤ b) :
    2 * truncSlope d a * (b - a) ≤ posDiffSq d b - posDiffSq d a := by
  rcases le_total a 0 with ha0 | ha0
  · obtain ⟨hpa, hsa⟩ := posDiffSq_of_le_zero hd ha0
    rw [hpa, hsa]
    rcases le_total b 0 with hb0 | hb0
    · rw [(posDiffSq_of_le_zero hd hb0).1]; norm_num
    · rcases le_total b d with hbd | hdb
      · rw [(posDiffSq_of_nonneg_le hb0 hbd).1]; nlinarith
      · rw [(posDiffSq_of_le hd hdb).1]; nlinarith
  · rcases le_total a d with had | hda
    · obtain ⟨hpa, hsa⟩ := posDiffSq_of_nonneg_le ha0 had
      rw [hpa, hsa]
      rcases le_total b d with hbd | hdb
      · rw [(posDiffSq_of_nonneg_le (ha0.trans hab) hbd).1]; nlinarith
      · rw [(posDiffSq_of_le hd hdb).1]; nlinarith
    · obtain ⟨hpa, hsa⟩ := posDiffSq_of_le hd hda
      rw [hpa, hsa, (posDiffSq_of_le hd (hda.trans hab)).1]
      linarith

private lemma posDiffSq_sub_upper {d a b : ℝ} (hd : 0 ≤ d) (hab : a ≤ b) :
    posDiffSq d b - posDiffSq d a ≤ 2 * truncSlope d b * (b - a) := by
  rcases le_total b 0 with hb0 | hb0
  · obtain ⟨hpb, hsb⟩ := posDiffSq_of_le_zero hd hb0
    rw [hpb, hsb, (posDiffSq_of_le_zero hd (hab.trans hb0)).1]
    norm_num
  · rcases le_total b d with hbd | hdb
    · obtain ⟨hpb, hsb⟩ := posDiffSq_of_nonneg_le hb0 hbd
      rw [hpb, hsb]
      rcases le_total a 0 with ha0 | ha0
      · rw [(posDiffSq_of_le_zero hd ha0).1]; nlinarith
      · rw [(posDiffSq_of_nonneg_le ha0 (hab.trans hbd)).1]; nlinarith
    · obtain ⟨hpb, hsb⟩ := posDiffSq_of_le hd hdb
      rw [hpb, hsb]
      rcases le_total a 0 with ha0 | ha0
      · rw [(posDiffSq_of_le_zero hd ha0).1]; nlinarith
      · rcases le_total a d with had | hda
        · rw [(posDiffSq_of_nonneg_le ha0 had).1]; nlinarith
        · rw [(posDiffSq_of_le hd hda).1]; linarith

private lemma convexOn_posDiffSq {d : ℝ} (hd : 0 ≤ d) :
    ConvexOn ℝ Set.univ (posDiffSq d) := by
  refine convexOn_of_slope_mono_adjacent convex_univ ?_
  intro x y z _ _ hxy hyz
  have h1 := posDiffSq_sub_upper hd hxy.le
  have h2 := posDiffSq_sub_lower hd hyz.le
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  have hyx_pos : 0 < y - x := sub_pos.mpr hxy
  have hzy_pos : 0 < z - y := sub_pos.mpr hyz
  nlinarith

private lemma threeSetPhi_eq_sub_posDiffSq {x a w : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hw : 0 ≤ w) :
    threeSetPhi x a w = min a w * x - posDiffSq (2 * min a w) (x - |a - w|) / 4 := by
  rw [threeSetPhi_eq_posPart hx ha hw]
  rcases le_total a w with haw | hwa
  · rw [min_eq_left haw, abs_of_nonpos (sub_nonpos.mpr haw)]
    have hzero : max (a - x - w) 0 = 0 := max_eq_right (by linarith)
    rw [hzero]
    simp only [posDiffSq]
    have he1 : x - -(a - w) = x + a - w := by ring
    have he2 : x + a - w - 2 * a = x - a - w := by ring
    rw [he1, he2]
    ring
  · rw [min_eq_right hwa, abs_of_nonneg (sub_nonneg.mpr hwa)]
    have hpos1 : max (x + a - w) 0 = x + a - w := max_eq_left (by linarith)
    rw [hpos1]
    simp only [posDiffSq]
    have he2 : x - (a - w) - 2 * w = x - a - w := by ring
    rw [he2]
    rcases le_total x (a - w) with hxa | hax
    · have hz1 : max (x - a - w) 0 = 0 := max_eq_right (by linarith)
      have hl1 : max (a - x - w) 0 = a - x - w := max_eq_left (by linarith)
      have hz2 : max (x - (a - w)) 0 = 0 := max_eq_right (by linarith)
      rw [hz1, hl1, hz2]
      ring
    · have hz1 : max (a - x - w) 0 = 0 := max_eq_right (by linarith)
      have hl1 : max (x - (a - w)) 0 = x - (a - w) := max_eq_left (by linarith)
      rw [hz1, hl1]
      ring

/-- Pairwise balancing inequality: moving a pair `(x₀, x₁)` inward to `(x₀', x₁')` with the same
sum increases `Real.threeSetPhi x₀ a w + Real.threeSetPhi x₁ a w`. -/
theorem threeSetPhi_balance_pair {x₀ x₀' x₁' x₁ a w : ℝ} (hx₀ : 0 ≤ x₀) (h₀ : x₀ ≤ x₀')
    (h' : x₀' ≤ x₁') (h₁ : x₁' ≤ x₁) (hsum : x₀' + x₁' = x₀ + x₁) (ha : 0 ≤ a)
    (hw : 0 ≤ w) :
    threeSetPhi x₀ a w + threeSetPhi x₁ a w ≤
      threeSetPhi x₀' a w + threeSetPhi x₁' a w := by
  have hx₀' : 0 ≤ x₀' := hx₀.trans h₀
  have hx₁' : 0 ≤ x₁' := hx₀'.trans h'
  have hx₁ : 0 ≤ x₁ := hx₁'.trans h₁
  rw [threeSetPhi_eq_sub_posDiffSq hx₀ ha hw, threeSetPhi_eq_sub_posDiffSq hx₁ ha hw,
    threeSetPhi_eq_sub_posDiffSq hx₀' ha hw, threeSetPhi_eq_sub_posDiffSq hx₁' ha hw]
  set s := min a w
  set p := |a - w|
  have hconv : ConvexOn ℝ Set.univ (posDiffSq (2 * s)) :=
    convexOn_posDiffSq (mul_nonneg zero_le_two (le_min ha hw))
  rcases eq_or_lt_of_le (h₀.trans (h'.trans h₁)) with heq | hlt
  · have hx0eq : x₀' = x₀ := by linarith
    have hx1eq : x₁' = x₁ := by linarith
    rw [hx0eq, hx1eq]
  · set t := (x₀' - x₀) / (x₁ - x₀)
    have hden : 0 < x₁ - x₀ := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₀) hden.le
    have h1t0 : 0 ≤ 1 - t := by
      have hx₀'₁ : x₀' ≤ x₁ := h'.trans h₁
      rw [sub_nonneg, div_le_one hden]
      linarith
    have hsum_t : (1 - t) + t = 1 := by ring
    have hsum_t' : t + (1 - t) = 1 := by ring
    have hx1'eq : x₁' = x₀ + x₁ - x₀' := by linarith
    have hc1 : (1 - t) • (x₀ - p) + t • (x₁ - p) = x₀' - p := by
      simp only [smul_eq_mul, t]
      field_simp [hden.ne']
      ring
    have hc2 : t • (x₀ - p) + (1 - t) • (x₁ - p) = x₁' - p := by
      simp only [smul_eq_mul, t]
      rw [hx1'eq]
      field_simp [hden.ne']
      ring
    have hi1 := hconv.2 (Set.mem_univ (x₀ - p)) (Set.mem_univ (x₁ - p)) h1t0 ht0 hsum_t
    have hi2 := hconv.2 (Set.mem_univ (x₀ - p)) (Set.mem_univ (x₁ - p)) ht0 h1t0 hsum_t'
    rw [hc1] at hi1
    rw [hc2] at hi2
    simp only [smul_eq_mul] at hi1 hi2
    have hs_sum : s * x₀ + s * x₁ = s * x₀' + s * x₁' := by
      rw [← mul_add, ← mul_add, hsum]
    have hcomb : (1 - t) * posDiffSq (2 * s) (x₀ - p) + t * posDiffSq (2 * s) (x₁ - p) +
        (t * posDiffSq (2 * s) (x₀ - p) + (1 - t) * posDiffSq (2 * s) (x₁ - p)) =
        posDiffSq (2 * s) (x₀ - p) + posDiffSq (2 * s) (x₁ - p) := by
      ring
    have hpd : posDiffSq (2 * s) (x₀' - p) + posDiffSq (2 * s) (x₁' - p) ≤
        posDiffSq (2 * s) (x₀ - p) + posDiffSq (2 * s) (x₁ - p) := by
      linarith [hi1, hi2, hcomb]
    linarith [hs_sum, hpd]

/-! ### 2. The Concave Normalized Profile `Real.oneSubPosSq` -/

/-- The normalized concave profile `1 - (max (1 - t) 0) ^ 2`. -/
noncomputable def oneSubPosSq (t : ℝ) : ℝ :=
  1 - (max (1 - t) 0) ^ 2

/-- Definitional expansion of `Real.oneSubPosSq`. -/
theorem oneSubPosSq_def (t : ℝ) : oneSubPosSq t = 1 - (max (1 - t) 0) ^ 2 :=
  rfl

@[simp]
theorem oneSubPosSq_zero : oneSubPosSq 0 = 0 := by
  simp [oneSubPosSq]

/-- Formula for `Real.oneSubPosSq` on `t ≤ 1`. -/
theorem oneSubPosSq_of_le_one {t : ℝ} (ht : t ≤ 1) : oneSubPosSq t = 1 - (1 - t) ^ 2 := by
  rw [oneSubPosSq_def, max_eq_left (sub_nonneg.mpr ht)]

@[simp]
theorem oneSubPosSq_of_one_le {t : ℝ} (ht : 1 ≤ t) : oneSubPosSq t = 1 := by
  rw [oneSubPosSq_def, max_eq_right (sub_nonpos.mpr ht)]
  ring

/-- `Real.oneSubPosSq t` is nonnegative for `0 ≤ t`. -/
theorem oneSubPosSq_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ oneSubPosSq t := by
  rcases le_total t 1 with ht1 | ht1
  · rw [oneSubPosSq_of_le_one ht1]
    nlinarith
  · rw [oneSubPosSq_of_one_le ht1]
    norm_num

/-- `Real.oneSubPosSq t` is at most `1` for all `t : ℝ`. -/
theorem oneSubPosSq_le_one (t : ℝ) : oneSubPosSq t ≤ 1 := by
  rw [oneSubPosSq_def]
  linarith [sq_nonneg (max (1 - t) 0)]

/-- `Real.oneSubPosSq` is monotone nondecreasing on `[0, ∞)`. -/
theorem oneSubPosSq_mono_on : MonotoneOn oneSubPosSq (Set.Ici 0) := by
  intro x _ y _ hxy
  rw [oneSubPosSq_def, oneSubPosSq_def]
  have h1 : max (1 - y) 0 ≤ max (1 - x) 0 := max_le_max_right 0 (sub_le_sub_left hxy 1)
  have hsq : (max (1 - y) 0) ^ 2 ≤ (max (1 - x) 0) ^ 2 := by
    nlinarith [le_max_right (1 - y) 0]
  linarith

private lemma concaveOn_oneSubPosSq : ConcaveOn ℝ (Set.Ici 0) oneSubPosSq := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, oneSubPosSq_def]
  have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    calc 1 - (a * x + b * y) = (a + b) - (a * x + b * y) := by rw [hab]
    _ = a * (1 - x) + b * (1 - y) := by ring
  have hle : max (1 - (a * x + b * y)) 0 ≤ a * max (1 - x) 0 + b * max (1 - y) 0 := by
    rw [hlin]
    refine max_le ?_ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hsq1 : (max (1 - (a * x + b * y)) 0) ^ 2 ≤
      (a * max (1 - x) 0 + b * max (1 - y) 0) ^ 2 := by
    nlinarith [le_max_right (1 - (a * x + b * y)) 0]
  have hsq2 : (a * max (1 - x) 0 + b * max (1 - y) 0) ^ 2 ≤
      a * (max (1 - x) 0) ^ 2 + b * (max (1 - y) 0) ^ 2 := by
    set u := max (1 - x) 0
    set v := max (1 - y) 0
    have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = a * ((a + b) - a) * u ^ 2 + b * ((a + b) - b) * v ^ 2 - 2 * a * b * u * v := by
            rw [hab]; ring
      _ = a * b * (u - v) ^ 2 := by ring
    have hnonneg : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    linarith
  linarith [hsq1, hsq2, hab]

/-- Weighted Jensen inequality for `Real.oneSubPosSq` on `[0, ∞)`. -/
theorem sum_mul_oneSubPosSq_le {ι : Type*} {w t : ι → ℝ} {s : Finset ι}
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 ≤ t i) (hsum : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * oneSubPosSq (t i) ≤
      (∑ i ∈ s, w i) * oneSubPosSq ((∑ i ∈ s, w i * t i) / ∑ i ∈ s, w i) := by
  have hj := concaveOn_oneSubPosSq.le_map_centerMass hw hsum (fun i hi ↦ ht i hi)
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hsum.le
  rw [← mul_assoc, mul_inv_cancel₀ hsum.ne', one_mul, inv_mul_eq_div] at hmul
  exact hmul

/-- Comparison between `Real.threeSetPhi u v w` and `u * v * Real.oneSubPosSq (w / (u + v))`. -/
theorem threeSetPhi_le_mul_oneSubPosSq {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (huv : 0 < u + v) :
    threeSetPhi u v w ≤ u * v * oneSubPosSq (w / (u + v)) := by
  by_cases hsum : u + v ≤ w
  · have hle1 : 1 ≤ w / (u + v) := (one_le_div huv).mpr hsum
    rw [threeSetPhi_eq_mul_of_add_le hu hv hsum, oneSubPosSq_of_one_le hle1, mul_one]
  · push Not at hsum
    have hle1 : w / (u + v) ≤ 1 := (div_le_one huv).mpr hsum.le
    rw [oneSubPosSq_of_le_one hle1]
    have hsub : 1 - w / (u + v) = (u + v - w) / (u + v) := by
      field_simp [huv.ne']
    rw [hsub]
    rcases lt_or_ge (v + w) u with h1 | h1
    · have hphi := threeSetPhi_le_mul_right (u := u) hv hw
      have hdiff : 0 ≤ u * (2 * (u + v) - w) - (u + v) ^ 2 := by
        have hwu : w < u - v := by linarith
        nlinarith
      have hrhs : v * w ≤ u * v * (1 - ((u + v - w) / (u + v)) ^ 2) := by
        have hid : u * v * (1 - ((u + v - w) / (u + v)) ^ 2) - v * w =
            v * w * (u * (2 * (u + v) - w) - (u + v) ^ 2) / (u + v) ^ 2 := by
          field_simp [huv.ne']
          ring
        rw [← sub_nonneg, hid]
        positivity
      exact hphi.trans hrhs
    · rcases lt_or_ge (u + w) v with h2 | h2
      · have hphi := threeSetPhi_le_mul_outer hu (v := v) hw
        have hdiff : 0 ≤ v * (2 * (u + v) - w) - (u + v) ^ 2 := by
          have hwv : w < v - u := by linarith
          nlinarith
        have hrhs : u * w ≤ u * v * (1 - ((u + v - w) / (u + v)) ^ 2) := by
          have hid : u * v * (1 - ((u + v - w) / (u + v)) ^ 2) - u * w =
              u * w * (v * (2 * (u + v) - w) - (u + v) ^ 2) / (u + v) ^ 2 := by
            field_simp [huv.ne']
            ring
          rw [← sub_nonneg, hid]
          positivity
        exact hphi.trans hrhs
      · rw [threeSetPhi_eq_posPart hu hv hw]
        have hp1 : max (u + v - w) 0 = u + v - w := max_eq_left (by linarith)
        have hz2 : max (u - v - w) 0 = 0 := max_eq_right (by linarith)
        have hz3 : max (v - u - w) 0 = 0 := max_eq_right (by linarith)
        rw [hp1, hz2, hz3]
        have ham : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
        have hmul_le : u * v * (u + v - w) ^ 2 * 4 ≤ (u + v - w) ^ 2 * (u + v) ^ 2 := by
          have h1 : 4 * (u * v) * (u + v - w) ^ 2 ≤ (u + v) ^ 2 * (u + v - w) ^ 2 :=
            mul_le_mul_of_nonneg_right ham (sq_nonneg _)
          linarith
        have hdiv : u * v * ((u + v - w) / (u + v)) ^ 2 ≤ (u + v - w) ^ 2 / 4 := by
          rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith

end Real

/-! ### 3. Lev–Pinchasi Linear Equation Upper Bounds and Tightness Witness -/

namespace Finset

private lemma lChain_comparable {u v t : ℕ} {p₁ p₂ : Fin u × Fin v}
    (h₁ : min p₁.1.val (v - 1 - p₁.2.val) = t)
    (h₂ : min p₂.1.val (v - 1 - p₂.2.val) = t) :
    (p₁.1 ≤ p₂.1 ∧ p₁.2 ≤ p₂.2) ∨ (p₂.1 ≤ p₁.1 ∧ p₂.2 ≤ p₁.2) := by
  change (p₁.1.val ≤ p₂.1.val ∧ p₁.2.val ≤ p₂.2.val) ∨
    (p₂.1.val ≤ p₁.1.val ∧ p₂.2.val ≤ p₁.2.val)
  have hp1j : p₁.2.val < v := p₁.2.isLt
  have hp2j : p₂.2.val < v := p₂.2.isLt
  omega

private lemma two_mul_sum_range (m : ℕ) :
    2 * ∑ j ∈ Finset.range m, j = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ k' => simp; ring

private lemma sum_range_add_sub_two_mul (m n : ℕ) (hmn : m ≤ n) :
    (∑ j ∈ Finset.range m, ((m + n - 1 - 2 * j : ℕ) : ℝ)) = (m : ℝ) * (n : ℝ) := by
  have hcast : ∀ j ∈ Finset.range m,
      ((m + n - 1 - 2 * j : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) - 1 - 2 * (j : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : 2 * j ≤ m + n - 1 := by omega
    have h1 : 1 ≤ m + n := by omega
    rw [Nat.cast_sub hle, Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hcast]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hid : 2 * ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have h2 : ((2 * ∑ j ∈ Finset.range m, j : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_sum_range m
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · push_cast [hm] at h2
      exact h2
  linarith

private lemma sum_min_lChain_le {u v w : ℕ} (huv : u ≤ v) :
    ((∑ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) : ℕ) : ℝ) ≤
      Real.threeSetPhi u v w + 1 / 4 := by
  by_cases hw_hi : u + v ≤ w
  · have hmin : ∀ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) = u + v - 1 - 2 * t := by
      intro t _
      exact min_eq_right (by omega)
    rw [Finset.sum_congr rfl hmin]
    push_cast
    rw [sum_range_add_sub_two_mul u v huv,
      Real.threeSetPhi_eq_mul_of_add_le (Nat.cast_nonneg u) (Nat.cast_nonneg v)
        (by exact_mod_cast hw_hi)]
    linarith
  · by_cases hw_lo : w ≤ v - u
    · have hmin : ∀ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) = w := by
        intro t ht
        rw [Finset.mem_range] at ht
        exact min_eq_left (by omega)
      rw [Finset.sum_congr rfl hmin, Finset.sum_const, Finset.card_range, smul_eq_mul]
      push_cast
      rw [Real.threeSetPhi_comm₂₃,
        Real.threeSetPhi_eq_mul_of_add_le (Nat.cast_nonneg u) (Nat.cast_nonneg w)
          (by
            have hle : u + w ≤ v := by omega
            exact_mod_cast hle)]
      linarith
    · push Not at hw_hi hw_lo
      set s : ℕ := u + v - w
      set k : ℕ := s / 2
      have hs_pos : 1 ≤ s := by omega
      have hs_lt : s < 2 * u := by omega
      have hk_le : k ≤ u := by omega
      have hsplit : (∑ t ∈ Finset.range u, min w (u + v - 1 - 2 * t)) =
          ∑ t ∈ Finset.range k, min w (u + v - 1 - 2 * t) +
            ∑ t ∈ Finset.Ico k u, min w (u + v - 1 - 2 * t) := by
        rw [← Finset.sum_range_add_sum_Ico _ hk_le]
      have hleft : ∑ t ∈ Finset.range k, min w (u + v - 1 - 2 * t) = k * w := by
        have hmin : ∀ t ∈ Finset.range k, min w (u + v - 1 - 2 * t) = w := by
          intro t ht
          rw [Finset.mem_range] at ht
          exact min_eq_left (by omega)
        rw [Finset.sum_congr rfl hmin, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hright : ((∑ t ∈ Finset.Ico k u, min w (u + v - 1 - 2 * t) : ℕ) : ℝ) =
          ((u - k : ℕ) : ℝ) * ((v - k : ℕ) : ℝ) := by
        have hmin : ∀ t ∈ Finset.Ico k u, min w (u + v - 1 - 2 * t) = u + v - 1 - 2 * t := by
          intro t ht
          rw [Finset.mem_Ico] at ht
          exact min_eq_right (by omega)
        have hnat : ∑ t ∈ Finset.Ico k u, min w (u + v - 1 - 2 * t) =
            ∑ t ∈ Finset.Ico k u, (u + v - 1 - 2 * t) :=
          Finset.sum_congr rfl hmin
        rw [hnat, Finset.sum_Ico_eq_sum_range]
        have hshift : (∑ j ∈ Finset.range (u - k), (u + v - 1 - 2 * (k + j))) =
            ∑ j ∈ Finset.range (u - k), ((u - k) + (v - k) - 1 - 2 * j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          omega
        rw [hshift, Nat.cast_sum]
        exact sum_range_add_sub_two_mul (u - k) (v - k) (by omega)
      have htotal : ((∑ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) : ℕ) : ℝ) =
          (k : ℝ) * (w : ℝ) + ((u - k : ℕ) : ℝ) * ((v - k : ℕ) : ℝ) := by
        rw [hsplit, Nat.cast_add, hleft, Nat.cast_mul, hright]
      rw [htotal]
      have hk_le_v : k ≤ v := hk_le.trans huv
      have hs_cast : (s : ℝ) = (u : ℝ) + (v : ℝ) - (w : ℝ) := by
        have : w ≤ u + v := by omega
        simp only [s, Nat.cast_sub this, Nat.cast_add]
      have hku : ((u - k : ℕ) : ℝ) = (u : ℝ) - (k : ℝ) := by simp [Nat.cast_sub hk_le]
      have hkv : ((v - k : ℕ) : ℝ) = (v : ℝ) - (k : ℝ) := by simp [Nat.cast_sub hk_le_v]
      have hid : 4 * ((k : ℝ) * (w : ℝ) + ((u - k : ℕ) : ℝ) * ((v - k : ℕ) : ℝ)) =
          4 * (u : ℝ) * (v : ℝ) - (s : ℝ) ^ 2 + ((s : ℝ) - 2 * (k : ℝ)) ^ 2 := by
        rw [hku, hkv, hs_cast]
        ring
      have hrem_nonneg : 0 ≤ (s : ℝ) - 2 * (k : ℝ) := by
        have hle : 2 * k ≤ s := by omega
        have hcast : ((2 * k : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hle
        push_cast at hcast
        linarith
      have hrem_le_one : (s : ℝ) - 2 * (k : ℝ) ≤ 1 := by
        have hle : s ≤ 2 * k + 1 := by omega
        have hcast : (s : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
        push_cast at hcast
        linarith
      have hrem_sq : ((s : ℝ) - 2 * (k : ℝ)) ^ 2 ≤ 1 := by nlinarith
      have hphi : Real.threeSetPhi u v w = (u : ℝ) * (v : ℝ) - (s : ℝ) ^ 2 / 4 := by
        rw [Real.threeSetPhi_eq_posPart (Nat.cast_nonneg u) (Nat.cast_nonneg v)
          (Nat.cast_nonneg w)]
        have h1 : 0 ≤ (u : ℝ) + (v : ℝ) - (w : ℝ) := by
          have hwle : w ≤ u + v := by omega
          have h' : (w : ℝ) ≤ (u : ℝ) + (v : ℝ) := by exact_mod_cast hwle
          linarith
        have h2 : (u : ℝ) - (v : ℝ) - (w : ℝ) ≤ 0 := by
          have h' : (u : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr huv
          linarith [Nat.cast_nonneg (α := ℝ) w]
        have h3 : (v : ℝ) - (u : ℝ) - (w : ℝ) ≤ 0 := by
          have hvu : v - u ≤ w := by omega
          have h' : ((v - u : ℕ) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hvu
          rw [Nat.cast_sub huv] at h'
          linarith
        rw [max_eq_left h1, max_eq_right h2, max_eq_right h3, hs_cast]
        ring
      rw [hphi]
      linarith

/-- **Lev–Pinchasi three-set linear equation bound** in a linearly ordered abelian group:
the number of triples `(x, y, z) ∈ A × B × C` satisfying `x + y + z = 0` is at most
`Real.threeSetPhi A.card B.card C.card + 1 / 4`. -/
theorem card_add_add_eq_zero_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [DecidableEq G] (A B C : Finset G) :
    (((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) ≤
      Real.threeSetPhi A.card B.card C.card + 1 / 4 := by
  wlog huv : A.card ≤ B.card
  · have hcomm : ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card =
        ((B ×ˢ A ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2.1, p.1, p.2.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2⟩, ?_⟩
        rw [add_comm p.2.1 p.1]
        exact hp.2
      · intro p₁ _ p₂ _ h
        ext <;> simp only [Prod.mk.injEq] at h <;> tauto
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(q.2.1, q.1, q.2.2), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2⟩, ?_⟩
        rw [add_comm q.2.1 q.1]
        exact hq.2
    rw [hcomm, Real.threeSetPhi_comm₁₂]
    exact this B A C (le_of_not_ge huv)
  let u := A.card
  let v := B.card
  let w := C.card
  let a : Fin u ↪o G := A.orderEmbOfFin rfl
  let b : Fin v ↪o G := B.orderEmbOfFin rfl
  let goodPairs : Finset (Fin u × Fin v) :=
    Finset.univ.filter fun p ↦ -(a p.1 + b p.2) ∈ C
  have hS_le_good : ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card ≤
      goodPairs.card := by
    let f : Fin u × Fin v → G × G × G := fun p ↦ (a p.1, b p.2, -(a p.1 + b p.2))
    have hsub : ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0) ⊆
        goodPairs.image f := by
      rintro ⟨x, y, z⟩ hxyz
      simp only [Finset.mem_filter, Finset.mem_product] at hxyz
      rcases hxyz with ⟨⟨hx, hy, hz⟩, hzero⟩
      have hxa : x ∈ Set.range a := by
        rw [Finset.range_orderEmbOfFin A rfl]
        exact hx
      have hyb : y ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin B rfl]
        exact hy
      obtain ⟨i, rfl⟩ := hxa
      obtain ⟨j, rfl⟩ := hyb
      have hzc : -(a i + b j) = z := add_eq_zero_iff_neg_eq.mp hzero
      rw [Finset.mem_image]
      refine ⟨(i, j), ?_, ?_⟩
      · simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [hzc]
      · dsimp only [f]
        rw [hzc]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hfiber_sum : goodPairs.card =
      ∑ t ∈ Finset.range u,
        (goodPairs.filter fun p ↦ min p.1.val (v - 1 - p.2.val) = t).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro p _
    rw [Finset.mem_coe, Finset.mem_range]
    exact (min_le_left _ _).trans_lt p.1.isLt
  have hfiber_bound : ∀ t ∈ Finset.range u,
      (goodPairs.filter fun p ↦ min p.1.val (v - 1 - p.2.val) = t).card ≤
        min w (u + v - 1 - 2 * t) := by
    intro t ht
    rw [Finset.mem_range] at ht
    let fiber := goodPairs.filter fun p ↦ min p.1.val (v - 1 - p.2.val) = t
    refine le_min ?_ ?_
    · refine Finset.card_le_card_of_injOn (fun p ↦ -(a p.1 + b p.2)) ?_ ?_
      · intro p hp
        simp only [goodPairs, Finset.mem_coe, Finset.mem_filter] at hp
        exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        have heq' : a p₁.1 + b p₁.2 = a p₂.1 + b p₂.2 := neg_inj.mp heq
        rcases lChain_comparable hp₁.2 hp₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha_le : a p₁.1 ≤ a p₂.1 := a.monotone h1
          have hb_le : b p₁.2 ≤ b p₂.2 := b.monotone h2
          rcases eq_or_lt_of_le h1 with h1eq | h1lt
          · rcases eq_or_lt_of_le h2 with h2eq | h2lt
            · exact Prod.ext h1eq h2eq
            · have : a p₁.1 + b p₁.2 < a p₂.1 + b p₂.2 :=
                add_lt_add_of_le_of_lt ha_le (b.strictMono h2lt)
              exact absurd heq' this.ne
          · have : a p₁.1 + b p₁.2 < a p₂.1 + b p₂.2 :=
              add_lt_add_of_lt_of_le (a.strictMono h1lt) hb_le
            exact absurd heq' this.ne
        · have ha_le : a p₂.1 ≤ a p₁.1 := a.monotone h1
          have hb_le : b p₂.2 ≤ b p₁.2 := b.monotone h2
          rcases eq_or_lt_of_le h1 with h1eq | h1lt
          · rcases eq_or_lt_of_le h2 with h2eq | h2lt
            · exact Prod.ext h1eq.symm h2eq.symm
            · have : a p₂.1 + b p₂.2 < a p₁.1 + b p₁.2 :=
                add_lt_add_of_le_of_lt ha_le (b.strictMono h2lt)
              exact absurd heq'.symm this.ne
          · have : a p₂.1 + b p₂.2 < a p₁.1 + b p₁.2 :=
              add_lt_add_of_lt_of_le (a.strictMono h1lt) hb_le
            exact absurd heq'.symm this.ne
    · have hcard_icc : (Finset.Icc t (u + v - 2 - t)).card = u + v - 1 - 2 * t := by
        rw [Nat.card_Icc]
        omega
      rw [← hcard_icc]
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1.val + p.2.val) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter] at hp
        rw [Finset.mem_coe, Finset.mem_Icc]
        dsimp only
        have hp1 : p.1.val < u := p.1.isLt
        have hp2 : p.2.val < v := p.2.isLt
        have hmin : min p.1.val (v - 1 - p.2.val) = t := hp.2
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        dsimp only at heq
        rcases lChain_comparable hp₁.2 hp₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 : p₁.1.val = p₂.1.val := by omega
          have hv2 : p₁.2.val = p₂.2.val := by omega
          exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
        · have hv1 : p₁.1.val = p₂.1.val := by omega
          have hv2 : p₁.2.val = p₂.2.val := by omega
          exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)
  have hnat_bound : ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card ≤
      ∑ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) := by
    calc ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card
        ≤ goodPairs.card := hS_le_good
    _ = ∑ t ∈ Finset.range u,
          (goodPairs.filter fun p ↦ min p.1.val (v - 1 - p.2.val) = t).card := hfiber_sum
    _ ≤ ∑ t ∈ Finset.range u, min w (u + v - 1 - 2 * t) := Finset.sum_le_sum hfiber_bound
  exact (Nat.cast_le.mpr hnat_bound).trans (sum_min_lChain_le huv)

/-- **Lev–Pinchasi three-set linear equation bound** over `ℤ`: for any finite sets `X, Y, Z ⊆ ℤ`,
nonzero coefficients `α, β, γ : ℤ`, and target `δ : ℤ`, the number of triples
`(x, y, z) ∈ X × Y × Z` satisfying `α * x + β * y + γ * z = δ` is at most
`Real.threeSetPhi X.card Y.card Z.card + 1 / 4`. -/
theorem card_threeSetLinear_le (X Y Z : Finset ℤ) {α β γ : ℤ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (δ : ℤ) :
    (((X ×ˢ Y ×ˢ Z).filter fun p ↦ α * p.1 + β * p.2.1 + γ * p.2.2 = δ).card : ℝ) ≤
      Real.threeSetPhi X.card Y.card Z.card + 1 / 4 := by
  let f₁ : ℤ → ℤ := fun x ↦ α * x - δ
  let f₂ : ℤ → ℤ := fun y ↦ β * y
  let f₃ : ℤ → ℤ := fun z ↦ γ * z
  have hf₁ : Function.Injective f₁ := fun x₁ x₂ h ↦ by
    dsimp [f₁] at h
    exact mul_left_cancel₀ hα (by linarith)
  have hf₂ : Function.Injective f₂ := fun y₁ y₂ h ↦ mul_left_cancel₀ hβ h
  have hf₃ : Function.Injective f₃ := fun z₁ z₂ h ↦ mul_left_cancel₀ hγ h
  let A := X.image f₁
  let B := Y.image f₂
  let C := Z.image f₃
  have hcard : ((X ×ˢ Y ×ˢ Z).filter fun p ↦ α * p.1 + β * p.2.1 + γ * p.2.2 = δ).card ≤
      ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (f₁ p.1, f₂ p.2.1, f₃ p.2.2)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨⟨Finset.mem_image_of_mem f₁ hp.1.1, Finset.mem_image_of_mem f₂ hp.1.2.1,
        Finset.mem_image_of_mem f₃ hp.1.2.2⟩, ?_⟩
      dsimp [f₁, f₂, f₃]
      linarith [hp.2]
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hf₁ heq.1) (Prod.ext (hf₂ heq.2.1) (hf₃ heq.2.2))
  have hle := card_add_add_eq_zero_le A B C
  have hA : A.card = X.card := Finset.card_image_of_injective X hf₁
  have hB : B.card = Y.card := Finset.card_image_of_injective Y hf₂
  have hC : C.card = Z.card := Finset.card_image_of_injective Z hf₃
  rw [hA, hB, hC] at hle
  exact (Nat.cast_le.mpr hcard).trans hle

/-- Concrete tightness witness on `ℤ`: taking `A = [0, 2]`, `B = [0, 2]`, and `C = [-3, -1]`
yields `7` solutions to `x + y + z = 0`, matching `Real.threeSetPhi 3 3 3 + 1 / 4 = 7`. -/
theorem card_add_add_eq_zero_tight_witness :
    let A : Finset ℤ := Finset.Icc 0 2
    let B : Finset ℤ := Finset.Icc 0 2
    let C : Finset ℤ := Finset.Icc (-3) (-1)
    A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧
      (((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card : ℝ) = 7 ∧
      Real.threeSetPhi A.card B.card C.card + 1 / 4 = 7 := by
  intro A B C
  have hA : A.card = 3 := by decide
  have hB : B.card = 3 := by decide
  have hC : C.card = 3 := by decide
  have hcnt : ((A ×ˢ B ×ˢ C).filter fun p ↦ p.1 + p.2.1 + p.2.2 = 0).card = 7 := by decide
  refine ⟨hA, hB, hC, by exact_mod_cast hcnt, ?_⟩
  simp only [hA, hB, hC]
  norm_num [Real.threeSetPhi_def]

end Finset
