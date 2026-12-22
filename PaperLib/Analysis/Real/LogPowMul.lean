/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Shifted Log-Power Growth Gauges and Superlinear Power-Recurrence Blow-Up

This module develops two complementary analytic tools for critical and subcritical nonlinear wave,
Klein–Gordon, and generalized Tricomi lifespan analysis:

1. **Shifted log-power growth gauges (`Real.mulLogPow`, `Real.invMulLogPow`)**: the function
   `Real.mulLogPow p s = s * (Real.log (2 + s)) ^ p` avoids both the logarithmic singularity at `0`
   and the sign change at `1` by shifting the argument to `2 + s ≥ 2 > 1` on `[0, ∞)`. For every
   `p ≥ 0`, `Real.mulLogPow p` is strictly increasing, strictly differentiable on `(-1, ∞)`, and
   maps `[0, ∞)` onto `[0, ∞)` as an order isomorphism (`Real.mulLogPowOrderIso`), with inverse
   `Real.invMulLogPow p` satisfying Galois equivalences, strict differentiability on `(0, ∞)`, the
   global linear bound `invMulLogPow p y ≤ y / (Real.log 2) ^ p`, exponential dominance by
   `Real.exp (κ * ξ) - 2`, and sharp exponent-scaling crossover at `ξ = Real.log 3`.
2. **Superlinear Kato–Zhou–Takamura power-recurrence blow-up (`Real.geomAffineSeq`)**: the
   affine-geometric exponent sequence `a₀, p * a₀ + 1, ...` admits closed-form geometric
   expressions, factor and product upper bounds at `b₀ ∈ {0, 1}`, exact finite and infinite
   arithmetic-geometric series evaluations, a double-exponential lower bound for sequences
   satisfying `C₀ * p ^ (-(2 * (n + 1 + k))) * (M n) ^ p ≤ M (n + 1)`, and ready-to-apply
   blow-up contradiction theorems together with sharpness and small-data non-vacuity witnesses.

## Main declarations

* `Real.mulLogPow`, `Real.mulLogPow_def`, `Real.mulLogPowOrderIso`: shifted log-power growth
  function `s * (Real.log (2 + s)) ^ p` and its bundled order isomorphism on `Set.Ici 0` for
  `0 ≤ p`.
* `Real.hasStrictDerivAt_mulLogPow`, `Real.strictMonoOn_mulLogPow`, `Real.surjOn_mulLogPow`,
  `Real.tendsto_mulLogPow_atTop`: strict derivative on `(-1, ∞)`, strict monotonicity,
  surjectivity, and unbounded growth on `[0, ∞)`.
* `Real.invMulLogPow`, `Real.mulLogPow_invMulLogPow`, `Real.invMulLogPow_mulLogPow`,
  `Real.invMulLogPow_le_iff`, `Real.le_invMulLogPow_iff`: inverse shifted log-power gauge and
  its left/right inverse and Galois order equivalences on `[0, ∞)`.
* `Real.continuousOn_invMulLogPow`, `Real.tendsto_invMulLogPow_atTop`,
  `Real.hasStrictDerivAt_invMulLogPow`, `Real.invMulLogPow_le_div_log_two_rpow`: continuity,
  growth to `+∞`, strict derivative on `(0, ∞)`, and global linear upper bound.
* `Real.invMulLogPow_rpow_le_exp_sub_two`, `Real.eventually_invMulLogPow_rpow_le_exp_sub_two`,
  `Real.exists_pos_forall_le_invMulLogPow_and_le_exp_sub_two`,
  `Real.not_exists_le_invMulLogPow_zero_rpow`: quantitative exponential dominance and sharpness
  of `0 < p` for the unbounded lower bound.
* `Real.invMulLogPow_rpow_log_three`, `Real.invMulLogPow_one_lt_invMulLogPow_rpow`,
  `Real.invMulLogPow_rpow_lt_invMulLogPow_one`: exact crossover of `invMulLogPow 1 ξ` and
  `invMulLogPow p (ξ ^ p)` across `ξ = Real.log 3`.
* `Real.geomAffineSeq`, `Real.geomAffineSeq_eq`, `Real.geomAffineSeq_mul_succ_le_rpow`,
  `Real.hasSum_arith_div_pow`, `Real.sum_range_arith_div_pow_le`: affine-geometric exponent
  sequence, product bounds for `b₀ ∈ {0, 1}`, and arithmetic-geometric series bounds.
* `Real.exp_mul_rpow_le_of_power_recurrence`, `Real.tendsto_atTop_of_power_recurrence`,
  `Real.exists_upperBound_of_power_recurrence_lt`: double-exponential power-recurrence lower bound
  and exact sub-threshold convergence to `0`.
* `Real.false_of_superlinear_geomAffineSeq_bound`, `Real.false_of_superlinear_geomAffineSeq_zero`,
  `Real.false_of_superlinear_geomAffineSeq_one`,
  `Real.exists_bound_of_superlinear_geomAffineSeq_zero_small`,
  `Real.exists_bound_of_superlinear_geomAffineSeq_one_small`: Kato–Zhou–Takamura superlinear
  blow-up contradiction theorems and small-data non-vacuity witnesses.

## References

* Shunsuke Kitamura, Katsuaki Morisawa, Hiroyuki Takamura, *The lifespan of classical solutions
  of semilinear wave equations with spatial weights and compactly supported data in one space
  dimension*, arXiv:2103.08156 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Shifted log-power growth function `Real.mulLogPow` -/

/-- The shifted log-power growth function `s ↦ s * (Real.log (2 + s)) ^ p`. -/
def mulLogPow (p s : ℝ) : ℝ :=
  s * (Real.log (2 + s)) ^ p

/-- Definitional expansion of `Real.mulLogPow`. -/
theorem mulLogPow_def (p s : ℝ) :
    mulLogPow p s = s * (Real.log (2 + s)) ^ p := by rfl

/-- Evaluation at `s = 0`: `mulLogPow p 0 = 0` for all `p : ℝ`. -/
@[simp, grind =]
theorem mulLogPow_zero_right (p : ℝ) : mulLogPow p 0 = 0 := by
  simp [mulLogPow_def]

/-- Evaluation at `p = 0`: `mulLogPow 0 s = s` for all `s : ℝ`. -/
@[simp, grind =]
theorem mulLogPow_zero_left (s : ℝ) : mulLogPow 0 s = s := by
  simp [mulLogPow_def]

/-- Evaluation at `p = 1`: `mulLogPow 1 s = s * Real.log (2 + s)` for all `s : ℝ`. -/
@[simp]
theorem mulLogPow_one_left (s : ℝ) : mulLogPow 1 s = s * Real.log (2 + s) := by
  simp [mulLogPow_def]

/-- Evaluation at `s = 1`: `mulLogPow p 1 = (Real.log 3) ^ p`. -/
theorem mulLogPow_one_right (p : ℝ) : mulLogPow p 1 = (Real.log 3) ^ p := by
  rw [mulLogPow_def]
  norm_num

private lemma log_two_add_pos {s : ℝ} (hs : -1 < s) : 0 < Real.log (2 + s) :=
  Real.log_pos (by linarith)

private lemma log_two_add_rpow_pos (p : ℝ) {s : ℝ} (hs : -1 < s) :
    0 < (Real.log (2 + s)) ^ p :=
  Real.rpow_pos_of_pos (log_two_add_pos hs) p

/-- For `0 ≤ s` and any `p : ℝ`, `0 ≤ mulLogPow p s`. -/
theorem mulLogPow_nonneg {p s : ℝ} (hs : 0 ≤ s) : 0 ≤ mulLogPow p s :=
  mul_nonneg hs (log_two_add_rpow_pos p (by linarith)).le

/-- For `0 < s` and any `p : ℝ`, `0 < mulLogPow p s`. -/
theorem mulLogPow_pos {p s : ℝ} (hs : 0 < s) : 0 < mulLogPow p s :=
  mul_pos hs (log_two_add_rpow_pos p (by linarith))

/-- On `[0, ∞)`, `0 < mulLogPow p s` if and only if `0 < s`. -/
theorem mulLogPow_pos_iff {p s : ℝ} (hs : 0 ≤ s) : 0 < mulLogPow p s ↔ 0 < s := by
  constructor
  · intro h
    rcases hs.eq_or_lt with rfl | hlt
    · simp at h
    · exact hlt
  · exact mulLogPow_pos

/-- On `[0, ∞)`, `mulLogPow p s = 0` if and only if `s = 0`. -/
theorem mulLogPow_eq_zero_iff {p s : ℝ} (hs : 0 ≤ s) : mulLogPow p s = 0 ↔ s = 0 := by
  rw [mulLogPow_def, mul_eq_zero]
  have hrpos : (Real.log (2 + s)) ^ p ≠ 0 := (log_two_add_rpow_pos p (by linarith)).ne'
  simp [hrpos]

/-- For every `p : ℝ`, `mulLogPow p` is continuous on `(-1, ∞)`. -/
theorem continuousOn_mulLogPow_Ioi_neg_one (p : ℝ) :
    ContinuousOn (mulLogPow p) (Ioi (-1)) := by
  intro s hs
  have hs' : -1 < s := mem_Ioi.mp hs
  have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (2 + t)) s :=
    (continuousAt_log (by linarith)).comp (continuous_const.add continuous_id).continuousAt
  have hrpow : ContinuousAt (fun t : ℝ ↦ (Real.log (2 + t)) ^ p) s :=
    hlog.rpow_const (Or.inl (log_two_add_pos hs').ne')
  exact (continuousAt_id.mul hrpow).continuousWithinAt

/-- For `0 ≤ p`, `mulLogPow p` is continuous on `[-1, ∞)`. -/
theorem continuousOn_mulLogPow_Ici_neg_one {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (mulLogPow p) (Ici (-1)) := by
  have h2 : ContinuousOn (fun s : ℝ ↦ 2 + s) (Ici (-1)) :=
    continuousOn_const.add continuousOn_id
  have hlog : ContinuousOn (fun s : ℝ ↦ Real.log (2 + s)) (Ici (-1)) :=
    continuousOn_log.comp h2 fun s hs ↦ ne_of_gt (by have hs' : -1 ≤ s := hs; linarith)
  have hrpow : ContinuousOn (fun s : ℝ ↦ (Real.log (2 + s)) ^ p) (Ici (-1)) :=
    (Real.continuous_rpow_const hp).comp_continuousOn hlog
  exact continuousOn_id.mul hrpow

/-- For every `p : ℝ`, `mulLogPow p` is continuous on `[0, ∞)`. -/
theorem continuousOn_mulLogPow (p : ℝ) : ContinuousOn (mulLogPow p) (Ici 0) :=
  (continuousOn_mulLogPow_Ioi_neg_one p).mono fun _ hs ↦
    mem_Ioi.mpr (by linarith [mem_Ici.mp hs])

/-- Strict derivative of `mulLogPow p` at any `s > -1`. -/
theorem hasStrictDerivAt_mulLogPow {p s : ℝ} (hs : -1 < s) :
    HasStrictDerivAt (mulLogPow p)
      ((Real.log (2 + s)) ^ p + p * s / (2 + s) * (Real.log (2 + s)) ^ (p - 1)) s := by
  have h2s : 2 + s ≠ 0 := by linarith
  have hadd : HasStrictDerivAt (fun t : ℝ ↦ 2 + t) 1 s := by
    simpa using (hasStrictDerivAt_id s).const_add (2 : ℝ)
  have hlog : HasStrictDerivAt (fun t : ℝ ↦ Real.log (2 + t)) ((2 + s)⁻¹) s := by
    simpa using hadd.log h2s
  have hrpow := hlog.rpow (hasStrictDerivAt_const s p) (log_two_add_pos hs)
  have hprod : HasStrictDerivAt (mulLogPow p) _ s := (hasStrictDerivAt_id s).mul hrpow
  convert hprod using 1
  dsimp only [id]
  rw [div_eq_mul_inv]
  ring

/-- Derivative of `mulLogPow p` at any `s > -1`. -/
theorem hasDerivAt_mulLogPow {p s : ℝ} (hs : -1 < s) :
    HasDerivAt (mulLogPow p)
      ((Real.log (2 + s)) ^ p + p * s / (2 + s) * (Real.log (2 + s)) ^ (p - 1)) s :=
  (hasStrictDerivAt_mulLogPow hs).hasDerivAt

/-- Explicit formula for `deriv (mulLogPow p) s` when `-1 < s`. -/
theorem deriv_mulLogPow {p s : ℝ} (hs : -1 < s) :
    deriv (mulLogPow p) s =
      (Real.log (2 + s)) ^ p + p * s / (2 + s) * (Real.log (2 + s)) ^ (p - 1) :=
  (hasDerivAt_mulLogPow hs).deriv

/-- For `0 ≤ p` and `0 ≤ s`, the derivative of `mulLogPow p` at `s` is strictly positive. -/
theorem deriv_mulLogPow_pos {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    0 < deriv (mulLogPow p) s := by
  have hs1 : -1 < s := by linarith
  rw [deriv_mulLogPow hs1]
  have h1 : 0 < (Real.log (2 + s)) ^ p := log_two_add_rpow_pos p hs1
  have h2 : 0 ≤ p * s / (2 + s) * (Real.log (2 + s)) ^ (p - 1) :=
    mul_nonneg (div_nonneg (mul_nonneg hp hs) (by linarith)) (log_two_add_rpow_pos (p - 1) hs1).le
  linarith

/-- For `0 ≤ p`, `mulLogPow p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_mulLogPow {p : ℝ} (hp : 0 ≤ p) :
    StrictMonoOn (mulLogPow p) (Ici 0) := by
  intro x hx y _ hxy
  have hx0 : 0 ≤ x := hx
  have hx1 : -1 < x := by linarith
  have hy1 : -1 < y := by linarith
  have hlog_le : Real.log (2 + x) ≤ Real.log (2 + y) :=
    Real.log_le_log (by linarith) (by linarith)
  have hrpow_le : (Real.log (2 + x)) ^ p ≤ (Real.log (2 + y)) ^ p :=
    Real.rpow_le_rpow (log_two_add_pos hx1).le hlog_le hp
  calc
    mulLogPow p x = x * (Real.log (2 + x)) ^ p := rfl
    _ ≤ x * (Real.log (2 + y)) ^ p := mul_le_mul_of_nonneg_left hrpow_le hx0
    _ < y * (Real.log (2 + y)) ^ p := mul_lt_mul_of_pos_right hxy (log_two_add_rpow_pos p hy1)
    _ = mulLogPow p y := rfl

/-- For `0 ≤ p`, `mulLogPow p` is monotone on `[0, ∞)`. -/
theorem monoOn_mulLogPow {p : ℝ} (hp : 0 ≤ p) : MonotoneOn (mulLogPow p) (Ici 0) :=
  (strictMonoOn_mulLogPow hp).monotoneOn

/-- For every `p : ℝ`, `mulLogPow p` maps `[0, ∞)` into `[0, ∞)`. -/
theorem mapsTo_mulLogPow (p : ℝ) : MapsTo (mulLogPow p) (Ici 0) (Ici 0) :=
  fun _ hs ↦ mulLogPow_nonneg hs

private lemma self_le_mulLogPow_of_exp_one_le {p s : ℝ} (hp : 0 ≤ p) (hs : Real.exp 1 ≤ s) :
    s ≤ mulLogPow p s := by
  have hs0 : 0 ≤ s := (Real.exp_pos 1).le.trans hs
  have h2s : Real.exp 1 ≤ 2 + s := by linarith
  have hlog : 1 ≤ Real.log (2 + s) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h2s
  have hrpow : 1 ≤ (Real.log (2 + s)) ^ p := Real.one_le_rpow hlog hp
  calc
    s = s * 1 := (mul_one s).symm
    _ ≤ s * (Real.log (2 + s)) ^ p := mul_le_mul_of_nonneg_left hrpow hs0
    _ = mulLogPow p s := rfl

/-- For `0 ≤ p`, `mulLogPow p s → +∞` as `s → +∞`. -/
theorem tendsto_mulLogPow_atTop {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (mulLogPow p) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with s hs
  exact self_le_mulLogPow_of_exp_one_le hp hs

/-- For `0 ≤ p`, `mulLogPow p` maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem surjOn_mulLogPow {p : ℝ} (hp : 0 ≤ p) :
    SurjOn (mulLogPow p) (Ici 0) (Ici 0) := by
  intro y hy
  set b : ℝ := max (Real.exp 1) y
  have hb_exp : Real.exp 1 ≤ b := le_max_left _ _
  have hb_y : y ≤ b := le_max_right _ _
  have hb0 : 0 ≤ b := (Real.exp_pos 1).le.trans hb_exp
  have hmem : y ∈ Icc (mulLogPow p 0) (mulLogPow p b) :=
    ⟨by simpa using hy, hb_y.trans (self_le_mulLogPow_of_exp_one_le hp hb_exp)⟩
  obtain ⟨s, hsIcc, hs_eq⟩ :=
    intermediate_value_Icc hb0 ((continuousOn_mulLogPow p).mono Icc_subset_Ici_self) hmem
  exact ⟨s, hsIcc.1, hs_eq⟩

/-! ### Inverse shifted log-power gauge `Real.invMulLogPow` and order isomorphism -/

/-- The inverse of `Real.mulLogPow p` on `[0, ∞)`, defined via `Function.invFunOn`. -/
def invMulLogPow (p y : ℝ) : ℝ :=
  Function.invFunOn (mulLogPow p) (Ici 0) y

/-- Definitional expansion of `Real.invMulLogPow`. -/
theorem invMulLogPow_def (p y : ℝ) :
    invMulLogPow p y = Function.invFunOn (mulLogPow p) (Ici 0) y := by rfl

/-- For `0 ≤ p` and `0 ≤ y`, `0 ≤ invMulLogPow p y`. -/
theorem invMulLogPow_nonneg {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    0 ≤ invMulLogPow p y :=
  Function.invFunOn_mem (surjOn_mulLogPow hp hy)

/-- Right-inverse identity: `mulLogPow p (invMulLogPow p y) = y` for `0 ≤ p` and `0 ≤ y`. -/
@[simp]
theorem mulLogPow_invMulLogPow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    mulLogPow p (invMulLogPow p y) = y :=
  Function.invFunOn_eq (surjOn_mulLogPow hp hy)

/-- Left-inverse identity: `invMulLogPow p (mulLogPow p s) = s` for `0 ≤ p` and `0 ≤ s`. -/
@[simp]
theorem invMulLogPow_mulLogPow {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) :
    invMulLogPow p (mulLogPow p s) = s := by
  have hy : 0 ≤ mulLogPow p s := mulLogPow_nonneg hs
  exact (strictMonoOn_mulLogPow hp).injOn (invMulLogPow_nonneg hp hy) hs
    (mulLogPow_invMulLogPow hp hy)

/-- Characterization of `invMulLogPow p` on `[0, ∞)`: for `0 ≤ p`, `0 ≤ y`, and `0 ≤ s`,
`invMulLogPow p y = s` if and only if `mulLogPow p s = y`. -/
theorem invMulLogPow_eq_iff {p y s : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    invMulLogPow p y = s ↔ mulLogPow p s = y := by
  constructor
  · rintro rfl
    exact mulLogPow_invMulLogPow hp hy
  · rintro rfl
    exact invMulLogPow_mulLogPow hp hs

/-- Evaluation at `y = 0`: for `0 ≤ p`, `invMulLogPow p 0 = 0`. -/
@[simp]
theorem invMulLogPow_zero_right {p : ℝ} (hp : 0 ≤ p) : invMulLogPow p 0 = 0 := by
  simpa using invMulLogPow_mulLogPow hp le_rfl

/-- Evaluation at `p = 0`: for `0 ≤ y`, `invMulLogPow 0 y = y`. -/
@[simp]
theorem invMulLogPow_zero_left {y : ℝ} (hy : 0 ≤ y) : invMulLogPow 0 y = y := by
  simpa using invMulLogPow_mulLogPow (p := 0) le_rfl hy

/-- For `0 ≤ p` and `0 ≤ y`, `invMulLogPow p y = 0` if and only if `y = 0`. -/
theorem invMulLogPow_eq_zero_iff {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    invMulLogPow p y = 0 ↔ y = 0 := by
  rw [invMulLogPow_eq_iff hp hy le_rfl, mulLogPow_zero_right, eq_comm]

/-- For `0 ≤ p` and `0 < y`, `0 < invMulLogPow p y`. -/
theorem invMulLogPow_pos {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    0 < invMulLogPow p y := by
  refine lt_of_le_of_ne (invMulLogPow_nonneg hp hy.le) ?_
  intro h0
  exact hy.ne' ((invMulLogPow_eq_zero_iff hp hy.le).mp h0.symm)

/-- For `0 ≤ p` and `0 ≤ y`, `0 < invMulLogPow p y` if and only if `0 < y`. -/
theorem invMulLogPow_pos_iff {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    0 < invMulLogPow p y ↔ 0 < y := by
  constructor
  · intro h
    rw [← mulLogPow_invMulLogPow hp hy]
    exact mulLogPow_pos h
  · exact invMulLogPow_pos hp

/-- For `0 ≤ p`, `invMulLogPow p` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_invMulLogPow {p : ℝ} (hp : 0 ≤ p) :
    StrictMonoOn (invMulLogPow p) (Ici 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hmono : mulLogPow p (invMulLogPow p y) ≤ mulLogPow p (invMulLogPow p x) :=
    (monoOn_mulLogPow hp) (invMulLogPow_nonneg hp hy) (invMulLogPow_nonneg hp hx) hle
  rw [mulLogPow_invMulLogPow hp hy, mulLogPow_invMulLogPow hp hx] at hmono
  linarith

/-- For `0 ≤ p`, `invMulLogPow p` is monotone on `[0, ∞)`. -/
theorem monoOn_invMulLogPow {p : ℝ} (hp : 0 ≤ p) : MonotoneOn (invMulLogPow p) (Ici 0) :=
  (strictMonoOn_invMulLogPow hp).monotoneOn

/-- Upper Galois equivalence: for `0 ≤ p`, `0 ≤ y`, and `0 ≤ s`,
`invMulLogPow p y ≤ s ↔ y ≤ mulLogPow p s`. -/
theorem invMulLogPow_le_iff {p y s : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    invMulLogPow p y ≤ s ↔ y ≤ mulLogPow p s := by
  constructor
  · intro h
    calc
      y = mulLogPow p (invMulLogPow p y) := (mulLogPow_invMulLogPow hp hy).symm
      _ ≤ mulLogPow p s := monoOn_mulLogPow hp (invMulLogPow_nonneg hp hy) hs h
  · intro h
    calc
      invMulLogPow p y ≤ invMulLogPow p (mulLogPow p s) :=
        monoOn_invMulLogPow hp hy (mulLogPow_nonneg hs) h
      _ = s := invMulLogPow_mulLogPow hp hs

/-- Lower Galois equivalence: for `0 ≤ p`, `0 ≤ s`, and `0 ≤ y`,
`s ≤ invMulLogPow p y ↔ mulLogPow p s ≤ y`. -/
theorem le_invMulLogPow_iff {p s y : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    s ≤ invMulLogPow p y ↔ mulLogPow p s ≤ y := by
  constructor
  · intro h
    calc
      mulLogPow p s ≤ mulLogPow p (invMulLogPow p y) :=
        monoOn_mulLogPow hp hs (invMulLogPow_nonneg hp hy) h
      _ = y := mulLogPow_invMulLogPow hp hy
  · intro h
    calc
      s = invMulLogPow p (mulLogPow p s) := (invMulLogPow_mulLogPow hp hs).symm
      _ ≤ invMulLogPow p y := monoOn_invMulLogPow hp (mulLogPow_nonneg hs) hy h

/-- Strict upper Galois equivalence: for `0 ≤ p`, `0 ≤ y`, and `0 ≤ s`,
`invMulLogPow p y < s ↔ y < mulLogPow p s`. -/
theorem invMulLogPow_lt_iff {p y s : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    invMulLogPow p y < s ↔ y < mulLogPow p s := by
  rw [← not_le, ← not_le, le_invMulLogPow_iff hp hs hy]

/-- Strict lower Galois equivalence: for `0 ≤ p`, `0 ≤ s`, and `0 ≤ y`,
`s < invMulLogPow p y ↔ mulLogPow p s < y`. -/
theorem lt_invMulLogPow_iff {p s y : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hy : 0 ≤ y) :
    s < invMulLogPow p y ↔ mulLogPow p s < y := by
  rw [← not_le, ← not_le, invMulLogPow_le_iff hp hy hs]

/-- For `0 ≤ p`, `Real.mulLogPow p` restricts to an order isomorphism `[0, ∞) ≃o [0, ∞)` with
inverse `Real.invMulLogPow p`. -/
def mulLogPowOrderIso {p : ℝ} (hp : 0 ≤ p) : Ici (0 : ℝ) ≃o Ici (0 : ℝ) where
  toFun s := ⟨mulLogPow p s.val, mapsTo_mulLogPow p s.property⟩
  invFun y := ⟨invMulLogPow p y.val, invMulLogPow_nonneg hp y.property⟩
  left_inv s := Subtype.ext (invMulLogPow_mulLogPow hp s.property)
  right_inv y := Subtype.ext (mulLogPow_invMulLogPow hp y.property)
  map_rel_iff' {u v} := by
    change mulLogPow p u.val ≤ mulLogPow p v.val ↔ u.val ≤ v.val
    exact (strictMonoOn_mulLogPow hp).le_iff_le u.property v.property

/-- Forward coercion of `Real.mulLogPowOrderIso` equals `Real.mulLogPow`. -/
@[simp, grind =]
theorem mulLogPowOrderIso_coe {p : ℝ} (hp : 0 ≤ p) (s : Ici (0 : ℝ)) :
    ((mulLogPowOrderIso hp s : Ici (0 : ℝ)) : ℝ) = mulLogPow p s := by rfl

/-- Inverse coercion of `Real.mulLogPowOrderIso` equals `Real.invMulLogPow`. -/
@[simp, grind =]
theorem mulLogPowOrderIso_symm_coe {p : ℝ} (hp : 0 ≤ p) (y : Ici (0 : ℝ)) :
    (((mulLogPowOrderIso hp).symm y : Ici (0 : ℝ)) : ℝ) = invMulLogPow p y := by rfl

/-- For `0 ≤ p`, `invMulLogPow p` is continuous on `[0, ∞)`. -/
theorem continuousOn_invMulLogPow {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (invMulLogPow p) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp (mulLogPowOrderIso hp).toHomeomorph.symm.continuous

/-- For `0 ≤ p` and `0 < y`, `invMulLogPow p` is continuous at `y`. -/
theorem continuousAt_invMulLogPow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    ContinuousAt (invMulLogPow p) y :=
  (continuousOn_invMulLogPow hp).continuousAt (Ici_mem_nhds hy)

/-- For `0 ≤ p`, `invMulLogPow p y → +∞` as `y → +∞`. -/
theorem tendsto_invMulLogPow_atTop {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (invMulLogPow p) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set s : ℝ := max 0 M
  have hs0 : 0 ≤ s := le_max_left 0 M
  refine ⟨mulLogPow p s, fun y hy ↦ ?_⟩
  have hys : 0 ≤ mulLogPow p s := mulLogPow_nonneg hs0
  calc
    M ≤ s := le_max_right 0 M
    _ = invMulLogPow p (mulLogPow p s) := (invMulLogPow_mulLogPow hp hs0).symm
    _ ≤ invMulLogPow p y := monoOn_invMulLogPow hp hys (hys.trans hy) hy

/-- Strict derivative of `invMulLogPow p` at any `y > 0` when `0 ≤ p`. -/
theorem hasStrictDerivAt_invMulLogPow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    HasStrictDerivAt (invMulLogPow p)
      (((Real.log (2 + invMulLogPow p y)) ^ p +
          p * invMulLogPow p y / (2 + invMulLogPow p y) *
            (Real.log (2 + invMulLogPow p y)) ^ (p - 1))⁻¹) y := by
  have hs_pos : 0 < invMulLogPow p y := invMulLogPow_pos hp hy
  have hs1 : -1 < invMulLogPow p y := by linarith
  have hf_deriv := hasStrictDerivAt_mulLogPow (p := p) hs1
  have hf_ne :
      (Real.log (2 + invMulLogPow p y)) ^ p +
          p * invMulLogPow p y / (2 + invMulLogPow p y) *
            (Real.log (2 + invMulLogPow p y)) ^ (p - 1) ≠ 0 := by
    rw [← deriv_mulLogPow hs1]
    exact (deriv_mulLogPow_pos hp hs_pos.le).ne'
  have hfg : ∀ᶠ z in 𝓝 y, mulLogPow p (invMulLogPow p z) = z :=
    Filter.eventually_of_mem (Ici_mem_nhds hy) fun z hz ↦ mulLogPow_invMulLogPow hp hz
  exact hf_deriv.of_local_left_inverse (continuousAt_invMulLogPow hp hy) hf_ne hfg

/-- Derivative of `invMulLogPow p` at any `y > 0` when `0 ≤ p`. -/
theorem hasDerivAt_invMulLogPow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    HasDerivAt (invMulLogPow p)
      (((Real.log (2 + invMulLogPow p y)) ^ p +
          p * invMulLogPow p y / (2 + invMulLogPow p y) *
            (Real.log (2 + invMulLogPow p y)) ^ (p - 1))⁻¹) y :=
  (hasStrictDerivAt_invMulLogPow hp hy).hasDerivAt

/-- Explicit formula for `deriv (invMulLogPow p) y` when `0 ≤ p` and `0 < y`. -/
theorem deriv_invMulLogPow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 < y) :
    deriv (invMulLogPow p) y =
      ((Real.log (2 + invMulLogPow p y)) ^ p +
          p * invMulLogPow p y / (2 + invMulLogPow p y) *
            (Real.log (2 + invMulLogPow p y)) ^ (p - 1))⁻¹ :=
  (hasDerivAt_invMulLogPow hp hy).deriv

/-- Global linear upper bound: for `0 ≤ p` and `0 ≤ y`,
`invMulLogPow p y ≤ y / (Real.log 2) ^ p`. -/
theorem invMulLogPow_le_div_log_two_rpow {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    invMulLogPow p y ≤ y / (Real.log 2) ^ p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow2 : 0 < (Real.log 2) ^ p := Real.rpow_pos_of_pos hlog2 p
  set t : ℝ := y / (Real.log 2) ^ p
  have ht : 0 ≤ t := div_nonneg hy hrpow2.le
  rw [invMulLogPow_le_iff hp hy ht, mulLogPow_def]
  have hlog_le : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log two_pos (by linarith)
  calc
    y = t * (Real.log 2) ^ p := (div_mul_cancel₀ y hrpow2.ne').symm
    _ ≤ t * (Real.log (2 + t)) ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog2.le hlog_le hp) ht

/-! ### Exponential dominance and exponent-scaling crossover -/

/-- Explicit exponential upper bound: for `0 ≤ p`, `0 < c`, `0 < κ`, and
`Real.log (c / κ ^ p + 2) / κ ≤ ξ`, one has `invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2`. -/
theorem invMulLogPow_rpow_le_exp_sub_two {p c κ ξ : ℝ} (hp : 0 ≤ p) (hc : 0 < c) (hκ : 0 < κ)
    (hξ : Real.log (c / κ ^ p + 2) / κ ≤ ξ) :
    invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2 := by
  have hκp : 0 < κ ^ p := Real.rpow_pos_of_pos hκ p
  have hdiv_pos : 0 < c / κ ^ p := div_pos hc hκp
  have hlog_pos : 0 < Real.log (c / κ ^ p + 2) := Real.log_pos (by linarith)
  have hξ_pos : 0 < ξ := (div_pos hlog_pos hκ).trans_le hξ
  have hκξ_ge : Real.log (c / κ ^ p + 2) ≤ κ * ξ := by
    calc
      Real.log (c / κ ^ p + 2) = κ * (Real.log (c / κ ^ p + 2) / κ) := by field_simp [hκ.ne']
      _ ≤ κ * ξ := mul_le_mul_of_nonneg_left hξ hκ.le
  have hexp_ge : c / κ ^ p + 2 ≤ Real.exp (κ * ξ) := by
    rw [← Real.exp_log (by linarith : 0 < c / κ ^ p + 2)]
    exact Real.exp_le_exp.mpr hκξ_ge
  have hs_nonneg : 0 ≤ Real.exp (κ * ξ) - 2 := by linarith
  have hy_nonneg : 0 ≤ c * ξ ^ p := mul_nonneg hc.le (Real.rpow_pos_of_pos hξ_pos p).le
  rw [invMulLogPow_le_iff hp hy_nonneg hs_nonneg, mulLogPow_def]
  have h2s : 2 + (Real.exp (κ * ξ) - 2) = Real.exp (κ * ξ) := by ring
  rw [h2s, Real.log_exp, Real.mul_rpow hκ.le hξ_pos.le]
  have hc_le : c ≤ (Real.exp (κ * ξ) - 2) * κ ^ p := (div_le_iff₀ hκp).mp (by linarith)
  calc
    c * ξ ^ p ≤ ((Real.exp (κ * ξ) - 2) * κ ^ p) * ξ ^ p :=
      mul_le_mul_of_nonneg_right hc_le (Real.rpow_pos_of_pos hξ_pos p).le
    _ = (Real.exp (κ * ξ) - 2) * (κ ^ p * ξ ^ p) := mul_assoc _ _ _

/-- Eventual exponential dominance: for `0 ≤ p`, `0 < c`, and `0 < κ`, eventually as `ξ → +∞`,
`invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2`. -/
theorem eventually_invMulLogPow_rpow_le_exp_sub_two {p c κ : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (hκ : 0 < κ) :
    ∀ᶠ ξ in atTop, invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2 := by
  filter_upwards [eventually_ge_atTop (Real.log (c / κ ^ p + 2) / κ)] with ξ hξ
  exact invMulLogPow_rpow_le_exp_sub_two hp hc hκ hξ

/-- For `0 < p` and `0 < c`, `invMulLogPow p (c * ξ ^ p) → +∞` as `ξ → +∞`. -/
theorem tendsto_invMulLogPow_mul_rpow_atTop {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun ξ : ℝ ↦ invMulLogPow p (c * ξ ^ p)) atTop atTop :=
  (tendsto_invMulLogPow_atTop hp.le).comp ((tendsto_rpow_atTop hp).const_mul_atTop' hc)

/-- Two-sided growth and exponential dominance: for `0 < p`, `0 < c`, `0 < κ`, and any `B : ℝ`,
there exists `ξ₀ > 0` such that `B ≤ invMulLogPow p (c * ξ ^ p)` and
`invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2` for all `ξ ≥ ξ₀`. -/
theorem exists_pos_forall_le_invMulLogPow_and_le_exp_sub_two {p c κ : ℝ} (hp : 0 < p)
    (hc : 0 < c) (hκ : 0 < κ) (B : ℝ) :
    ∃ ξ₀ > 0, ∀ ξ ≥ ξ₀,
      B ≤ invMulLogPow p (c * ξ ^ p) ∧ invMulLogPow p (c * ξ ^ p) ≤ Real.exp (κ * ξ) - 2 := by
  have hev_low : ∀ᶠ ξ : ℝ in atTop, B ≤ invMulLogPow p (c * ξ ^ p) :=
    (tendsto_invMulLogPow_mul_rpow_atTop hp hc).eventually_ge_atTop B
  have hev_high := eventually_invMulLogPow_rpow_le_exp_sub_two hp.le hc hκ
  obtain ⟨ξ₁, hξ₁⟩ := Filter.eventually_atTop.mp (hev_low.and hev_high)
  refine ⟨max 1 ξ₁, lt_of_lt_of_le zero_lt_one (le_max_left 1 ξ₁), fun ξ hξ ↦ ?_⟩
  exact hξ₁ ξ ((le_max_right 1 ξ₁).trans hξ)

/-- Sharpness of `0 < p` in `Real.exists_pos_forall_le_invMulLogPow_and_le_exp_sub_two`: at
`p = 0`, `invMulLogPow 0 (c * ξ ^ 0) = c` for all `ξ : ℝ`, so no `ξ` satisfies
`B ≤ invMulLogPow 0 (c * ξ ^ 0)` whenever `c < B`. -/
theorem not_exists_le_invMulLogPow_zero_rpow {c B : ℝ} (hc : 0 < c) (hB : c < B) :
    ¬ ∃ ξ : ℝ, B ≤ invMulLogPow 0 (c * ξ ^ (0 : ℝ)) := by
  rintro ⟨ξ, hξ⟩
  rw [Real.rpow_zero, mul_one, invMulLogPow_zero_left hc.le] at hξ
  linarith

/-- Exact fixed-point evaluation `invMulLogPow p ((Real.log 3) ^ p) = 1` for every `0 ≤ p`. -/
theorem invMulLogPow_rpow_log_three {p : ℝ} (hp : 0 ≤ p) :
    invMulLogPow p ((Real.log 3) ^ p) = 1 := by
  rw [← mulLogPow_one_right, invMulLogPow_mulLogPow hp zero_le_one]

/-- Exact fixed-point evaluation `invMulLogPow 1 (Real.log 3) = 1`. -/
theorem invMulLogPow_one_log_three : invMulLogPow 1 (Real.log 3) = 1 := by
  simpa using invMulLogPow_rpow_log_three zero_le_one

/-- Super-threshold exponent-scaling comparison: for `1 < p` and `Real.log 3 < ξ`,
`invMulLogPow 1 ξ < invMulLogPow p (ξ ^ p)`. -/
theorem invMulLogPow_one_lt_invMulLogPow_rpow {p ξ : ℝ} (hp : 1 < p) (hξ : Real.log 3 < ξ) :
    invMulLogPow 1 ξ < invMulLogPow p (ξ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hξ_pos : 0 < ξ := hlog3_pos.trans hξ
  set s : ℝ := invMulLogPow 1 ξ
  have hs_gt_one : 1 < s := by
    rw [← invMulLogPow_one_log_three]
    exact strictMonoOn_invMulLogPow zero_le_one hlog3_pos.le hξ_pos.le hξ
  have hs0 : 0 ≤ s := zero_le_one.trans hs_gt_one.le
  have hs_eq : s * Real.log (2 + s) = ξ := by
    simpa [s] using mulLogPow_invMulLogPow (p := 1) zero_le_one hξ_pos.le
  rw [lt_invMulLogPow_iff hp0 hs0 (Real.rpow_pos_of_pos hξ_pos p).le, mulLogPow_def, ← hs_eq,
    Real.mul_rpow hs0 (log_two_add_pos (by linarith)).le]
  have hsp : s < s ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hs_gt_one hp
  exact mul_lt_mul_of_pos_right hsp (log_two_add_rpow_pos p (by linarith))

/-- Sub-threshold exponent-scaling comparison: for `1 < p` and `0 < ξ < Real.log 3`,
`invMulLogPow p (ξ ^ p) < invMulLogPow 1 ξ`. -/
theorem invMulLogPow_rpow_lt_invMulLogPow_one {p ξ : ℝ} (hp : 1 < p) (hξ0 : 0 < ξ)
    (hξ : ξ < Real.log 3) :
    invMulLogPow p (ξ ^ p) < invMulLogPow 1 ξ := by
  have hp0 : 0 ≤ p := by linarith
  set s : ℝ := invMulLogPow 1 ξ
  have hs_pos : 0 < s := invMulLogPow_pos zero_le_one hξ0
  have hs_lt_one : s < 1 := by
    rw [← invMulLogPow_one_log_three]
    exact strictMonoOn_invMulLogPow zero_le_one hξ0.le (Real.log_pos (by norm_num)).le hξ
  have hs_eq : s * Real.log (2 + s) = ξ := by
    simpa [s] using mulLogPow_invMulLogPow (p := 1) zero_le_one hξ0.le
  rw [invMulLogPow_lt_iff hp0 (Real.rpow_pos_of_pos hξ0 p).le hs_pos.le, mulLogPow_def, ← hs_eq,
    Real.mul_rpow hs_pos.le (log_two_add_pos (by linarith)).le]
  have hsp : s ^ p < s := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt hs_pos hs_lt_one hp
  exact mul_lt_mul_of_pos_right hsp (log_two_add_rpow_pos p (by linarith))

/-! ### Affine-geometric exponent sequence and arithmetic-geometric series -/

/-- The affine-geometric exponent sequence defined recursively by `geomAffineSeq p a₀ 0 = a₀` and
`geomAffineSeq p a₀ (n + 1) = p * geomAffineSeq p a₀ n + 1`. -/
def geomAffineSeq (p a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => p * geomAffineSeq p a₀ n + 1

/-- Definitional recursion presentation of `Real.geomAffineSeq`. -/
theorem geomAffineSeq_def (p a₀ : ℝ) (n : ℕ) :
    geomAffineSeq p a₀ n = Nat.rec a₀ (fun _ prev ↦ p * prev + 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [geomAffineSeq, ih]

/-- Initial value `geomAffineSeq p a₀ 0 = a₀`. -/
@[simp, grind =]
theorem geomAffineSeq_zero (p a₀ : ℝ) : geomAffineSeq p a₀ 0 = a₀ := by rfl

/-- Recurrence step `geomAffineSeq p a₀ (n + 1) = p * geomAffineSeq p a₀ n + 1`. -/
@[simp, grind =]
theorem geomAffineSeq_succ (p a₀ : ℝ) (n : ℕ) :
    geomAffineSeq p a₀ (n + 1) = p * geomAffineSeq p a₀ n + 1 := by rfl

/-- Finite geometric-sum representation `geomAffineSeq p a₀ n = a₀ * p ^ n + ∑ j ∈ range n, p ^ j`
for all `p, a₀ : ℝ` and `n : ℕ`. -/
theorem geomAffineSeq_eq_sum (p a₀ : ℝ) (n : ℕ) :
    geomAffineSeq p a₀ n = a₀ * p ^ n + ∑ j ∈ Finset.range n, p ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomAffineSeq_succ, ih, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have hsum : ∑ j ∈ Finset.range n, p * p ^ j = ∑ j ∈ Finset.range n, p ^ (j + 1) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    ring

/-- Closed rational form of `geomAffineSeq p a₀ n` when `p ≠ 1`. -/
theorem geomAffineSeq_eq {p : ℝ} (hp : p ≠ 1) (a₀ : ℝ) (n : ℕ) :
    geomAffineSeq p a₀ n = a₀ * p ^ n + (p ^ n - 1) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geomAffineSeq_succ, ih]
    field_simp [hp1]
    ring

/-- For `0 ≤ p` and `0 ≤ a₀`, every term `geomAffineSeq p a₀ n` is nonnegative. -/
theorem geomAffineSeq_nonneg {p a₀ : ℝ} (hp : 0 ≤ p) (ha₀ : 0 ≤ a₀) (n : ℕ) :
    0 ≤ geomAffineSeq p a₀ n := by
  induction n with
  | zero => exact ha₀
  | succ n ih =>
    rw [geomAffineSeq_succ]
    linarith [mul_nonneg hp ih]

/-- For `0 ≤ p` and `0 ≤ a₀`, every positive-index iterate `geomAffineSeq p a₀ (n + 1)` is
strictly positive. -/
theorem geomAffineSeq_succ_pos {p a₀ : ℝ} (hp : 0 ≤ p) (ha₀ : 0 ≤ a₀) (n : ℕ) :
    0 < geomAffineSeq p a₀ (n + 1) := by
  rw [geomAffineSeq_succ]
  linarith [mul_nonneg hp (geomAffineSeq_nonneg hp ha₀ n)]

/-- Single-factor upper bound for `1 < p` and `b₀ ∈ {0, 1}`:
`p * geomAffineSeq p b₀ n + 1 ≤ p ^ (n + 1 + b₀) / (p - 1)`. -/
theorem geomAffineSeq_succ_le_rpow {p b₀ : ℝ} (hp : 1 < p) (hb₀ : b₀ = 0 ∨ b₀ = 1) (n : ℕ) :
    p * geomAffineSeq p b₀ n + 1 ≤ p ^ ((n : ℝ) + 1 + b₀) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← geomAffineSeq_succ, geomAffineSeq_eq hp.ne']
  rcases hb₀ with rfl | rfl
  · simp only [zero_mul, zero_add, add_zero]
    have hpow : p ^ ((n : ℝ) + 1) = p ^ (n + 1) := by
      exact_mod_cast Real.rpow_natCast p (n + 1)
    rw [hpow]
    exact div_le_div_of_nonneg_right (by linarith) hp1.le
  · have hpow : p ^ ((n : ℝ) + 1 + 1) = p ^ (n + 2) := by
      exact_mod_cast Real.rpow_natCast p (n + 2)
    rw [hpow, one_mul, le_div_iff₀ hp1]
    have h1 : (p ^ (n + 1) + (p ^ (n + 1) - 1) / (p - 1)) * (p - 1) = p ^ (n + 2) - 1 := by
      field_simp [hp1.ne']
      ring
    linarith

/-- Sharp product upper bound for `1 < p` and `b₀ ∈ {0, 1}`:
`(p * geomAffineSeq p 0 n + 1) * (p * geomAffineSeq p b₀ n + 1) ≤
p ^ (2 * (n + 1 + b₀ / 2)) / (p - 1) ^ 2`. -/
theorem geomAffineSeq_mul_succ_le_rpow_half {p b₀ : ℝ} (hp : 1 < p) (hb₀ : b₀ = 0 ∨ b₀ = 1)
    (n : ℕ) :
    (p * geomAffineSeq p 0 n + 1) * (p * geomAffineSeq p b₀ n + 1) ≤
      p ^ (2 * ((n : ℝ) + 1 + b₀ / 2)) / (p - 1) ^ 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb₀_nonneg : 0 ≤ b₀ := by rcases hb₀ with rfl | rfl <;> norm_num
  have h0 := geomAffineSeq_succ_le_rpow hp (Or.inl rfl) n
  have hb := geomAffineSeq_succ_le_rpow hp hb₀ n
  have hpos0 : 0 ≤ p * geomAffineSeq p 0 n + 1 :=
    (geomAffineSeq_succ_pos hp0.le le_rfl n).le
  have hposR : 0 ≤ p ^ ((n : ℝ) + 1 + 0) / (p - 1) :=
    div_nonneg (Real.rpow_pos_of_pos hp0 _).le (sub_pos.mpr hp).le
  have hposB : 0 ≤ p * geomAffineSeq p b₀ n + 1 :=
    (geomAffineSeq_succ_pos hp0.le hb₀_nonneg n).le
  calc
    (p * geomAffineSeq p 0 n + 1) * (p * geomAffineSeq p b₀ n + 1)
        ≤ (p ^ ((n : ℝ) + 1 + 0) / (p - 1)) * (p ^ ((n : ℝ) + 1 + b₀) / (p - 1)) :=
      mul_le_mul h0 hb hposB hposR
    _ = (p ^ ((n : ℝ) + 1 + 0) * p ^ ((n : ℝ) + 1 + b₀)) / (p - 1) ^ 2 := by
      rw [div_mul_div_comm, sq]
    _ = p ^ (2 * ((n : ℝ) + 1 + b₀ / 2)) / (p - 1) ^ 2 := by
      rw [← Real.rpow_add hp0]
      congr 2
      ring

/-- Product upper bound with exponent `2 * (n + 1 + b₀)` for `1 < p` and `b₀ ∈ {0, 1}`. -/
theorem geomAffineSeq_mul_succ_le_rpow {p b₀ : ℝ} (hp : 1 < p) (hb₀ : b₀ = 0 ∨ b₀ = 1) (n : ℕ) :
    (p * geomAffineSeq p 0 n + 1) * (p * geomAffineSeq p b₀ n + 1) ≤
      p ^ (2 * ((n : ℝ) + 1 + b₀)) / (p - 1) ^ 2 := by
  have hb₀_nonneg : 0 ≤ b₀ := by rcases hb₀ with rfl | rfl <;> norm_num
  refine (geomAffineSeq_mul_succ_le_rpow_half hp hb₀ n).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (p - 1))
  exact Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)

/-- Specialization of the product upper bound at `b₀ = 0`. -/
theorem geomAffineSeq_zero_sq_succ_le {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (p * geomAffineSeq p 0 n + 1) ^ 2 ≤ p ^ (2 * ((n : ℝ) + 1)) / (p - 1) ^ 2 := by
  simpa [sq] using geomAffineSeq_mul_succ_le_rpow hp (Or.inl rfl) n

/-- Specialization of the product upper bound at `b₀ = 1`. -/
theorem geomAffineSeq_zero_mul_one_succ_le {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (p * geomAffineSeq p 0 n + 1) * (p * geomAffineSeq p 1 n + 1) ≤
      p ^ (2 * ((n : ℝ) + 2)) / (p - 1) ^ 2 := by
  have h := geomAffineSeq_mul_succ_le_rpow hp (Or.inr rfl) n
  convert h using 3
  ring

/-- Exact closed form for the finite arithmetic-geometric sum
`∑ j ∈ Finset.range n, (j + 1 + k) / p ^ (j + 1)` when `p ≠ 1` and `p ≠ 0`. -/
theorem sum_range_arith_div_pow_eq {p : ℝ} (hp : p ≠ 1) (hp0 : p ≠ 0) (k : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1)) =
      (p + k * (p - 1)) / (p - 1) ^ 2 -
        (p + ((n : ℝ) + k) * (p - 1)) / ((p - 1) ^ 2 * p ^ n) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp0
    have hpn1 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp0
    push_cast
    field_simp [hp1, hpn, hpn1]
    ring

private lemma tendsto_nat_div_pow_atTop_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / p ^ n) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have heq : (fun n : ℕ ↦ (n : ℝ) / p ^ n) = fun n : ℕ ↦ (n : ℝ) ^ (1 : ℕ) * (p⁻¹) ^ n := by
    ext n
    rw [pow_one, div_eq_mul_inv, inv_pow]
  rw [heq]
  exact tendsto_pow_const_mul_const_pow_of_lt_one 1 (inv_nonneg.mpr hp0.le)
    (inv_lt_one_of_one_lt₀ hp)

/-- Exact infinite sum
`HasSum (fun j : ℕ ↦ (j + 1 + k) / p ^ (j + 1)) ((p + k * (p - 1)) / (p - 1) ^ 2)`
for `1 < p` and any `k : ℝ`. -/
theorem hasSum_arith_div_pow {p : ℝ} (hp : 1 < p) (k : ℝ) :
    HasSum (fun j : ℕ ↦ (((j : ℝ) + 1 + k) / p ^ (j + 1)))
      ((p + k * (p - 1)) / (p - 1) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [sum_range_arith_div_pow_eq hp.ne' (zero_lt_one.trans hp).ne' k]
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / p ^ n) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hp).le)
          (inv_lt_one_of_one_lt₀ hp)
    have hnat0 := tendsto_nat_div_pow_atTop_zero hp
    have hrem : Tendsto (fun n : ℕ ↦
        (p + ((n : ℝ) + k) * (p - 1)) / ((p - 1) ^ 2 * p ^ n)) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ ↦ (p + ((n : ℝ) + k) * (p - 1)) / ((p - 1) ^ 2 * p ^ n)) =
          fun n : ℕ ↦ ((p + k * (p - 1)) / (p - 1) ^ 2) * (1 / p ^ n) +
            ((1 : ℝ) / (p - 1)) * ((n : ℝ) / p ^ n) := by
        ext n
        have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
        have hpn : p ^ n ≠ 0 := pow_ne_zero n (zero_lt_one.trans hp).ne'
        field_simp [hp1, hpn]
        ring
      rw [hrew]
      simpa using (hpow0.const_mul ((p + k * (p - 1)) / (p - 1) ^ 2)).add
        (hnat0.const_mul (1 / (p - 1)))
    simpa using tendsto_const_nhds.sub hrem
  · have hp0 : 0 < p := zero_lt_one.trans hp
    have hgeom : Summable (fun j : ℕ ↦ (p⁻¹) ^ j) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp)
    have harith : Summable (fun j : ℕ ↦ (j : ℝ) ^ (1 : ℕ) * (p⁻¹) ^ j) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hp0.le)]
        exact inv_lt_one_of_one_lt₀ hp)
    have hdom : Summable (fun j : ℕ ↦ p⁻¹ * ((j : ℝ) ^ (1 : ℕ) * (p⁻¹) ^ j) +
        (|1 + k| * p⁻¹) * (p⁻¹) ^ j) :=
      (harith.mul_left p⁻¹).add (hgeom.mul_left (|1 + k| * p⁻¹))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hdom
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hp0 (j + 1))]
    have habs : |(j : ℝ) + 1 + k| ≤ (j : ℝ) + |1 + k| := by
      calc
        |(j : ℝ) + 1 + k| = |(j : ℝ) + (1 + k)| := by ring_nf
        _ ≤ |(j : ℝ)| + |1 + k| := abs_add_le _ _
        _ = (j : ℝ) + |1 + k| := by rw [abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      |(j : ℝ) + 1 + k| / p ^ (j + 1) ≤ ((j : ℝ) + |1 + k|) / p ^ (j + 1) :=
        div_le_div_of_nonneg_right habs (pow_pos hp0 (j + 1)).le
      _ = p⁻¹ * ((j : ℝ) ^ (1 : ℕ) * (p⁻¹) ^ j) + (|1 + k| * p⁻¹) * (p⁻¹) ^ j := by
        rw [pow_one, pow_succ, div_eq_mul_inv, mul_inv, inv_pow]
        ring

/-- For `1 < p` and any `k : ℝ`, `fun j : ℕ ↦ (j + 1 + k) / p ^ (j + 1)` is summable. -/
theorem summable_arith_div_pow {p : ℝ} (hp : 1 < p) (k : ℝ) :
    Summable (fun j : ℕ ↦ (((j : ℝ) + 1 + k) / p ^ (j + 1))) :=
  (hasSum_arith_div_pow hp k).summable

/-- Exact value of the infinite arithmetic-geometric series for `1 < p` and `k : ℝ`. -/
theorem tsum_arith_div_pow {p : ℝ} (hp : 1 < p) (k : ℝ) :
    (∑' j : ℕ, (((j : ℝ) + 1 + k) / p ^ (j + 1))) = (p + k * (p - 1)) / (p - 1) ^ 2 :=
  (hasSum_arith_div_pow hp k).tsum_eq

/-- For `1 < p` and `0 ≤ k`, every partial sum of `(j + 1 + k) / p ^ (j + 1)` is bounded above by
the infinite series sum. -/
theorem sum_range_arith_div_pow_le_tsum {p k : ℝ} (hp : 1 < p) (hk : 0 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1)) ≤
      ∑' j : ℕ, (((j : ℝ) + 1 + k) / p ^ (j + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  exact (summable_arith_div_pow hp k).sum_le_tsum (Finset.range n) fun j _ ↦
    div_nonneg (by positivity) (pow_pos hp0 (j + 1)).le

/-- Elementary rational upper bound on the finite arithmetic-geometric sum for `1 < p` and
`0 ≤ k`. -/
theorem sum_range_arith_div_pow_le {p k : ℝ} (hp : 1 < p) (hk : 0 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1)) ≤
      (p + k * (p - 1)) / (p - 1) ^ 2 :=
  (sum_range_arith_div_pow_le_tsum hp hk n).trans_eq (tsum_arith_div_pow hp k)

/-! ### Double-exponential power-recurrence lower bound and Kato–Zhou–Takamura blow-up -/

private lemma sum_range_one_div_pow_succ_eq {p : ℝ} (hp : p ≠ 1) (hp0 : p ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / p ^ (j + 1)) = (1 - 1 / p ^ n) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hpn : p ^ n ≠ 0 := pow_ne_zero n hp0
    have hpn1 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp0
    field_simp [hp1, hpn, hpn1]
    ring

private lemma pos_of_power_recurrence {M : ℕ → ℝ} {p C₀ k : ℝ} (hp0 : 0 < p) (hC₀ : 0 < C₀)
    (hM0 : 0 < M 0)
    (hrec : ∀ n : ℕ, C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p ≤ M (n + 1)) :
    ∀ n : ℕ, 0 < M n
  | 0 => hM0
  | n + 1 =>
    lt_of_lt_of_le
      (mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hp0 _))
        (Real.rpow_pos_of_pos (pos_of_power_recurrence hp0 hC₀ hM0 hrec n) p))
      (hrec n)

private lemma log_div_pow_ge_of_power_recurrence {M : ℕ → ℝ} {p C₀ k : ℝ} (hp : 1 < p)
    (hC₀ : 0 < C₀) (hM0 : 0 < M 0)
    (hrec : ∀ n : ℕ, C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p ≤ M (n + 1)) (n : ℕ) :
    Real.log (M 0) + Real.log C₀ * (∑ j ∈ Finset.range n, (1 / p ^ (j + 1))) -
        2 * Real.log p * (∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1))) ≤
      Real.log (M n) / p ^ n := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hMpos : ∀ m, 0 < M m := pos_of_power_recurrence hp0 hC₀ hM0 hrec
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep_pos : 0 < C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p :=
      mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hp0 _)) (Real.rpow_pos_of_pos (hMpos n) p)
    have hlog_step : Real.log C₀ - 2 * ((n : ℝ) + 1 + k) * Real.log p + p * Real.log (M n) ≤
        Real.log (M (n + 1)) := by
      have h1 := Real.log_le_log hstep_pos (hrec n)
      rw [Real.log_mul (mul_pos hC₀ (Real.rpow_pos_of_pos hp0 _)).ne'
            (Real.rpow_pos_of_pos (hMpos n) p).ne',
          Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hp0 _).ne',
          Real.log_rpow hp0, Real.log_rpow (hMpos n)] at h1
      linarith
    have hdiv_step :
        Real.log C₀ / p ^ (n + 1) - 2 * Real.log p * (((n : ℝ) + 1 + k) / p ^ (n + 1)) +
            Real.log (M n) / p ^ n ≤
          Real.log (M (n + 1)) / p ^ (n + 1) := by
      have hpn1 : 0 < p ^ (n + 1) := pow_pos hp0 (n + 1)
      rw [le_div_iff₀ hpn1]
      have hid : (Real.log C₀ / p ^ (n + 1) -
            2 * Real.log p * (((n : ℝ) + 1 + k) / p ^ (n + 1)) +
            Real.log (M n) / p ^ n) * p ^ (n + 1) =
          Real.log C₀ - 2 * ((n : ℝ) + 1 + k) * Real.log p + p * Real.log (M n) := by
        have hpn : p ^ n ≠ 0 := (pow_pos hp0 n).ne'
        rw [pow_succ]
        field_simp [hpn, hp0.ne']
      linarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, mul_one_div]
    linarith

/-- Double-exponential lower bound for any sequence `M : ℕ → ℝ` with `0 < M 0` satisfying
`C₀ * p ^ (-(2 * (n + 1 + k))) * (M n) ^ p ≤ M (n + 1)` (`1 < p`, `0 < C₀`, `0 ≤ k`). -/
theorem exp_mul_rpow_le_of_power_recurrence {M : ℕ → ℝ} {p C₀ k : ℝ} (hp : 1 < p)
    (hC₀ : 0 < C₀) (hk : 0 ≤ k) (hM0 : 0 < M 0)
    (hrec : ∀ n : ℕ, C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p ≤ M (n + 1)) (n : ℕ) :
    C₀ ^ (-1 / (p - 1)) *
        Real.exp ((p ^ n / (p - 1)) *
          (Real.log (C₀ * (M 0) ^ (p - 1)) -
            2 * (p + k * (p - 1)) / (p - 1) * Real.log p)) ≤
      M n := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hMpos : 0 < M n := pos_of_power_recurrence hp0 hC₀ hM0 hrec n
  have htel := log_div_pow_ge_of_power_recurrence hp hC₀ hM0 hrec n
  rw [sum_range_one_div_pow_succ_eq hp.ne' hp0.ne' n] at htel
  have hsum_ub :
      2 * Real.log p * (∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1))) ≤
        2 * Real.log p * ((p + k * (p - 1)) / (p - 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (sum_range_arith_div_pow_le hp hk n) (by positivity)
  have hlog_prod : Real.log (C₀ * (M 0) ^ (p - 1)) = Real.log C₀ + (p - 1) * Real.log (M 0) := by
    rw [Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hM0 _).ne', Real.log_rpow hM0]
  have hpn_pos : 0 < p ^ n := pow_pos hp0 n
  have hlog_ge :
      -(Real.log C₀ / (p - 1)) +
          (p ^ n / (p - 1)) *
            (Real.log (C₀ * (M 0) ^ (p - 1)) -
              2 * (p + k * (p - 1)) / (p - 1) * Real.log p) ≤
        Real.log (M n) := by
    have hdiv_ge :
        -(Real.log C₀ / ((p - 1) * p ^ n)) +
            (1 / (p - 1)) *
              (Real.log (C₀ * (M 0) ^ (p - 1)) -
                2 * (p + k * (p - 1)) / (p - 1) * Real.log p) ≤
          Real.log (M n) / p ^ n := by
      have hid :
          Real.log (M 0) + Real.log C₀ * ((1 - 1 / p ^ n) / (p - 1)) -
              2 * Real.log p * ((p + k * (p - 1)) / (p - 1) ^ 2) =
            -(Real.log C₀ / ((p - 1) * p ^ n)) +
              (1 / (p - 1)) *
                (Real.log (C₀ * (M 0) ^ (p - 1)) -
                  2 * (p + k * (p - 1)) / (p - 1) * Real.log p) := by
        rw [hlog_prod]
        field_simp [hp1.ne', hpn_pos.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge hpn_pos.le
    rw [div_mul_cancel₀ _ hpn_pos.ne'] at hmul
    have hid2 :
        (-(Real.log C₀ / ((p - 1) * p ^ n)) +
              (1 / (p - 1)) *
                (Real.log (C₀ * (M 0) ^ (p - 1)) -
                  2 * (p + k * (p - 1)) / (p - 1) * Real.log p)) *
            p ^ n =
          -(Real.log C₀ / (p - 1)) +
            (p ^ n / (p - 1)) *
              (Real.log (C₀ * (M 0) ^ (p - 1)) -
                2 * (p + k * (p - 1)) / (p - 1) * Real.log p) := by
      field_simp [hp1.ne', hpn_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log hMpos, Real.exp_add] at hexp
  have hC₀_rpow : Real.exp (-(Real.log C₀ / (p - 1))) = C₀ ^ (-1 / (p - 1)) := by
    rw [Real.rpow_def_of_pos hC₀]
    congr 1
    ring
  rwa [hC₀_rpow] at hexp

/-- Super-threshold divergence: if `M : ℕ → ℝ` satisfies the power recurrence with `0 < M 0` and
`Real.exp (2 * (p + k * (p - 1)) / (p - 1) * Real.log p) < C₀ * (M 0) ^ (p - 1)`, then
`M n → +∞` as `n → ∞`. -/
theorem tendsto_atTop_of_power_recurrence {M : ℕ → ℝ} {p C₀ k : ℝ} (hp : 1 < p) (hC₀ : 0 < C₀)
    (hk : 0 ≤ k) (hM0 : 0 < M 0)
    (hrec : ∀ n : ℕ, C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p ≤ M (n + 1))
    (hlarge : Real.exp (2 * (p + k * (p - 1)) / (p - 1) * Real.log p) < C₀ * (M 0) ^ (p - 1)) :
    Tendsto M atTop atTop := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hprod_pos : 0 < C₀ * (M 0) ^ (p - 1) := mul_pos hC₀ (Real.rpow_pos_of_pos hM0 _)
  set δ : ℝ :=
    Real.log (C₀ * (M 0) ^ (p - 1)) - 2 * (p + k * (p - 1)) / (p - 1) * Real.log p
  have hδ : 0 < δ := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hlarge
    rw [Real.log_exp] at hlog
    linarith
  have hpow_top : Tendsto (fun n : ℕ ↦ (p ^ n / (p - 1)) * δ) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_div_const hp1).atTop_mul_const hδ
  have hexp_top :
      Tendsto (fun n : ℕ ↦ C₀ ^ (-1 / (p - 1)) * Real.exp ((p ^ n / (p - 1)) * δ))
        atTop atTop :=
    (Real.tendsto_exp_atTop.comp hpow_top).const_mul_atTop' (Real.rpow_pos_of_pos hC₀ _)
  exact tendsto_atTop_mono (exp_mul_rpow_le_of_power_recurrence hp hC₀ hk hM0 hrec) hexp_top

/-- Sharpness of the threshold in `Real.tendsto_atTop_of_power_recurrence`: whenever `1 < p`,
`0 < C₀`, `0 < M₀`, and
`C₀ * M₀ ^ (p - 1) < Real.exp (2 * (p + k * (p - 1)) / (p - 1) * Real.log p)`, the exact
power-recurrence sequence `M 0 = M₀`, `M (n + 1) = C₀ * p ^ (-(2 * (n + 1 + k))) * (M n) ^ p`
satisfies `M n → 0` as `n → ∞` and admits a finite global upper bound `u`. -/
theorem exists_upperBound_of_power_recurrence_lt {p C₀ k M₀ : ℝ} (hp : 1 < p) (hC₀ : 0 < C₀)
    (hM₀ : 0 < M₀)
    (hsmall : C₀ * M₀ ^ (p - 1) < Real.exp (2 * (p + k * (p - 1)) / (p - 1) * Real.log p)) :
    ∃ (M : ℕ → ℝ) (u : ℝ),
      M 0 = M₀ ∧
      (∀ n : ℕ, M (n + 1) = C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p) ∧
      Tendsto M atTop (𝓝 0) ∧
      ∀ n : ℕ, M n ≤ u := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let M : ℕ → ℝ := fun n ↦
    Nat.rec M₀ (fun m prev ↦ C₀ * p ^ (-(2 * ((m : ℝ) + 1 + k))) * prev ^ p) n
  have hM_zero : M 0 = M₀ := rfl
  have hM_succ : ∀ n : ℕ, M (n + 1) = C₀ * p ^ (-(2 * ((n : ℝ) + 1 + k))) * (M n) ^ p :=
    fun _ ↦ rfl
  have hM_pos : ∀ n : ℕ, 0 < M n :=
    pos_of_power_recurrence hp0 hC₀ hM₀ (fun n ↦ (hM_succ n).symm.le)
  have hlog_eq : ∀ n : ℕ,
      Real.log (M n) / p ^ n =
        Real.log M₀ + Real.log C₀ * (∑ j ∈ Finset.range n, (1 / p ^ (j + 1))) -
          2 * Real.log p * (∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1))) := by
    intro n
    induction n with
    | zero => simp [hM_zero]
    | succ n ih =>
      have hlog_step :
          Real.log (M (n + 1)) =
            Real.log C₀ - 2 * ((n : ℝ) + 1 + k) * Real.log p + p * Real.log (M n) := by
        rw [hM_succ n,
            Real.log_mul (mul_pos hC₀ (Real.rpow_pos_of_pos hp0 _)).ne'
              (Real.rpow_pos_of_pos (hM_pos n) p).ne',
            Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hp0 _).ne',
            Real.log_rpow hp0, Real.log_rpow (hM_pos n)]
        ring
      have hpn : p ^ n ≠ 0 := (pow_pos hp0 n).ne'
      calc
        Real.log (M (n + 1)) / p ^ (n + 1)
            = Real.log (M n) / p ^ n + Real.log C₀ * (1 / p ^ (n + 1)) -
                2 * Real.log p * (((n : ℝ) + 1 + k) / p ^ (n + 1)) := by
              rw [hlog_step, pow_succ]
              field_simp [hpn, hp0.ne']
              ring
        _ = Real.log M₀ + Real.log C₀ * (∑ j ∈ Finset.range (n + 1), (1 / p ^ (j + 1))) -
              2 * Real.log p *
                (∑ j ∈ Finset.range (n + 1), (((j : ℝ) + 1 + k) / p ^ (j + 1))) := by
              rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
              ring
  set δ : ℝ := Real.log (C₀ * M₀ ^ (p - 1)) - 2 * (p + k * (p - 1)) / (p - 1) * Real.log p
  have hδ_neg : δ < 0 := by
    have hprod_pos : 0 < C₀ * M₀ ^ (p - 1) := mul_pos hC₀ (Real.rpow_pos_of_pos hM₀ _)
    have hlog := Real.log_lt_log hprod_pos hsmall
    rw [Real.log_exp] at hlog
    linarith
  have hquot_lim : Tendsto (fun n : ℕ ↦ Real.log (M n) / p ^ n) atTop (𝓝 (δ / (p - 1))) := by
    have h1 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 / p ^ (j + 1)))
        atTop (𝓝 (1 / (p - 1))) := by
      simp_rw [sum_range_one_div_pow_succ_eq hp.ne' hp0.ne']
      have hpow0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / p ^ n) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0.le) (inv_lt_one_of_one_lt₀ hp)
      have hsub : Tendsto (fun n : ℕ ↦ (1 - 1 / p ^ n) / (p - 1)) atTop (𝓝 ((1 - 0) / (p - 1))) :=
        (tendsto_const_nhds.sub hpow0).div_const (p - 1)
      simpa using hsub
    have h2 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (((j : ℝ) + 1 + k) / p ^ (j + 1)))
        atTop (𝓝 ((p + k * (p - 1)) / (p - 1) ^ 2)) :=
      (hasSum_arith_div_pow hp k).tendsto_sum_nat
    have hlim_eq :
        Real.log M₀ + Real.log C₀ * (1 / (p - 1)) -
            2 * Real.log p * ((p + k * (p - 1)) / (p - 1) ^ 2) =
          δ / (p - 1) := by
      have hlog_prod : Real.log (C₀ * M₀ ^ (p - 1)) = Real.log C₀ + (p - 1) * Real.log M₀ := by
        rw [Real.log_mul hC₀.ne' (Real.rpow_pos_of_pos hM₀ _).ne', Real.log_rpow hM₀]
      simp only [δ, hlog_prod]
      field_simp [hp1.ne']
      ring
    rw [← hlim_eq]
    simpa [hlog_eq] using
      (tendsto_const_nhds.add (h1.const_mul (Real.log C₀))).sub (h2.const_mul (2 * Real.log p))
  have hlog_bot : Tendsto (fun n : ℕ ↦ Real.log (M n)) atTop atBot := by
    have hhalf_neg : δ / (2 * (p - 1)) < 0 := div_neg_of_neg_of_pos hδ_neg (by positivity)
    have hlt : δ / (p - 1) < δ / (2 * (p - 1)) := by
      have : 2 * (δ / (2 * (p - 1))) = δ / (p - 1) := by field_simp [hp1.ne']
      linarith
    have hev := hquot_lim.eventually (gt_mem_nhds hlt)
    have hdom : Tendsto (fun n : ℕ ↦ (δ / (2 * (p - 1))) * p ^ n) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hhalf_neg (tendsto_pow_atTop_atTop_of_one_lt hp)
    refine tendsto_atBot_mono' atTop ?_ hdom
    filter_upwards [hev] with n hn
    have hpn_pos : 0 < p ^ n := pow_pos hp0 n
    exact (div_lt_iff₀ hpn_pos).mp hn |>.le
  have hM_tendsto : Tendsto M atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (M n))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlog_bot
    exact hexp0.congr fun n ↦ Real.exp_log (hM_pos n)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hM_tendsto.eventually (gt_mem_nhds zero_lt_one))
  let S : Finset ℝ := (Finset.range (N + 1)).image M
  have hS_ne : S.Nonempty := ⟨M 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  refine ⟨M, max 1 (S.max' hS_ne), hM_zero, hM_succ, hM_tendsto, fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_max' S (M n)
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)).trans (le_max_right _ _)
  · exact (hN n (by omega)).le.trans (le_max_left _ _)

/-- Unified Kato–Zhou–Takamura superlinear blow-up contradiction theorem for `b₀ ∈ {0, 1}` in
relational iteration form. -/
theorem false_of_superlinear_geomAffineSeq_bound {P : ℝ → ℝ → ℝ → Prop}
    {p b₀ C₁ M₀ A B u : ℝ} (hp : 1 < p) (hb₀ : b₀ = 0 ∨ b₀ = 1) (hC₁ : 0 < C₁)
    (hM₀ : 0 < M₀) (hA : 0 < A) (hB : 0 < B) (hbase : P 0 b₀ M₀)
    (hstep : ∀ a b m : ℝ, 0 ≤ a → 0 ≤ b → 0 < m → P a b m →
      P (p * a + 1) (p * b + 1) (C₁ * m ^ p / ((p * a + 1) * (p * b + 1))))
    (hub : ∀ a b m : ℝ, P a b m → m * A ^ a * B ^ b ≤ u)
    (hlarge :
      Real.exp (2 * (p + (b₀ / 2) * (p - 1)) / (p - 1) * Real.log p) <
        ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ (1 + b₀ * (p - 1))) :
    False := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb₀_nonneg : 0 ≤ b₀ := by rcases hb₀ with rfl | rfl <;> norm_num
  let mSeq : ℕ → ℝ := fun n ↦
    Nat.rec M₀
      (fun j prev ↦
        C₁ * prev ^ p / ((p * geomAffineSeq p 0 j + 1) * (p * geomAffineSeq p b₀ j + 1))) n
  have hm_zero : mSeq 0 = M₀ := rfl
  have hm_succ : ∀ j : ℕ, mSeq (j + 1) =
      C₁ * (mSeq j) ^ p / ((p * geomAffineSeq p 0 j + 1) * (p * geomAffineSeq p b₀ j + 1)) :=
    fun _ ↦ rfl
  have hm_pos : ∀ n : ℕ, 0 < mSeq n := by
    intro n
    induction n with
    | zero => exact hM₀
    | succ n ih =>
      exact div_pos (mul_pos hC₁ (Real.rpow_pos_of_pos ih p))
        (mul_pos (geomAffineSeq_succ_pos hp0.le le_rfl n)
          (geomAffineSeq_succ_pos hp0.le hb₀_nonneg n))
  have hP_seq : ∀ n : ℕ, P (geomAffineSeq p 0 n) (geomAffineSeq p b₀ n) (mSeq n) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      exact hstep _ _ _ (geomAffineSeq_nonneg hp0.le le_rfl n)
        (geomAffineSeq_nonneg hp0.le hb₀_nonneg n) (hm_pos n) ih
  let M : ℕ → ℝ := fun n ↦
    mSeq n * A ^ geomAffineSeq p 0 n * B ^ geomAffineSeq p b₀ n
  have hM0_pos : 0 < M 0 :=
    mul_pos (mul_pos hM₀ (Real.rpow_pos_of_pos hA _)) (Real.rpow_pos_of_pos hB _)
  set C₀ : ℝ := (p - 1) ^ 2 * C₁ * A * B
  have hC₀_pos : 0 < C₀ :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hp)) hC₁) hA) hB
  have hM_rec : ∀ n : ℕ, C₀ * p ^ (-(2 * ((n : ℝ) + 1 + b₀ / 2))) * (M n) ^ p ≤ M (n + 1) := by
    intro n
    set a := geomAffineSeq p 0 n
    set b := geomAffineSeq p b₀ n
    have hden_pos : 0 < (p * a + 1) * (p * b + 1) :=
      mul_pos (geomAffineSeq_succ_pos hp0.le le_rfl n)
        (geomAffineSeq_succ_pos hp0.le hb₀_nonneg n)
    have hden_ub := geomAffineSeq_mul_succ_le_rpow_half hp hb₀ n
    have hinv_ge :
        (p - 1) ^ 2 * p ^ (-(2 * ((n : ℝ) + 1 + b₀ / 2))) ≤
          ((p * a + 1) * (p * b + 1))⁻¹ := by
      have h1 := inv_anti₀ hden_pos hden_ub
      rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hp0.le] at h1
      exact h1
    have hMn_rpow :
        (M n) ^ p = (mSeq n) ^ p * A ^ (p * a) * B ^ (p * b) := by
      dsimp only [M]
      rw [Real.mul_rpow (mul_pos (hm_pos n) (Real.rpow_pos_of_pos hA a)).le
            (Real.rpow_pos_of_pos hB b).le,
          Real.mul_rpow (hm_pos n).le (Real.rpow_pos_of_pos hA a).le,
          ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le, mul_comm a p, mul_comm b p]
    have hMn_succ :
        M (n + 1) = ((p * a + 1) * (p * b + 1))⁻¹ * (C₁ * A * B * (M n) ^ p) := by
      dsimp only [M]
      rw [hm_succ n, geomAffineSeq_succ, geomAffineSeq_succ, Real.rpow_add hA, Real.rpow_one,
          Real.rpow_add hB, Real.rpow_one, hMn_rpow]
      ring
    rw [hMn_succ]
    have hfac_nonneg : 0 ≤ C₁ * A * B * (M n) ^ p := by
      have hMn_pos : 0 < M n :=
        mul_pos (mul_pos (hm_pos n) (Real.rpow_pos_of_pos hA a)) (Real.rpow_pos_of_pos hB b)
      exact mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hA.le) hB.le)
        (Real.rpow_pos_of_pos hMn_pos p).le
    calc
      C₀ * p ^ (-(2 * ((n : ℝ) + 1 + b₀ / 2))) * (M n) ^ p
          = ((p - 1) ^ 2 * p ^ (-(2 * ((n : ℝ) + 1 + b₀ / 2)))) *
              (C₁ * A * B * (M n) ^ p) := by
            dsimp only [C₀]
            ring
      _ ≤ ((p * a + 1) * (p * b + 1))⁻¹ * (C₁ * A * B * (M n) ^ p) :=
        mul_le_mul_of_nonneg_right hinv_ge hfac_nonneg
  have hC₀_M0 :
      C₀ * (M 0) ^ (p - 1) = ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ (1 + b₀ * (p - 1)) := by
    dsimp only [C₀, M]
    rw [hm_zero, geomAffineSeq_zero, geomAffineSeq_zero, Real.rpow_zero, mul_one,
        Real.mul_rpow hM₀.le (Real.rpow_pos_of_pos hB b₀).le, ← Real.rpow_mul hB.le,
        Real.rpow_add hB, Real.rpow_one]
    ring
  have htend := tendsto_atTop_of_power_recurrence hp hC₀_pos (by positivity) hM0_pos hM_rec
    (by rwa [hC₀_M0])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop u)
  exact (hN N le_rfl).not_ge (hub _ _ _ (hP_seq N))

/-- Kato–Zhou–Takamura superlinear blow-up contradiction (`b₀ = 0`): if `M₀ ≤ u`, every bound
`m * D ^ a ≤ u` (`0 ≤ a`, `0 < m`) propagates to
`(C₁ * m ^ p / (p * a + 1) ^ 2) * D ^ (p * a + 1) ≤ u`, and
`Real.exp (2 * p / (p - 1) * Real.log p) < ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D`, then `False`. -/
theorem false_of_superlinear_geomAffineSeq_zero {p C₁ M₀ D u : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁)
    (hM₀ : 0 < M₀) (hD : 0 < D) (hbase : M₀ ≤ u)
    (hstep : ∀ a m : ℝ, 0 ≤ a → 0 < m → m * D ^ a ≤ u →
      (C₁ * m ^ p / (p * a + 1) ^ 2) * D ^ (p * a + 1) ≤ u)
    (hlarge : Real.exp (2 * p / (p - 1) * Real.log p) < ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D) :
    False := by
  refine false_of_superlinear_geomAffineSeq_bound
    (P := fun a b m ↦ a = b ∧ m * D ^ a ≤ u) (u := u)
    hp (Or.inl rfl) hC₁ hM₀ hD zero_lt_one ?_ ?_ ?_ ?_
  · exact ⟨rfl, by simpa using hbase⟩
  · rintro a _ m ha _ hm ⟨rfl, hP⟩
    exact ⟨rfl, by simpa [sq] using hstep a m ha hm hP⟩
  · rintro a _ m ⟨_, hP⟩
    simpa using hP
  · simpa using hlarge

/-- Kato–Zhou–Takamura superlinear blow-up contradiction (`b₀ = 1`): if `M₀ * B ≤ u`, every bound
`m * A ^ a * B ^ b ≤ u` (`0 ≤ a`, `0 ≤ b`, `0 < m`) propagates to
`(C₁ * m ^ p / ((p * a + 1) * (p * b + 1))) * A ^ (p * a + 1) * B ^ (p * b + 1) ≤ u`, and
`Real.exp (2 * (2 * p - 1) / (p - 1) * Real.log p) < ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ p`,
then `False`. -/
theorem false_of_superlinear_geomAffineSeq_one {p C₁ M₀ A B u : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁)
    (hM₀ : 0 < M₀) (hA : 0 < A) (hB : 0 < B) (hbase : M₀ * B ≤ u)
    (hstep : ∀ a b m : ℝ, 0 ≤ a → 0 ≤ b → 0 < m → m * A ^ a * B ^ b ≤ u →
      (C₁ * m ^ p / ((p * a + 1) * (p * b + 1))) * A ^ (p * a + 1) * B ^ (p * b + 1) ≤ u)
    (hlarge :
      Real.exp (2 * (2 * p - 1) / (p - 1) * Real.log p) <
        ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ p) :
    False := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp_le :
      Real.exp (2 * (p + (1 / 2 : ℝ) * (p - 1)) / (p - 1) * Real.log p) ≤
        Real.exp (2 * (2 * p - 1) / (p - 1) * Real.log p) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.log_pos hp).le)
    exact div_le_div_of_nonneg_right (by linarith) hp1.le
  refine false_of_superlinear_geomAffineSeq_bound (P := fun a b m ↦ m * A ^ a * B ^ b ≤ u)
    hp (Or.inr rfl) hC₁ hM₀ hA hB ?_ hstep (fun _ _ _ h ↦ h) ?_
  · simpa using hbase
  · have hB_eq : B ^ (1 + 1 * (p - 1)) = B ^ p := by
      congr 1
      ring
    rw [hB_eq]
    exact hexp_le.trans_lt hlarge

private lemma sub_one_sq_lt_exp_two_mul_div {p : ℝ} (hp : 1 < p) :
    (p - 1) ^ 2 < Real.exp (2 * p / (p - 1) * Real.log p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsq : (p - 1) ^ 2 < p ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact sq_lt_sq' (by linarith) (by linarith)
  have hexp_eq : Real.exp (2 * p / (p - 1) * Real.log p) = p ^ (2 * p / (p - 1)) := by
    rw [Real.rpow_def_of_pos hp0, mul_comm]
  rw [hexp_eq]
  have hgt2 : (2 : ℝ) < 2 * p / (p - 1) := by
    rw [lt_div_iff₀ hp1]
    linarith
  exact hsq.trans (Real.rpow_lt_rpow_of_exponent_lt hp hgt2)

/-- Small-data non-vacuity and necessity of the large-data condition in
`Real.false_of_superlinear_geomAffineSeq_zero`: when `C₁ * D * M₀ ^ (p - 1) ≤ 1`, choosing
`u = M₀` satisfies both `M₀ ≤ u` and the recurrence implication while violating the super-threshold
inequality. -/
theorem exists_bound_of_superlinear_geomAffineSeq_zero_small {p C₁ M₀ D : ℝ} (hp : 1 < p)
    (hC₁ : 0 < C₁) (hM₀ : 0 < M₀) (hD : 0 < D) (hsmall : C₁ * D * M₀ ^ (p - 1) ≤ 1) :
    ∃ u : ℝ,
      M₀ ≤ u ∧
      (∀ a m : ℝ, 0 ≤ a → 0 < m → m * D ^ a ≤ u →
        (C₁ * m ^ p / (p * a + 1) ^ 2) * D ^ (p * a + 1) ≤ u) ∧
      ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D <
        Real.exp (2 * p / (p - 1) * Real.log p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨M₀, le_rfl, ?_, ?_⟩
  · intro a m ha hm hle
    have hden_ge : 1 ≤ (p * a + 1) ^ 2 := by nlinarith [mul_nonneg hp0.le ha]
    have hrpow_le : (m * D ^ a) ^ p ≤ M₀ ^ p :=
      Real.rpow_le_rpow (mul_pos hm (Real.rpow_pos_of_pos hD a)).le hle hp0.le
    have hnum_eq :
        C₁ * m ^ p * D ^ (p * a + 1) = C₁ * D * (m * D ^ a) ^ p := by
      rw [Real.rpow_add hD, Real.rpow_one,
          Real.mul_rpow hm.le (Real.rpow_pos_of_pos hD a).le, ← Real.rpow_mul hD.le,
          mul_comm a p]
      ring
    have hM₀_p : M₀ ^ p = M₀ ^ (p - 1) * M₀ := by
      rw [← Real.rpow_add_one hM₀.ne']
      congr 1
      ring
    calc
      (C₁ * m ^ p / (p * a + 1) ^ 2) * D ^ (p * a + 1)
          = (C₁ * m ^ p * D ^ (p * a + 1)) / (p * a + 1) ^ 2 := by ring
      _ ≤ C₁ * m ^ p * D ^ (p * a + 1) :=
        div_le_self (by positivity) hden_ge
      _ = C₁ * D * (m * D ^ a) ^ p := hnum_eq
      _ ≤ C₁ * D * M₀ ^ p := mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC₁ hD).le
      _ = (C₁ * D * M₀ ^ (p - 1)) * M₀ := by rw [hM₀_p]; ring
      _ ≤ 1 * M₀ := mul_le_mul_of_nonneg_right hsmall hM₀.le
      _ = M₀ := one_mul M₀
  · have hle : ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D ≤ (p - 1) ^ 2 := by
      calc
        ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * D
            = (p - 1) ^ 2 * (C₁ * D * M₀ ^ (p - 1)) := by ring
        _ ≤ (p - 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
        _ = (p - 1) ^ 2 := mul_one _
    exact hle.trans_lt (sub_one_sq_lt_exp_two_mul_div hp)

/-- Small-data non-vacuity and necessity of the large-data condition in
`Real.false_of_superlinear_geomAffineSeq_one`: when `C₁ * A * B ^ p * M₀ ^ (p - 1) ≤ 1`, choosing
`u = M₀ * B` satisfies both `M₀ * B ≤ u` and the two-base recurrence implication while violating
the super-threshold inequality. -/
theorem exists_bound_of_superlinear_geomAffineSeq_one_small {p C₁ M₀ A B : ℝ} (hp : 1 < p)
    (hC₁ : 0 < C₁) (hM₀ : 0 < M₀) (hA : 0 < A) (hB : 0 < B)
    (hsmall : C₁ * A * B ^ p * M₀ ^ (p - 1) ≤ 1) :
    ∃ u : ℝ,
      M₀ * B ≤ u ∧
      (∀ a b m : ℝ, 0 ≤ a → 0 ≤ b → 0 < m → m * A ^ a * B ^ b ≤ u →
        (C₁ * m ^ p / ((p * a + 1) * (p * b + 1))) * A ^ (p * a + 1) * B ^ (p * b + 1) ≤ u) ∧
      ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ p <
        Real.exp (2 * (2 * p - 1) / (p - 1) * Real.log p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨M₀ * B, le_rfl, ?_, ?_⟩
  · intro a b m ha hb hm hle
    have hden_ge : 1 ≤ (p * a + 1) * (p * b + 1) := by
      nlinarith [mul_nonneg hp0.le ha, mul_nonneg hp0.le hb]
    have hrpow_le : (m * A ^ a * B ^ b) ^ p ≤ (M₀ * B) ^ p :=
      Real.rpow_le_rpow
        (mul_pos (mul_pos hm (Real.rpow_pos_of_pos hA a)) (Real.rpow_pos_of_pos hB b)).le
        hle hp0.le
    have hnum_eq :
        C₁ * m ^ p * A ^ (p * a + 1) * B ^ (p * b + 1) =
          C₁ * A * B * (m * A ^ a * B ^ b) ^ p := by
      rw [Real.rpow_add hA, Real.rpow_one, Real.rpow_add hB, Real.rpow_one,
          Real.mul_rpow (mul_pos hm (Real.rpow_pos_of_pos hA a)).le
            (Real.rpow_pos_of_pos hB b).le,
          Real.mul_rpow hm.le (Real.rpow_pos_of_pos hA a).le,
          ← Real.rpow_mul hA.le, ← Real.rpow_mul hB.le, mul_comm a p, mul_comm b p]
      ring
    have hu_p : (M₀ * B) ^ p = M₀ ^ (p - 1) * B ^ (p - 1) * (M₀ * B) := by
      rw [Real.mul_rpow hM₀.le hB.le]
      have hM₀_p : M₀ ^ p = M₀ ^ (p - 1) * M₀ := by
        rw [← Real.rpow_add_one hM₀.ne']
        congr 1; ring
      have hB_p : B ^ p = B ^ (p - 1) * B := by
        rw [← Real.rpow_add_one hB.ne']
        congr 1; ring
      rw [hM₀_p, hB_p]
      ring
    have hB_p' : B * B ^ (p - 1) = B ^ p := by
      rw [mul_comm, ← Real.rpow_add_one hB.ne']
      congr 1; ring
    calc
      (C₁ * m ^ p / ((p * a + 1) * (p * b + 1))) * A ^ (p * a + 1) * B ^ (p * b + 1)
          = (C₁ * m ^ p * A ^ (p * a + 1) * B ^ (p * b + 1)) / ((p * a + 1) * (p * b + 1)) := by
            ring
      _ ≤ C₁ * m ^ p * A ^ (p * a + 1) * B ^ (p * b + 1) :=
        div_le_self (by positivity) hden_ge
      _ = C₁ * A * B * (m * A ^ a * B ^ b) ^ p := hnum_eq
      _ ≤ C₁ * A * B * (M₀ * B) ^ p :=
        mul_le_mul_of_nonneg_left hrpow_le (mul_pos (mul_pos hC₁ hA) hB).le
      _ = (C₁ * A * (B * B ^ (p - 1)) * M₀ ^ (p - 1)) * (M₀ * B) := by rw [hu_p]; ring
      _ = (C₁ * A * B ^ p * M₀ ^ (p - 1)) * (M₀ * B) := by rw [hB_p']
      _ ≤ 1 * (M₀ * B) := mul_le_mul_of_nonneg_right hsmall (mul_pos hM₀ hB).le
      _ = M₀ * B := one_mul _
  · have hle : ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ p ≤ (p - 1) ^ 2 := by
      calc
        ((p - 1) ^ 2 * C₁) * M₀ ^ (p - 1) * A * B ^ p
            = (p - 1) ^ 2 * (C₁ * A * B ^ p * M₀ ^ (p - 1)) := by ring
        _ ≤ (p - 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
        _ = (p - 1) ^ 2 := mul_one _
    have hexp_le :
        Real.exp (2 * p / (p - 1) * Real.log p) ≤
          Real.exp (2 * (2 * p - 1) / (p - 1) * Real.log p) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Real.log_pos hp).le)
      exact div_le_div_of_nonneg_right (by linarith) hp1.le
    exact (hle.trans_lt (sub_one_sq_lt_exp_two_mul_div hp)).trans_le hexp_le

end Real
