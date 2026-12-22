/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticSequenceSpace
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Circle

/-!
# Shift, Rotation, Difference Quotient, and Multiplication Operators on `AnalyticEllpSpace`

This module defines the fundamental bounded linear operators and isometries on the analytic
sequence space $\ell^p_A$ (`Complex.AnalyticEllpSpace p` for `p : ℝ≥0∞`), building on
`PaperLib.Analysis.Complex.AnalyticSequenceSpace`.

## Main declarations

* `Complex.AnalyticEllpSpace.forwardShift`, `Complex.AnalyticEllpSpace.forwardShiftPow`:
  the forward shift isometry `(S f)(z) = z * f z` and its `k`-th iterates `(S^k f)(z) = z^k * f z`.
* `Complex.AnalyticEllpSpace.backwardShift`:
  the backward shift contraction `(S^* f)(z) = (f z - f 0) / z` (extended by `f' 0` at `z = 0`).
* `Complex.AnalyticEllpSpace.rotationIso`:
  the isometric circle rotation `f ↦ (z ↦ f (u * z))` for `u : Circle`.
* `Complex.AnalyticEllpSpace.diffQuotCLM`:
  the bounded difference quotient operator `f ↦ (z ↦ (f z - f w) / (z - w))` at
  `w ∈ Metric.ball (0 : ℂ) 1`, together with `(S - w I)(Q_w f) = f - f w • 1`.
* `Complex.AnalyticEllpSpace.mulOfEllOne`, `Complex.AnalyticEllpSpace.mulOfEllOneCLM`:
  the continuous bilinear Cauchy-product multiplication by $\ell^1_A$ on $\ell^p_A$.

## References

* Raymond Cheng, Christopher Felder, *On the geometry of the multiplier space of $\ell_A^p$*,
  arXiv:2111.02558 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

namespace AnalyticEllpSpace

private lemma toReal_pos_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

private lemma summable_norm_mul_pow_of_memℓp {p : ℝ≥0∞} {a : ℕ → ℂ} (ha : Memℓp a p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖a n * z ^ n‖) := by
  obtain ⟨C, hC⟩ := (ha.of_exponent_ge le_top).bddAbove
  have hgeom : Summable (fun n : ℕ ↦ C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) (pow_nonneg (norm_nonneg z) n)

private lemma summable_mul_pow_of_memℓp {p : ℝ≥0∞} {a : ℕ → ℂ} (ha : Memℓp a p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ a n * z ^ n) :=
  (summable_norm_mul_pow_of_memℓp ha hz).of_norm

/-! ### Section 1: Shifts and Circle Rotations -/

section ShiftsAndRotations

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memℓp_shiftPow_coeff (k : ℕ) (f : AnalyticEllpSpace p) :
    Memℓp (fun n : ℕ ↦ if k ≤ n then f.coeff (n - k) else 0) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact norm_coeff_le f (n - k)
    · rw [norm_zero]; exact norm_nonneg f
  · have hp_pos : 0 < p.toReal := toReal_pos_of_ne_top hp_top
    refine memℓp_gen ((summable_nat_add_iff k).mp ?_)
    have heq : (fun n : ℕ ↦ ‖if k ≤ n + k then f.coeff (n + k - k) else 0‖ ^ p.toReal) =
        fun n : ℕ ↦ ‖(toLp f) n‖ ^ p.toReal := by ext n; simp
    rw [heq]; exact (lp.memℓp (toLp f)).summable hp_pos

private lemma norm_shiftPow_coeff (k : ℕ) (f : AnalyticEllpSpace p) :
    ‖(⟨fun n : ℕ ↦ if k ≤ n then f.coeff (n - k) else 0,
      memℓp_shiftPow_coeff k f⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ = ‖f‖ := by
  let x : lp (fun _ : ℕ ↦ ℂ) p :=
    ⟨fun n : ℕ ↦ if k ≤ n then f.coeff (n - k) else 0, memℓp_shiftPow_coeff k f⟩
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [lp.norm_eq_ciSup, norm_eq_ciSup_coeff]
    refine le_antisymm (ciSup_le fun n ↦ ?_) (ciSup_le fun n ↦ ?_)
    · change ‖if k ≤ n then f.coeff (n - k) else 0‖ ≤ _
      split_ifs
      · exact le_ciSup f.memℓp_coeff.bddAbove (n - k)
      · rw [norm_zero]; exact (norm_nonneg _).trans (le_ciSup f.memℓp_coeff.bddAbove 0)
    · have hle : ‖f.coeff n‖ = ‖x (n + k)‖ := by simp [x]
      rw [hle]; exact le_ciSup (memℓp_shiftPow_coeff (p := ∞) k f).bddAbove (n + k)
  · have hp_pos : 0 < p.toReal := toReal_pos_of_ne_top hp_top
    refine Real.rpow_left_injOn hp_pos.ne' (lp.norm_nonneg' x) (norm_nonneg f) ?_
    dsimp only
    rw [lp.norm_rpow_eq_tsum hp_pos x, norm_rpow_eq_tsum hp_top f]
    have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ p.toReal) := (lp.memℓp x).summable hp_pos
    rw [← hx_sum.sum_add_tsum_nat_add k]
    have hzero : ∑ i ∈ Finset.range k, ‖x i‖ ^ p.toReal = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [x, not_le.mpr (Finset.mem_range.mp hi), Real.zero_rpow hp_pos.ne']
    rw [hzero, zero_add]
    exact tsum_congr fun n ↦ by simp [x]

private lemma toFun_eq_shiftPow (k : ℕ) (f : AnalyticEllpSpace p) (z : ℂ) :
    (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w ^ k * f w) z =
      (Metric.ball (0 : ℂ) 1).indicator
        (fun w ↦ ∑' n : ℕ, (if k ≤ n then f.coeff (n - k) else 0) * w ^ n) z := by
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [indicator_of_mem hz, indicator_of_mem hz]
    have hsum : Summable (fun n : ℕ ↦ (if k ≤ n then f.coeff (n - k) else 0) * z ^ n) :=
      summable_mul_pow_of_memℓp (memℓp_shiftPow_coeff k f) hz
    rw [← hsum.sum_add_tsum_nat_add k]
    have hfin : ∑ i ∈ Finset.range k, (if k ≤ i then f.coeff (i - k) else 0) * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
    rw [hfin, zero_add, f.apply_of_mem hz, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_left k n) h), Nat.add_sub_cancel, pow_add]
    ring
  · simp [indicator_of_notMem hz]

/-- Forward shift isometry `(S f)(z) = z * f z` on `AnalyticEllpSpace p`. -/
def forwardShift : AnalyticEllpSpace p →ₗᵢ[ℂ] AnalyticEllpSpace p where
  toFun f :=
    ⟨(Metric.ball (0 : ℂ) 1).indicator (fun z ↦ z * f z),
      fun n ↦ if 1 ≤ n then f.coeff (n - 1) else 0,
      memℓp_shiftPow_coeff 1 f,
      fun z ↦ by simpa only [pow_one] using toFun_eq_shiftPow 1 f z⟩
  map_add' f g := ext_coeff fun n ↦ by cases n <;> simp
  map_smul' c f := ext_coeff fun n ↦ by cases n <;> simp
  norm_map' f := by
    rw [norm_def]
    exact norm_shiftPow_coeff 1 f

@[simp, grind =] theorem coeff_forwardShift_zero (f : AnalyticEllpSpace p) :
    (forwardShift f).coeff 0 = 0 := by rfl

@[simp, grind =] theorem coeff_forwardShift_succ (f : AnalyticEllpSpace p) (n : ℕ) :
    (forwardShift f).coeff (n + 1) = f.coeff n := by rfl

theorem forwardShift_def (f : AnalyticEllpSpace p) (z : ℂ) :
    forwardShift f z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w * f w) z := by
  rw [(forwardShift f).coe_def z]
  have hc : (forwardShift f).coeff = fun n : ℕ ↦ if 1 ≤ n then f.coeff (n - 1) else 0 :=
    funext fun n ↦ by cases n <;> simp
  rw [hc]
  simpa only [pow_one] using (toFun_eq_shiftPow 1 f z).symm

@[simp, grind =] theorem forwardShift_apply_of_mem (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : forwardShift f z = z * f z := by
  rw [forwardShift_def, indicator_of_mem hz]

@[simp, grind =] theorem forwardShift_apply_of_notMem (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : forwardShift f z = 0 := by
  rw [forwardShift_def, indicator_of_notMem hz]

/-- `k`-th power of the forward shift isometry: `(S^k f)(z) = z ^ k * f z`. -/
def forwardShiftPow (k : ℕ) : AnalyticEllpSpace p →ₗᵢ[ℂ] AnalyticEllpSpace p where
  toFun f :=
    ⟨(Metric.ball (0 : ℂ) 1).indicator (fun z ↦ z ^ k * f z),
      fun n ↦ if k ≤ n then f.coeff (n - k) else 0,
      memℓp_shiftPow_coeff k f,
      fun z ↦ toFun_eq_shiftPow k f z⟩
  map_add' f g := ext_coeff fun n ↦ by by_cases hk : k ≤ n <;> simp [hk]
  map_smul' c f := ext_coeff fun n ↦ by by_cases hk : k ≤ n <;> simp [hk]
  norm_map' f := by
    rw [norm_def]
    exact norm_shiftPow_coeff k f

@[simp, grind =] theorem coeff_forwardShiftPow (k : ℕ) (f : AnalyticEllpSpace p) (n : ℕ) :
    (forwardShiftPow k f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by rfl

theorem forwardShiftPow_def (k : ℕ) (f : AnalyticEllpSpace p) (z : ℂ) :
    forwardShiftPow k f z = (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ w ^ k * f w) z := by
  rw [(forwardShiftPow k f).coe_def z]
  exact (toFun_eq_shiftPow k f z).symm

@[simp, grind =] theorem forwardShiftPow_apply_of_mem (k : ℕ) (f : AnalyticEllpSpace p)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : forwardShiftPow k f z = z ^ k * f z := by
  rw [forwardShiftPow_def, indicator_of_mem hz]

@[simp, grind =] theorem forwardShiftPow_apply_of_notMem (k : ℕ) (f : AnalyticEllpSpace p)
    {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) : forwardShiftPow k f z = 0 := by
  rw [forwardShiftPow_def, indicator_of_notMem hz]

@[simp] theorem forwardShiftPow_zero (f : AnalyticEllpSpace p) :
    forwardShiftPow 0 f = f := ext_coeff fun n ↦ by simp

@[simp] theorem forwardShiftPow_one (f : AnalyticEllpSpace p) :
    forwardShiftPow 1 f = forwardShift f :=
  ext_coeff fun n ↦ by cases n <;> simp

/-- Recurrence `S^{k+1} f = S (S^k f)` for forward shift powers. -/
theorem forwardShiftPow_succ (k : ℕ) (f : AnalyticEllpSpace p) :
    forwardShiftPow (k + 1) f = forwardShift (forwardShiftPow k f) := by
  refine ext_coeff fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [coeff_forwardShift_succ, coeff_forwardShiftPow]
    by_cases hkm : k ≤ m
    · simp [hkm, show k + 1 ≤ m + 1 by omega, show m + 1 - (k + 1) = m - k by omega]
    · simp [hkm, show ¬ k + 1 ≤ m + 1 by omega]

/-- Action of `forwardShiftPow k` on monomials: `S^k (z^n) = z^{n + k}`. -/
@[simp] theorem forwardShiftPow_monomial (k n : ℕ) :
    forwardShiftPow k (monomial p n) = monomial p (n + k) := by
  refine ext_coeff fun m ↦ ?_
  simp only [coeff_forwardShiftPow, coeff_monomial]
  split_ifs <;> first | rfl | omega

private lemma memℓp_backwardShift (f : AnalyticEllpSpace p) :
    Memℓp (fun n : ℕ ↦ f.coeff (n + 1)) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact norm_coeff_le f (n + 1)
  · have hsum : Summable (fun n : ℕ ↦ ‖f.coeff n‖ ^ p.toReal) := by
      simpa [toLp_apply] using (lp.memℓp (toLp f)).summable (toReal_pos_of_ne_top hp_top)
    exact memℓp_gen ((summable_nat_add_iff 1).mpr hsum)

private lemma norm_backwardShift_aux (f : AnalyticEllpSpace p) :
    ‖ofCoeff (fun n : ℕ ↦ f.coeff (n + 1)) (memℓp_backwardShift f)‖ ≤ ‖f‖ := by
  let g := ofCoeff (fun n : ℕ ↦ f.coeff (n + 1)) (memℓp_backwardShift f)
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [norm_eq_ciSup_coeff]
    exact ciSup_le fun n ↦ by
      change ‖g.coeff n‖ ≤ ‖f‖
      rw [coeff_ofCoeff]
      exact norm_coeff_le f (n + 1)
  · have hp_pos : 0 < p.toReal := toReal_pos_of_ne_top hp_top
    refine (Real.rpow_le_rpow_iff (norm_nonneg g) (norm_nonneg f) hp_pos).mp ?_
    rw [norm_rpow_eq_tsum hp_top g, norm_rpow_eq_tsum hp_top f]
    have hsum : Summable (fun n : ℕ ↦ ‖f.coeff n‖ ^ p.toReal) := by
      simpa [toLp_apply] using (lp.memℓp (toLp f)).summable hp_pos
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    have hnn : 0 ≤ ‖f.coeff 0‖ ^ p.toReal := by positivity
    refine le_add_of_nonneg_left (a := ∑' n, ‖f.coeff (n + 1)‖ ^ p.toReal) hnn |>.trans' ?_
    exact le_of_eq (tsum_congr fun n ↦ by simp [g])

/-- Backward shift operator `(S^* f)(z) = (f z - f 0) / z` (extended by `f' 0` at `z = 0`). -/
def backwardShift : AnalyticEllpSpace p →L[ℂ] AnalyticEllpSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofCoeff (fun n : ℕ ↦ f.coeff (n + 1)) (memℓp_backwardShift f)
      map_add' := fun _ _ ↦ ext_coeff fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ext_coeff fun _ ↦ by simp }
    1 fun f ↦ by
      change ‖ofCoeff (fun n : ℕ ↦ f.coeff (n + 1)) (memℓp_backwardShift f)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      exact norm_backwardShift_aux f

@[simp, grind =] theorem coeff_backwardShift (f : AnalyticEllpSpace p) (n : ℕ) :
    (backwardShift f).coeff n = f.coeff (n + 1) := by
  change (ofCoeff (fun k : ℕ ↦ f.coeff (k + 1)) (memℓp_backwardShift f)).coeff n = f.coeff (n + 1)
  exact coeff_ofCoeff _ _ n

theorem backwardShift_def (f : AnalyticEllpSpace p) (z : ℂ) :
    backwardShift f z =
      (Metric.ball (0 : ℂ) 1).indicator (fun w ↦ ∑' n : ℕ, f.coeff (n + 1) * w ^ n) z := by
  rw [(backwardShift f).coe_def z]
  simp_rw [coeff_backwardShift]

/-- The backward shift is a contraction on `AnalyticEllpSpace p`. -/
theorem norm_backwardShift_le : ‖backwardShift (p := p)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Left inverse identity `S^* (S f) = f` on `AnalyticEllpSpace p`. -/
@[simp] theorem backwardShift_forwardShift (f : AnalyticEllpSpace p) :
    backwardShift (forwardShift f) = f := ext_coeff fun n ↦ by simp

private lemma forwardShift_backwardShift (f : AnalyticEllpSpace p) :
    forwardShift (backwardShift f) = f - f 0 • monomial p 0 :=
  ext_coeff fun n ↦ by cases n <;> simp

/-- Pointwise formula `(f z - f 0) / z` for `backwardShift f z` on the punctured unit disc. -/
theorem backwardShift_apply_of_ne_zero (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    backwardShift f z = (f z - f 0) / z := by
  have h := congrArg (fun g : AnalyticEllpSpace p ↦ g z) (forwardShift_backwardShift f)
  simp only [forwardShift_apply_of_mem _ hz, sub_apply, smul_apply,
    monomial_apply_of_mem _ _ hz, pow_zero, mul_one] at h
  exact (eq_div_iff hz0).mpr (by rw [mul_comm]; exact h)

@[simp, grind =] theorem backwardShift_apply_of_notMem (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) : backwardShift f z = 0 :=
  (backwardShift f).eq_zero_of_notMem hz

/-- On `Metric.ball (0 : ℂ) 1`, `backwardShift f` equals the slope extension `dslope f 0`. -/
theorem backwardShift_apply_of_mem (f : AnalyticEllpSpace p) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : backwardShift f z = dslope f 0 z := by
  have hne : (backwardShift f : ℂ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)] dslope f 0 := by
    have hmem : Metric.ball (0 : ℂ) 1 \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with w ⟨hwb, hw0⟩
    rw [backwardShift_apply_of_ne_zero f hwb hw0, dslope_of_ne f hw0, slope_def_field, sub_zero]
  rcases eq_or_ne z 0 with hzw | hz0
  · rw [hzw]
    have h1 : Tendsto (backwardShift f) (𝓝[≠] (0 : ℂ)) (𝓝 (backwardShift f 0)) :=
      ((backwardShift f).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).continuousWithinAt.tendsto
    have h2 : Tendsto (dslope f 0) (𝓝[≠] (0 : ℂ)) (𝓝 (dslope f 0 0)) :=
      (continuousAt_dslope_same.mpr (f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))).continuousWithinAt.tendsto
    exact tendsto_nhds_unique (h1.congr' hne) h2
  · rw [backwardShift_apply_of_ne_zero f hz hz0, dslope_of_ne f hz0, slope_def_field, sub_zero]

private def rotateRaw (u : Circle) (f : AnalyticEllpSpace p) : AnalyticEllpSpace p where
  toFun z := f ((u : ℂ) * z)
  coeff n := (u : ℂ) ^ n * f.coeff n
  memℓp_coeff := f.memℓp_coeff.mono' fun n ↦ by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
  toFun_eq' z := by
    have hmem : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    rw [f.coe_def ((u : ℂ) * z)]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · rw [indicator_of_mem (hmem.mpr hz), indicator_of_mem hz]
      exact tsum_congr fun n ↦ by rw [mul_pow]; ring
    · rw [indicator_of_notMem (mt hmem.mp hz), indicator_of_notMem hz]

omit [Fact (1 ≤ p)] in
private lemma rotateRaw_apply (u : Circle) (f : AnalyticEllpSpace p) (z : ℂ) :
    rotateRaw u f z = f ((u : ℂ) * z) := by
  have hmem : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul]
  by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
  · rw [(rotateRaw u f).apply_of_mem hz, f.apply_of_mem (hmem.mpr hz)]
    exact tsum_congr fun n ↦ by change ((u : ℂ) ^ n * f.coeff n) * z ^ n = _; rw [mul_pow]; ring
  · rw [(rotateRaw u f).eq_zero_of_notMem hz, f.eq_zero_of_notMem (mt hmem.mp hz)]

/-- Isometric circle rotation operator `f ↦ (z ↦ f (u * z))` on `AnalyticEllpSpace p`. -/
def rotationIso (u : Circle) : AnalyticEllpSpace p ≃ₗᵢ[ℂ] AnalyticEllpSpace p where
  toFun f := rotateRaw u f
  map_add' _ _ := ext_coeff fun _ ↦ by dsimp [rotateRaw]; simp [mul_add]
  map_smul' _ _ := ext_coeff fun _ ↦ by dsimp [rotateRaw]; simp [mul_left_comm]
  invFun f := rotateRaw u⁻¹ f
  left_inv f := ext_coeff fun n ↦ by
    have hpow : ((u⁻¹ : Circle) : ℂ) ^ n * (u : ℂ) ^ n = 1 := by
      rw [Circle.coe_inv, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero u))]
    change (((u⁻¹ : Circle) : ℂ) ^ n) * ((u : ℂ) ^ n * f.coeff n) = f.coeff n
    rw [← mul_assoc, hpow, one_mul]
  right_inv f := ext_coeff fun n ↦ by
    have hpow : (u : ℂ) ^ n * ((u⁻¹ : Circle) : ℂ) ^ n = 1 := by
      rw [Circle.coe_inv, inv_pow, mul_inv_cancel₀ (pow_ne_zero n (Circle.coe_ne_zero u))]
    change (u : ℂ) ^ n * (((u⁻¹ : Circle) : ℂ) ^ n * f.coeff n) = f.coeff n
    rw [← mul_assoc, hpow, one_mul]
  norm_map' f := by
    have hnorm : ∀ n : ℕ, ‖(rotateRaw u f).coeff n‖ = ‖f.coeff n‖ := fun n ↦ by
      change ‖(u : ℂ) ^ n * f.coeff n‖ = ‖f.coeff n‖
      rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul]
    rw [norm_def, norm_def]
    exact le_antisymm
      (lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun n ↦ (hnorm n).le)
      (lp.norm_mono (zero_lt_one.trans_le Fact.out).ne' fun n ↦ (hnorm n).ge)

theorem rotationIso_def (u : Circle) (f : AnalyticEllpSpace p) :
    (rotationIso u f : ℂ → ℂ) = fun z ↦ f ((u : ℂ) * z) :=
  funext (rotateRaw_apply u f)

@[simp, grind =] theorem rotationIso_apply (u : Circle) (f : AnalyticEllpSpace p) (z : ℂ) :
    rotationIso u f z = f ((u : ℂ) * z) :=
  rotateRaw_apply u f z

@[simp, grind =] theorem coeff_rotationIso (u : Circle) (f : AnalyticEllpSpace p) (n : ℕ) :
    (rotationIso u f).coeff n = (u : ℂ) ^ n * f.coeff n := by rfl

@[simp] theorem rotationIso_symm (u : Circle) :
    (rotationIso (p := p) u).symm = rotationIso u⁻¹ := by
  ext f n
  rfl

@[simp] theorem rotationIso_one :
    rotationIso (p := p) 1 = LinearIsometryEquiv.refl ℂ (AnalyticEllpSpace p) := by
  ext f z hz; simp

/-- Multiplicativity of circle rotations on `AnalyticEllpSpace p`. -/
theorem rotationIso_mul (u v : Circle) :
    rotationIso (p := p) (u * v) = (rotationIso v).trans (rotationIso u) := by
  ext f z hz; simp [mul_assoc, mul_left_comm (v : ℂ) (u : ℂ) z]

private lemma coeff_iterate_backwardShift (m : ℕ) (f : AnalyticEllpSpace p) (j : ℕ) :
    ((backwardShift (p := p))^[m] f).coeff j = f.coeff (j + m) := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_backwardShift, ih (j + 1), Nat.add_assoc,
      Nat.add_comm 1 m]

private lemma norm_iterate_backwardShift_le (m : ℕ) (f : AnalyticEllpSpace p) :
    ‖(backwardShift (p := p))^[m] f‖ ≤ ‖f‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ((backwardShift (p := p)).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) norm_backwardShift_le).trans ih)

private lemma summable_norm_diffQuot_term {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) :
    Summable (fun n : ℕ ↦ ‖w ^ n • ((backwardShift (p := p))^[n + 1] f)‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ n * ‖f‖) :=
    (summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)).mul_right ‖f‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_iterate_backwardShift_le (n + 1) f)
    (pow_nonneg (norm_nonneg w) n)

private lemma iterate_backwardShift_add (m : ℕ) (f g : AnalyticEllpSpace p) :
    (backwardShift (p := p))^[m] (f + g) =
      (backwardShift (p := p))^[m] f + (backwardShift (p := p))^[m] g :=
  ext_coeff fun j ↦ by simp [coeff_iterate_backwardShift]

private lemma iterate_backwardShift_smul (m : ℕ) (c : ℂ) (f : AnalyticEllpSpace p) :
    (backwardShift (p := p))^[m] (c • f) = c • (backwardShift (p := p))^[m] f :=
  ext_coeff fun j ↦ by simp [coeff_iterate_backwardShift]

end ShiftsAndRotations

/-! ### Section 2: Difference Quotients -/

/-- Continuous difference-quotient operator `f ↦ dslope f w` on `AnalyticEllpSpace p` for
`w ∈ Metric.ball (0 : ℂ) 1`. -/
def diffQuotCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticEllpSpace p →L[ℂ] AnalyticEllpSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' n : ℕ, w ^ n • ((backwardShift (p := p))^[n + 1] f)
      map_add' := fun f g ↦ by
        have hf := (summable_norm_diffQuot_term hw f).of_norm.hasSum
        have hg := (summable_norm_diffQuot_term hw g).of_norm.hasSum
        rw [← (hf.add hg).tsum_eq]
        exact tsum_congr fun n ↦ by rw [iterate_backwardShift_add, smul_add]
      map_smul' := fun c f ↦ by
        have hf := (summable_norm_diffQuot_term hw f).of_norm.hasSum
        rw [RingHom.id_apply, ← (hf.const_smul c).tsum_eq]
        exact tsum_congr fun n ↦ by rw [iterate_backwardShift_smul, smul_comm] }
    (1 - ‖w‖)⁻¹
    fun f ↦ by
      have hnorm := summable_norm_diffQuot_term hw f
      have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ n * ‖f‖) :=
        (summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)).mul_right ‖f‖
      calc
        ‖∑' n : ℕ, w ^ n • ((backwardShift (p := p))^[n + 1] f)‖
          ≤ ∑' n : ℕ, ‖w ^ n • ((backwardShift (p := p))^[n + 1] f)‖ :=
            norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' n : ℕ, ‖w‖ ^ n * ‖f‖ := hnorm.tsum_le_tsum (fun n ↦ by
          rw [norm_smul, norm_pow]
          exact mul_le_mul_of_nonneg_left (norm_iterate_backwardShift_le (n + 1) f)
            (pow_nonneg (norm_nonneg w) n)) hgeom
        _ = (1 - ‖w‖)⁻¹ * ‖f‖ := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)]

theorem diffQuotCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) :
    diffQuotCLM p hw f = ∑' n : ℕ, w ^ n • ((backwardShift (p := p))^[n + 1] f) := by rfl

/-- Operator norm bound `‖diffQuotCLM p hw‖ ≤ (1 - ‖w‖)⁻¹` on `AnalyticEllpSpace p`. -/
theorem norm_diffQuotCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : ‖diffQuotCLM p hw‖ ≤ (1 - ‖w‖)⁻¹ :=
  LinearMap.mkContinuous_norm_le _
    (inv_nonneg.mpr (sub_nonneg.mpr (mem_ball_zero_iff.mp hw).le)) _

section DiffQuotAPI

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Taylor coefficients of `diffQuotCLM p hw f`. -/
theorem coeff_diffQuotCLM {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (f : AnalyticEllpSpace p)
    (j : ℕ) : (diffQuotCLM p hw f).coeff j = ∑' n : ℕ, f.coeff (j + 1 + n) * w ^ n := by
  have hs := (summable_norm_diffQuot_term hw f).of_norm.hasSum
  have hcoeff := hs.map (coeffCLM p j) (coeffCLM p j).continuous
  rw [diffQuotCLM_def, ← coeffCLM_apply p j, ← hcoeff.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeffCLM_apply, coeff_smul, coeff_iterate_backwardShift, mul_comm,
    show j + (n + 1) = j + 1 + n by omega]

private lemma summable_coeff_add_mul_pow {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) (k : ℕ) :
    Summable (fun n : ℕ ↦ f.coeff (k + n) * w ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖f‖ * ‖w‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)).mul_left ‖f‖
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_le f (k + n)) (pow_nonneg (norm_nonneg w) n)

/-- Algebraic identity `(S - w I) (Q_w f) = f - f w • 1` in `AnalyticEllpSpace p`. -/
theorem forwardShift_sub_smul_diffQuotCLM {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) :
    forwardShift (diffQuotCLM p hw f) - w • diffQuotCLM p hw f =
      f - f w • monomial p 0 := by
  refine ext_coeff fun j ↦ ?_
  cases j with
  | zero =>
    have hsplit : ∑' n : ℕ, f.coeff n * w ^ n =
        f.coeff 0 + ∑' n : ℕ, f.coeff (n + 1) * w ^ (n + 1) := by
      have hs := (summable_mul_pow_of_memℓp f.memℓp_coeff hw).tsum_eq_zero_add
      simpa only [pow_zero, mul_one, Nat.add_comm 1] using hs
    have hmul : w * ∑' n : ℕ, f.coeff (1 + n) * w ^ n =
        ∑' n : ℕ, f.coeff (n + 1) * w ^ (n + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [add_comm 1 n, pow_succ]; ring
    simp only [coeff_sub, coeff_forwardShift_zero, coeff_smul, coeff_monomial, ↓reduceIte,
      mul_one, zero_sub]
    rw [coeff_diffQuotCLM hw f 0, hmul, f.apply_of_mem hw, hsplit]
    ring
  | succ m =>
    have hs := (summable_coeff_add_mul_pow hw f (m + 1)).tsum_eq_zero_add
    have hmul : w * ∑' n : ℕ, f.coeff (m + 1 + 1 + n) * w ^ n =
        ∑' n : ℕ, f.coeff (m + 1 + (n + 1)) * w ^ (n + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [show m + 1 + (n + 1) = m + 1 + 1 + n by omega, pow_succ]; ring
    simp only [coeff_sub, coeff_forwardShift_succ, coeff_smul, coeff_monomial,
      Nat.add_one_ne_zero, ↓reduceIte, mul_zero, sub_zero]
    rw [coeff_diffQuotCLM hw f m, coeff_diffQuotCLM hw f (m + 1), hs, hmul]
    simp

/-- Pointwise formula `(f z - f w) / (z - w)` for `diffQuotCLM p hw f z` at `z ≠ w`. -/
theorem diffQuotCLM_apply_of_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzw : z ≠ w) :
    diffQuotCLM p hw f z = (f z - f w) / (z - w) := by
  have h := congrArg (fun g : AnalyticEllpSpace p ↦ g z)
    (forwardShift_sub_smul_diffQuotCLM hw f)
  simp only [sub_apply, forwardShift_apply_of_mem _ hz, smul_apply,
    monomial_apply_of_mem _ _ hz, pow_zero, mul_one] at h
  exact (eq_div_iff (sub_ne_zero.mpr hzw)).mpr (by linear_combination h)

/-- On `Metric.ball (0 : ℂ) 1`, `diffQuotCLM p hw f` agrees with `dslope f w`. -/
theorem diffQuotCLM_apply_of_mem {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (f : AnalyticEllpSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diffQuotCLM p hw f z = dslope f w z := by
  have hne : (diffQuotCLM p hw f : ℂ → ℂ) =ᶠ[𝓝[≠] w] dslope f w := by
    have hmem : Metric.ball (0 : ℂ) 1 \ {w} ∈ 𝓝[≠] w :=
      inter_mem (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)) self_mem_nhdsWithin
    filter_upwards [hmem] with u ⟨hub, huw⟩
    rw [diffQuotCLM_apply_of_ne hw f hub huw, dslope_of_ne f huw, slope_def_field]
  rcases eq_or_ne z w with hzw | hzw
  · rw [hzw]
    have h1 : Tendsto (diffQuotCLM p hw f) (𝓝[≠] w) (𝓝 (diffQuotCLM p hw f w)) :=
      ((diffQuotCLM p hw f).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hw)).continuousWithinAt.tendsto
    have h2 : Tendsto (dslope f w) (𝓝[≠] w) (𝓝 (dslope f w w)) :=
      (continuousAt_dslope_same.mpr
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))).continuousWithinAt.tendsto
    exact tendsto_nhds_unique (h1.congr' hne) h2
  · rw [diffQuotCLM_apply_of_ne hw f hz hzw, dslope_of_ne f hzw, slope_def_field]

/-- Difference quotient at `w = 0` coincides with the backward shift. -/
@[simp] theorem diffQuotCLM_zero :
    diffQuotCLM p (mem_ball_self zero_lt_one) = backwardShift := by
  refine ContinuousLinearMap.ext fun f ↦ ext_coeff fun n ↦ ?_
  rw [coeff_diffQuotCLM, coeff_backwardShift,
    tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]]
  simp

end DiffQuotAPI

/-! ### Section 3: $\ell^1_A$ Multiplication (Cauchy Product) -/

section EllOneMul

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma summable_norm_mulOfEllOne (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    Summable (fun k : ℕ ↦ ‖a.coeff k • forwardShiftPow k f‖) := by
  have ha : Summable (fun k : ℕ ↦ ‖a.coeff k‖) := by
    simpa [toLp_apply] using (lp.hasSum_norm_one (toLp a)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (ha.mul_right ‖f‖)
  rw [norm_smul, (forwardShiftPow k).norm_map f]

/-- Cauchy-product multiplication by $\ell^1_A$ on `AnalyticEllpSpace p`. -/
def mulOfEllOne (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) : AnalyticEllpSpace p :=
  ∑' k : ℕ, a.coeff k • forwardShiftPow k f

theorem mulOfEllOne_def (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    mulOfEllOne a f = ∑' k : ℕ, a.coeff k • forwardShiftPow k f := by rfl

/-- Norm bound `‖mulOfEllOne a f‖ ≤ ‖a‖ * ‖f‖` for $\ell^1_A$ multiplication. -/
theorem norm_mulOfEllOne_le (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    ‖mulOfEllOne a f‖ ≤ ‖a‖ * ‖f‖ := by
  have hsum := summable_norm_mulOfEllOne a f
  have htsum_eq : ∑' k : ℕ, ‖a.coeff k • forwardShiftPow k f‖ = ‖a‖ * ‖f‖ := by
    have hcongr : (fun k : ℕ ↦ ‖a.coeff k • forwardShiftPow k f‖) =
        fun k : ℕ ↦ ‖a.coeff k‖ * ‖f‖ := by
      ext k; rw [norm_smul, (forwardShiftPow k).norm_map f]
    rw [hcongr, tsum_mul_right]
    have h1 : ∑' k : ℕ, ‖a.coeff k‖ = ‖a‖ := by
      simpa [toLp_apply, (toLp (p := 1)).norm_map a] using (lp.hasSum_norm_one (toLp a)).tsum_eq
    rw [h1]
  rw [mulOfEllOne_def]
  exact (norm_tsum_le_tsum_norm hsum).trans_eq htsum_eq

private lemma mulOfEllOne_add_left (a b : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    mulOfEllOne (a + b) f = mulOfEllOne a f + mulOfEllOne b f := by
  have ha := (summable_norm_mulOfEllOne a f).of_norm.hasSum
  have hb := (summable_norm_mulOfEllOne b f).of_norm.hasSum
  rw [mulOfEllOne_def, mulOfEllOne_def, mulOfEllOne_def, ← (ha.add hb).tsum_eq]
  exact tsum_congr fun k ↦ by rw [coeff_add, add_smul]

private lemma mulOfEllOne_smul_left (c : ℂ) (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    mulOfEllOne (c • a) f = c • mulOfEllOne a f := by
  have ha := (summable_norm_mulOfEllOne a f).of_norm.hasSum
  rw [mulOfEllOne_def, mulOfEllOne_def, ← (ha.const_smul c).tsum_eq]
  exact tsum_congr fun k ↦ by rw [coeff_smul, mul_smul]

private lemma mulOfEllOne_add_right (a : AnalyticEllpSpace 1) (f g : AnalyticEllpSpace p) :
    mulOfEllOne a (f + g) = mulOfEllOne a f + mulOfEllOne a g := by
  have hf := (summable_norm_mulOfEllOne a f).of_norm.hasSum
  have hg := (summable_norm_mulOfEllOne a g).of_norm.hasSum
  rw [mulOfEllOne_def, mulOfEllOne_def, mulOfEllOne_def, ← (hf.add hg).tsum_eq]
  exact tsum_congr fun k ↦ by rw [map_add, smul_add]

private lemma mulOfEllOne_smul_right (c : ℂ) (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) :
    mulOfEllOne a (c • f) = c • mulOfEllOne a f := by
  have hf := (summable_norm_mulOfEllOne a f).of_norm.hasSum
  rw [mulOfEllOne_def, mulOfEllOne_def, ← (hf.const_smul c).tsum_eq]
  exact tsum_congr fun k ↦ by rw [map_smul, smul_comm]

end EllOneMul

/-- Continuous bilinear Cauchy-product multiplication operator
`AnalyticEllpSpace 1 →L[ℂ] AnalyticEllpSpace p →L[ℂ] AnalyticEllpSpace p`. -/
def mulOfEllOneCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    AnalyticEllpSpace 1 →L[ℂ] AnalyticEllpSpace p →L[ℂ] AnalyticEllpSpace p :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (mulOfEllOne (p := p))
      mulOfEllOne_add_left mulOfEllOne_smul_left mulOfEllOne_add_right mulOfEllOne_smul_right)
    1 fun a f ↦ by
      change ‖mulOfEllOne a f‖ ≤ 1 * ‖a‖ * ‖f‖
      rw [one_mul]
      exact norm_mulOfEllOne_le a f

theorem mulOfEllOneCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : AnalyticEllpSpace 1) :
    (mulOfEllOneCLM p a : AnalyticEllpSpace p → AnalyticEllpSpace p) = mulOfEllOne a := by rfl

/-- The operator norm of `mulOfEllOneCLM p` is at most `1`. -/
theorem norm_mulOfEllOneCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖mulOfEllOneCLM p‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

section EllOneMulAPI

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp, grind =] theorem mulOfEllOneCLM_apply (a : AnalyticEllpSpace 1)
    (f : AnalyticEllpSpace p) : mulOfEllOneCLM p a f = mulOfEllOne a f := by rfl

/-- Pointwise evaluation `(mulOfEllOne a f) z = a z * f z` on the open unit disc. -/
@[simp, grind =] theorem mulOfEllOne_apply_of_mem (a : AnalyticEllpSpace 1)
    (f : AnalyticEllpSpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mulOfEllOne a f z = a z * f z := by
  have hs := ((summable_norm_mulOfEllOne a f).of_norm.hasSum).map (evalCLM p hz)
    (evalCLM p hz).continuous
  have ha := (a.hasSum_coeff_mul_pow hz).mul_right (f z)
  rw [← mulOfEllOne_def] at hs
  rw [← evalCLM_apply p hz]
  refine hs.unique (ha.congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, evalCLM_apply, smul_apply, forwardShiftPow_apply_of_mem k f hz]
  ring

@[simp, grind =] theorem mulOfEllOne_apply_of_notMem (a : AnalyticEllpSpace 1)
    (f : AnalyticEllpSpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mulOfEllOne a f z = 0 := (mulOfEllOne a f).eq_zero_of_notMem hz

/-- Cauchy-product formula for the Taylor coefficients of `mulOfEllOne a f`. -/
theorem coeff_mulOfEllOne (a : AnalyticEllpSpace 1) (f : AnalyticEllpSpace p) (n : ℕ) :
    (mulOfEllOne a f).coeff n = ∑ k ∈ Finset.range (n + 1), a.coeff k * f.coeff (n - k) := by
  have hs := ((summable_norm_mulOfEllOne a f).of_norm.hasSum).map (coeffCLM p n)
    (coeffCLM p n).continuous
  rw [mulOfEllOne_def, ← coeffCLM_apply p n, ← hs.tsum_eq]
  have hsupp : ∀ k ∉ Finset.range (n + 1),
      (⇑(coeffCLM p n) ∘ fun k ↦ a.coeff k • forwardShiftPow k f) k = 0 := fun k hk ↦ by
    have hnk : ¬ k ≤ n := by rw [Finset.mem_range, not_lt] at hk; omega
    dsimp only [Function.comp_apply]
    simp [hnk]
  rw [tsum_eq_sum hsupp]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [Function.comp_apply]
    simp [hkn]

/-- Multiplication by the monomial `z^k` in $\ell^1_A$ equals `forwardShiftPow k`. -/
@[simp, grind =] theorem mulOfEllOne_monomial_left (k : ℕ) (f : AnalyticEllpSpace p) :
    mulOfEllOne (monomial 1 k) f = forwardShiftPow k f := by
  rw [mulOfEllOne_def, tsum_eq_single k fun m hm ↦ by
    simp [ite_eq_right_iff.mpr fun h ↦ absurd h hm]]
  simp

end EllOneMulAPI

end AnalyticEllpSpace

end Complex
