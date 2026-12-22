module

public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma.Kernel

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform $L2$-$1_\sigma$ Caputo Discretization: Positivity, Bracketing, and Monotonicity

Establishes positivity, pointwise and $L1$-comparison bracketing, strict monotonicity, and
dominant-diagonal separation for the composite nonuniform $L2$-$1_\sigma$ discrete convolution
kernels $B_{n-k}^{(n)}$ ($1 \le k \le n$) on strictly increasing temporal grids
$t_0 < t_1 < \cdots < t_N$:

- general quadrature-moment bounds `NumericalAnalysis.l21QuadAvg_right_sub_ge`,
  `NumericalAnalysis.l21QuadMoment_bounds`, `NumericalAnalysis.l21QuadMoment_div_gridRatio_le`,
  and strict monotonicity `NumericalAnalysis.l21QuadKernel_strictMono` for positive convex $C^1$
  weight functions $g$ whenever adjacent step ratios satisfy $r_j \ge r_* = 4036 / 10000$;
- unconditional kernel positivity `NumericalAnalysis.l21Kernel_pos` and diagonal bounds
  `NumericalAnalysis.l21Kernel_diag_gt`
  ($B_0^{(n)} > \frac{4}{11\Gamma(2-\alpha)}\tau_n^{-\alpha}$),
  `NumericalAnalysis.l21Kernel_diag_ge`;
- uniform $L1$-kernel comparison `NumericalAnalysis.l21Kernel_ge_four_elevenths_l1Kernel`
  ($\frac{4}{11} A_{n-k}^{(n)} \le B_{n-k}^{(n)}$) and `NumericalAnalysis.l21Kernel_diag_le`
  ($B_0^{(n)} \le \frac{24}{11} A_0^{(n)}$) under $r_j \ge 4 / 7$;
- dominant-diagonal separation `NumericalAnalysis.l21Kernel_first_gt_second` and
  `NumericalAnalysis.l21Kernel_sub_prev_gt` under $r_j \ge 4 / 7$, and strict monotonicity
  `NumericalAnalysis.l21Kernel_strictMono_of_threshold` under $r_j \ge 4036 / 10000$ (together
  with `NumericalAnalysis.l21Kernel_strictMono` under $r_j \ge 4 / 7$).

## Main declarations

- `NumericalAnalysis.l21QuadAvg_right_sub_ge`, `NumericalAnalysis.l21QuadMoment_bounds`,
  `NumericalAnalysis.l21QuadMoment_div_gridRatio_le`, `NumericalAnalysis.l21QuadKernel_strictMono`.
- `NumericalAnalysis.l21Kernel_pos`, `NumericalAnalysis.l21Kernel_diag_gt`,
  `NumericalAnalysis.l21Kernel_diag_ge`,
  `NumericalAnalysis.l21Kernel_ge_four_elevenths_l1Kernel`, `NumericalAnalysis.l21Kernel_diag_le`.
- `NumericalAnalysis.l21Kernel_second_le_rlKernel`,
  `NumericalAnalysis.half_gridStep_mul_rlKernel_deriv_lt`,
  `NumericalAnalysis.l21Kernel_first_gt_second`, `NumericalAnalysis.l21Kernel_sub_prev_gt`,
  `NumericalAnalysis.l21Kernel_strictMono_of_threshold`, `NumericalAnalysis.l21Kernel_strictMono`.

## References

* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. General $L2$-$1_\sigma$ Quadrature Bounds and Strict Monotonicity -/

section AbstractQuadratureBounds

private lemma cub_ratio_inv_lt {r : ℝ} (hr : l21RatioThreshold ≤ r) :
    1 / (6 * r ^ 2 * (1 + r)) < 3 / 4 := by
  rw [l21RatioThreshold_def] at hr
  have hr0 : 0 < r := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have h1 := sq_le_sq' (by linarith) hr
  have h2 := mul_le_mul h1 (by linarith : 1 + (4036 / 10000 : ℝ) ≤ 1 + r)
    (by positivity) (by positivity)
  linarith

private lemma cub_ratio_inv_lt_half {r : ℝ} (hr : 4 / 7 ≤ r) :
    1 / (6 * r ^ 2 * (1 + r)) < 1 / 2 := by
  have hr0 : 0 < r := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have h1 := sq_le_sq' (by linarith) hr
  have h2 := mul_le_mul h1 (by linarith : 1 + (4 / 7 : ℝ) ≤ 1 + r)
    (by positivity) (by positivity)
  linarith

private lemma integral_sub_left_eq {a b : ℝ} :
    (∫ s in a..b, (s - a)) = (b - a) ^ 2 / 2 := by
  have hQ : ∀ s ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2 / 2) (s - a) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 s := (hasDerivAt_id s).sub_const a
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2 / 2) ((2 * (s - a) ^ 1 * 1) / 2) s :=
      (h1.pow 2).div_const 2
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private lemma integral_right_sub_sq_eq {a b : ℝ} :
    (∫ s in a..b, (b - s) ^ 2) = (b - a) ^ 3 / 3 := by
  have hQ : ∀ s ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ -((b - x) ^ 3) / 3) ((b - s) ^ 2) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) s := (hasDerivAt_id s).const_sub b
      convert ((h1.pow 3).neg).div_const 3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private lemma integral_quad_weight {a b : ℝ} :
    (∫ s in a..b, (b - s) * (s - a)) = (b - a) ^ 3 / 6 := by
  have hQ : ∀ s ∈ uIcc a b,
      HasDerivAt (fun x : ℝ ↦ -((x - a) ^ 3) / 3 + (b - a) * (x - a) ^ 2 / 2)
        ((b - s) * (s - a)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x - a) 1 s := (hasDerivAt_id s).sub_const a
    convert ((h1.pow 3).neg.div_const 3).add (((h1.pow 2).const_mul (b - a)).div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private lemma right_sub_avg_eq {a b : ℝ} (hab : a ≠ b) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ uIcc a b, HasDerivAt g (g' s) s) (hg' : ContinuousOn g' (uIcc a b)) :
    g b - (∫ s in a..b, g s) / (b - a) = (1 / (b - a)) * ∫ s in a..b, (s - a) * g' s := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg
    (fun s _ ↦ (hasDerivAt_id' s).sub_const a) hg'.intervalIntegrable intervalIntegrable_const
  simp only [mul_one, sub_self, mul_zero, sub_zero] at hibp
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _] at hibp
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp; linarith

private lemma avg_sub_left_eq {a b : ℝ} (hab : a ≠ b) {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ uIcc a b, HasDerivAt g (g' s) s) (hg' : ContinuousOn g' (uIcc a b)) :
    (∫ s in a..b, g s) / (b - a) - g a = (1 / (b - a)) * ∫ s in a..b, (b - s) * g' s := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg
    (fun s _ ↦ (hasDerivAt_id' s).sub_const b) hg'.intervalIntegrable intervalIntegrable_const
  simp only [mul_one, sub_self, mul_zero, zero_sub] at hibp
  have hcomm : (∫ s in a..b, g' s * (s - b)) = -(∫ s in a..b, (b - s) * g' s) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hcomm] at hibp; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp; linarith

/-- Endpoint quadrature lower bound
$\frac{1}{2} \tau_k g'(t_{k-1}) \le g(t_k) - \bar{A}_k[g]$ whenever $g'$ is monotone on
$[t_{k-1}, t_k]$. -/
theorem l21QuadAvg_right_sub_ge {g g' : ℝ → ℝ} {t : ℕ → ℝ} (ht : StrictMono t)
    {k : ℕ} (hk1 : 1 ≤ k) (hg : ∀ s ∈ Icc (t (k - 1)) (t k), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (t (k - 1)) (t k)))
    (hmono : MonotoneOn g' (Icc (t (k - 1)) (t k))) :
    (1 / 2) * gridStep t k * g' (t (k - 1)) ≤ g (t k) - l21QuadAvg g t k := by
  set a := t (k - 1); set b := t k
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos); have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  rw [l21QuadAvg_def, gridStep_def, right_sub_avg_eq hab.ne (hu ▸ hg) (hu ▸ hg')]
  have hlow : g' a * ((b - a) ^ 2 / 2) ≤ ∫ s in a..b, (s - a) * g' s := by
    rw [← integral_sub_left_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      (Continuous.intervalIntegrable (by fun_prop) a b)
      ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn (hu ▸ hg')) fun s hs ↦ by
      nlinarith [sub_nonneg.mpr hs.1, hmono ⟨le_rfl, hab.le⟩ hs hs.1]
  have hmul := mul_le_mul_of_nonneg_left hlow (one_div_pos.mpr (sub_pos.mpr hab)).le
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  linarith [show (1 / (b - a)) * (g' a * ((b - a) ^ 2 / 2)) = (1 / 2) * (b - a) * g' a by
    field_simp]

private lemma l21QuadAvg_sub_left_sub_l21QuadMoment_ge {g g' : ℝ → ℝ} {t : ℕ → ℝ}
    (ht : StrictMono t) {k : ℕ} (hk1 : 1 ≤ k)
    (hg : ∀ s ∈ Icc (t (k - 1)) (t k), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (t (k - 1)) (t k)))
    (hpos : ∀ s ∈ Icc (t (k - 1)) (t k), 0 ≤ g' s)
    (hmono : MonotoneOn g' (Icc (t (k - 1)) (t k))) :
    (1 / 3) * gridStep t k * g' (t (k - 1)) ≤
      (l21QuadAvg g t k - g (t (k - 1))) - l21QuadMoment g t k := by
  set a := t (k - 1); set b := t k
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos); have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hτk := gridStep_pos ht hk1; have hτk1 := gridStep_pos ht (by omega : 1 ≤ k + 1)
  have hτ_eq : b - a = gridStep t k := (gridStep_def t k).symm
  have hB : l21QuadMoment g t k = (1 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
      ∫ s in a..b, (b - s) * (s - a) * g' s := by
    rw [l21QuadMoment_def, integral_sub_midpoint_mul_eq (hu ▸ hg) (hu ▸ hg')]; ring
  have hB_le : l21QuadMoment g t k ≤
      (1 / gridStep t k ^ 2) * ∫ s in a..b, (b - s) * (s - a) * g' s := by
    rw [hB]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (sq_pos_of_pos hτk) (by nlinarith))
      (intervalIntegral.integral_nonneg hab.le fun s hs ↦
        mul_nonneg (mul_nonneg (by linarith [hs.2]) (by linarith [hs.1])) (hpos s hs))
  have hcomb : (1 / gridStep t k) * (∫ s in a..b, (b - s) * g' s) -
      (1 / gridStep t k ^ 2) * (∫ s in a..b, (b - s) * (s - a) * g' s) =
      (1 / gridStep t k ^ 2) * ∫ s in a..b, (b - s) ^ 2 * g' s := by
    have hi1 := (Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun s ↦ b - s) a b).mul_continuousOn (hu ▸ hg')
    have hi2 := (Continuous.intervalIntegrable (μ := volume)
      (by fun_prop : Continuous fun s ↦ (b - s) * (s - a)) a b).mul_continuousOn (hu ▸ hg')
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← hτ_eq]; have hne := (sub_pos.mpr hab).ne'; field_simp; ring
  have hsq_low : g' a * ((b - a) ^ 3 / 3) ≤ ∫ s in a..b, (b - s) ^ 2 * g' s := by
    rw [← integral_right_sub_sq_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      (Continuous.intervalIntegrable (by fun_prop) a b)
      ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn (hu ▸ hg')) fun s hs ↦ by
      rw [mul_comm (g' a)]
      exact mul_le_mul_of_nonneg_left (hmono ⟨le_rfl, hab.le⟩ hs hs.1) (sq_nonneg _)
  have hA' : l21QuadAvg g t k - g a = (1 / gridStep t k) * ∫ s in a..b, (b - s) * g' s := by
    rw [l21QuadAvg_def, ← hτ_eq]; exact avg_sub_left_eq hab.ne (hu ▸ hg) (hu ▸ hg')
  have hmul := mul_le_mul_of_nonneg_left hsq_low (one_div_pos.mpr (sq_pos_of_pos hτk)).le
  rw [hτ_eq] at hmul
  have hlhs : (1 / gridStep t k ^ 2) * (g' a * (gridStep t k ^ 3 / 3)) =
      (1 / 3) * gridStep t k * g' a := by have hne := hτk.ne'; field_simp
  linarith

/-- Two-sided bounds on the quadratic quadrature moment correction `l21QuadMoment g t k` for a
$C^1$ weight $g$ with monotone derivative on $[t_{k-1}, t_k]$. -/
theorem l21QuadMoment_bounds {g g' : ℝ → ℝ} {t : ℕ → ℝ} (ht : StrictMono t)
    {k : ℕ} (hk1 : 1 ≤ k) (hg : ∀ s ∈ Icc (t (k - 1)) (t k), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (t (k - 1)) (t k)))
    (hmono : MonotoneOn g' (Icc (t (k - 1)) (t k))) :
    (gridStep t k ^ 2 / (6 * (gridStep t k + gridStep t (k + 1)))) * g' (t (k - 1)) ≤
        l21QuadMoment g t k ∧
      l21QuadMoment g t k ≤
        (gridStep t k ^ 2 / (6 * (gridStep t k + gridStep t (k + 1)))) * g' (t k) := by
  set a := t (k - 1); set b := t k
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos); have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hτk := gridStep_pos ht hk1; have hτk1 := gridStep_pos ht (by omega : 1 ≤ k + 1)
  have hτ_eq : b - a = gridStep t k := (gridStep_def t k).symm
  have hB : l21QuadMoment g t k = (1 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
      ∫ s in a..b, (b - s) * (s - a) * g' s := by
    rw [l21QuadMoment_def, integral_sub_midpoint_mul_eq (hu ▸ hg) (hu ▸ hg')]; ring
  have hpref : 0 < 1 / (gridStep t k * (gridStep t k + gridStep t (k + 1))) :=
    one_div_pos.mpr (mul_pos hτk (add_pos hτk hτk1))
  have hne1 := hτk.ne'; have hne2 := (add_pos hτk hτk1).ne'
  constructor
  · have hlow : g' a * ((b - a) ^ 3 / 6) ≤ ∫ s in a..b, (b - s) * (s - a) * g' s := by
      rw [← integral_quad_weight, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        (Continuous.intervalIntegrable (by fun_prop) a b)
        ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn (hu ▸ hg'))
        fun s hs ↦ by
        nlinarith [mul_nonneg (by linarith [hs.2] : 0 ≤ b - s) (by linarith [hs.1] : 0 ≤ s - a),
          hmono ⟨le_rfl, hab.le⟩ hs hs.1]
    have hm := mul_le_mul_of_nonneg_left hlow hpref.le; rw [hτ_eq, ← hB] at hm
    linarith [show (1 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
      (g' a * (gridStep t k ^ 3 / 6)) =
      (gridStep t k ^ 2 / (6 * (gridStep t k + gridStep t (k + 1)))) * g' a by field_simp]
  · have hhigh : (∫ s in a..b, (b - s) * (s - a) * g' s) ≤ g' b * ((b - a) ^ 3 / 6) := by
      rw [← integral_quad_weight, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn (hu ▸ hg'))
        (Continuous.intervalIntegrable (by fun_prop) a b) fun s hs ↦ by
        nlinarith [mul_nonneg (by linarith [hs.2] : 0 ≤ b - s) (by linarith [hs.1] : 0 ≤ s - a),
          hmono hs ⟨hab.le, le_rfl⟩ hs.2]
    have hm := mul_le_mul_of_nonneg_left hhigh hpref.le; rw [hτ_eq, ← hB] at hm
    linarith [show (1 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
      (g' b * (gridStep t k ^ 3 / 6)) =
      (gridStep t k ^ 2 / (6 * (gridStep t k + gridStep t (k + 1)))) * g' b by field_simp]

/-- Upper bound for the ratio-scaled quadratic moment `l21QuadMoment g t (j - 1) / gridRatio t j`
when $2 \le j$. -/
theorem l21QuadMoment_div_gridRatio_le {g g' : ℝ → ℝ} {t : ℕ → ℝ} (ht : StrictMono t)
    {j : ℕ} (hj2 : 2 ≤ j) (hg : ∀ s ∈ Icc (t (j - 2)) (t (j - 1)), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (t (j - 2)) (t (j - 1))))
    (hmono : MonotoneOn g' (Icc (t (j - 2)) (t (j - 1)))) :
    l21QuadMoment g t (j - 1) / gridRatio t j ≤
      (1 / (6 * gridRatio t j ^ 2 * (1 + gridRatio t j))) *
        gridStep t j * g' (t (j - 1)) := by
  have hj1 : 1 ≤ j - 1 := by omega
  have hsub1 : j - 1 - 1 = j - 2 := by omega
  have hb := (l21QuadMoment_bounds ht hj1 (hsub1.symm ▸ hg) (hsub1.symm ▸ hg')
    (hsub1.symm ▸ hmono)).2
  rw [show j - 1 + 1 = j by omega] at hb
  have hr := gridRatio_pos ht hj2; have hτ_prev := gridStep_pos ht hj1
  refine (div_le_div_of_nonneg_right hb hr.le).trans_eq ?_
  rw [gridStep_eq_mul_gridRatio ht hj2]
  have hne1 := hτ_prev.ne'; have hne2 := hr.ne'; have hne3 : 1 + gridRatio t j ≠ 0 := by linarith
  field_simp

/-- Strict monotonicity of the abstract composite $L2$-$1_\sigma$ quadrature kernel
`l21QuadKernel g t (k - 1) < l21QuadKernel g t k` for any weight $g$ with positive monotone
continuous derivative on $[t_0, t_m]$ when $r_{k-1} \ge 4036 / 10000$ (or $k = 2$). -/
theorem l21QuadKernel_strictMono {g g' : ℝ → ℝ} {t : ℕ → ℝ} (ht : StrictMono t)
    {m k : ℕ} (hk2 : 2 ≤ k) (hkm : k ≤ m)
    (hg : ∀ s ∈ Icc (t 0) (t m), HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (t 0) (t m)))
    (hpos : ∀ s ∈ Icc (t 0) (t m), 0 < g' s)
    (hmono : MonotoneOn g' (Icc (t 0) (t m)))
    (hr : k = 2 ∨ l21RatioThreshold ≤ gridRatio t (k - 1)) :
    l21QuadKernel g t (k - 1) < l21QuadKernel g t k := by
  set j : ℕ := k - 1; have hj1 : 1 ≤ j := by omega
  have hsub_j : Icc (t (j - 1)) (t j) ⊆ Icc (t 0) (t m) :=
    Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone (by omega))
  have hsub_k : Icc (t j) (t k) ⊆ Icc (t 0) (t m) :=
    Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone hkm)
  have h1 := l21QuadAvg_right_sub_ge ht hj1
    (fun s hs ↦ hg s (hsub_j hs)) (hg'.mono hsub_j) (hmono.mono hsub_j)
  have h2 := l21QuadAvg_sub_left_sub_l21QuadMoment_ge ht (k := k) (by omega)
    (by simpa [j] using fun s hs ↦ hg s (hsub_k hs))
    (by simpa [j] using hg'.mono hsub_k)
    (by simpa [j] using fun s hs ↦ (hpos s (hsub_k hs)).le)
    (by simpa [j] using hmono.mono hsub_k)
  simp only [show k - 1 = j by omega] at h2
  have hτj := gridStep_pos ht hj1; have hτk_pos := gridStep_pos ht (by omega : 1 ≤ k)
  have hrk := gridRatio_pos ht hk2
  have hτk : gridStep t k = gridRatio t k * gridStep t j := by
    simpa [j] using gridStep_eq_mul_gridRatio ht hk2
  have hg'_le : g' (t (j - 1)) ≤ g' (t j) :=
    hmono (hsub_j ⟨le_rfl, (ht (Nat.sub_lt hj1 one_pos)).le⟩)
      (hsub_j ⟨(ht (Nat.sub_lt hj1 one_pos)).le, le_rfl⟩) (ht (Nat.sub_lt hj1 one_pos)).le
  have hg'_pos : 0 < g' (t (j - 1)) := hpos _ (hsub_j ⟨le_rfl, (ht (Nat.sub_lt hj1 one_pos)).le⟩)
  have h2' : (gridRatio t k / 3) * gridStep t j * g' (t (j - 1)) ≤
      (l21QuadAvg g t k - g (t j)) - l21QuadMoment g t k := by
    have h2m := (mul_le_mul_of_nonneg_left hg'_le
      (by positivity : 0 ≤ (1 / 3) * gridStep t k)).trans h2
    rw [hτk] at h2m
    linarith [show (gridRatio t k / 3) * gridStep t j * g' (t (j - 1)) =
      (1 / 3) * (gridRatio t k * gridStep t j) * g' (t (j - 1)) by ring]
  have hBj := (l21QuadMoment_bounds ht hj1
    (fun s hs ↦ hg s (hsub_j hs)) (hg'.mono hsub_j) (hmono.mono hsub_j)).1
  rw [show j + 1 = k by omega] at hBj
  have h3 : (1 / (6 * gridRatio t k)) * gridStep t j * g' (t (j - 1)) ≤
      (1 + 1 / gridRatio t k) * l21QuadMoment g t j := by
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left hBj (by positivity : 0 ≤ 1 + 1 / gridRatio t k))
    rw [hτk]; have hne1 := hrk.ne'
    have hne2 : gridStep t j + gridRatio t k * gridStep t j ≠ 0 := by positivity
    field_simp; linarith
  have hamgm : 9 / 20 < gridRatio t k / 3 + 1 / (6 * gridRatio t k) := by
    rw [← sub_pos, show gridRatio t k / 3 + 1 / (6 * gridRatio t k) - 9 / 20 =
      (20 * (gridRatio t k - 27 / 40) ^ 2 + 71 / 80) / (60 * gridRatio t k) by
        have := hrk.ne'; field_simp; ring]
    positivity
  have hsum123 : (19 / 20) * gridStep t j * g' (t (j - 1)) <
      (l21QuadAvg g t k - l21QuadAvg g t j) + (1 + 1 / gridRatio t k) * l21QuadMoment g t j -
        l21QuadMoment g t k := by
    linarith [mul_lt_mul_of_pos_right hamgm (mul_pos hτj hg'_pos)]
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · change l21QuadKernel g t 1 < l21QuadKernel g t 2
    rw [l21QuadKernel_def, l21QuadKernel_def]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) - 1 = 1 by omega]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 19 / 20) hτj) hg'_pos,
      (hsum123 : (19 / 20) * gridStep t 1 * g' (t 0) < _),
      show l21QuadAvg g t 2 + l21QuadMoment g t 1 / gridRatio t 2 - l21QuadMoment g t 2 -
          (l21QuadAvg g t 1 - l21QuadMoment g t 1) =
        (l21QuadAvg g t 2 - l21QuadAvg g t 1) + (1 + 1 / gridRatio t 2) * l21QuadMoment g t 1 -
          l21QuadMoment g t 2 by ring]
  · have hsub_prev : Icc (t (j - 2)) (t (j - 1)) ⊆ Icc (t 0) (t m) :=
      Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone (by omega))
    have h4 := l21QuadMoment_div_gridRatio_le ht (j := j) (by omega)
      (fun s hs ↦ hg s (hsub_prev hs)) (hg'.mono hsub_prev) (hmono.mono hsub_prev)
    have h4' : l21QuadMoment g t (j - 1) / gridRatio t j <
        (3 / 4) * gridStep t j * g' (t (j - 1)) := by
      linarith [mul_lt_mul_of_pos_right (cub_ratio_inv_lt (hr.resolve_left (by omega)))
        (mul_pos hτj hg'_pos)]
    change l21QuadKernel g t j < l21QuadKernel g t k
    rw [l21QuadKernel_def, l21QuadKernel_def]
    simp only [show j ≠ 1 by omega, show k ≠ 1 by omega, ↓reduceIte]
    rw [show k - 1 = j from rfl]
    linarith [mul_pos (by norm_num : (0 : ℝ) < 19 / 20 - 3 / 4) (mul_pos hτj hg'_pos),
      show (l21QuadAvg g t k + l21QuadMoment g t j / gridRatio t k - l21QuadMoment g t k) -
        (l21QuadAvg g t j + l21QuadMoment g t (j - 1) / gridRatio t j - l21QuadMoment g t j) =
        ((l21QuadAvg g t k - l21QuadAvg g t j) + (1 + 1 / gridRatio t k) * l21QuadMoment g t j -
          l21QuadMoment g t k) - l21QuadMoment g t (j - 1) / gridRatio t j by ring]

end AbstractQuadratureBounds

/-! ### 2. Kernel Positivity, Diagonal Bounds, and $L1$ Comparison -/

section KernelPositivityAndBracketing

/-- Unconditional positivity of the nonuniform $L2$-$1_\sigma$ convolution kernel
$B_{n-k}^{(n)}$ ($1 \le k \le n$). -/
theorem l21Kernel_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < l21Kernel α t n k := by
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [l21Kernel_of_le_one α t hn1]; exact l21CoeffA_pos hα0 hα1 ht hk1 hkn
  · rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [l21Kernel_diag_of_two_le α t hn2]
      exact add_pos (l21CoeffA_diag_pos hα0 hα1 ht hk1)
        (div_pos (l21CoeffB_pos hα0 hα1 ht (n := k) (k := k - 1) (by omega) (by omega))
          (gridRatio_pos ht hn2))
    · have hge := l21CoeffA_sub_l21CoeffB_ge hα1 ht hk1 hlt
      have hr := gridRatio_pos ht (k := k + 1) (by omega)
      have hpos : 0 < (gridRatio t (k + 1) / (1 + gridRatio t (k + 1))) * l21CoeffA α t n k :=
        mul_pos (div_pos hr (by linarith)) (l21CoeffA_pos hα0 hα1 ht hk1 hkn)
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [l21Kernel_first_of_two_le α t hn2]; linarith
      · rw [l21Kernel_mid_of_two_le α t hk2 hlt]
        linarith [div_pos (l21CoeffB_pos hα0 hα1 ht (n := n) (k := k - 1) (by omega) (by omega))
          (gridRatio_pos ht hk2)]

/-- Unconditional strict diagonal lower bound
$\frac{4}{11 \Gamma(2 - \alpha)} \tau_n^{-\alpha} < B_0^{(n)}$ ($1 \le n$). -/
theorem l21Kernel_diag_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    (4 / 11) * (gridStep t n ^ (-α) / Real.Gamma (2 - α)) < l21Kernel α t n n := by
  have hτ := gridStep_pos ht hn; have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)
  have hd_gt : 4 / 11 < (1 - α / 2) ^ (1 - α) := by
    linarith [show 1 - α / 2 < (1 - α / 2) ^ (1 - α) by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 1 - α / 2)
        (by linarith) (by linarith) (by linarith : 1 - α < 1)]
  have hA_gt : (4 / 11) * (gridStep t n ^ (-α) / Real.Gamma (2 - α)) < l21CoeffA α t n n := by
    rw [l21CoeffA_diag hα0 hα1 ht hn, Real.rpow_neg hτ.le,
      show (1 - α / 2) ^ (1 - α) / (Real.Gamma (2 - α) * gridStep t n ^ α) =
        (1 - α / 2) ^ (1 - α) * ((gridStep t n ^ α)⁻¹ / Real.Gamma (2 - α)) by field_simp]
    exact mul_lt_mul_of_pos_right hd_gt (div_pos (inv_pos.mpr (Real.rpow_pos_of_pos hτ _)) hΓ)
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [l21Kernel_of_le_one α t hn1]; exact hA_gt
  · rw [l21Kernel_diag_of_two_le α t hn2]
    linarith [div_pos (l21CoeffB_pos hα0 hα1 ht (n := n) (k := n - 1) (by omega) (by omega))
      (gridRatio_pos ht hn2)]

/-- Unconditional diagonal comparison $\frac{4}{11} A_0^{(n)} \le B_0^{(n)}$ ($1 \le n$). -/
theorem l21Kernel_diag_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    (4 / 11) * l1Kernel α t n n ≤ l21Kernel α t n n := by
  rw [l1Kernel_diag hα1 ht hn]; exact (l21Kernel_diag_gt hα0 hα1 ht hn).le

/-- Uniform $L1$-comparison lower bound $\frac{4}{11} A_{n-k}^{(n)} \le B_{n-k}^{(n)}$
($1 \le k \le n$) whenever adjacent step ratios satisfy $r_j \ge 4 / 7$ for $2 \le j \le n$. -/
theorem l21Kernel_ge_four_elevenths_l1Kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    (4 / 11) * l1Kernel α t n k ≤ l21Kernel α t n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact l21Kernel_diag_ge hα0 hα1 ht hk1
  · have hn2 : 2 ≤ n := by omega
    have hA_ge : l1Kernel α t n k ≤ l21CoeffA α t n k := by
      rw [l1Kernel_eq_integral hα1, l21CoeffA_eq_integral (by linarith) ht hlt]
      refine div_le_div_of_nonneg_right ?_ (gridStep_pos ht hk1).le
      have hab := (ht (Nat.sub_lt hk1 one_pos)).le
      have hbx : t k < l21Offset α t n :=
        (ht.monotone (by omega : k ≤ n - 1)).trans_lt
          (t_prev_lt_l21Offset (by linarith) ht (by omega))
      have hxt := l21Offset_lt_t hα0 ht (by omega : 1 ≤ n)
      refine intervalIntegral.integral_mono_on hab
        ((continuousOn_rlKernel_sub (hbx.trans hxt)).intervalIntegrable_of_Icc hab)
        ((continuousOn_rlKernel_sub hbx).intervalIntegrable_of_Icc hab) fun s hs ↦
        (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (by linarith [hs.2]) (by linarith)).le
    have hrk1 := hr (k + 1) (by omega) (by omega)
    have hrat : 4 / 11 ≤ gridRatio t (k + 1) / (1 + gridRatio t (k + 1)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hsub := l21CoeffA_sub_l21CoeffB_ge hα1 ht hk1 hlt
    have h1 := (mul_le_mul_of_nonneg_left hA_ge (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hrat (l21CoeffA_pos hα0 hα1 ht hk1 hkn).le)
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [l21Kernel_first_of_two_le α t hn2]; linarith
    · rw [l21Kernel_mid_of_two_le α t hk2 hlt]
      linarith [div_pos (l21CoeffB_pos hα0 hα1 ht (n := n) (k := k - 1) (by omega) (by omega))
        (gridRatio_pos ht hk2)]

/-- Diagonal upper bound $B_0^{(n)} \le \frac{24}{11} A_0^{(n)}$ ($1 \le n$) whenever
$r_j \ge 4 / 7$ for $2 \le j \le n$. -/
theorem l21Kernel_diag_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    l21Kernel α t n n ≤ (24 / 11) * l1Kernel α t n n := by
  have hτ := gridStep_pos ht hn; have hΓ := Real.Gamma_pos_of_pos (by linarith : 0 < 2 - α)
  have hA1_pos := l1Kernel_pos hα1 ht hn le_rfl
  have hA_le : l21CoeffA α t n n ≤ l1Kernel α t n n := by
    rw [l21CoeffA_diag hα0 hα1 ht hn, l1Kernel_diag hα1 ht hn, Real.rpow_neg hτ.le,
      show (1 - α / 2) ^ (1 - α) / (Real.Gamma (2 - α) * gridStep t n ^ α) =
        (1 - α / 2) ^ (1 - α) * ((gridStep t n ^ α)⁻¹ / Real.Gamma (2 - α)) by field_simp]
    exact mul_le_of_le_one_left (div_pos (inv_pos.mpr (Real.rpow_pos_of_pos hτ _)) hΓ).le
      (Real.rpow_lt_one (by linarith) (by linarith) (by linarith)).le
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [l21Kernel_of_le_one α t hn1]; linarith
  · rw [l21Kernel_diag_of_two_le α t hn2]
    set a := t (n - 2); set b := t (n - 1); set x := l21Offset α t n
    have hab : a < b := ht (by omega)
    have hbx : b < x := t_prev_lt_l21Offset (by linarith) ht (by omega)
    have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
    have hτn1 := gridStep_pos ht (by omega : 1 ≤ n - 1)
    have hτ_eq : b - a = gridStep t (n - 1) := by rw [gridStep_def, show n - 1 - 1 = n - 2 by omega]
    have hB_ibp : l21CoeffB α t n (n - 1) =
        (1 / (gridStep t (n - 1) * (gridStep t (n - 1) + gridStep t n))) *
          ∫ s in a..b, (b - s) * (s - a) * (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) := by
      rw [l21CoeffB_def, show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega,
        integral_sub_midpoint_mul_eq
          (fun s hs ↦ hasDerivAt_rlKernel_sub (by rw [hu] at hs; linarith [hs.2]))
          (continuousOn_rlKernel_sub_deriv hab.le hbx)]; ring
    have hint_le : (∫ s in a..b,
          (b - s) * (s - a) * (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α))) ≤
        ((b - a) ^ 2 / 4) * rlKernel (1 - α) (x - b) := by
      have hftc : (∫ s in a..b, α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) =
          rlKernel (1 - α) (x - b) - rlKernel (1 - α) (x - a) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hasDerivAt_rlKernel_sub (by rw [hu] at hs; linarith [hs.2]))
          (continuousOn_rlKernel_sub_deriv hab.le hbx).intervalIntegrable
      have h1 : (∫ s in a..b,
            (b - s) * (s - a) * (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α))) ≤
          ∫ s in a..b, ((b - a) ^ 2 / 4) * (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) :=
        intervalIntegral.integral_mono_on hab.le
          ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn
            (continuousOn_rlKernel_sub_deriv hab.le hbx))
          (((continuousOn_rlKernel_sub_deriv hab.le hbx).const_mul _).intervalIntegrable)
          fun s hs ↦ mul_le_mul_of_nonneg_right
            (by nlinarith [sq_nonneg (s - (a + b) / 2)])
            (rlKernel_sub_deriv_pos hα0 hα1 (hs.2.trans_lt hbx)).le
      rw [intervalIntegral.integral_const_mul, hftc] at h1
      nlinarith [rlKernel_nonneg (sub_pos.mpr hα1) (by linarith : 0 ≤ x - a), sq_nonneg (b - a)]
    have hgb_le : rlKernel (1 - α) (x - b) ≤ 2 * l1Kernel α t n n := by
      rw [← mul_l21CoeffA_diag_eq_rlKernel hα0 hα1 ht (by omega),
        l21CoeffA_diag hα0 hα1 ht (by omega), l1Kernel_diag hα1 ht (by omega), Real.rpow_neg hτ.le]
      have hd : 0 < 1 - α / 2 := by linarith
      have hd_pow : (1 - α / 2) ^ (1 - α) / (1 - α / 2) = ((1 - α / 2) ^ α)⁻¹ := by
        rw [← Real.rpow_sub_one hd.ne', show 1 - α - 1 = -α by ring, Real.rpow_neg hd.le]
      have hd_gt : 1 / 2 < (1 - α / 2) ^ α := by
        linarith [show 1 - α / 2 < (1 - α / 2) ^ α by
          simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 1 - α / 2) hd (by linarith) hα1]
      have hinv_le : ((1 - α / 2) ^ α)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      have hcoef : ((1 - α) / (1 - α / 2)) * (1 - α / 2) ^ (1 - α) ≤ 2 := by
        rw [show ((1 - α) / (1 - α / 2)) * (1 - α / 2) ^ (1 - α) =
          (1 - α) * ((1 - α / 2) ^ (1 - α) / (1 - α / 2)) by ring, hd_pow]
        nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ (1 - α / 2) ^ α)]
      rw [show ((1 - α) / (1 - α / 2)) *
          ((1 - α / 2) ^ (1 - α) / (Real.Gamma (2 - α) * gridStep t n ^ α)) =
          (((1 - α) / (1 - α / 2)) * (1 - α / 2) ^ (1 - α)) *
            ((gridStep t n ^ α)⁻¹ / Real.Gamma (2 - α)) by field_simp]
      exact mul_le_mul_of_nonneg_right hcoef
        (div_pos (inv_pos.mpr (Real.rpow_pos_of_pos hτ _)) hΓ).le
    have hrn := hr n hn2 le_rfl
    have hb_div_le : l21CoeffB α t n (n - 1) / gridRatio t n ≤
        (1 / (2 * gridRatio t n * (1 + gridRatio t n))) * l1Kernel α t n n := by
      have hm1 : l21CoeffB α t n (n - 1) ≤
          (1 / (gridStep t (n - 1) * (gridStep t (n - 1) + gridStep t n))) *
            ((gridStep t (n - 1) ^ 2 / 4) * (2 * l1Kernel α t n n)) := by
        rw [hB_ibp]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hτ_eq]; exact hint_le.trans (mul_le_mul_of_nonneg_left hgb_le (by positivity))
      refine (div_le_div_of_nonneg_right hm1 (by linarith : 0 ≤ gridRatio t n)).trans_eq ?_
      rw [gridStep_eq_mul_gridRatio ht hn2]
      have hne1 := hτn1.ne'; have hne2 : gridRatio t n ≠ 0 := by linarith
      have hne3 : 1 + gridRatio t n ≠ 0 := by linarith
      field_simp; ring
    have hrat_le : 1 / (2 * gridRatio t n * (1 + gridRatio t n)) ≤ 49 / 88 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [hb_div_le.trans (mul_le_mul_of_nonneg_right hrat_le hA1_pos.le)]

end KernelPositivityAndBracketing

/-! ### 3. Dominant-Diagonal Separation and Strict Monotonicity -/

section KernelMonotonicityAndDominance

/-- Sharp pointwise upper bound for the subdiagonal kernel $B_1^{(n)}$ ($n \ge 2$) in terms of
$\omega_{1-\alpha}(t_{n-\sigma} - t_{n-1})$ and the step-ratio correction. -/
theorem l21Kernel_second_le_rlKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 2 ≤ n) :
    let x := l21Offset α t n
    let g' := fun s ↦ α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)
    l21Kernel α t n (n - 1) ≤
      rlKernel (1 - α) (x - t (n - 1)) -
        ((1 / 2) - if n = 2 then 0 else
            1 / (6 * gridRatio t (n - 1) ^ 2 * (1 + gridRatio t (n - 1)))) *
          gridStep t (n - 1) * g' (t (n - 1 - 1)) := by
  intro x g'
  set g : ℝ → ℝ := fun s ↦ rlKernel (1 - α) (x - s)
  have hbx : t (n - 1) < x := t_prev_lt_l21Offset (by linarith) ht (by omega)
  have hgap := l21QuadAvg_right_sub_ge (g := g) (g' := g') ht (k := n - 1) (by omega)
    (fun s hs ↦ hasDerivAt_rlKernel_sub (lt_of_le_of_lt hs.2 hbx))
    (uIcc_of_le (ht (by omega : n - 1 - 1 < n - 1)).le ▸
      continuousOn_rlKernel_sub_deriv (ht (by omega)).le hbx)
    (fun _ _ _ hs₂ h12 ↦ rlKernel_sub_deriv_mono hα0 hα1 h12 (lt_of_le_of_lt hs₂.2 hbx))
  have hA_eq : l21CoeffA α t n (n - 1) = l21QuadAvg g t (n - 1) := by
    rw [l21QuadAvg_def]; exact l21CoeffA_eq_integral (by linarith) ht (by omega)
  have hb1 : 0 < l21CoeffB α t n (n - 1) := l21CoeffB_pos hα0 hα1 ht (by omega) (by omega)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp only [↓reduceIte, sub_zero, show (2 : ℕ) - 1 = 1 by omega] at hgap hA_eq hb1 ⊢
    rw [l21Kernel_first_of_two_le α t (by omega), hA_eq]; linarith
  · simp only [show n ≠ 2 by omega, ↓reduceIte]
    rw [l21Kernel_mid_of_two_le α t (by omega) (by omega), hA_eq]
    have hb2 := l21QuadMoment_div_gridRatio_le (g := g) (g' := g') ht (j := n - 1) (by omega)
      (fun s hs ↦ hasDerivAt_rlKernel_sub
        (lt_of_le_of_lt hs.2 ((ht (by omega : n - 1 - 1 < n - 1)).trans hbx)))
      (uIcc_of_le (ht (by omega : n - 1 - 2 < n - 1 - 1)).le ▸
        continuousOn_rlKernel_sub_deriv (ht (by omega)).le ((ht (by omega)).trans hbx))
      (fun _ _ _ hs₂ h12 ↦ rlKernel_sub_deriv_mono hα0 hα1 h12
        (lt_of_le_of_lt hs₂.2 ((ht (by omega)).trans hbx)))
    have hb2_eq : l21CoeffB α t n (n - 1 - 1) = l21QuadMoment g t (n - 1 - 1) := by
      simp [l21QuadMoment_def, l21CoeffB_def, g, x]
    rw [← hb2_eq] at hb2; linarith

/-- Slope-increment bound
$\frac{1}{2} \tau_{n-1} g'(t_{n-2}) < \frac{\alpha}{2} \omega_{1-\alpha}(t_{n-\sigma} - t_{n-1})$
for $2 \le n$. -/
theorem half_gridStep_mul_rlKernel_deriv_lt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2) * gridStep t (n - 1) *
        (α * (l21Offset α t n - t (n - 1 - 1)) ^ (-α - 1) / Real.Gamma (1 - α)) <
      (α / 2) * rlKernel (1 - α) (l21Offset α t n - t (n - 1)) := by
  set x := l21Offset α t n; set u := x - t (n - 1 - 1)
  have hbx : t (n - 1) < x := t_prev_lt_l21Offset (by linarith) ht (by omega)
  have hstep_lt : gridStep t (n - 1) < u := by rw [gridStep_def]; linarith
  have hu : 0 < u := lt_trans (gridStep_pos ht (k := n - 1) (by omega)) hstep_lt
  have h1 : (1 / 2) * gridStep t (n - 1) * (α * u ^ (-α - 1) / Real.Gamma (1 - α)) <
      (α / 2) * rlKernel (1 - α) u := by
    rw [rlKernel_def, show 1 - α - 1 = -α by ring, Real.rpow_sub_one hu.ne',
      show (1 / 2) * gridStep t (n - 1) * (α * (u ^ (-α) / u) / Real.Gamma (1 - α)) =
        (gridStep t (n - 1) / u) * ((α / 2) * (u ^ (-α) / Real.Gamma (1 - α))) by field_simp]
    exact mul_lt_of_lt_one_left
      (mul_pos (by linarith) (div_pos (Real.rpow_pos_of_pos hu _)
        (Real.Gamma_pos_of_pos (by linarith)))) ((div_lt_one hu).mpr hstep_lt)
  have h2 := mul_lt_mul_of_pos_left
    (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith) (sub_pos.mpr hbx)
      (sub_lt_sub_left (ht (by omega : n - 1 - 1 < n - 1)) x)) (by linarith : 0 < α / 2)
  linarith

/-- Dominant-diagonal separation $\frac{1 - \alpha}{1 - \alpha / 2} B_0^{(n)} - B_1^{(n)} > 0$
for $2 \le n$ whenever $r_j \ge 4 / 7$ for $2 \le j \le n$. -/
theorem l21Kernel_first_gt_second {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 2 ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    0 < ((1 - α) / (1 - α / 2)) * l21Kernel α t n n - l21Kernel α t n (n - 1) := by
  have hup := l21Kernel_second_le_rlKernel hα0 hα1 ht hn; dsimp only at hup
  have hbx : t (n - 1) < l21Offset α t n := t_prev_lt_l21Offset (by linarith) ht (by omega)
  have hextra : 0 < ((1 - α) / (1 - α / 2)) * (l21CoeffB α t n (n - 1) / gridRatio t n) :=
    mul_pos (div_pos (by linarith) (by linarith))
      (div_pos (l21CoeffB_pos hα0 hα1 ht (by omega) (by omega)) (gridRatio_pos ht hn))
  rw [l21Kernel_diag_of_two_le α t hn, mul_add,
    mul_l21CoeffA_diag_eq_rlKernel hα0 hα1 ht (by omega)]
  have hpos_fac : 0 < gridStep t (n - 1) *
      (α * (l21Offset α t n - t (n - 1 - 1)) ^ (-α - 1) / Real.Gamma (1 - α)) :=
    mul_pos (gridStep_pos ht (by omega))
      (rlKernel_sub_deriv_pos hα0 hα1 ((ht (by omega : n - 1 - 1 < n - 1)).trans hbx))
  have hcoef : 0 < (1 / 2 : ℝ) - if n = 2 then 0 else
      1 / (6 * gridRatio t (n - 1) ^ 2 * (1 + gridRatio t (n - 1))) := by
    split_ifs with hn2
    · norm_num
    · linarith [cub_ratio_inv_lt_half (hr (n - 1) (by omega) (by omega))]
  nlinarith

/-- Rearranged diagonal-dominance inequality
$\frac{\sigma}{1 - \sigma} B_0^{(n)} < B_0^{(n)} - B_1^{(n)}$ for $2 \le n$ whenever
$r_j \ge 4 / 7$ for $2 \le j \le n$. -/
theorem l21Kernel_sub_prev_gt {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 2 ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    (l21Sigma α / (1 - l21Sigma α)) * l21Kernel α t n n <
      l21Kernel α t n n - l21Kernel α t n (n - 1) := by
  have h := l21Kernel_first_gt_second hα0 hα1 ht hn hr
  rw [l21Sigma_def]
  have hid : 1 - (α / 2) / (1 - α / 2) = (1 - α) / (1 - α / 2) := by
    have hne : 2 - α ≠ 0 := by linarith
    rw [show 1 - α / 2 = (2 - α) / 2 by ring]; field_simp; ring
  linarith [show (α / 2 / (1 - α / 2)) * l21Kernel α t n n =
    l21Kernel α t n n - ((1 - α) / (1 - α / 2)) * l21Kernel α t n n by rw [← hid]; ring]

/-- Strict monotonicity $B_{n-k+1}^{(n)} < B_{n-k}^{(n)}$ ($2 \le k \le n$) under
$r_j \ge 4036 / 10000$. -/
theorem l21Kernel_strictMono_of_threshold {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → l21RatioThreshold ≤ gridRatio t j) :
    l21Kernel α t n (k - 1) < l21Kernel α t n k := by
  set x := l21Offset α t n
  have hbx : t (n - 1) < x := t_prev_lt_l21Offset (by linarith) ht (by omega)
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hup := l21Kernel_second_le_rlKernel hα0 hα1 ht hk2; dsimp only at hup
    have hrel := half_gridStep_mul_rlKernel_deriv_lt hα0 hα1 ht hk2
    have heq : l21CoeffA α t k k =
        ((1 - α / 2) / (1 - α)) * rlKernel (1 - α) (x - t (k - 1)) := by
      have h1 : 1 - α ≠ 0 := by linarith
      have h2 : 1 - α / 2 ≠ 0 := by linarith
      have h2α : 2 - α ≠ 0 := by linarith
      calc l21CoeffA α t k k
          = ((1 - α / 2) / (1 - α)) * (((1 - α) / (1 - α / 2)) * l21CoeffA α t k k) := by
              field_simp [h1, h2, h2α]
        _ = ((1 - α / 2) / (1 - α)) * rlKernel (1 - α) (x - t (k - 1)) := by
            rw [mul_l21CoeffA_diag_eq_rlKernel hα0 hα1 ht (n := k) (by omega)]
    have hcoef1 : α / 2 < (1 - α / 2) / (1 - α) - 1 := by
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by linarith)]; nlinarith
    have hgap1 : (1 / 2) * gridStep t (k - 1) *
        (α * (x - t (k - 1 - 1)) ^ (-α - 1) / Real.Gamma (1 - α)) <
        l21CoeffA α t k k - rlKernel (1 - α) (x - t (k - 1)) := by
      rw [heq]
      nlinarith [mul_lt_mul_of_pos_right hcoef1 (rlKernel_pos (sub_pos.mpr hα1) (sub_pos.mpr hbx))]
    have hextra := div_pos (l21CoeffB_pos hα0 hα1 ht (n := k) (k := k - 1) (by omega) (by omega))
      (gridRatio_pos ht hk2)
    have hpos_fac : 0 < gridStep t (k - 1) *
        (α * (x - t (k - 1 - 1)) ^ (-α - 1) / Real.Gamma (1 - α)) :=
      mul_pos (gridStep_pos ht (by omega))
        (rlKernel_sub_deriv_pos hα0 hα1 ((ht (by omega : k - 1 - 1 < k - 1)).trans hbx))
    have hrat : (if k = 2 then (0 : ℝ) else
        1 / (6 * gridRatio t (k - 1) ^ 2 * (1 + gridRatio t (k - 1)))) < 1 := by
      split_ifs with hk_eq
      · norm_num
      · linarith [cub_ratio_inv_lt (hr (k - 1) (by omega) (by omega))]
    rw [l21Kernel_diag_of_two_le α t hk2]; nlinarith
  · rw [l21Kernel_eq_l21QuadKernel (by linarith) ht (by omega) (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht (by omega) hlt]
    refine l21QuadKernel_strictMono (g' := fun s ↦ α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α))
      ht (m := n - 1) hk2 (by omega)
      (fun s hs ↦ hasDerivAt_rlKernel_sub (lt_of_le_of_lt hs.2 hbx))
      (uIcc_of_le (ht.monotone (Nat.zero_le (n - 1))) ▸
        continuousOn_rlKernel_sub_deriv (ht.monotone (Nat.zero_le _)) hbx)
      (fun s hs ↦ rlKernel_sub_deriv_pos hα0 hα1 (lt_of_le_of_lt hs.2 hbx))
      (fun _ _ _ hs₂ h12 ↦ rlKernel_sub_deriv_mono hα0 hα1 h12 (lt_of_le_of_lt hs₂.2 hbx)) ?_
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · exact Or.inl rfl
    · exact Or.inr (hr (k - 1) (by omega) (by omega))

/-- Strict monotonicity of the nonuniform $L2$-$1_\sigma$ convolution kernels when
$r_j \ge 4 / 7$: $B_{n-k+1}^{(n)} < B_{n-k}^{(n)}$ for $2 \le k \le n$. -/
theorem l21Kernel_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hr : ∀ j, 2 ≤ j → j ≤ n → 4 / 7 ≤ gridRatio t j) :
    l21Kernel α t n (k - 1) < l21Kernel α t n k :=
  l21Kernel_strictMono_of_threshold hα0 hα1 ht hk2 hkn fun j hj2 hjn ↦
    (by rw [l21RatioThreshold_def]; norm_num : l21RatioThreshold ≤ 4 / 7).trans (hr j hj2 hjn)

end KernelMonotonicityAndDominance

end NumericalAnalysis
