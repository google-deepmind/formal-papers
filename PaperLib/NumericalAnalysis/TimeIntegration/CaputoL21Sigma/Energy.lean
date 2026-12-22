module

public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma.Monotonicity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonuniform $L2$-$1_\sigma$ Caputo Discretization: Modified Energy Kernels and Antitonicity

Defines the modified discrete energy convolution kernels $C_{n-k}^{(n)}$ ($1 \le k \le n$) and
the nonnegative discrete history energy functional $\mathcal{G}[v^n]$ associated with the
variable-step Alikhanov $L2$-$1_\sigma$ operator $\tilde{\mathbb{D}}_\tau^\alpha$, and establishes
the structural properties required for discrete energy dissipation whenever adjacent time-step
ratios satisfy $r_k \ge r_* = 4036 / 10000$:

- exact diagonal bridge
  `NumericalAnalysis.l21Kernel_diag_eq_half_l21EnergyKernel`:
  $B_0^{(n)} = \frac{1}{2} C_0^{(n)} + \frac{\alpha}{2 - \alpha} a_0^{(n)}$;
- positivity `NumericalAnalysis.l21EnergyKernel_pos`, strict monotonicity
  `NumericalAnalysis.l21EnergyKernel_strictMono`, and functional nonnegativity
  `NumericalAnalysis.l21EnergyFunctional_nonneg`;
- cross-level antitonicity of the initial modified kernel
  `NumericalAnalysis.l21EnergyKernel_first_le_prev` ($C_{n-1}^{(n)} \le C_{n-2}^{(n-1)}$) and of
  adjacent modified kernel differences `NumericalAnalysis.l21EnergyKernel_diff_antitone`
  ($C_{n-j-1}^{(n)} - C_{n-j}^{(n)} \le C_{n-j-2}^{(n-1)} - C_{n-j-1}^{(n-1)}$).

## Main declarations

- `NumericalAnalysis.l21EnergyKernel`, `NumericalAnalysis.l21EnergyKernel_def`,
  `NumericalAnalysis.l21EnergyKernel_offdiag`, `NumericalAnalysis.l21EnergyKernel_diag_of_le_one`,
  `NumericalAnalysis.l21EnergyKernel_diag_of_two_le`,
  `NumericalAnalysis.l21Kernel_diag_eq_half_l21EnergyKernel`.
- `NumericalAnalysis.l21EnergyFunctional`, `NumericalAnalysis.l21EnergyFunctional_def`,
  `NumericalAnalysis.l21EnergyFunctional_zero`.
- `NumericalAnalysis.l21EnergyKernel_pos`, `NumericalAnalysis.l21EnergyKernel_strictMono`,
  `NumericalAnalysis.l21EnergyFunctional_nonneg`.
- `NumericalAnalysis.l21EnergyKernel_first_le_prev`,
  `NumericalAnalysis.l21EnergyKernel_diff_antitone`.

## References

* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. Modified Energy Kernels and Functional Definitions -/

section EnergyDefinitions

/-- Modified discrete energy convolution kernel $C_{n-k}^{(n)}$ ($1 \le k \le n$). -/
noncomputable def l21EnergyKernel (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if k = n then
    if n ≤ 1 then (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n
    else (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n +
      2 * l21CoeffB α t n (n - 1) / gridRatio t n
  else l21Kernel α t n k

/-- Definitional unfolding of `NumericalAnalysis.l21EnergyKernel`. -/
theorem l21EnergyKernel_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l21EnergyKernel α t n k =
      if k = n then
        if n ≤ 1 then (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n
        else (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n +
          2 * l21CoeffB α t n (n - 1) / gridRatio t n
      else l21Kernel α t n k := by rfl

/-- Off-diagonal evaluation of `l21EnergyKernel`. -/
@[simp, grind =] theorem l21EnergyKernel_offdiag (α : ℝ) (t : ℕ → ℝ) {n k : ℕ} (hkn : k ≠ n) :
    l21EnergyKernel α t n k = l21Kernel α t n k := by simp [l21EnergyKernel_def, hkn]

/-- Diagonal evaluation of `l21EnergyKernel` for $n \le 1$. -/
theorem l21EnergyKernel_diag_of_le_one (α : ℝ) (t : ℕ → ℝ) {n : ℕ} (hn : n ≤ 1) :
    l21EnergyKernel α t n n = (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n := by
  simp [l21EnergyKernel_def, hn]

/-- Diagonal evaluation of `l21EnergyKernel` for $n \ge 2$. -/
theorem l21EnergyKernel_diag_of_two_le (α : ℝ) (t : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    l21EnergyKernel α t n n =
      (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n +
        2 * l21CoeffB α t n (n - 1) / gridRatio t n := by
  rw [l21EnergyKernel_def]; split_ifs <;> first | rfl | omega

/-- Exact decomposition $B_0^{(n)} = \frac{1}{2} C_0^{(n)} + \frac{\alpha}{2 - \alpha} a_0^{(n)}$.
-/
theorem l21Kernel_diag_eq_half_l21EnergyKernel {α : ℝ} (hα : α ≠ 2) (t : ℕ → ℝ) (n : ℕ) :
    l21Kernel α t n n =
      (1 / 2) * l21EnergyKernel α t n n + (α * l21CoeffA α t n n) / (2 - α) := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rcases le_or_gt n 1 with hn1 | hn2
  · rw [l21Kernel_of_le_one α t hn1, l21EnergyKernel_diag_of_le_one α t hn1]; field_simp; ring
  · rw [l21Kernel_diag_of_two_le α t hn2, l21EnergyKernel_diag_of_two_le α t hn2]; field_simp; ring

/-- Nonnegative discrete history energy functional $\mathcal{G}[v^n]$. -/
noncomputable def l21EnergyFunctional (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else
    (1 / 2) * ∑ j ∈ Finset.Icc 1 (n - 1),
      (l21EnergyKernel α t n (j + 1) - l21EnergyKernel α t n j) *
        (∑ l ∈ Finset.Icc (j + 1) n, v l) ^ 2 +
      (1 / 2) * l21EnergyKernel α t n 1 * (∑ l ∈ Finset.Icc 1 n, v l) ^ 2

/-- Definitional unfolding of `NumericalAnalysis.l21EnergyFunctional`. -/
theorem l21EnergyFunctional_def (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) :
    l21EnergyFunctional α t v n =
      if n = 0 then 0
      else
        (1 / 2) * ∑ j ∈ Finset.Icc 1 (n - 1),
          (l21EnergyKernel α t n (j + 1) - l21EnergyKernel α t n j) *
            (∑ l ∈ Finset.Icc (j + 1) n, v l) ^ 2 +
          (1 / 2) * l21EnergyKernel α t n 1 * (∑ l ∈ Finset.Icc 1 n, v l) ^ 2 := by rfl

/-- At `n = 0`, `l21EnergyFunctional α t v 0 = 0`. -/
@[simp, grind =] theorem l21EnergyFunctional_zero (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) :
    l21EnergyFunctional α t v 0 = 0 := by simp [l21EnergyFunctional_def]

end EnergyDefinitions

/-! ### 2. Positivity, Strict Monotonicity, and Cross-Level Kernel Antitonicity -/

section EnergyKernelProperties

private lemma cub_ratio_inv_lt {r : ℝ} (hr : l21RatioThreshold ≤ r) :
    1 / (6 * r ^ 2 * (1 + r)) < 3 / 4 := by
  rw [l21RatioThreshold_def] at hr
  have hr0 : 0 < r := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have h1 := sq_le_sq' (by linarith) hr
  have h2 := mul_le_mul h1 (by linarith : 1 + (4036 / 10000 : ℝ) ≤ 1 + r)
    (by positivity) (by positivity)
  linarith

private lemma four_sub_div_mul_l21CoeffA_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    (4 * (1 - α) / (2 - α)) * l21CoeffA α t n n =
      2 * rlKernel (1 - α) (l21Offset α t n - t (n - 1)) := by
  have hne : 2 - α ≠ 0 := by linarith
  have hid : 4 * (1 - α) / (2 - α) = 2 * ((1 - α) / (1 - α / 2)) := by
    rw [show 1 - α / 2 = (2 - α) / 2 by ring]; field_simp; ring
  rw [hid, mul_assoc, mul_l21CoeffA_diag_eq_rlKernel hα0 hα1 ht hn]

/-- Positivity of the modified energy kernel $C_{n-k}^{(n)}$ ($1 \le k \le n$). -/
theorem l21EnergyKernel_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < l21EnergyKernel α t n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hcoef : 0 < (4 * (1 - α) / (2 - α)) * l21CoeffA α t k k :=
      mul_pos (div_pos (by linarith) (by linarith)) (l21CoeffA_diag_pos hα0 hα1 ht hk1)
    rcases le_or_gt k 1 with hk_le | hk2
    · rw [l21EnergyKernel_diag_of_le_one α t hk_le]; exact hcoef
    · rw [l21EnergyKernel_diag_of_two_le α t hk2]
      exact add_pos hcoef (div_pos
        (mul_pos two_pos (l21CoeffB_pos hα0 hα1 ht (n := k) (k := k - 1) (by omega) (by omega)))
        (gridRatio_pos ht hk2))
  · rw [l21EnergyKernel_offdiag α t hlt.ne]; exact l21Kernel_pos hα0 hα1 ht hk1 hkn

/-- Strict monotonicity $C_{n-j}^{(n)} < C_{n-j-1}^{(n)}$ ($1 \le j \le n - 1$) under
$r_k \ge 4036 / 10000$. -/
theorem l21EnergyKernel_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyKernel α t n j < l21EnergyKernel α t n (j + 1) := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le hjn with rfl | hlt
  · rw [show n - 1 + 1 = n by omega, l21EnergyKernel_offdiag α t (by omega),
      l21EnergyKernel_diag_of_two_le α t hn2, four_sub_div_mul_l21CoeffA_eq hα0 hα1 ht (by omega)]
    have hup := l21Kernel_second_le_rlKernel hα0 hα1 ht hn2; dsimp only at hup
    have hrel := half_gridStep_mul_rlKernel_deriv_lt hα0 hα1 ht hn2
    have hbx : t (n - 1) < l21Offset α t n := t_prev_lt_l21Offset (by linarith) ht (by omega)
    have hg_pos := rlKernel_pos (sub_pos.mpr hα1) (sub_pos.mpr hbx)
    have hextra := div_pos
      (mul_pos two_pos (l21CoeffB_pos hα0 hα1 ht (n := n) (k := n - 1) (by omega) (by omega)))
      (gridRatio_pos ht hn2)
    have hpos_fac : 0 < gridStep t (n - 1) *
        (α * (l21Offset α t n - t (n - 1 - 1)) ^ (-α - 1) / Real.Gamma (1 - α)) :=
      mul_pos (gridStep_pos ht (by omega))
        (rlKernel_sub_deriv_pos hα0 hα1 ((ht (by omega : n - 1 - 1 < n - 1)).trans hbx))
    have hrat : (if n = 2 then (0 : ℝ) else
        1 / (6 * gridRatio t (n - 1) ^ 2 * (1 + gridRatio t (n - 1)))) < 1 := by
      split_ifs with hn_eq
      · norm_num
      · linarith [cub_ratio_inv_lt (hr (n - 1) (by omega) (by omega))]
    nlinarith
  · rw [l21EnergyKernel_offdiag α t (by omega), l21EnergyKernel_offdiag α t (by omega)]
    simpa using l21Kernel_strictMono_of_threshold hα0 hα1 ht (k := j + 1) (by omega) (by omega) hr

/-- Nonnegativity of `l21EnergyFunctional` whenever adjacent step ratios satisfy
$r_k \ge 4036 / 10000$. -/
theorem l21EnergyFunctional_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (v : ℕ → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    0 ≤ l21EnergyFunctional α t v n := by
  rw [l21EnergyFunctional_def]; split_ifs with hn0
  · exact le_rfl
  · refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj ↦ ?_))
      (mul_nonneg (mul_nonneg (by norm_num)
        (l21EnergyKernel_pos hα0 hα1 ht (n := n) le_rfl (by omega)).le) (sq_nonneg _))
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (sub_pos.mpr (l21EnergyKernel_strictMono hα0 hα1 ht hj.1 hj.2 hr)).le
      (sq_nonneg _)

private lemma rpow_le_weighted_arith {z α : ℝ} (hz : 0 ≤ z) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    z ^ α ≤ (1 - α) + α * z := by
  simpa using Real.geom_mean_le_arith_mean2_weighted (p₁ := 1) (p₂ := z)
    (by linarith) hα0 zero_le_one hz (by ring)

private lemma log_bound_small {q p : ℝ} (hq : 0 < q)
    (h : q ^ (5 : ℕ) ≤ 2.71 ^ (9 : ℕ) ∧ p = 9 / 5
      ∨ q ^ (3 : ℕ) ≤ 2.71 ^ (5 : ℕ) ∧ p = 5 / 3
      ∨ q ^ (2 : ℕ) ≤ 2.71 ^ (3 : ℕ) ∧ p = 3 / 2) :
    Real.log q ≤ p := by
  rw [Real.log_le_iff_le_exp hq]
  have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rcases h with ⟨hq5, rfl⟩ | ⟨hq3, rfl⟩ | ⟨hq2, rfl⟩
  · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (Real.exp_pos _).le ?_
    rw [← exp_natCast_mul]; norm_num
    exact hq5.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num) |>.le.trans_eq
      (by rw [← exp_natCast_mul]; norm_num))
  · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (Real.exp_pos _).le ?_
    rw [← exp_natCast_mul]; norm_num
    exact hq3.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num) |>.le.trans_eq
      (by rw [← exp_natCast_mul]; norm_num))
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.exp_pos _).le ?_
    rw [← exp_natCast_mul]; norm_num
    exact hq2.trans (pow_lt_pow_left₀ he (by norm_num) (by norm_num) |>.le.trans_eq
      (by rw [← exp_natCast_mul]; norm_num))

private lemma rescaled_avg_le_seven_sixths {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hr : 2 / 5 ≤ r) :
    let d := 1 - α / 2
    let c := d * r
    ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) ≤ (7 / 6) * d ^ (-α) := by
  intro d c
  have hd : 0 < d := by dsimp [d]; linarith
  have hc : 0 < c := mul_pos hd (by linarith)
  have h1α : 0 < 1 - α := by linarith
  have hftc1 : (∫ u in (0 : ℝ)..1, (u + c) ^ (-α)) =
      ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) := by
    have hcomp : (∫ u in (0 : ℝ)..1, (u + c) ^ (-α)) = ∫ v in c..(1 + c), v ^ (-α) := by
      simpa [zero_add] using
        (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1)
          (fun v : ℝ ↦ v ^ (-α)) c)
    rw [hcomp, integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ 1 / (x + c)) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_id.add continuousOn_const) fun u hu ↦ by
      have : 0 ≤ u := hu.1; change u + c ≠ 0; linarith
  have hftc_log : (∫ u in (0 : ℝ)..1, 1 / (u + c)) = Real.log ((1 + c) / c) := by
    have hd_log : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ Real.log (x + c)) (1 / (u + c)) u :=
      fun u hu ↦ by
        rw [uIcc_of_le zero_le_one] at hu
        simpa [one_div] using ((hasDerivAt_id' u).add_const c).log (by linarith [hu.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log
      (hcont_inv.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      zero_add, Real.log_div (by linarith) hc.ne']
  have hint_le : d ^ α * ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) ≤
      (1 - α) + α * d * Real.log ((1 + c) / c) := by
    rw [mul_div_assoc, ← hftc1, ← intervalIntegral.integral_const_mul]
    have hcont_rpow : ContinuousOn (fun x : ℝ ↦ (x + c) ^ (-α)) (Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun u hu ↦ Or.inl
        (by have : 0 ≤ u := hu.1; change u + c ≠ 0; linarith)
    have hle := intervalIntegral.integral_mono_on zero_le_one
      ((hcont_rpow.const_mul (d ^ α)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (((continuousOn_const (c := 1 - α)).add
        (hcont_inv.const_mul (α * d))).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      fun u hu ↦ by
        have huc : 0 < u + c := by linarith [hu.1]
        have hrw : d ^ α * (u + c) ^ (-α) = (d / (u + c)) ^ α := by
          rw [Real.rpow_neg huc.le, ← inv_rpow huc.le,
            ← Real.mul_rpow hd.le (inv_nonneg.mpr huc.le), div_eq_mul_inv]
        change d ^ α * (u + c) ^ (-α) ≤ (1 - α) + α * d * (1 / (u + c))
        rw [hrw]
        exact (rpow_le_weighted_arith (div_nonneg hd.le huc.le) hα0.le hα1.le).trans_eq (by ring)
    dsimp only [Pi.add_apply] at hle
    rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
      ((hcont_inv.const_mul (α * d)).intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const, sub_zero, one_smul] at hle
    simp_rw [intervalIntegral.integral_const_mul, hftc1, hftc_log] at hle
    rw [intervalIntegral.integral_const_mul, hftc1]
    linarith
  have hval_le : (1 - α) + α * d * Real.log ((1 + c) / c) ≤ 7 / 6 := by
    have hqc_pos : 0 < (1 + c) / c := div_pos (by linarith) hc
    have hαd : 0 ≤ α * d := mul_nonneg hα0.le hd.le
    rcases le_or_gt α (1 / 2) with hα_half | hα_half
    · have hc_ge : 3 / 10 ≤ c := by dsimp [c, d]; nlinarith
      have hq_le : (1 + c) / c ≤ 13 / 3 := by rw [div_le_iff₀ hc]; linarith
      have hlog : Real.log ((1 + c) / c) ≤ 3 / 2 :=
        (Real.log_le_log hqc_pos hq_le).trans
          (log_bound_small (by norm_num) (Or.inr (Or.inr ⟨by norm_num, rfl⟩)))
      have hm := mul_le_mul_of_nonneg_left hlog hαd
      dsimp [d] at hm ⊢; nlinarith [sq_nonneg (α - 1 / 3)]
    · rcases le_or_gt α (3 / 4) with hα_34 | hα_34
      · have hc_ge : 1 / 4 ≤ c := by dsimp [c, d]; nlinarith
        have hq_le : (1 + c) / c ≤ 5 := by rw [div_le_iff₀ hc]; linarith
        have hlog : Real.log ((1 + c) / c) ≤ 5 / 3 :=
          (Real.log_le_log hqc_pos hq_le).trans
            (log_bound_small (by norm_num) (Or.inr (Or.inl ⟨by norm_num, rfl⟩)))
        have hm := mul_le_mul_of_nonneg_left hlog hαd
        dsimp [d] at hm ⊢; nlinarith [sq_nonneg (α - 2 / 5)]
      · have hc_ge : 1 / 5 ≤ c := by dsimp [c, d]; nlinarith
        have hq_le : (1 + c) / c ≤ 6 := by rw [div_le_iff₀ hc]; linarith
        have hlog : Real.log ((1 + c) / c) ≤ 9 / 5 :=
          (Real.log_le_log hqc_pos hq_le).trans
            (log_bound_small (by norm_num) (Or.inl ⟨by norm_num, rfl⟩))
        have hm := mul_le_mul_of_nonneg_left hlog hαd
        dsimp [d] at hm ⊢; nlinarith [sq_nonneg (α - 3 / 4)]
  have hd_pos : 0 < d ^ α := Real.rpow_pos_of_pos hd _
  have hm := mul_le_mul_of_nonneg_left (hint_le.trans hval_le) (Real.rpow_pos_of_pos hd (-α)).le
  rw [Real.rpow_neg hd.le] at hm ⊢
  have hne := hd_pos.ne'
  calc
    ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)
      = (d ^ α)⁻¹ * (d ^ α * ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) := by field_simp
    _ ≤ (d ^ α)⁻¹ * (7 / 6) := hm
    _ = (7 / 6) * (d ^ α)⁻¹ := mul_comm _ _

private lemma three_quarters_prev_add_five_quarters_gt_l21CoeffA {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t) {n : ℕ} (hn3 : 3 ≤ n)
    (hr : 2 / 5 ≤ gridRatio t n) :
    l21CoeffA α t n (n - 1) <
      (3 / 4) * rlKernel (1 - α) (l21Offset α t (n - 1) - t (n - 2)) +
        (5 / 4) * rlKernel (1 - α) (l21Offset α t n - t (n - 2)) := by
  set τ := gridStep t (n - 1); set r := gridRatio t n; set d := 1 - α / 2; set c := d * r
  have hτ : 0 < τ := gridStep_pos ht (by omega)
  have hd : 0 < d := by dsimp [d]; linarith
  have hc : 0 < c := mul_pos hd (by linarith)
  have h1α : 0 < 1 - α := by linarith
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hΓ2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α.ne'
  have hx1 : l21Offset α t (n - 1) - t (n - 2) = d * τ := by
    simpa [d, τ, show n - 1 - 1 = n - 2 by omega] using l21Offset_sub_prev α t (n - 1)
  have hx2_end : l21Offset α t n - t (n - 1) = c * τ := by
    rw [l21Offset_sub_prev, gridStep_eq_mul_gridRatio ht (by omega)]; dsimp [c, d, r, τ]; ring
  have hx2_start : l21Offset α t n - t (n - 2) = (1 + c) * τ := by
    have hstep : t (n - 1) - t (n - 2) = τ := by
      rw [show τ = gridStep t (n - 1) from rfl, gridStep_def, show n - 1 - 1 = n - 2 by omega]
    linarith
  have hfac : 0 < τ ^ (-α) / Real.Gamma (1 - α) := div_pos (Real.rpow_pos_of_pos hτ _) hΓ
  have hg1 : rlKernel (1 - α) (l21Offset α t (n - 1) - t (n - 2)) =
      d ^ (-α) * (τ ^ (-α) / Real.Gamma (1 - α)) := by
    rw [hx1, rlKernel_def, show 1 - α - 1 = -α by ring, Real.mul_rpow hd.le hτ.le, mul_div_assoc]
  have hg2 : rlKernel (1 - α) (l21Offset α t n - t (n - 2)) =
      (1 + c) ^ (-α) * (τ ^ (-α) / Real.Gamma (1 - α)) := by
    rw [hx2_start, rlKernel_def, show 1 - α - 1 = -α by ring,
      Real.mul_rpow (by linarith) hτ.le, mul_div_assoc]
  have ha1 : l21CoeffA α t n (n - 1) =
      (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) * (τ ^ (-α) / Real.Gamma (1 - α)) := by
    rw [l21CoeffA_eq_sub hα1 ht (by omega), show n - 1 - 1 = n - 2 by omega, hx2_start, hx2_end,
      rlKernel_def, rlKernel_def, hΓ2, show 2 - α - 1 = 1 - α by ring,
      Real.mul_rpow (by linarith) hτ.le, Real.mul_rpow hc.le hτ.le]
    have hpow : τ ^ (1 - α) / τ = τ ^ (-α) := by
      rw [← Real.rpow_sub_one hτ.ne', show 1 - α - 1 = -α by ring]
    have hne1 := h1α.ne'; have hne2 := hΓ.ne'; have hne3 := hτ.ne'
    calc
      ((1 + c) ^ (1 - α) * τ ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) -
          c ^ (1 - α) * τ ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α))) / τ
        = (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) *
            ((τ ^ (1 - α) / τ) / Real.Gamma (1 - α)) := by field_simp
      _ = (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) *
            (τ ^ (-α) / Real.Gamma (1 - α)) := by rw [hpow]
  rw [hg1, hg2, ha1,
    show (3 / 4) * (d ^ (-α) * (τ ^ (-α) / Real.Gamma (1 - α))) +
        (5 / 4) * ((1 + c) ^ (-α) * (τ ^ (-α) / Real.Gamma (1 - α))) =
      ((3 / 4) * d ^ (-α) + (5 / 4) * (1 + c) ^ (-α)) * (τ ^ (-α) / Real.Gamma (1 - α)) by ring]
  refine mul_lt_mul_of_pos_right ?_ hfac
  rcases le_or_gt 1 r with hr1 | hr1
  · have hc_ge_d : d ≤ c := by dsimp [c]; nlinarith
    have hd_ge_c : c ^ (-α) ≤ d ^ (-α) := by
      rw [Real.rpow_neg hc.le, Real.rpow_neg hd.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le hc_ge_d hα0.le)
    have h3c : 1 + c < 3 * c := by dsimp [c, d] at hc_ge_d ⊢; linarith
    have h1c_gt : (1 / 3) * c ^ (-α) < (1 + c) ^ (-α) := by
      have hlt : (3 * c) ^ (-α) < (1 + c) ^ (-α) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_lt_rpow (by linarith) h3c hα0)
      have h3pow : (1 / 3 : ℝ) ≤ 3 ^ (-α) := by
        rw [Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans_eq (Real.rpow_one 3))
      calc
        (1 / 3) * c ^ (-α) ≤ 3 ^ (-α) * c ^ (-α) :=
          mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hc.le _)
        _ = (3 * c) ^ (-α) := (Real.mul_rpow (by norm_num) hc.le).symm
        _ < (1 + c) ^ (-α) := hlt
    have ha_le : ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) ≤ c ^ (-α) := by
      have hcomp : ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) = ∫ v in c..(1 + c), v ^ (-α) := by
        rw [integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]
      rw [hcomp]
      have hcont_v : ContinuousOn (fun v : ℝ ↦ v ^ (-α)) (Icc c (1 + c)) :=
        ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl
          (by have : c ≤ v := hv.1; change v ≠ 0; linarith)
      have hm := intervalIntegral.integral_mono_on (by linarith : c ≤ 1 + c)
        (hcont_v.intervalIntegrable_of_Icc (μ := volume) (by linarith))
        (intervalIntegrable_const (μ := volume) (c := c ^ (-α))) fun v hv ↦ by
          have hcv : c ≤ v := hv.1
          change v ^ (-α) ≤ c ^ (-α)
          rw [Real.rpow_neg (by linarith), Real.rpow_neg hc.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hcv hα0.le)
      simpa using hm
    linarith [Real.rpow_pos_of_pos hc (-α)]
  · have h3d : 1 + c < 3 * d := by dsimp [c, d]; nlinarith
    have h1c_gt : (1 / 3) * d ^ (-α) < (1 + c) ^ (-α) := by
      have hlt : (3 * d) ^ (-α) < (1 + c) ^ (-α) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_lt_rpow (by linarith) h3d hα0)
      have h3pow : (1 / 3 : ℝ) ≤ 3 ^ (-α) := by
        rw [Real.rpow_neg (by norm_num), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans_eq (Real.rpow_one 3))
      calc
        (1 / 3) * d ^ (-α) ≤ 3 ^ (-α) * d ^ (-α) :=
          mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hd.le _)
        _ = (3 * d) ^ (-α) := (Real.mul_rpow (by norm_num) hd.le).symm
        _ < (1 + c) ^ (-α) := hlt
    have ha_le := rescaled_avg_le_seven_sixths hα0 hα1 hr
    dsimp only at ha_le
    linarith [Real.rpow_pos_of_pos hd (-α)]

private lemma diff_rlKernel_deriv_props {α x₁ x₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : x₁ < x₂)
    {a b : ℝ} (hab : a ≤ b) (hbx : b < x₁) :
    let h := fun s ↦ rlKernel (1 - α) (x₁ - s) - rlKernel (1 - α) (x₂ - s)
    let h' := fun s ↦ α * (x₁ - s) ^ (-α - 1) / Real.Gamma (1 - α) -
      α * (x₂ - s) ^ (-α - 1) / Real.Gamma (1 - α)
    (∀ s ∈ Icc a b, 0 < h s) ∧
      (∀ s ∈ Icc a b, HasDerivAt h (h' s) s) ∧
      ContinuousOn h' (Icc a b) ∧
      (∀ s ∈ Icc a b, 0 < h' s) ∧
      MonotoneOn h' (Icc a b) := by
  intro h h'
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcont_h' : ContinuousOn h' (Icc a b) :=
    (uIcc_of_le hab ▸ continuousOn_rlKernel_sub_deriv hab hbx).sub
      (uIcc_of_le hab ▸ continuousOn_rlKernel_sub_deriv hab (hbx.trans hx))
  refine ⟨fun s hs ↦ sub_pos.mpr (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith)
      (by linarith [hs.2]) (by linarith)),
    fun s hs ↦ (hasDerivAt_rlKernel_sub (lt_of_le_of_lt hs.2 hbx)).sub
      (hasDerivAt_rlKernel_sub (lt_of_le_of_lt hs.2 (hbx.trans hx))),
    hcont_h', fun s hs ↦ ?_, ?_⟩
  · dsimp [h']; rw [← sub_div, ← mul_sub]
    refine div_pos (mul_pos hα0 (sub_pos.mpr ?_)) hΓ
    rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg (by linarith [hs.2]),
      Real.rpow_neg (by linarith [hs.2])]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith [hs.2]) _)
      (Real.rpow_lt_rpow (by linarith [hs.2]) (by linarith) (by linarith))
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont_h'
      (f' := fun u ↦ (α * (α + 1) / Real.Gamma (1 - α)) *
        ((x₁ - u) ^ (-α - 2) - (x₂ - u) ^ (-α - 2)))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu1 : 0 < x₁ - u := by linarith [hu.2]
      have hu2 : 0 < x₂ - u := by linarith [hu.2]
      have hd1 := ((((hasDerivAt_id' u).const_sub x₁).rpow_const (p := -α - 1)
        (Or.inl hu1.ne')).const_mul α).div_const (Real.Gamma (1 - α))
      have hd2 := ((((hasDerivAt_id' u).const_sub x₂).rpow_const (p := -α - 1)
        (Or.inl hu2.ne')).const_mul α).div_const (Real.Gamma (1 - α))
      refine HasDerivAt.hasDerivWithinAt ?_
      convert hd1.sub hd2 using 1
      rw [show -α - 1 - 1 = -α - 2 by ring]; ring
    · rw [interior_Icc] at hu
      refine mul_nonneg (div_pos (mul_pos hα0 (by linarith)) hΓ).le (sub_nonneg.mpr ?_)
      rw [show -α - 2 = -(α + 2) by ring, Real.rpow_neg (by linarith [hu.2]),
        Real.rpow_neg (by linarith [hu.2])]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hu.2]) _)
        (Real.rpow_le_rpow (by linarith [hu.2]) (by linarith) (by linarith))

/-- Antitonicity of the initial modified energy kernel across adjacent time levels:
$C_{n-1}^{(n)} \le C_{n-2}^{(n-1)}$ for $2 \le n$ when $r_k \ge 4036 / 10000$. -/
theorem l21EnergyKernel_first_le_prev {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn2 : 2 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyKernel α t n 1 ≤ l21EnergyKernel α t (n - 1) 1 := by
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · rw [l21EnergyKernel_offdiag α t (by omega), show (2 : ℕ) - 1 = 1 by omega,
      l21EnergyKernel_diag_of_le_one α t le_rfl, four_sub_div_mul_l21CoeffA_eq hα0 hα1 ht le_rfl,
      l21Kernel_first_of_two_le α t (by omega)]
    have hb1 : 0 < l21CoeffB α t 2 1 := l21CoeffB_pos hα0 hα1 ht le_rfl (by omega)
    have hr2 : 2 / 5 ≤ gridRatio t 2 :=
      (by rw [l21RatioThreshold_def]; norm_num : (2 / 5 : ℝ) ≤ l21RatioThreshold).trans
        (hr 2 le_rfl le_rfl)
    set τ := gridStep t 1; set r := gridRatio t 2; set d := 1 - α / 2; set c := d * r
    have hτ : 0 < τ := gridStep_pos ht le_rfl
    have hd : 0 < d := by dsimp [d]; linarith
    have hc : 0 < c := mul_pos hd (by linarith)
    have h1α : 0 < 1 - α := by linarith
    have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
    have hΓ2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α.ne'
    have hx1 : l21Offset α t 1 - t 0 = d * τ := l21Offset_sub_prev α t 1
    have hx2_end : l21Offset α t 2 - t 1 = c * τ := by
      rw [l21Offset_sub_prev, gridStep_eq_mul_gridRatio ht (by omega)]; dsimp [c, d, r, τ]; ring
    have hx2_start : l21Offset α t 2 - t 0 = (1 + c) * τ := by
      have hstep : t 1 - t 0 = τ := rfl; linarith
    have hg1 : rlKernel (1 - α) (l21Offset α t 1 - t 0) =
        d ^ (-α) * (τ ^ (-α) / Real.Gamma (1 - α)) := by
      rw [hx1, rlKernel_def, show 1 - α - 1 = -α by ring, Real.mul_rpow hd.le hτ.le, mul_div_assoc]
    have ha1 : l21CoeffA α t 2 1 =
        (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) * (τ ^ (-α) / Real.Gamma (1 - α)) := by
      rw [l21CoeffA_eq_sub hα1 ht (by omega), show (1 : ℕ) - 1 = 0 by omega, hx2_start, hx2_end,
        rlKernel_def, rlKernel_def, hΓ2, show 2 - α - 1 = 1 - α by ring,
        Real.mul_rpow (by linarith) hτ.le, Real.mul_rpow hc.le hτ.le]
      have hpow : τ ^ (1 - α) / τ = τ ^ (-α) := by
        rw [← Real.rpow_sub_one hτ.ne', show 1 - α - 1 = -α by ring]
      have hne1 := h1α.ne'; have hne2 := hΓ.ne'; have hne3 := hτ.ne'
      calc
        ((1 + c) ^ (1 - α) * τ ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) -
            c ^ (1 - α) * τ ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α))) / τ
          = (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) *
              ((τ ^ (1 - α) / τ) / Real.Gamma (1 - α)) := by field_simp
        _ = (((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α)) *
              (τ ^ (-α) / Real.Gamma (1 - α)) := by rw [hpow]
    have ha_le : l21CoeffA α t 2 1 ≤ 2 * rlKernel (1 - α) (l21Offset α t 1 - t 0) := by
      rw [ha1, hg1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (div_pos (Real.rpow_pos_of_pos hτ _) hΓ).le
      rcases le_or_gt 1 r with hr1 | hr1
      · have hc_ge_d : d ≤ c := by dsimp [c]; nlinarith
        have hcomp : ((1 + c) ^ (1 - α) - c ^ (1 - α)) / (1 - α) =
            ∫ v in c..(1 + c), v ^ (-α) := by
          rw [integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]
        have hcont_v : ContinuousOn (fun v : ℝ ↦ v ^ (-α)) (Icc c (1 + c)) :=
          ContinuousOn.rpow_const continuousOn_id fun v hv ↦ Or.inl
            (by have : c ≤ v := hv.1; change v ≠ 0; linarith)
        have hm := intervalIntegral.integral_mono_on (by linarith : c ≤ 1 + c)
          (hcont_v.intervalIntegrable_of_Icc (μ := volume) (by linarith))
          (intervalIntegrable_const (μ := volume) (c := d ^ (-α))) fun v hv ↦ by
            have hcv : c ≤ v := hv.1
            change v ^ (-α) ≤ d ^ (-α)
            rw [Real.rpow_neg (by linarith), Real.rpow_neg hd.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hd _)
              (Real.rpow_le_rpow hd.le (hc_ge_d.trans hcv) hα0.le)
        rw [intervalIntegral.integral_const, smul_eq_mul, show 1 + c - c = 1 by ring, one_mul,
          ← hcomp] at hm
        linarith [Real.rpow_pos_of_pos hd (-α)]
      · have ha76 := rescaled_avg_le_seven_sixths hα0 hα1 hr2; dsimp only at ha76
        linarith [Real.rpow_pos_of_pos hd (-α)]
    linarith
  · rw [l21EnergyKernel_offdiag α t (by omega), l21EnergyKernel_offdiag α t (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht le_rfl (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht le_rfl (by omega)]
    set x₁ := l21Offset α t (n - 1); set x₂ := l21Offset α t n
    have hx : x₁ < x₂ := l21Offset_strictMono hα0 (by linarith) ht (by omega)
    have hbx₁ : t 1 < x₁ :=
      (ht.monotone (by omega : 1 ≤ n - 2)).trans_lt
        (t_prev_lt_l21Offset (by linarith) ht (n := n - 1) (by omega))
    have hsub := l21QuadKernel_sub (f := fun s ↦ rlKernel (1 - α) (x₁ - s))
      (g := fun s ↦ rlKernel (1 - α) (x₂ - s)) ht le_rfl
      (continuousOn_rlKernel_sub hbx₁) (continuousOn_rlKernel_sub (hbx₁.trans hx))
    set h : ℝ → ℝ := fun s ↦ rlKernel (1 - α) (x₁ - s) - rlKernel (1 - α) (x₂ - s)
    have hh_pos : ∀ s ∈ Icc (t 0) (t 1), 0 ≤ h s := fun s hs ↦
      (sub_pos.mpr (rlKernel_strictAnti (sub_pos.mpr hα1) (by linarith)
        (by linarith [hs.2]) (by linarith))).le
    have hcont : ContinuousOn h (Icc (t 0) (t 1)) :=
      (continuousOn_rlKernel_sub hbx₁).sub (continuousOn_rlKernel_sub (hbx₁.trans hx))
    have hab : t 0 < t 1 := ht zero_lt_one
    have hint_le : (∫ s in t 0..t 1, (s - (t 0 + t 1) / 2) * h s) ≤
        ((t 1 - t 0) / 2) * ∫ s in t 0..t 1, h s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hab.le
        (((Continuous.continuousOn (by fun_prop)).mul hcont).intervalIntegrable_of_Icc hab.le)
        ((hcont.const_mul _).intervalIntegrable_of_Icc hab.le) fun s hs ↦
        mul_le_mul_of_nonneg_right (by linarith [hs.2]) (hh_pos s hs)
    have hτ1 := gridStep_pos ht le_rfl; have hτ2 := gridStep_pos ht (k := 2) (by omega)
    have hint_nn : 0 ≤ ∫ s in t 0..t 1, h s := intervalIntegral.integral_nonneg hab.le hh_pos
    have hB_le_A : l21QuadMoment h t 1 ≤ l21QuadAvg h t 1 := by
      rw [l21QuadMoment_def, l21QuadAvg_def, show (1 : ℕ) - 1 = 0 by omega]
      have hm := mul_le_mul_of_nonneg_left hint_le
        (div_pos two_pos (mul_pos hτ1 (add_pos hτ1 hτ2))).le
      rw [show t 1 - t 0 = gridStep t 1 from rfl] at hm
      have h1 := hτ1.ne'; have h2 := (add_pos hτ1 hτ2).ne'
      have hrhs : (2 / (gridStep t 1 * (gridStep t 1 + gridStep t 2))) *
          ((gridStep t 1 / 2) * ∫ s in t 0..t 1, h s) =
          (gridStep t 1 / (gridStep t 1 + gridStep t 2)) *
            ((∫ s in t 0..t 1, h s) / gridStep t 1) := by field_simp
      have hlt_one : gridStep t 1 / (gridStep t 1 + gridStep t 2) ≤ 1 :=
        (div_le_one (add_pos hτ1 hτ2)).mpr (by linarith)
      have hA_nn : 0 ≤ (∫ s in t 0..t 1, h s) / gridStep t 1 := div_nonneg hint_nn hτ1.le
      nlinarith
    have hK_nn : 0 ≤ l21QuadKernel h t 1 := by simp only [l21QuadKernel_def, ↓reduceIte]; linarith
    linarith

/-- Antitonicity of adjacent modified energy kernel differences across consecutive time levels:
$C_{n-j-1}^{(n)} - C_{n-j}^{(n)} \le C_{n-j-2}^{(n-1)} - C_{n-j-1}^{(n-1)}$ for
$3 \le n$ and $1 \le j \le n - 2$ when $r_k \ge 4036 / 10000$. -/
theorem l21EnergyKernel_diff_antitone {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n j : ℕ} (hn3 : 3 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 2)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyKernel α t n (j + 1) - l21EnergyKernel α t n j ≤
      l21EnergyKernel α t (n - 1) (j + 1) - l21EnergyKernel α t (n - 1) j := by
  set x₁ := l21Offset α t (n - 1); set x₂ := l21Offset α t n
  have hx : x₁ < x₂ := l21Offset_strictMono hα0 (by linarith) ht (by omega)
  have hbx₁ : t (n - 2) < x₁ := by
    simpa [show n - 1 - 1 = n - 2 by omega] using
      t_prev_lt_l21Offset (α := α) (by linarith) ht (n := n - 1) (by omega)
  set g₁ : ℝ → ℝ := fun s ↦ rlKernel (1 - α) (x₁ - s)
  set g₂ : ℝ → ℝ := fun s ↦ rlKernel (1 - α) (x₂ - s)
  set h : ℝ → ℝ := fun s ↦ g₁ s - g₂ s
  set h' : ℝ → ℝ := fun s ↦ α * (x₁ - s) ^ (-α - 1) / Real.Gamma (1 - α) -
    α * (x₂ - s) ^ (-α - 1) / Real.Gamma (1 - α)
  have hprops := diff_rlKernel_deriv_props hα0 hα1 hx (ht.monotone (Nat.zero_le (n - 2))) hbx₁
  rcases hprops with ⟨hh_pos, hh_deriv, hh'_cont, hh'_pos, hh'_mono⟩
  rcases eq_or_lt_of_le hjn with rfl | hlt
  · rw [show n - 2 + 1 = n - 1 by omega,
      l21EnergyKernel_offdiag α t (n := n) (k := n - 1) (by omega),
      l21EnergyKernel_offdiag α t (n := n) (k := n - 2) (by omega),
      l21EnergyKernel_offdiag α t (n := n - 1) (k := n - 2) (by omega),
      l21EnergyKernel_diag_of_two_le α t (n := n - 1) (by omega),
      four_sub_div_mul_l21CoeffA_eq hα0 hα1 ht (n := n - 1) (by omega),
      show n - 1 - 1 = n - 2 by omega]
    have hrn : 2 / 5 ≤ gridRatio t n :=
      (by rw [l21RatioThreshold_def]; norm_num : (2 / 5 : ℝ) ≤ l21RatioThreshold).trans
        (hr n (by omega) le_rfl)
    have hterm1 := three_quarters_prev_add_five_quarters_gt_l21CoeffA hα0 hα1 ht hn3 hrn
    have hb1_n : 0 < l21CoeffB α t n (n - 1) := l21CoeffB_pos hα0 hα1 ht (by omega) (by omega)
    have hhab_n2 : t (n - 2 - 1) ≤ t (n - 2) := (ht (by omega)).le
    have hsub_n2 : Icc (t (n - 2 - 1)) (t (n - 2)) ⊆ Icc (t 0) (t (n - 2)) :=
      Icc_subset_Icc (ht.monotone (Nat.zero_le _)) le_rfl
    have hb_diff_eq :
        l21CoeffB α t (n - 1) (n - 2) - l21CoeffB α t n (n - 2) = l21QuadMoment h t (n - 2) := by
      have h1 : l21CoeffB α t (n - 1) (n - 2) = l21QuadMoment g₁ t (n - 2) := by
        simp [l21CoeffB_def, l21QuadMoment_def, g₁, x₁]
      have h2 : l21CoeffB α t n (n - 2) = l21QuadMoment g₂ t (n - 2) := by
        simp [l21CoeffB_def, l21QuadMoment_def, g₂, x₂]
      rw [h1, h2]
      exact l21QuadMoment_sub hhab_n2
        ((continuousOn_rlKernel_sub hbx₁).mono hsub_n2)
        ((continuousOn_rlKernel_sub (hbx₁.trans hx)).mono hsub_n2)
    have hb_diff_pos : 0 ≤ l21QuadMoment h t (n - 2) := by
      have hb_low := (l21QuadMoment_bounds (g := h) (g' := h') ht (k := n - 2) (by omega)
        (fun s hs ↦ hh_deriv s (hsub_n2 hs)) (hh'_cont.mono hsub_n2) (hh'_mono.mono hsub_n2)).1
      have hpos : 0 ≤ (gridStep t (n - 2) ^ 2 /
          (6 * (gridStep t (n - 2) + gridStep t (n - 2 + 1)))) * h' (t (n - 2 - 1)) :=
        mul_nonneg (div_nonneg (sq_nonneg _)
          (mul_nonneg (by norm_num) (add_nonneg (gridStep_pos ht (by omega)).le
            (gridStep_pos ht (by omega)).le)))
          (hh'_pos _ (hsub_n2 ⟨le_rfl, hhab_n2⟩)).le
      linarith
    have hb1_prev_pos : 0 < l21CoeffB α t (n - 1) (n - 2) :=
      l21CoeffB_pos hα0 hα1 ht (n := n - 1) (k := n - 2) (by omega) (by omega)
    have hdiv_pos : 0 < (2 * l21CoeffB α t (n - 1) (n - 2) - l21CoeffB α t n (n - 2)) /
        gridRatio t (n - 1) :=
      div_pos (by linarith) (gridRatio_pos ht (by omega))
    have ha_diff_eq :
        l21CoeffA α t (n - 1) (n - 2) - l21CoeffA α t n (n - 2) = l21QuadAvg h t (n - 2) := by
      have h1 : l21CoeffA α t (n - 1) (n - 2) = l21QuadAvg g₁ t (n - 2) := by
        rw [l21QuadAvg_def]; exact l21CoeffA_eq_integral (by linarith) ht (by omega)
      have h2 : l21CoeffA α t n (n - 2) = l21QuadAvg g₂ t (n - 2) := by
        rw [l21QuadAvg_def]; exact l21CoeffA_eq_integral (by linarith) ht (by omega)
      rw [h1, h2]
      exact l21QuadAvg_sub hhab_n2 ((continuousOn_rlKernel_sub hbx₁).mono hsub_n2)
        ((continuousOn_rlKernel_sub (hbx₁.trans hx)).mono hsub_n2)
    have hh_ftc : gridStep t (n - 2) * h' (t (n - 2 - 1)) < h (t (n - 2)) := by
      have hu : uIcc (t (n - 2 - 1)) (t (n - 2)) = Icc (t (n - 2 - 1)) (t (n - 2)) :=
        uIcc_of_le hhab_n2
      have hftc : h (t (n - 2)) - h (t (n - 2 - 1)) = ∫ s in t (n - 2 - 1)..t (n - 2), h' s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hh_deriv s (hsub_n2 (hu ▸ hs)))
          ((hh'_cont.mono hsub_n2).intervalIntegrable_of_Icc hhab_n2)).symm
      have hm := intervalIntegral.integral_mono_on hhab_n2 (intervalIntegrable_const (μ := volume))
        ((hh'_cont.mono hsub_n2).intervalIntegrable_of_Icc hhab_n2) fun s hs ↦
          hh'_mono (hsub_n2 ⟨le_rfl, hhab_n2⟩) (hsub_n2 hs) hs.1
      simp only [intervalIntegral.integral_const, smul_eq_mul, ← gridStep_def] at hm
      have hh0 : 0 < h (t (n - 2 - 1)) := hh_pos _ (hsub_n2 ⟨le_rfl, hhab_n2⟩)
      linarith
    have hh_gap := l21QuadAvg_right_sub_ge (g := h) (g' := h') ht (k := n - 2) (by omega)
      (fun s hs ↦ hh_deriv s (hsub_n2 hs)) (hh'_cont.mono hsub_n2) (hh'_mono.mono hsub_n2)
    have hτh' : 0 < gridStep t (n - 2) * h' (t (n - 2 - 1)) :=
      mul_pos (gridStep_pos ht (by omega)) (hh'_pos _ (hsub_n2 ⟨le_rfl, hhab_n2⟩))
    rw [l21Kernel_mid_of_two_le α t (by omega) (by omega), show n - 1 - 1 = n - 2 by omega]
    rcases eq_or_lt_of_le hn3 with rfl | hn4
    · simp only [show (3 : ℕ) - 1 = 2 by omega, show (3 : ℕ) - 2 = 1 by omega]
        at hterm1 hb1_n hb_diff_eq hb_diff_pos ha_diff_eq hh_ftc hh_gap hτh' hdiv_pos ⊢
      rw [l21Kernel_first_of_two_le α t (by omega), l21Kernel_first_of_two_le α t (by omega)]
      have hrew : (2 * rlKernel (1 - α) (l21Offset α t 2 - t 1) +
            2 * l21CoeffB α t 2 1 / gridRatio t 2 - (l21CoeffA α t 2 1 - l21CoeffB α t 2 1)) -
          (l21CoeffA α t 3 2 + l21CoeffB α t 3 1 / gridRatio t 2 - l21CoeffB α t 3 2 -
            (l21CoeffA α t 3 1 - l21CoeffB α t 3 1)) =
          ((3 / 4) * rlKernel (1 - α) (l21Offset α t 2 - t 1) +
            (5 / 4) * rlKernel (1 - α) (l21Offset α t 3 - t 1) - l21CoeffA α t 3 2) +
          ((5 / 4) * h (t 1) - (l21CoeffA α t 2 1 - l21CoeffA α t 3 1)) +
          (2 * l21CoeffB α t 2 1 - l21CoeffB α t 3 1) / gridRatio t 2 +
          (l21CoeffB α t 2 1 - l21CoeffB α t 3 1) + l21CoeffB α t 3 2 := by
        dsimp [h, g₁, g₂, x₁, x₂]; ring
      linarith
    · rw [l21Kernel_mid_of_two_le α t (by omega) (by omega),
        l21Kernel_mid_of_two_le α t (by omega) (by omega)]
      have hsub_n3 : Icc (t (n - 2 - 2)) (t (n - 2 - 1)) ⊆ Icc (t 0) (t (n - 2)) :=
        Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone (by omega))
      have hb3_diff : (l21CoeffB α t (n - 1) (n - 2 - 1) - l21CoeffB α t n (n - 2 - 1)) /
          gridRatio t (n - 2) = l21QuadMoment h t (n - 2 - 1) / gridRatio t (n - 2) := by
        congr 1
        have h1 : l21CoeffB α t (n - 1) (n - 2 - 1) = l21QuadMoment g₁ t (n - 2 - 1) := by
          simp [l21CoeffB_def, l21QuadMoment_def, g₁, x₁]
        have h2 : l21CoeffB α t n (n - 2 - 1) = l21QuadMoment g₂ t (n - 2 - 1) := by
          simp [l21CoeffB_def, l21QuadMoment_def, g₂, x₂]
        rw [h1, h2]
        exact l21QuadMoment_sub (ht (by omega)).le
          ((continuousOn_rlKernel_sub hbx₁).mono hsub_n3)
          ((continuousOn_rlKernel_sub (hbx₁.trans hx)).mono hsub_n3)
      have hb3_le := l21QuadMoment_div_gridRatio_le (g := h) (g' := h') ht (j := n - 2) (by omega)
        (fun s hs ↦ hh_deriv s (hsub_n3 hs)) (hh'_cont.mono hsub_n3) (hh'_mono.mono hsub_n3)
      have hcub :
          (1 / (6 * gridRatio t (n - 2) ^ 2 * (1 + gridRatio t (n - 2)))) *
            gridStep t (n - 2) * h' (t (n - 2 - 1)) <
          (3 / 4) * gridStep t (n - 2) * h' (t (n - 2 - 1)) := by
        simpa only [mul_assoc] using
          mul_lt_mul_of_pos_right (cub_ratio_inv_lt (hr (n - 2) (by omega) (by omega))) hτh'
      have hrew : (2 * rlKernel (1 - α) (x₁ - t (n - 2)) +
            2 * l21CoeffB α t (n - 1) (n - 2) / gridRatio t (n - 1) -
            (l21CoeffA α t (n - 1) (n - 2) +
              l21CoeffB α t (n - 1) (n - 2 - 1) / gridRatio t (n - 2) -
              l21CoeffB α t (n - 1) (n - 2))) -
          (l21CoeffA α t n (n - 1) + l21CoeffB α t n (n - 2) / gridRatio t (n - 1) -
            l21CoeffB α t n (n - 1) -
            (l21CoeffA α t n (n - 2) + l21CoeffB α t n (n - 2 - 1) / gridRatio t (n - 2) -
              l21CoeffB α t n (n - 2))) =
          ((3 / 4) * rlKernel (1 - α) (x₁ - t (n - 2)) +
            (5 / 4) * rlKernel (1 - α) (x₂ - t (n - 2)) - l21CoeffA α t n (n - 1)) +
          ((5 / 4) * h (t (n - 2)) - (l21CoeffA α t (n - 1) (n - 2) - l21CoeffA α t n (n - 2)) -
            (l21CoeffB α t (n - 1) (n - 2 - 1) - l21CoeffB α t n (n - 2 - 1)) /
              gridRatio t (n - 2)) +
          (2 * l21CoeffB α t (n - 1) (n - 2) - l21CoeffB α t n (n - 2)) / gridRatio t (n - 1) +
          (l21CoeffB α t (n - 1) (n - 2) - l21CoeffB α t n (n - 2)) +
          l21CoeffB α t n (n - 1) := by
        dsimp only [h, g₁, g₂]; ring
      dsimp only [x₁, x₂] at hrew ⊢
      linarith
  · rw [l21EnergyKernel_offdiag α t (n := n) (k := j + 1) (by omega),
      l21EnergyKernel_offdiag α t (n := n) (k := j) (by omega),
      l21EnergyKernel_offdiag α t (n := n - 1) (k := j + 1) (by omega),
      l21EnergyKernel_offdiag α t (n := n - 1) (k := j) (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht (by omega) (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht hj1 (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht (by omega) (by omega),
      l21Kernel_eq_l21QuadKernel (by linarith) ht hj1 (by omega)]
    have hsub_j : Icc (t 0) (t j) ⊆ Icc (t 0) (t (n - 2)) :=
      Icc_subset_Icc le_rfl (ht.monotone (by omega))
    have hsub_j1 : Icc (t 0) (t (j + 1)) ⊆ Icc (t 0) (t (n - 2)) :=
      Icc_subset_Icc le_rfl (ht.monotone (by omega))
    have hK_j := l21QuadKernel_sub (f := g₁) (g := g₂) ht hj1
      ((continuousOn_rlKernel_sub hbx₁).mono hsub_j)
      ((continuousOn_rlKernel_sub (hbx₁.trans hx)).mono hsub_j)
    have hK_j1 := l21QuadKernel_sub (f := g₁) (g := g₂) ht (k := j + 1) (by omega)
      ((continuousOn_rlKernel_sub hbx₁).mono hsub_j1)
      ((continuousOn_rlKernel_sub (hbx₁.trans hx)).mono hsub_j1)
    have hmono := l21QuadKernel_strictMono (g := h) (g' := h') ht (m := n - 2) (k := j + 1)
      (by omega) (by omega) hh_deriv hh'_cont hh'_pos hh'_mono
      (by rcases eq_or_lt_of_le hj1 with rfl | hj2
          · exact Or.inl rfl
          · exact Or.inr (hr j (by omega) (by omega)))
    simp only [Nat.add_sub_cancel] at hmono
    change l21QuadKernel g₂ t (j + 1) - l21QuadKernel g₂ t j ≤
      l21QuadKernel g₁ t (j + 1) - l21QuadKernel g₁ t j
    linarith

end EnergyKernelProperties

end NumericalAnalysis
