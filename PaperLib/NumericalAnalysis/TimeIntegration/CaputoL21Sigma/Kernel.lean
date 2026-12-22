module

public import PaperLib.NumericalAnalysis.TimeIntegration.NonuniformCaputoL1

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Nonuniform $L2$-$1_\sigma$ Caputo Discretization: Definitions, Algebra, and Quadrature Weights

Defines the second-order nonuniform Alikhanov $L2$-$1_\sigma$ finite-difference approximation of the
left-sided Caputo fractional derivative ${}_0^C D_t^\alpha w(t_{n-\sigma})$ of order
$\alpha \in (0, 1)$ at the offset point $t_{n-\sigma} = (1 - \sigma) t_n + \sigma t_{n-1}$ with
$\sigma = \alpha / 2$ on an arbitrary strictly increasing temporal grid $t_0 < t_1 < \cdots < t_N$.

## Main declarations

- `NumericalAnalysis.l21Sigma`, `NumericalAnalysis.l21Offset`, `NumericalAnalysis.l21Weight`,
  `NumericalAnalysis.l21Weight_mul_sub`: Alikhanov offset parameter $\sigma = \alpha / 2$, shifted
  temporal node $t_{n-\sigma}$, weighted state $w^{n-\sigma}$, and weighted quadratic identity.
- `NumericalAnalysis.l21CoeffA`, `NumericalAnalysis.l21CoeffB`, `NumericalAnalysis.l21Kernel`,
  `NumericalAnalysis.l21Caputo`, `NumericalAnalysis.l21RatioThreshold`: piecewise-linear and
  quadratic correction integral coefficients $a_{n-k}^{(n)}$, $b_{n-k}^{(n)}$, composite
  discrete kernels $B_{n-k}^{(n)}$, discrete $L2$-$1_\sigma$ Caputo operator
  $\tilde{\mathbb{D}}_\tau^\alpha$, and universal step-ratio threshold $r_* = 4036 / 10000$.
- `NumericalAnalysis.l21Caputo_add`, `NumericalAnalysis.l21Caputo_sub`,
  `NumericalAnalysis.l21Caputo_smul`, `NumericalAnalysis.l21Caputo_congr`,
  `NumericalAnalysis.l21History_eq_sum`, `NumericalAnalysis.l21Caputo_eq_sum`,
  `NumericalAnalysis.l21Caputo_split`: linearity, prefix congruence, and summation-by-parts
  identities.
- `NumericalAnalysis.l21CoeffA_diag`, `NumericalAnalysis.l21CoeffA_diag_pos`,
  `NumericalAnalysis.mul_l21CoeffA_diag_eq_rlKernel`, `NumericalAnalysis.l21CoeffA_eq_integral`,
  `NumericalAnalysis.l21CoeffA_eq_sub`, `NumericalAnalysis.l21CoeffA_pos`,
  `NumericalAnalysis.integral_sub_midpoint_mul_eq`, `NumericalAnalysis.hasDerivAt_rlKernel_sub`,
  `NumericalAnalysis.continuousOn_rlKernel_sub`,
  `NumericalAnalysis.continuousOn_rlKernel_sub_deriv`, `NumericalAnalysis.rlKernel_sub_deriv_pos`,
  `NumericalAnalysis.rlKernel_sub_deriv_mono`, `NumericalAnalysis.l21CoeffB_pos`,
  `NumericalAnalysis.l21CoeffA_sub_l21CoeffB_ge`: closed-form formulas, positivity, shifted
  Riemann–Liouville derivative bounds, and adjacent step-ratio lower bounds for
  $a_{n-k}^{(n)}$ and $b_{n-k}^{(n)}$.
- `NumericalAnalysis.l21QuadAvg`, `NumericalAnalysis.l21QuadMoment`,
  `NumericalAnalysis.l21QuadKernel`, `NumericalAnalysis.l21Kernel_eq_l21QuadKernel`:
  abstract $L2$-$1_\sigma$ quadrature-moment kernel induced by a general weight function $g$.

## References

* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. Offset Nodes, Auxiliary Coefficients, and Discrete $L2$-$1_\sigma$ Operator -/

section DefinitionsAndAlgebra

/-- Alikhanov offset parameter $\sigma = \alpha / 2$ for fractional order $\alpha$. -/
noncomputable def l21Sigma (α : ℝ) : ℝ := α / 2

/-- Definitional unfolding of `NumericalAnalysis.l21Sigma`. -/
@[simp, grind =] theorem l21Sigma_def (α : ℝ) : l21Sigma α = α / 2 := by rfl

/-- Offset temporal evaluation point
$t_{n-\sigma} = (1 - \alpha / 2) t_n + (\alpha / 2) t_{n-1}$. -/
noncomputable def l21Offset (α : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - α / 2) * t n + (α / 2) * t (n - 1)

/-- Definitional unfolding of `NumericalAnalysis.l21Offset`. -/
theorem l21Offset_def (α : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    l21Offset α t n = (1 - α / 2) * t n + (α / 2) * t (n - 1) := by rfl

/-- Express `l21Offset` via `l21Sigma`. -/
theorem l21Offset_eq_sigma (α : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    l21Offset α t n = (1 - l21Sigma α) * t n + l21Sigma α * t (n - 1) := by rfl

/-- Offset-weighted grid state $w^{n-\sigma} = (1 - \alpha / 2) w_n + (\alpha / 2) w_{n-1}$. -/
noncomputable def l21Weight (α : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - α / 2) * w n + (α / 2) * w (n - 1)

/-- Definitional unfolding of `NumericalAnalysis.l21Weight`. -/
theorem l21Weight_def (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    l21Weight α w n = (1 - α / 2) * w n + (α / 2) * w (n - 1) := by rfl

/-- Express `l21Weight` via `l21Sigma`. -/
theorem l21Weight_eq_sigma (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    l21Weight α w n = (1 - l21Sigma α) * w n + l21Sigma α * w (n - 1) := by rfl

/-- Quadratic energy identity pairing `l21Weight α w n` with `w n - w (n - 1)`. -/
theorem l21Weight_mul_sub (α : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    l21Weight α w n * (w n - w (n - 1)) =
      (1 / 2) * (w n) ^ 2 - (1 / 2) * (w (n - 1)) ^ 2 +
        ((1 - α) / 2) * (w n - w (n - 1)) ^ 2 := by
  rw [l21Weight_def]; ring

/-- Auxiliary piecewise-linear integral coefficient $a_{n-k}^{(n)}$ ($1 \le k \le n$). -/
noncomputable def l21CoeffA (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (∫ s in t (k - 1)..min (t k) (l21Offset α t n), rlKernel (1 - α) (l21Offset α t n - s)) /
    gridStep t k

/-- Definitional unfolding of `NumericalAnalysis.l21CoeffA`. -/
theorem l21CoeffA_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l21CoeffA α t n k =
      (∫ s in t (k - 1)..min (t k) (l21Offset α t n), rlKernel (1 - α) (l21Offset α t n - s)) /
        gridStep t k := by rfl

/-- Auxiliary quadratic-interpolation integral coefficient
$b_{n-k}^{(n)}$ ($1 \le k \le n - 1$). -/
noncomputable def l21CoeffB (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (2 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
    ∫ s in t (k - 1)..t k,
      (s - (t (k - 1) + t k) / 2) * rlKernel (1 - α) (l21Offset α t n - s)

/-- Definitional unfolding of `NumericalAnalysis.l21CoeffB`. -/
theorem l21CoeffB_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l21CoeffB α t n k =
      (2 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
        ∫ s in t (k - 1)..t k,
          (s - (t (k - 1) + t k) / 2) * rlKernel (1 - α) (l21Offset α t n - s) := by rfl

/-- Composite nonuniform $L2$-$1_\sigma$ discrete convolution kernel
$B_{n-k}^{(n)}$ ($1 \le k \le n$). -/
noncomputable def l21Kernel (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  if n ≤ 1 then l21CoeffA α t n k
  else if k = n then l21CoeffA α t n n + l21CoeffB α t n (n - 1) / gridRatio t n
  else if k = 1 then l21CoeffA α t n 1 - l21CoeffB α t n 1
  else l21CoeffA α t n k + l21CoeffB α t n (k - 1) / gridRatio t k - l21CoeffB α t n k

/-- Definitional unfolding of `NumericalAnalysis.l21Kernel`. -/
theorem l21Kernel_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l21Kernel α t n k =
      if n ≤ 1 then l21CoeffA α t n k
      else if k = n then l21CoeffA α t n n + l21CoeffB α t n (n - 1) / gridRatio t n
      else if k = 1 then l21CoeffA α t n 1 - l21CoeffB α t n 1
      else l21CoeffA α t n k + l21CoeffB α t n (k - 1) / gridRatio t k - l21CoeffB α t n k := by
  rfl

/-- Evaluation of `l21Kernel` for $n \le 1$. -/
@[simp, grind =] theorem l21Kernel_of_le_one (α : ℝ) (t : ℕ → ℝ) {n : ℕ} (hn : n ≤ 1) (k : ℕ) :
    l21Kernel α t n k = l21CoeffA α t n k := by simp [l21Kernel_def, hn]

/-- Diagonal evaluation of `l21Kernel` for $n \ge 2$. -/
theorem l21Kernel_diag_of_two_le (α : ℝ) (t : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    l21Kernel α t n n = l21CoeffA α t n n + l21CoeffB α t n (n - 1) / gridRatio t n := by
  rw [l21Kernel_def]; split_ifs <;> first | rfl | omega

/-- First-step evaluation `k = 1` of `l21Kernel` for $n \ge 2$. -/
theorem l21Kernel_first_of_two_le (α : ℝ) (t : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    l21Kernel α t n 1 = l21CoeffA α t n 1 - l21CoeffB α t n 1 := by
  rw [l21Kernel_def]; split_ifs <;> first | rfl | omega

/-- Interior evaluation `2 ≤ k < n` of `l21Kernel`. -/
theorem l21Kernel_mid_of_two_le (α : ℝ) (t : ℕ → ℝ) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    l21Kernel α t n k =
      l21CoeffA α t n k + l21CoeffB α t n (k - 1) / gridRatio t k - l21CoeffB α t n k := by
  rw [l21Kernel_def]; split_ifs <;> first | rfl | omega

/-- Nonuniform $L2$-$1_\sigma$ discrete Caputo fractional derivative
$\tilde{\mathbb{D}}_\tau^\alpha w^n$. -/
noncomputable def l21Caputo (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, l21Kernel α t n k * (w k - w (k - 1))

/-- Definitional unfolding of `NumericalAnalysis.l21Caputo`. -/
theorem l21Caputo_def (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) (n : ℕ) :
    l21Caputo α t w n = ∑ k ∈ Finset.Icc 1 n, l21Kernel α t n k * (w k - w (k - 1)) := by rfl

/-- At `n = 0`, `l21Caputo α t w 0 = 0`. -/
@[simp, grind =] theorem l21Caputo_zero (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) :
    l21Caputo α t w 0 = 0 := by simp [l21Caputo_def]

/-- At `n = 1`, `l21Caputo α t w 1 = l21Kernel α t 1 1 * (w 1 - w 0)`. -/
@[simp, grind =] theorem l21Caputo_one (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) :
    l21Caputo α t w 1 = l21Kernel α t 1 1 * (w 1 - w 0) := by simp [l21Caputo_def]

/-- `l21Caputo` vanishes on constant sequences. -/
@[simp] theorem l21Caputo_const (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    l21Caputo α t (fun _ ↦ c) n = 0 := by simp [l21Caputo_def]

/-- Additivity of `l21Caputo`. -/
theorem l21Caputo_add (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l21Caputo α t (u + v) n = l21Caputo α t u n + l21Caputo α t v n := by
  simp only [l21Caputo_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtractivity of `l21Caputo`. -/
theorem l21Caputo_sub (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l21Caputo α t (u - v) n = l21Caputo α t u n - l21Caputo α t v n := by
  simp only [l21Caputo_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `l21Caputo`. -/
theorem l21Caputo_smul (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    l21Caputo α t (c • w) n = c * l21Caputo α t w n := by
  simp only [l21Caputo_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Prefix congruence for `l21Caputo`: `l21Caputo α t w n` depends only on `w k` for `k ≤ n`. -/
theorem l21Caputo_congr (α : ℝ) (t : ℕ → ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, u k = v k) : l21Caputo α t u n = l21Caputo α t v n := by
  simp only [l21Caputo_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [h k hk.2, h (k - 1) (by omega)]

private lemma Icc_one_insert_right {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_sub_mul_sub (K w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    K n * w (n - 1) - ∑ k ∈ Finset.Icc 1 (n - 1), K k * (w k - w (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (K (k + 1) - K k) * w k + K 1 * w 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Icc_one_insert_right hm, Finset.sum_insert hnot, Finset.sum_insert hnot]; linarith

/-- Discrete summation-by-parts identity for the $L2$-$1_\sigma$ history operator. -/
theorem l21History_eq_sum (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l21Kernel α t n n * w (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 1), l21Kernel α t n k * (w k - w (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (l21Kernel α t n (k + 1) - l21Kernel α t n k) * w k +
        l21Kernel α t n 1 * w 0 :=
  sum_Icc_sub_mul_sub (l21Kernel α t n) w hn

/-- Summation-by-parts decomposition of `l21Caputo` for $n \ge 1$. -/
theorem l21Caputo_eq_sum (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l21Caputo α t w n = l21Kernel α t n n * w n -
      (∑ k ∈ Finset.Icc 1 (n - 1), (l21Kernel α t n (k + 1) - l21Kernel α t n k) * w k +
        l21Kernel α t n 1 * w 0) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [l21Caputo_def, Icc_one_insert_right hn, Finset.sum_insert hnot, ← l21History_eq_sum α t w hn]
  ring

/-- Three-term splitting of `l21Caputo` for $n \ge 2$ separating $w_n$, $w_{n-1}$, and history. -/
theorem l21Caputo_split (α : ℝ) (t : ℕ → ℝ) (w : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    l21Caputo α t w n =
      l21Kernel α t n n * w n -
        (l21Kernel α t n n - l21Kernel α t n (n - 1)) * w (n - 1) -
        (∑ k ∈ Finset.Icc 1 (n - 2), (l21Kernel α t n (k + 1) - l21Kernel α t n k) * w k +
          l21Kernel α t n 1 * w 0) := by
  rw [l21Caputo_eq_sum α t w (by omega)]
  have hn1 : 1 ≤ n - 1 := by omega
  have hnot : n - 1 ∉ Finset.Icc 1 (n - 1 - 1) := by simp; omega
  rw [Icc_one_insert_right hn1, Finset.sum_insert hnot,
    show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega]; ring

/-- Universal adjacent step-ratio threshold $r_* = 4036 / 10000 = 0.4036$ guaranteeing
monotonicity and discrete energy dissipation of the nonuniform $L2$-$1_\sigma$ kernels across
all $\alpha \in (0, 1)$. -/
noncomputable def l21RatioThreshold : ℝ :=
  4036 / 10000

/-- Definitional unfolding of `NumericalAnalysis.l21RatioThreshold`. -/
@[simp, grind =] theorem l21RatioThreshold_def :
    l21RatioThreshold = 4036 / 10000 := by rfl

end DefinitionsAndAlgebra

/-! ### 2. Exact Coefficient Formulas and Integration-by-Parts Bounds -/

section CoefficientCalculus

/-- Distance $t_{n-\sigma} - t_{n-1} = (1 - \alpha / 2) \tau_n$. -/
theorem l21Offset_sub_prev (α : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    l21Offset α t n - t (n - 1) = (1 - α / 2) * gridStep t n := by
  rw [l21Offset_def, gridStep_def]; ring

/-- Distance $t_n - t_{n-\sigma} = (\alpha / 2) \tau_n$. -/
theorem self_sub_l21Offset (α : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    t n - l21Offset α t n = (α / 2) * gridStep t n := by
  rw [l21Offset_def, gridStep_def]; ring

/-- Strict inequality $t_{n-1} < t_{n-\sigma}$ for $\alpha < 2$ and $1 \le n$. -/
theorem t_prev_lt_l21Offset {α : ℝ} (hα : α < 2) {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} (hn : 1 ≤ n) : t (n - 1) < l21Offset α t n := by
  linarith [l21Offset_sub_prev α t n, mul_pos (by linarith : 0 < 1 - α / 2) (gridStep_pos ht hn)]

/-- Strict inequality $t_{n-\sigma} < t_n$ for $0 < \alpha$ and $1 \le n$. -/
theorem l21Offset_lt_t {α : ℝ} (hα : 0 < α) {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} (hn : 1 ≤ n) : l21Offset α t n < t n := by
  linarith [self_sub_l21Offset α t n, mul_pos (by linarith : 0 < α / 2) (gridStep_pos ht hn)]

/-- Strict monotonicity $t_{n-1-\sigma} < t_{n-\sigma}$ for $0 < \alpha < 2$ and $2 \le n$. -/
theorem l21Offset_strictMono {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 2 ≤ n) :
    l21Offset α t (n - 1) < l21Offset α t n :=
  (l21Offset_lt_t hα0 ht (by omega)).trans (t_prev_lt_l21Offset hα2 ht (by omega))

/-- Closed-form diagonal value
$a_0^{(n)} = (1 - \alpha / 2)^{1 - \alpha} / (\Gamma(2 - \alpha) \tau_n^\alpha)$. -/
theorem l21CoeffA_diag {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    l21CoeffA α t n n =
      (1 - α / 2) ^ (1 - α) / (Real.Gamma (2 - α) * gridStep t n ^ α) := by
  have hτ : 0 < gridStep t n := gridStep_pos ht hn
  have hmin : min (t n) (l21Offset α t n) = l21Offset α t n :=
    min_eq_right (l21Offset_lt_t hα0 ht hn).le
  have h1α : 2 - α - 1 ≠ 0 := by linarith
  have hd : 0 < 1 - α / 2 := by linarith
  rw [l21CoeffA_def, hmin, integral_rlKernel (sub_pos.mpr hα1),
    show 1 - α + 1 = 2 - α by ring, sub_self, l21Offset_sub_prev,
    rlKernel_def, rlKernel_def, Real.zero_rpow h1α, zero_div, sub_zero,
    show 2 - α - 1 = 1 - α by ring, Real.mul_rpow hd.le hτ.le]
  have hΓ : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpow : gridStep t n ^ (1 - α) / gridStep t n = (gridStep t n ^ α)⁻¹ := by
    rw [← Real.rpow_sub_one hτ.ne', show 1 - α - 1 = -α by ring, Real.rpow_neg hτ.le]
  rw [div_div, mul_comm (Real.Gamma _), ← div_div, mul_div_assoc, hpow]; field_simp

/-- Strict positivity of the diagonal coefficient $a_0^{(n)}$. -/
theorem l21CoeffA_diag_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    0 < l21CoeffA α t n n := by
  rw [l21CoeffA_diag hα0 hα1 ht hn]
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos (gridStep_pos ht hn) _))

/-- Scaling identity
$((1 - \alpha) / (1 - \alpha / 2)) a_0^{(n)} = \omega_{1-\alpha}(t_{n-\sigma} - t_{n-1})$. -/
theorem mul_l21CoeffA_diag_eq_rlKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n : ℕ} (hn : 1 ≤ n) :
    ((1 - α) / (1 - α / 2)) * l21CoeffA α t n n =
      rlKernel (1 - α) (l21Offset α t n - t (n - 1)) := by
  have hτ : 0 < gridStep t n := gridStep_pos ht hn
  have hd : 0 < 1 - α / 2 := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hΓ : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α.ne'
  rw [l21CoeffA_diag hα0 hα1 ht hn, hΓ, l21Offset_sub_prev, rlKernel_def,
    show 1 - α - 1 = -α by ring, Real.mul_rpow hd.le hτ.le]
  have hd_pow : (1 - α / 2) ^ (1 - α) / (1 - α / 2) = (1 - α / 2) ^ (-α) := by
    rw [← Real.rpow_sub_one hd.ne', show 1 - α - 1 = -α by ring]
  have hτ_pow : (gridStep t n ^ α)⁻¹ = gridStep t n ^ (-α) := (Real.rpow_neg hτ.le α).symm
  have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos h1α).ne'
  calc
    (1 - α) / (1 - α / 2) *
        ((1 - α / 2) ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α) * gridStep t n ^ α))
      = ((1 - α / 2) ^ (1 - α) / (1 - α / 2)) * (gridStep t n ^ α)⁻¹ / Real.Gamma (1 - α) := by
          field_simp
    _ = (1 - α / 2) ^ (-α) * gridStep t n ^ (-α) / Real.Gamma (1 - α) := by rw [hd_pow, hτ_pow]

/-- Integral representation of off-diagonal `l21CoeffA` for $k < n$. -/
theorem l21CoeffA_eq_integral {α : ℝ} (hα2 : α < 2) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hkn : k < n) :
    l21CoeffA α t n k =
      (∫ s in t (k - 1)..t k, rlKernel (1 - α) (l21Offset α t n - s)) / gridStep t k := by
  have hk_le : t k ≤ l21Offset α t n :=
    (ht.monotone (by omega : k ≤ n - 1)).trans (t_prev_lt_l21Offset hα2 ht (by omega)).le
  rw [l21CoeffA_def, min_eq_left hk_le]

/-- Exact antiderivative formula for off-diagonal `l21CoeffA` ($k < n$). -/
theorem l21CoeffA_eq_sub {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hkn : k < n) :
    l21CoeffA α t n k =
      (rlKernel (2 - α) (l21Offset α t n - t (k - 1)) -
        rlKernel (2 - α) (l21Offset α t n - t k)) / gridStep t k := by
  rw [l21CoeffA_eq_integral (by linarith) ht hkn, integral_rlKernel (sub_pos.mpr hα1),
    show 1 - α + 1 = 2 - α by ring]

/-- Positivity of `l21CoeffA` for all $1 \le k \le n$ and $0 < \alpha < 1$. -/
theorem l21CoeffA_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < l21CoeffA α t n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · exact l21CoeffA_diag_pos hα0 hα1 ht hk1
  · rw [l21CoeffA_eq_sub hα1 ht hlt]
    refine div_pos (sub_pos.mpr ?_) (gridStep_pos ht hk1)
    have hle1 := ht.monotone (by omega : k ≤ n - 1)
    have hlt1 := t_prev_lt_l21Offset (α := α) (by linarith) ht (n := n) (by omega)
    exact rlKernel_strictMono_of_one_lt (by linarith) (by linarith)
      (sub_lt_sub_left (ht (Nat.sub_lt hk1 one_pos)) _)

/-- Integration-by-parts identity for the midpoint-centered moment of a $C^1$ function. -/
theorem integral_sub_midpoint_mul_eq {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ s ∈ uIcc a b, HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (uIcc a b)) :
    (∫ s in a..b, (s - (a + b) / 2) * g s) =
      (1 / 2) * ∫ s in a..b, (b - s) * (s - a) * g' s := by
  let P : ℝ → ℝ := fun s ↦ -((1 / 2 : ℝ) * (b - s) * (s - a))
  have hP : ∀ s ∈ uIcc a b, HasDerivAt P (s - (a + b) / 2) s := fun s _ ↦ by
    have h := ((((hasDerivAt_id' s).const_sub b).mul ((hasDerivAt_id' s).sub_const a)).const_mul
      (1 / 2 : ℝ)).neg
    convert h using 1
    · ext x; dsimp [P]; ring
    · ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hg hP hg'.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, hibp]
  simp only [P, sub_self, mul_zero, zero_mul, neg_zero, zero_sub]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Derivative of $u \mapsto \omega_{1-\alpha}(x - u)$ for $u < x$. -/
theorem hasDerivAt_rlKernel_sub {α x s : ℝ} (hxs : s < x) :
    HasDerivAt (fun u : ℝ ↦ rlKernel (1 - α) (x - u))
      (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) s := by
  have hrpow : HasDerivAt (fun u : ℝ ↦ (x - u) ^ (-α))
      (-1 * (-α * (x - s) ^ (-α - 1))) s := by
    simpa [mul_comm] using
      ((hasDerivAt_id s).const_sub x).rpow_const (p := -α) (Or.inl (sub_pos.mpr hxs).ne')
  convert hrpow.div_const (Real.Gamma (1 - α)) using 1
  · ext u; simp [rlKernel_def, show 1 - α - 1 = -α by ring]
  · ring

/-- Continuity of $s \mapsto \omega_{1-\alpha}(x - s)$ on $[a, b]$ when $b < x$. -/
theorem continuousOn_rlKernel_sub {α x a b : ℝ} (hbx : b < x) :
    ContinuousOn (fun s : ℝ ↦ rlKernel (1 - α) (x - s)) (Icc a b) := by
  refine ContinuousOn.div_const (ContinuousOn.rpow_const
    ((continuousOn_const (s := Icc a b)).sub continuousOn_id) fun s hs ↦ Or.inl ?_) _
  have hsb : s ≤ b := hs.2; change x - s ≠ 0; linarith

/-- Continuity of the derivative $s \mapsto \alpha (x - s)^{-\alpha - 1} / \Gamma(1 - \alpha)$
on $[a, b]$ when $a \le b < x$. -/
theorem continuousOn_rlKernel_sub_deriv {α x a b : ℝ} (hab : a ≤ b) (hbx : b < x) :
    ContinuousOn (fun s : ℝ ↦ α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  refine (ContinuousOn.const_mul (ContinuousOn.rpow_const
    ((continuousOn_const (s := Icc a b)).sub continuousOn_id) fun s hs ↦ Or.inl ?_) α).div_const _
  have hsb : s ≤ b := hs.2; change x - s ≠ 0; linarith

/-- Strict positivity of the derivative of $s \mapsto \omega_{1-\alpha}(x - s)$ for
$0 < \alpha < 1$ and $s < x$. -/
theorem rlKernel_sub_deriv_pos {α x s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hsx : s < x) :
    0 < α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α) :=
  div_pos (mul_pos hα0 (Real.rpow_pos_of_pos (sub_pos.mpr hsx) _))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Monotonicity of $s \mapsto \alpha (x - s)^{-\alpha - 1} / \Gamma(1 - \alpha)$ on $(-\infty, x)$
for $0 < \alpha < 1$. -/
theorem rlKernel_sub_deriv_mono {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂) (hs₂x : s₂ < x) :
    α * (x - s₁) ^ (-α - 1) / Real.Gamma (1 - α) ≤
      α * (x - s₂) ^ (-α - 1) / Real.Gamma (1 - α) := by
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hα0.le)
    (Real.Gamma_pos_of_pos (by linarith)).le
  rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))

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

/-- Strict positivity of the quadratic correction coefficient $b_{n-k}^{(n)}$ ($1 \le k < n$). -/
theorem l21CoeffB_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    0 < l21CoeffB α t n k := by
  set a := t (k - 1); set b := t k; set x := l21Offset α t n
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos)
  have hbx : b < x :=
    (ht.monotone (by omega : k ≤ n - 1)).trans_lt (t_prev_lt_l21Offset (by linarith) ht (by omega))
  have hτk := gridStep_pos ht hk1; have hτk1 := gridStep_pos ht (by omega : 1 ≤ k + 1)
  rw [l21CoeffB_def]
  refine mul_pos (div_pos two_pos (mul_pos hτk (add_pos hτk hτk1))) ?_
  rw [integral_sub_midpoint_mul_eq
    (fun s hs ↦ hasDerivAt_rlKernel_sub (by rw [uIcc_of_le hab.le] at hs; linarith [hs.2]))
    (continuousOn_rlKernel_sub_deriv hab.le hbx)]
  refine mul_pos (by norm_num) ?_
  set c₀ := α * (x - a) ^ (-α - 1) / Real.Gamma (1 - α)
  have hc₀ : 0 < c₀ := rlKernel_sub_deriv_pos hα0 hα1 (hab.trans hbx)
  have hlow : c₀ * ((b - a) ^ 3 / 6) ≤
      ∫ s in a..b, (b - s) * (s - a) * (α * (x - s) ^ (-α - 1) / Real.Gamma (1 - α)) := by
    rw [← integral_quad_weight, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      (Continuous.intervalIntegrable (by fun_prop) a b)
      ((Continuous.intervalIntegrable (by fun_prop) a b).mul_continuousOn
        (continuousOn_rlKernel_sub_deriv hab.le hbx)) fun s hs ↦ by
      nlinarith [mul_nonneg (by linarith [hs.2] : 0 ≤ b - s) (by linarith [hs.1] : 0 ≤ s - a),
        rlKernel_sub_deriv_mono hα0 hα1 hs.1 (hs.2.trans_lt hbx)]
  linarith [mul_pos hc₀ (div_pos (pow_pos (sub_pos.mpr hab) 3) (by norm_num : (0 : ℝ) < 6))]

/-- Adjacent step-ratio lower bound
$a_{n-k}^{(n)} - b_{n-k}^{(n)} \ge \frac{r_{k+1}}{1 + r_{k+1}} a_{n-k}^{(n)}$. -/
theorem l21CoeffA_sub_l21CoeffB_ge {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (gridRatio t (k + 1) / (1 + gridRatio t (k + 1))) * l21CoeffA α t n k ≤
      l21CoeffA α t n k - l21CoeffB α t n k := by
  set a := t (k - 1); set b := t k; set x := l21Offset α t n
  have hab : a < b := ht (Nat.sub_lt hk1 one_pos)
  have hbx : b < x :=
    (ht.monotone (by omega : k ≤ n - 1)).trans_lt (t_prev_lt_l21Offset (by linarith) ht (by omega))
  have hτk := gridStep_pos ht hk1; have hτk1 := gridStep_pos ht (by omega : 1 ≤ k + 1)
  have hcont := continuousOn_rlKernel_sub (α := α) (a := a) hbx
  have hint_le : (∫ s in a..b, (s - (a + b) / 2) * rlKernel (1 - α) (x - s)) ≤
      ((b - a) / 2) * ∫ s in a..b, rlKernel (1 - α) (x - s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab.le
      (((Continuous.continuousOn (by fun_prop)).mul hcont).intervalIntegrable_of_Icc hab.le)
      ((hcont.const_mul _).intervalIntegrable_of_Icc hab.le) fun s hs ↦
      mul_le_mul_of_nonneg_right (by linarith [hs.2])
        (rlKernel_nonneg (sub_pos.mpr hα1) (by linarith [hs.2]))
  have hb_le : l21CoeffB α t n k ≤
      (gridStep t k / (gridStep t k + gridStep t (k + 1))) * l21CoeffA α t n k := by
    rw [l21CoeffB_def, l21CoeffA_eq_integral (by linarith) ht hkn]
    have hmul := mul_le_mul_of_nonneg_left hint_le
      (div_pos two_pos (mul_pos hτk (add_pos hτk hτk1))).le
    rw [show b - a = gridStep t k from (gridStep_def t k).symm] at hmul
    have h1 := hτk.ne'; have h2 := (add_pos hτk hτk1).ne'
    have hrhs : (2 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
        ((gridStep t k / 2) * ∫ s in a..b, rlKernel (1 - α) (x - s)) =
        (gridStep t k / (gridStep t k + gridStep t (k + 1))) *
          ((∫ s in a..b, rlKernel (1 - α) (x - s)) / gridStep t k) := by field_simp
    linarith
  have hrat : 1 - gridStep t k / (gridStep t k + gridStep t (k + 1)) =
      gridRatio t (k + 1) / (1 + gridRatio t (k + 1)) := by
    rw [gridRatio_def, Nat.add_sub_cancel]
    have h1 := hτk.ne'; have h2 := (add_pos hτk hτk1).ne'
    have h3 : 1 + gridStep t (k + 1) / gridStep t k ≠ 0 := by positivity
    field_simp; ring
  rw [← hrat]; linarith

end CoefficientCalculus

/-! ### 3. Abstract $L2$-$1_\sigma$ Quadrature Operators for Arbitrary Kernels -/

section AbstractQuadrature

/-- Cell-average linear quadrature coefficient $\frac{1}{\tau_k} \int_{t_{k-1}}^{t_k} g(s)\,ds$
induced by a weight function $g$. -/
noncomputable def l21QuadAvg (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∫ s in t (k - 1)..t k, g s) / gridStep t k

/-- Definitional unfolding of `NumericalAnalysis.l21QuadAvg`. -/
theorem l21QuadAvg_def (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    l21QuadAvg g t k = (∫ s in t (k - 1)..t k, g s) / gridStep t k := by rfl

/-- Midpoint-centered quadratic moment correction coefficient
$\frac{2}{\tau_k(\tau_k + \tau_{k+1})} \int_{t_{k-1}}^{t_k} (s - t_{k-1/2}) g(s)\,ds$. -/
noncomputable def l21QuadMoment (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
    ∫ s in t (k - 1)..t k, (s - (t (k - 1) + t k) / 2) * g s

/-- Definitional unfolding of `NumericalAnalysis.l21QuadMoment`. -/
theorem l21QuadMoment_def (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    l21QuadMoment g t k =
      (2 / (gridStep t k * (gridStep t k + gridStep t (k + 1)))) *
        ∫ s in t (k - 1)..t k, (s - (t (k - 1) + t k) / 2) * g s := by rfl

/-- Composite $L2$-$1_\sigma$ quadrature weight $K_k[g]$ for off-diagonal index $k \ge 1$. -/
noncomputable def l21QuadKernel (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 1 then l21QuadAvg g t 1 - l21QuadMoment g t 1
  else l21QuadAvg g t k + l21QuadMoment g t (k - 1) / gridRatio t k - l21QuadMoment g t k

/-- Definitional unfolding of `NumericalAnalysis.l21QuadKernel`. -/
theorem l21QuadKernel_def (g : ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    l21QuadKernel g t k =
      if k = 1 then l21QuadAvg g t 1 - l21QuadMoment g t 1
      else l21QuadAvg g t k + l21QuadMoment g t (k - 1) / gridRatio t k -
        l21QuadMoment g t k := by
  rfl

/-- Difference linearity of `l21QuadAvg`. -/
theorem l21QuadAvg_sub {f g : ℝ → ℝ} {t : ℕ → ℝ} {k : ℕ} (hab : t (k - 1) ≤ t k)
    (hf : ContinuousOn f (Icc (t (k - 1)) (t k)))
    (hg : ContinuousOn g (Icc (t (k - 1)) (t k))) :
    l21QuadAvg f t k - l21QuadAvg g t k = l21QuadAvg (fun s ↦ f s - g s) t k := by
  simp only [l21QuadAvg_def, ← sub_div]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab)
    (hg.intervalIntegrable_of_Icc hab)]

/-- Difference linearity of `l21QuadMoment`. -/
theorem l21QuadMoment_sub {f g : ℝ → ℝ} {t : ℕ → ℝ} {k : ℕ} (hab : t (k - 1) ≤ t k)
    (hf : ContinuousOn f (Icc (t (k - 1)) (t k)))
    (hg : ContinuousOn g (Icc (t (k - 1)) (t k))) :
    l21QuadMoment f t k - l21QuadMoment g t k = l21QuadMoment (fun s ↦ f s - g s) t k := by
  simp only [l21QuadMoment_def, ← mul_sub]
  have hw : ContinuousOn (fun s ↦ s - (t (k - 1) + t k) / 2) (Icc (t (k - 1)) (t k)) :=
    Continuous.continuousOn (by fun_prop)
  have hi1 : IntervalIntegrable (fun s ↦ (s - (t (k - 1) + t k) / 2) * f s) volume
      (t (k - 1)) (t k) := (hw.mul hf).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun s ↦ (s - (t (k - 1) + t k) / 2) * g s) volume
      (t (k - 1)) (t k) := (hw.mul hg).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_sub hi1 hi2]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Difference linearity of `l21QuadKernel` on a strictly increasing grid. -/
theorem l21QuadKernel_sub {f g : ℝ → ℝ} {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ}
    (hk1 : 1 ≤ k) (hf : ContinuousOn f (Icc (t 0) (t k)))
    (hg : ContinuousOn g (Icc (t 0) (t k))) :
    l21QuadKernel f t k - l21QuadKernel g t k = l21QuadKernel (fun s ↦ f s - g s) t k := by
  have hsub1 : Icc (t (k - 1)) (t k) ⊆ Icc (t 0) (t k) :=
    Icc_subset_Icc (ht.monotone (Nat.zero_le _)) le_rfl
  have hab1 : t (k - 1) ≤ t k := (ht (Nat.sub_lt hk1 one_pos)).le
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [l21QuadKernel_def, ↓reduceIte]
    rw [← l21QuadAvg_sub hab1 (hf.mono hsub1) (hg.mono hsub1),
      ← l21QuadMoment_sub hab1 (hf.mono hsub1) (hg.mono hsub1)]; ring
  · have hsub0 : Icc (t (k - 1 - 1)) (t (k - 1)) ⊆ Icc (t 0) (t k) :=
      Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone (by omega))
    have hab0 : t (k - 1 - 1) ≤ t (k - 1) := (ht (by omega)).le
    simp only [l21QuadKernel_def, show k ≠ 1 by omega, ↓reduceIte]
    rw [← l21QuadAvg_sub hab1 (hf.mono hsub1) (hg.mono hsub1),
      ← l21QuadMoment_sub hab1 (hf.mono hsub1) (hg.mono hsub1),
      ← l21QuadMoment_sub hab0 (hf.mono hsub0) (hg.mono hsub0)]; ring

/-- Identify off-diagonal `l21Kernel α t n k` ($1 \le k < n$) as `l21QuadKernel` applied to the
shifted Riemann–Liouville weight $s \mapsto \omega_{1-\alpha}(t_{n-\sigma} - s)$. -/
theorem l21Kernel_eq_l21QuadKernel {α : ℝ} (hα2 : α < 2) {t : ℕ → ℝ} (ht : StrictMono t)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    l21Kernel α t n k =
      l21QuadKernel (fun s ↦ rlKernel (1 - α) (l21Offset α t n - s)) t k := by
  have hn2 : 2 ≤ n := by omega
  have hA := l21CoeffA_eq_integral hα2 ht hkn
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [l21Kernel_first_of_two_le α t hn2, hA, l21QuadKernel_def]
    simp [l21QuadAvg_def, l21QuadMoment_def, l21CoeffB_def]
  · rw [l21Kernel_mid_of_two_le α t hk2 hkn, hA, l21QuadKernel_def]
    simp [show k ≠ 1 by omega, l21QuadAvg_def, l21QuadMoment_def, l21CoeffB_def]

end AbstractQuadrature

end NumericalAnalysis
