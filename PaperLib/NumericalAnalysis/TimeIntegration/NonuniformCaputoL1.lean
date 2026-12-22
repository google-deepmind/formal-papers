module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Nonuniform $L1$ Caputo Discretization: Kernel Monotonicity, MBP, Coercivity, and Consistency

Develops the nonuniform $L1$ finite-difference approximation of the left-sided Caputo fractional
derivative ${}_{t_{n_0}}^C D_t^\alpha v(t_n)$ of order $\alpha \in (0, 1)$ on an arbitrary strictly
increasing temporal grid $t_0 < t_1 < \cdots < t_N$ (all results verified under standard Lean
axioms):

$$(\mathbb{D}_\tau^\alpha v)^n := \sum_{k=1}^n A_{n-k}^{(n)} (v_k - v_{k-1}), \qquad
A_{n-k}^{(n)} := \frac{1}{\tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_n - s)\,\mathrm{d}s
= \frac{\omega_{2-\alpha}(t_n - t_{k-1}) - \omega_{2-\alpha}(t_n - t_k)}{\tau_k},$$

where $\omega_\beta(x) := x^{\beta - 1} / \Gamma(\beta)$ is the Riemann–Liouville kernel,
$\tau_k := t_k - t_{k-1}$ is the local time step, and $r_k := \tau_k / \tau_{k-1}$ is the
adjacent step ratio.

## Main declarations

- `NumericalAnalysis.rlKernel`, `NumericalAnalysis.rlKernel_def`, `NumericalAnalysis.rlKernel_pos`,
  `NumericalAnalysis.rlKernel_nonneg`, `NumericalAnalysis.rlKernel_strictAnti`,
  `NumericalAnalysis.integral_rlKernel`, `NumericalAnalysis.rlKernel_eq_laplace`:
  Riemann–Liouville kernel $\omega_\beta(x)$, positivity, monotonicity, exact antiderivative,
  subinterval integral bounds, and Euler–Laplace representation on $(0, \infty)$.
- `NumericalAnalysis.gridStep`, `NumericalAnalysis.gridStep_def`,
  `NumericalAnalysis.gridStep_pos_on`, `NumericalAnalysis.gridStep_pos`,
  `NumericalAnalysis.gridStep_nonneg`, `NumericalAnalysis.gridRatio`,
  `NumericalAnalysis.gridRatio_def`, `NumericalAnalysis.gridRatio_pos`,
  `NumericalAnalysis.gridStep_eq_mul_gridRatio`:
  local temporal grid steps $\tau_k$ and adjacent step ratios $r_k$.
- `NumericalAnalysis.l1Kernel`, `NumericalAnalysis.l1Kernel_def`,
  `NumericalAnalysis.l1Kernel_eq_integral`, `NumericalAnalysis.l1Kernel_diag`,
  `NumericalAnalysis.l1Kernel_pos_on`, `NumericalAnalysis.l1Kernel_pos`,
  `NumericalAnalysis.rlKernel_le_l1Kernel`, `NumericalAnalysis.l1Kernel_le_rlKernel`,
  `NumericalAnalysis.l1Kernel_lt_rlKernel`, `NumericalAnalysis.rlKernel_lt_l1Kernel`,
  `NumericalAnalysis.l1Kernel_mono_on`, `NumericalAnalysis.l1Kernel_strictMono_on`,
  `NumericalAnalysis.l1Kernel_lt_pointwise`, `NumericalAnalysis.pointwise_lt_l1Kernel`,
  `NumericalAnalysis.l1Kernel_strictMono`:
  nonuniform $L1$ discrete convolution kernels $A_{n-k}^{(n)}$, integral identity, positivity,
  pointwise kernel bracketing, and monotonicity on arbitrary strictly increasing grids.
- `NumericalAnalysis.l1CaputoFrom`, `NumericalAnalysis.l1Caputo`, `NumericalAnalysis.l1Caputo_def`,
  `NumericalAnalysis.l1Caputo_zero`, `NumericalAnalysis.l1Caputo_one`,
  `NumericalAnalysis.l1Caputo_const`, `NumericalAnalysis.l1Caputo_add`,
  `NumericalAnalysis.l1Caputo_sub`, `NumericalAnalysis.l1Caputo_smul`,
  `NumericalAnalysis.l1Caputo_congr`, `NumericalAnalysis.l1CaputoFrom_affine`,
  `NumericalAnalysis.l1History_eq_sum`, `NumericalAnalysis.l1Caputo_eq_sum`,
  `NumericalAnalysis.abs_l1History_le`, `NumericalAnalysis.l1Caputo_nonneg_of_max`,
  `NumericalAnalysis.inner_l1CaputoFrom_self_ge`, `NumericalAnalysis.l1CaputoFrom_norm_mul_norm_le`,
  `NumericalAnalysis.l1CaputoFrom_sqrt_sum_sq_le`:
  offset and base-zero discrete $L1$ Caputo operators, linearity, affine exactness,
  summation-by-parts decomposition, $\ell^\infty$ history bound, discrete maximum-principle
  comparison inequality, and Alikhanov / Huang–An–Chen discrete coercivity inequalities.
- `NumericalAnalysis.l1Kernel_eq_laplace`, `NumericalAnalysis.l1Kernel_inner_nonneg`,
  `NumericalAnalysis.l1Caputo_inner_nonneg`, `NumericalAnalysis.l1Caputo_uniform_inner_nonneg`,
  `NumericalAnalysis.exists_neg_l1Caputo_state_inner`:
  unconditional positive semidefiniteness of the nonuniform $L1$ convolution kernel and gradient
  inner product via Laplace transform and Tonelli's theorem, together with the uniform-grid state
  inner-product inequality and an explicit nonuniform counterexample showing why the backward
  difference is essential in the outer factor on general nonuniform grids.

## References

* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Topology

namespace NumericalAnalysis

/-! ### 1. Riemann–Liouville Kernel and Temporal Grid Steps -/

section KernelAndGrid

/-- Riemann–Liouville fractional kernel $\omega_\beta(x) = x^{\beta - 1} / \Gamma(\beta)$. -/
@[expose] noncomputable def rlKernel (β x : ℝ) : ℝ :=
  x ^ (β - 1) / Real.Gamma β

/-- Definitional unfolding of `NumericalAnalysis.rlKernel`. -/
@[grind =] theorem rlKernel_def (β x : ℝ) :
    rlKernel β x = x ^ (β - 1) / Real.Gamma β := rfl

/-- Positivity of `rlKernel β x` for `0 < β` and `0 < x`. -/
theorem rlKernel_pos {β x : ℝ} (hβ : 0 < β) (hx : 0 < x) : 0 < rlKernel β x := by
  rw [rlKernel_def]
  exact div_pos (Real.rpow_pos_of_pos hx _) (Real.Gamma_pos_of_pos hβ)

/-- Nonnegativity of `rlKernel β x` for `0 < β` and `0 ≤ x`. -/
theorem rlKernel_nonneg {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) : 0 ≤ rlKernel β x := by
  rw [rlKernel_def]
  exact div_nonneg (Real.rpow_nonneg hx _) (Real.Gamma_pos_of_pos hβ).le

/-- For `0 < β < 1`, `rlKernel β` is strictly decreasing on `(0, ∞)`. -/
theorem rlKernel_strictAnti {β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hx : 0 < x) (hxy : x < y) : rlKernel β y < rlKernel β x := by
  rw [rlKernel_def, rlKernel_def]
  refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos hβ0)
  have hy : 0 < y := hx.trans hxy
  rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hβ1))

/-- For `1 < β` and `0 ≤ x < y`, `rlKernel β x < rlKernel β y`. -/
theorem rlKernel_strictMono_of_one_lt {β x y : ℝ} (hβ : 1 < β)
    (hx : 0 ≤ x) (hxy : x < y) : rlKernel β x < rlKernel β y := by
  rw [rlKernel_def, rlKernel_def]
  refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos (by linarith))
  exact Real.rpow_lt_rpow hx hxy (sub_pos.mpr hβ)

/-- Exact interval integral of the shifted Riemann–Liouville kernel:
$\int_a^b \omega_\beta(c - s)\,\mathrm{d}s = \omega_{\beta + 1}(c - a) - \omega_{\beta + 1}(c - b)$
for $\beta > 0$. -/
theorem integral_rlKernel {β a b c : ℝ} (hβ : 0 < β) :
    (∫ s in a..b, rlKernel β (c - s)) =
      rlKernel (β + 1) (c - a) - rlKernel (β + 1) (c - b) := by
  simp_rw [rlKernel_def, intervalIntegral.integral_div]
  have hcomp : (∫ s in a..b, (c - s) ^ (β - 1)) = ∫ u in (c - b)..(c - a), u ^ (β - 1) := by
    simpa [sub_self] using
      (intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (β - 1)) c)
  rw [hcomp, integral_rpow (Or.inl (by linarith)), show β - 1 + 1 = β by ring,
    Real.Gamma_add_one hβ.ne']
  have hΓ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  field_simp
  simp only [add_sub_cancel_right]

/-- Interval integrability of the shifted singular kernel `z ↦ rlKernel (1 - β) (c - z)` for
`β < 1`. -/
theorem intervalIntegrable_rlKernel_sub {β c a b : ℝ} (hβ1 : β < 1) :
    IntervalIntegrable (fun z : ℝ ↦ rlKernel (1 - β) (c - z)) volume a b := by
  have hi : IntervalIntegrable (fun z : ℝ ↦ (c - z) ^ ((1 - β) - 1)) volume a b := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := c - b) (b := c - a)
      (by linarith : (-1 : ℝ) < (1 - β) - 1)).comp_sub_left c |>.symm
  simpa [rlKernel_def] using hi.div_const (Real.Gamma (1 - β))

/-- Lower endpoint bound
`(b - a) * rlKernel (1 - β) (c - a) ≤ ∫ z in a..b, rlKernel (1 - β) (c - z)`
for `0 ≤ β < 1` and `a ≤ b ≤ c`. -/
theorem rlKernel_mul_le_integral {β c a b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) * rlKernel (1 - β) (c - a) ≤ ∫ z in a..b, rlKernel (1 - β) (c - z) := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_rlKernel_sub hβ1) |>.mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo fun z hz ↦ ?_
  rw [rlKernel_def, rlKernel_def, show (1 - β) - 1 = -β by ring]
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).le
  exact Real.rpow_le_rpow_of_nonpos (by linarith [hz.2, hbc]) (by linarith [hz.1]) (by linarith)

/-- Upper endpoint bound
`∫ z in a..b, rlKernel (1 - β) (c - z) ≤ (b - a) * rlKernel (1 - β) (c - b)`
for `0 ≤ β < 1` and `a ≤ b < c`. -/
theorem integral_rlKernel_le_mul {β c a b : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hab : a ≤ b) (hbc : b < c) :
    ∫ z in a..b, rlKernel (1 - β) (c - z) ≤ (b - a) * rlKernel (1 - β) (c - b) := by
  rw [← smul_eq_mul, ← intervalIntegral.integral_const, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegrable_rlKernel_sub hβ1) |>.mono_set Ioo_subset_Ioc_self)
    (continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun z hz ↦ ?_
  rw [rlKernel_def, rlKernel_def, show (1 - β) - 1 = -β by ring]
  refine div_le_div_of_nonneg_right ?_ (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).le
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hbc) (by linarith [hz.2]) (by linarith)

/-- Strict lower endpoint bound
`(b - a) * rlKernel (1 - β) (c - a) < ∫ z in a..b, rlKernel (1 - β) (c - z)`
for `0 < β < 1` and `a < b ≤ c`. -/
theorem rlKernel_mul_lt_integral {β c a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hab : a < b) (hbc : b ≤ c) :
    (b - a) * rlKernel (1 - β) (c - a) < ∫ z in a..b, rlKernel (1 - β) (c - z) := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have h1 := rlKernel_mul_le_integral hβ0.le hβ1 (c := c) ham.le (hmb.le.trans hbc)
  have h2 := rlKernel_mul_le_integral hβ0.le hβ1 (c := c) hmb.le hbc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rlKernel_sub (a := a) (b := m) (c := c) hβ1)
    (intervalIntegrable_rlKernel_sub (a := m) (b := b) (c := c) hβ1)
  have hstrict : (b - m) * rlKernel (1 - β) (c - a) < (b - m) * rlKernel (1 - β) (c - m) :=
    mul_lt_mul_of_pos_left
      (rlKernel_strictAnti (sub_pos.mpr hβ1) (by linarith) (by linarith) (by linarith))
      (sub_pos.mpr hmb)
  have hm_eq : b - a = (m - a) + (b - m) := by ring
  rw [hm_eq, add_mul, ← hsplit]
  linarith

/-- Strict upper endpoint bound
`∫ z in a..b, rlKernel (1 - β) (c - z) < (b - a) * rlKernel (1 - β) (c - b)`
for `0 < β < 1` and `a < b < c`. -/
theorem integral_rlKernel_lt_mul {β c a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hab : a < b) (hbc : b < c) :
    ∫ z in a..b, rlKernel (1 - β) (c - z) < (b - a) * rlKernel (1 - β) (c - b) := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have h1 := integral_rlKernel_le_mul hβ0.le hβ1 (c := c) ham.le (hmb.trans hbc)
  have h2 := integral_rlKernel_le_mul hβ0.le hβ1 (c := c) hmb.le hbc
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rlKernel_sub (a := a) (b := m) (c := c) hβ1)
    (intervalIntegrable_rlKernel_sub (a := m) (b := b) (c := c) hβ1)
  have hstrict : (m - a) * rlKernel (1 - β) (c - m) < (m - a) * rlKernel (1 - β) (c - b) :=
    mul_lt_mul_of_pos_left
      (rlKernel_strictAnti (sub_pos.mpr hβ1) (by linarith) (sub_pos.mpr hbc) (by linarith))
      (sub_pos.mpr ham)
  have hm_eq : b - a = (m - a) + (b - m) := by ring
  rw [hm_eq, add_mul, ← hsplit]
  linarith

/-- Local temporal step size $\tau_k = t_k - t_{k-1}$ (returning `0` at `k = 0`). -/
@[expose] def gridStep (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t k - t (k - 1)

/-- Definitional unfolding of `NumericalAnalysis.gridStep`. -/
@[grind =] theorem gridStep_def (t : ℕ → ℝ) (k : ℕ) :
    gridStep t k = t k - t (k - 1) := rfl

/-- Initial mesh step `gridStep t 0 = 0`. -/
@[simp, grind =] theorem gridStep_zero (t : ℕ → ℝ) : gridStep t 0 = 0 := by
  simp [gridStep_def]

/-- Successor mesh step `gridStep t (k + 1) = t (k + 1) - t k`. -/
@[simp, grind =] theorem gridStep_succ (t : ℕ → ℝ) (k : ℕ) :
    gridStep t (k + 1) = t (k + 1) - t k := rfl

/-- Positivity of `gridStep t k` for `n₀ < k` on a grid strictly increasing on `Set.Ici n₀`. -/
theorem gridStep_pos_on {t : ℕ → ℝ} {n₀ k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀))
    (hk : n₀ < k) : 0 < gridStep t k := by
  rw [gridStep_def]
  exact sub_pos.mpr (ht (Set.mem_Ici.mpr (Nat.le_sub_one_of_lt hk)) (Set.mem_Ici.mpr hk.le)
    (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le n₀) hk) one_pos))

/-- Positivity of `gridStep t k` for `1 ≤ k` on a strictly increasing grid. -/
theorem gridStep_pos {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 1 ≤ k) :
    0 < gridStep t k :=
  gridStep_pos_on (ht.strictMonoOn _) hk

/-- Nonnegativity of `gridStep t k` on a monotone grid. -/
theorem gridStep_nonneg {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) :
    0 ≤ gridStep t k := by
  rw [gridStep_def]
  exact sub_nonneg.mpr (ht (Nat.sub_le k 1))

/-- Adjacent temporal step-size ratio $r_k = \tau_k / \tau_{k-1}$. -/
@[expose] noncomputable def gridRatio (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  gridStep t k / gridStep t (k - 1)

/-- Definitional unfolding of `NumericalAnalysis.gridRatio`. -/
@[grind =] theorem gridRatio_def (t : ℕ → ℝ) (k : ℕ) :
    gridRatio t k = gridStep t k / gridStep t (k - 1) := rfl

/-- Positivity of `gridRatio t k` for `2 ≤ k` on a strictly increasing grid. -/
theorem gridRatio_pos {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 2 ≤ k) :
    0 < gridRatio t k := by
  rw [gridRatio_def]
  exact div_pos (gridStep_pos ht (by omega)) (gridStep_pos ht (by omega))

/-- Step-size recursion $\tau_k = r_k \tau_{k-1}$ for `2 ≤ k` on a strictly increasing grid. -/
theorem gridStep_eq_mul_gridRatio {t : ℕ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 2 ≤ k) :
    gridStep t k = gridRatio t k * gridStep t (k - 1) := by
  rw [gridRatio_def, div_mul_cancel₀ _ (gridStep_pos ht (by omega)).ne']

end KernelAndGrid

/-! ### 2. Nonuniform $L1$ Convolution Kernel, Positivity, and Strict Monotonicity -/

section L1Kernel

/-- Nonuniform $L1$ discrete convolution kernel $A_{n-k}^{(n)}$ (indexed by $1 \le k \le n$):
$A_{n-k}^{(n)} = \frac{\omega_{2-\alpha}(t_n - t_{k-1}) - \omega_{2-\alpha}(t_n - t_k)}{\tau_k}$. -/
@[expose] noncomputable def l1Kernel (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (rlKernel (2 - α) (t n - t (k - 1)) - rlKernel (2 - α) (t n - t k)) / gridStep t k

/-- Definitional unfolding of `NumericalAnalysis.l1Kernel`. -/
@[grind =] theorem l1Kernel_def (α : ℝ) (t : ℕ → ℝ) (n k : ℕ) :
    l1Kernel α t n k =
      (rlKernel (2 - α) (t n - t (k - 1)) - rlKernel (2 - α) (t n - t k)) / gridStep t k := rfl

/-- Vanishing of the zero-index kernel `l1Kernel α t n 0 = 0`. -/
@[simp, grind =] theorem l1Kernel_zero_right (α : ℝ) (t : ℕ → ℝ) (n : ℕ) :
    l1Kernel α t n 0 = 0 := by
  simp [l1Kernel_def]

/-- Integral representation of the nonuniform $L1$ discrete convolution kernel:
$A_{n-k}^{(n)} = \frac{1}{\tau_k} \int_{t_{k-1}}^{t_k} \omega_{1-\alpha}(t_n - s)\,\mathrm{d}s$
for $\alpha < 1$. -/
theorem l1Kernel_eq_integral {α : ℝ} (hα1 : α < 1) (t : ℕ → ℝ) (n k : ℕ) :
    l1Kernel α t n k =
      (∫ s in t (k - 1)..t k, rlKernel (1 - α) (t n - s)) / gridStep t k := by
  rw [l1Kernel_def, integral_rlKernel (sub_pos.mpr hα1), show 1 - α + 1 = 2 - α by ring]

/-- Closed-form diagonal value $A_0^{(n)} = \frac{\tau_n^{-\alpha}}{\Gamma(2 - \alpha)}$
for $\alpha < 1$ whenever $t_{n-1} < t_n$. -/
theorem l1Kernel_diag_of_lt {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ} {n : ℕ}
    (htn : t (n - 1) < t n) :
    l1Kernel α t n n = gridStep t n ^ (-α) / Real.Gamma (2 - α) := by
  have hτ : 0 < gridStep t n := sub_pos.mpr htn
  have h1α : 2 - α - 1 ≠ 0 := sub_ne_zero.mpr (by linarith)
  rw [l1Kernel_def, sub_self, rlKernel_def, rlKernel_def, Real.zero_rpow h1α, zero_div, sub_zero,
    ← gridStep_def, div_div, mul_comm (Real.Gamma _), ← div_div, ← Real.rpow_sub_one hτ.ne']
  ring_nf

/-- Closed-form diagonal value $A_0^{(n)} = \frac{\tau_n^{-\alpha}}{\Gamma(2 - \alpha)}$
for $\alpha < 1$ and $1 \le n$. -/
theorem l1Kernel_diag {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ} (ht : StrictMono t)
    {n : ℕ} (hn : 1 ≤ n) :
    l1Kernel α t n n = gridStep t n ^ (-α) / Real.Gamma (2 - α) :=
  l1Kernel_diag_of_lt hα1 (ht (Nat.sub_lt hn one_pos))

/-- **(P1) Positivity of the nonuniform $L1$ convolution kernel on `Set.Ici n₀`**:
$0 < A_{n-k}^{(n)}$ for all $\alpha < 1$, grids strictly increasing on `Set.Ici n₀`, and
$n_0 < k \le n$. -/
theorem l1Kernel_pos_on {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ} {n₀ n k : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k ≤ n) :
    0 < l1Kernel α t n k := by
  rw [l1Kernel_def]
  refine div_pos ?_ (gridStep_pos_on ht hk)
  have hle := ht.monotoneOn (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (hk.le.trans hkn)) hkn
  have hlt := ht (Set.mem_Ici.mpr (Nat.le_sub_one_of_lt hk)) (Set.mem_Ici.mpr hk.le)
    (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le n₀) hk) one_pos)
  exact sub_pos.mpr (rlKernel_strictMono_of_one_lt (by linarith) (sub_nonneg.mpr hle)
    (sub_lt_sub_left hlt (t n)))

/-- **(P1) Positivity of the nonuniform $L1$ convolution kernel**:
$0 < A_{n-k}^{(n)}$ for all $\alpha < 1$, strictly increasing grids $t$, and $1 \le k \le n$. -/
theorem l1Kernel_pos {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < l1Kernel α t n k :=
  l1Kernel_pos_on hα1 (ht.strictMonoOn _) hk1 hkn

/-- Lower pointwise bracketing on `Set.Ici n₀` for `0 ≤ α < 1` and `n₀ < k ≤ n`:
$\omega_{1-\alpha}(t_n - t_{k-1}) \le A_{n-k}^{(n)}$. -/
theorem rlKernel_le_l1Kernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k ≤ n) :
    rlKernel (1 - α) (t n - t (k - 1)) ≤ l1Kernel α t n k := by
  have hτ : 0 < gridStep t k := gridStep_pos_on ht hk
  have hle_nk := ht.monotoneOn (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (hk.le.trans hkn)) hkn
  rw [l1Kernel_eq_integral hα1, le_div_iff₀ hτ, mul_comm, gridStep_def t k]
  exact rlKernel_mul_le_integral hα0 hα1 (sub_pos.mp hτ).le hle_nk

/-- Upper pointwise bracketing on `Set.Ici n₀` for `0 ≤ α < 1` and `n₀ < k < n`:
$A_{n-k}^{(n)} \le \omega_{1-\alpha}(t_n - t_k)$. -/
theorem l1Kernel_le_rlKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k < n) :
    l1Kernel α t n k ≤ rlKernel (1 - α) (t n - t k) := by
  have hτ : 0 < gridStep t k := gridStep_pos_on ht hk
  have hlt_nk := ht (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (hk.le.trans hkn.le)) hkn
  rw [l1Kernel_eq_integral hα1, div_le_iff₀ hτ, mul_comm, gridStep_def t k]
  exact integral_rlKernel_le_mul hα0 hα1 (sub_pos.mp hτ).le hlt_nk

/-- Strict upper pointwise bracketing on `Set.Ici n₀` for `0 < α < 1` and `n₀ < k < n`:
$A_{n-k}^{(n)} < \omega_{1-\alpha}(t_n - t_k)$. -/
theorem l1Kernel_lt_rlKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k < n) :
    l1Kernel α t n k < rlKernel (1 - α) (t n - t k) := by
  have hτ : 0 < gridStep t k := gridStep_pos_on ht hk
  have hlt_nk := ht (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (hk.le.trans hkn.le)) hkn
  rw [l1Kernel_eq_integral hα1, div_lt_iff₀ hτ, mul_comm, gridStep_def t k]
  exact integral_rlKernel_lt_mul hα0 hα1 (sub_pos.mp hτ) hlt_nk

/-- Strict lower pointwise bracketing on `Set.Ici n₀` for `0 < α < 1` and `n₀ < k ≤ n`:
$\omega_{1-\alpha}(t_n - t_{k-1}) < A_{n-k}^{(n)}$. -/
theorem rlKernel_lt_l1Kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k ≤ n) :
    rlKernel (1 - α) (t n - t (k - 1)) < l1Kernel α t n k := by
  have hτ : 0 < gridStep t k := gridStep_pos_on ht hk
  have hle_nk := ht.monotoneOn (Set.mem_Ici.mpr hk.le) (Set.mem_Ici.mpr (hk.le.trans hkn)) hkn
  rw [l1Kernel_eq_integral hα1, lt_div_iff₀ hτ, mul_comm, gridStep_def t k]
  exact rlKernel_mul_lt_integral hα0 hα1 (sub_pos.mp hτ) hle_nk

/-- Monotonicity of `l1Kernel` on `Set.Ici n₀` for `0 ≤ α < 1`, `n₀ < k`, `k + 1 ≤ n`:
$A_{n-k}^{(n)} \le A_{n-(k+1)}^{(n)}$. -/
theorem l1Kernel_mono_on {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k + 1 ≤ n) :
    l1Kernel α t n k ≤ l1Kernel α t n (k + 1) := by
  simpa only [Nat.add_sub_cancel] using
    (l1Kernel_le_rlKernel hα0 hα1 ht hk (Nat.lt_of_succ_le hkn)).trans
      (rlKernel_le_l1Kernel hα0 hα1 ht (Nat.lt_succ_of_lt hk) hkn)

/-- Strict monotonicity of `l1Kernel` on `Set.Ici n₀` for `0 < α < 1`, `n₀ < k`, `k + 1 ≤ n`:
$A_{n-k}^{(n)} < A_{n-(k+1)}^{(n)}$. -/
theorem l1Kernel_strictMono_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k + 1 ≤ n) :
    l1Kernel α t n k < l1Kernel α t n (k + 1) := by
  simpa only [Nat.add_sub_cancel] using
    (l1Kernel_lt_rlKernel hα0 hα1 ht hk (Nat.lt_of_succ_le hkn)).trans_le
      (rlKernel_le_l1Kernel hα0.le hα1 ht (Nat.lt_succ_of_lt hk) hkn)

/-- Upper pointwise bracketing of the nonuniform $L1$ kernel for $2 \le k \le n$:
$A_{n-k+1}^{(n)} < \omega_{1-\alpha}(t_n - t_{k-1})$. -/
theorem l1Kernel_lt_pointwise {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    l1Kernel α t n (k - 1) < rlKernel (1 - α) (t n - t (k - 1)) :=
  l1Kernel_lt_rlKernel hα0 hα1 (ht.strictMonoOn _) (n₀ := 0) (by omega) (by omega)

/-- Lower pointwise bracketing of the nonuniform $L1$ kernel for $1 \le k \le n$:
$\omega_{1-\alpha}(t_n - t_{k-1}) < A_{n-k}^{(n)}$. -/
theorem pointwise_lt_l1Kernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    rlKernel (1 - α) (t n - t (k - 1)) < l1Kernel α t n k :=
  rlKernel_lt_l1Kernel hα0 hα1 (ht.strictMonoOn _) (n₀ := 0) hk1 hkn

/-- **(P2) Strict monotonicity of the nonuniform $L1$ convolution kernel**:
$A_{n-k+1}^{(n)} < A_{n-k}^{(n)}$ (`l1Kernel α t n (k - 1) < l1Kernel α t n k`)
for $0 < \alpha < 1$, any strictly increasing grid $t$, and $2 \le k \le n$. -/
theorem l1Kernel_strictMono {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    l1Kernel α t n (k - 1) < l1Kernel α t n k := by
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
    l1Kernel_strictMono_on hα0 hα1 (ht.strictMonoOn _) (n₀ := 0) (k := k - 1)
      (by omega) (by omega)

end L1Kernel

/-! ### 3. Discrete $L1$ Caputo Operator, Summation by Parts, MBP, and Coercivity -/

section L1CaputoAndMBP

private lemma sum_Icc_sub_pred {E : Type*} [AddCommGroup E] (f : ℕ → E) {n₀ n : ℕ}
    (hn : n₀ ≤ n) :
    ∑ k ∈ Finset.Icc (n₀ + 1) n, (f k - f (k - 1)) = f n - f n₀ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; abel

private lemma abel_sum_caputo (w f : ℕ → ℝ) {n₀ n : ℕ} (hn : n₀ < n) :
    ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (f k - f (k - 1)) =
      w n * f n - w (n₀ + 1) * f n₀ -
        ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * f k := by
  have hshift : ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * f (k - 1) =
      ∑ k ∈ Finset.Icc n₀ (n - 1), w (k + 1) * f k :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨k + 1, by simp only [Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega)])
  rw [show ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (f k - f (k - 1)) =
      (∑ k ∈ Finset.Icc (n₀ + 1) n, w k * f k) -
        ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * f (k - 1)
    from by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hshift, show Finset.Icc (n₀ + 1) n = insert n (Finset.Icc (n₀ + 1) (n - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
    show Finset.Icc n₀ (n - 1) = insert n₀ (Finset.Icc (n₀ + 1) (n - 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
    show ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * f k =
      (∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), w (k + 1) * f k) -
        ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), w k * f k from by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  ring

private lemma caputo_cauchy_schwarz_comparison {w I N : ℕ → ℝ} {n₀ n : ℕ} (hn : n₀ < n)
    (hw0 : 0 ≤ w (n₀ + 1))
    (hw_mono : ∀ k ∈ Finset.Icc (n₀ + 1) (n - 1), w k ≤ w (k + 1))
    (hIn : I n = N n * N n) (hI_le : ∀ k ∈ Finset.Icc n₀ (n - 1), I k ≤ N k * N n) :
    N n * ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (N k - N (k - 1)) ≤
      ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (I k - I (k - 1)) := by
  rw [show N n * ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (N k - N (k - 1)) =
      ∑ k ∈ Finset.Icc (n₀ + 1) n, w k * (N k * N n - N (k - 1) * N n) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    abel_sum_caputo w (fun k ↦ N k * N n) hn, abel_sum_caputo w I hn, hIn]
  have h0 := hI_le n₀ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sub_one_of_lt hn⟩)
  have hsum : ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * I k ≤
      ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * (N k * N n) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (hI_le k (by simp only [Finset.mem_Icc] at hk ⊢; omega)) (sub_nonneg.mpr (hw_mono k hk))
  linarith [mul_le_mul_of_nonneg_left h0 hw0]

section ModuleE

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Offset nonuniform $L1$ discrete Caputo fractional difference operator starting from base index
`n₀` in any real vector space `E`:
$\mathcal{D}_{\tau, n_0}^\alpha v^n = \sum_{k = n_0 + 1}^n A_{n-k}^{(n)} \cdot (v_k - v_{k-1})$.
-/
@[expose] noncomputable def l1CaputoFrom
    (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) : E :=
  ∑ k ∈ Finset.Icc (n₀ + 1) n, l1Kernel α t n k • (v k - v (k - 1))

/-- Definitional unfolding of `NumericalAnalysis.l1CaputoFrom`. -/
theorem l1CaputoFrom_def (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) :
    l1CaputoFrom α t n₀ v n =
      ∑ k ∈ Finset.Icc (n₀ + 1) n, l1Kernel α t n k • (v k - v (k - 1)) := rfl

/-- Vanishing of `l1CaputoFrom` when `n ≤ n₀`. -/
@[simp, grind =] theorem l1CaputoFrom_of_le (α : ℝ) (t : ℕ → ℝ) {n₀ n : ℕ}
    (hn : n ≤ n₀) (v : ℕ → E) : l1CaputoFrom α t n₀ v n = 0 := by
  simp [l1CaputoFrom_def, Finset.Icc_eq_empty (by omega : ¬ n₀ + 1 ≤ n)]

/-- Vanishing of `l1CaputoFrom` at `n = n₀`. -/
@[grind =] theorem l1CaputoFrom_self (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (v : ℕ → E) :
    l1CaputoFrom α t n₀ v n₀ = 0 := l1CaputoFrom_of_le α t le_rfl v

/-- Action of `l1CaputoFrom` on the zero sequence. -/
@[simp, grind =] theorem l1CaputoFrom_zero (α : ℝ) (t : ℕ → ℝ) (n₀ n : ℕ) :
    l1CaputoFrom α t n₀ (0 : ℕ → E) n = 0 := by simp [l1CaputoFrom_def]

/-- Additivity of `l1CaputoFrom`. -/
theorem l1CaputoFrom_add (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (u v : ℕ → E) (n : ℕ) :
    l1CaputoFrom α t n₀ (u + v) n = l1CaputoFrom α t n₀ u n + l1CaputoFrom α t n₀ v n := by
  simp only [l1CaputoFrom_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add]; congr 1; abel

/-- Scalar homogeneity of `l1CaputoFrom`. -/
theorem l1CaputoFrom_smul (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (r : ℝ)
    (v : ℕ → E) (n : ℕ) :
    l1CaputoFrom α t n₀ (r • v) n = r • l1CaputoFrom α t n₀ v n := by
  simp only [l1CaputoFrom_def, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, smul_comm]

/-- Negation compatibility of `l1CaputoFrom`. -/
theorem l1CaputoFrom_neg (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) :
    l1CaputoFrom α t n₀ (-v) n = -l1CaputoFrom α t n₀ v n := by
  simp only [l1CaputoFrom_def, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_neg]; congr 1; abel

/-- Subtraction linearity of `l1CaputoFrom`. -/
theorem l1CaputoFrom_sub (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (u v : ℕ → E) (n : ℕ) :
    l1CaputoFrom α t n₀ (u - v) n = l1CaputoFrom α t n₀ u n - l1CaputoFrom α t n₀ v n := by
  rw [sub_eq_add_neg, l1CaputoFrom_add, l1CaputoFrom_neg, sub_eq_add_neg]

/-- `l1CaputoFrom` annihilates constant sequences. -/
@[simp] theorem l1CaputoFrom_const (α : ℝ) (t : ℕ → ℝ) (n₀ : ℕ) (c : E) (n : ℕ) :
    l1CaputoFrom α t n₀ (fun _ ↦ c) n = 0 := by simp [l1CaputoFrom_def]

/-- Prefix congruence for `l1CaputoFrom`: `l1CaputoFrom α t n₀ v n` depends only on `v` on
`Finset.Icc n₀ n`. -/
theorem l1CaputoFrom_congr (α : ℝ) (t : ℕ → ℝ) {n₀ n : ℕ} {u v : ℕ → E}
    (huv : ∀ k ∈ Finset.Icc n₀ n, u k = v k) :
    l1CaputoFrom α t n₀ u n = l1CaputoFrom α t n₀ v n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_mem := Finset.mem_Icc.mp hk
  rw [huv k (Finset.mem_Icc.mpr ⟨by omega, hk_mem.2⟩),
    huv (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

end ModuleE

/-- Exact evaluation of `l1CaputoFrom` on affine sequences `k ↦ c * t k + d` for `α < 1` and
`n₀ ≤ n`. -/
theorem l1CaputoFrom_affine {α : ℝ} (hα1 : α < 1) {t : ℕ → ℝ} {n₀ n : ℕ}
    (hn : n₀ ≤ n) (c d : ℝ) :
    l1CaputoFrom α t n₀ (fun k ↦ c * t k + d) n =
      c * (t n - t n₀) ^ (1 - α) / Real.Gamma (2 - α) := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hG2 : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hterm : ∀ k ∈ Finset.Icc (n₀ + 1) n,
      l1Kernel α t n k * ((c * t k + d) - (c * t (k - 1) + d)) =
        (c / Real.Gamma (2 - α)) *
          ((t n - t (k - 1)) ^ (1 - α) - (t n - t k) ^ (1 - α)) := fun k _ ↦ by
    by_cases hk : t k = t (k - 1)
    · simp [hk]
    · rw [l1Kernel_def, rlKernel_def, rlKernel_def, gridStep_def, show 2 - α - 1 = 1 - α by ring]
      field_simp [hG2, sub_ne_zero.mpr hk]
      ring
  rw [l1CaputoFrom_def]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, show ∑ k ∈ Finset.Icc (n₀ + 1) n,
      ((t n - t (k - 1)) ^ (1 - α) - (t n - t k) ^ (1 - α)) =
      ∑ k ∈ Finset.Icc (n₀ + 1) n,
        (-(t n - t k) ^ (1 - α) - -(t n - t (k - 1)) ^ (1 - α)) from
    Finset.sum_congr rfl fun k _ ↦ by ring,
    sum_Icc_sub_pred (fun k ↦ -(t n - t k) ^ (1 - α)) hn, sub_self, Real.zero_rpow h1α]
  ring

/-- Summation-by-parts expansion of `l1CaputoFrom` for `n₀ < n`. -/
theorem l1CaputoFrom_eq_sum (α : ℝ) (t : ℕ → ℝ) {n₀ n : ℕ} (hn : n₀ < n)
    (v : ℕ → ℝ) :
    l1CaputoFrom α t n₀ v n =
      l1Kernel α t n n * v n - l1Kernel α t n (n₀ + 1) * v n₀ -
        ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1),
          (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k := by
  rw [l1CaputoFrom_def]
  simpa only [smul_eq_mul] using abel_sum_caputo (l1Kernel α t n) v hn

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Alikhanov-type discrete coercivity of `l1CaputoFrom` in any real inner product space `H`:
$\frac{1}{2} \mathcal{D}_{\tau, n_0}^\alpha (\|v\|^2)^n \le
\langle \mathcal{D}_{\tau, n_0}^\alpha v^n, v_n \rangle$. -/
theorem inner_l1CaputoFrom_self_ge {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (v : ℕ → H) :
    (1 / 2 : ℝ) * l1CaputoFrom α t n₀ (fun k ↦ ‖v k‖ ^ 2) n ≤
      ⟪l1CaputoFrom α t n₀ v n, v n⟫_ℝ := by
  rcases le_or_gt n n₀ with hn | hn
  · simp [l1CaputoFrom_of_le α t hn]
  · let w : ℕ → ℝ := l1Kernel α t n
    have hid : 2 * ⟪l1CaputoFrom α t n₀ v n, v n⟫_ℝ -
          l1CaputoFrom α t n₀ (fun k ↦ ‖v k‖ ^ 2) n =
        w (n₀ + 1) * ‖v n - v n₀‖ ^ 2 +
          ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * ‖v n - v k‖ ^ 2 := by
      simp only [l1CaputoFrom_def, smul_eq_mul, sum_inner, real_inner_smul_left,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun k _ ↦ show
          2 * (w k * ⟪v k - v (k - 1), v n⟫_ℝ) - w k * (‖v k‖ ^ 2 - ‖v (k - 1)‖ ^ 2) =
            w k * (-‖v n - v k‖ ^ 2 - -‖v n - v (k - 1)‖ ^ 2) by
          rw [inner_sub_left, norm_sub_sq_real (v n) (v (k - 1)), norm_sub_sq_real (v n) (v k),
            real_inner_comm (v k) (v n), real_inner_comm (v (k - 1)) (v n)]; ring,
        abel_sum_caputo w (fun k ↦ -‖v n - v k‖ ^ 2) hn, sub_self, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, mul_zero,
        mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]; ring
    have hge0 : 0 ≤ w (n₀ + 1) * ‖v n - v n₀‖ ^ 2 +
        ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1), (w (k + 1) - w k) * ‖v n - v k‖ ^ 2 :=
      add_nonneg (mul_nonneg (l1Kernel_pos_on hα1 ht (Nat.lt_succ_self n₀) hn).le (sq_nonneg _))
        (Finset.sum_nonneg fun k hk ↦ mul_nonneg (sub_nonneg.mpr
          (l1Kernel_mono_on hα0 hα1 ht (Finset.mem_Icc.mp hk).1
            (by have := (Finset.mem_Icc.mp hk).2; omega))) (sq_nonneg _))
    linarith

/-- Huang–An–Chen norm-Caputo inequality in any real inner product space `H`:
`‖v n‖ * l1CaputoFrom α t n₀ (fun k ↦ ‖v k‖) n ≤`
`⟪l1CaputoFrom α t n₀ v n, v n⟫_ℝ`. -/
theorem l1CaputoFrom_norm_mul_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (v : ℕ → H) :
    ‖v n‖ * l1CaputoFrom α t n₀ (fun k ↦ ‖v k‖) n ≤
      ⟪l1CaputoFrom α t n₀ v n, v n⟫_ℝ := by
  rcases le_or_gt n n₀ with hn | hn
  · simp [l1CaputoFrom_of_le α t hn]
  · have hcs := caputo_cauchy_schwarz_comparison hn
      (l1Kernel_pos_on hα1 ht (Nat.lt_succ_self n₀) hn).le
      (fun k hk ↦ l1Kernel_mono_on hα0 hα1 ht (Finset.mem_Icc.mp hk).1
        (by have := (Finset.mem_Icc.mp hk).2; omega))
      (I := fun k ↦ ⟪v k, v n⟫_ℝ) (N := fun k ↦ ‖v k‖)
      (by rw [real_inner_self_eq_norm_sq, sq]) (fun k _ ↦ real_inner_le_norm (v k) (v n))
    rw [show ⟪l1CaputoFrom α t n₀ v n, v n⟫_ℝ = ∑ k ∈ Finset.Icc (n₀ + 1) n,
        l1Kernel α t n k * (⟪v k, v n⟫_ℝ - ⟪v (k - 1), v n⟫_ℝ) by
      simp only [l1CaputoFrom_def, sum_inner, real_inner_smul_left, inner_sub_left],
      l1CaputoFrom_def]
    simpa only [smul_eq_mul] using hcs

end Coercivity

/-- Euclidean $\ell^2$ vector norm-Caputo inequality on finite index sets `s : Finset ι`:
`l1CaputoFrom α t n₀ (fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)) n *`
`Real.sqrt (∑ i ∈ s, u i n ^ 2) ≤ ∑ i ∈ s, u i n * l1CaputoFrom α t n₀ (u i) n`. -/
theorem l1CaputoFrom_sqrt_sum_sq_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {t : ℕ → ℝ}
    {n₀ : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → ℝ) (n : ℕ) :
    l1CaputoFrom α t n₀ (fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)) n *
        Real.sqrt (∑ i ∈ s, u i n ^ 2) ≤
      ∑ i ∈ s, u i n * l1CaputoFrom α t n₀ (u i) n := by
  rcases le_or_gt n n₀ with hn | hn
  · simp [l1CaputoFrom_of_le α t hn]
  · let N : ℕ → ℝ := fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)
    let I : ℕ → ℝ := fun k ↦ ∑ i ∈ s, u i k * u i n
    have hIn : I n = N n * N n := by
      have hnn : 0 ≤ ∑ i ∈ s, u i n ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hI_le : ∀ k : ℕ, I k ≤ N k * N n := fun k ↦ by
      have hsq : I k ^ 2 ≤ (N k * N n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ u i k) (fun i ↦ u i n)
      exact le_trans (le_abs_self _) ((sq_le_sq.mp hsq).trans_eq
        (abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    have hcs := caputo_cauchy_schwarz_comparison hn
      (l1Kernel_pos_on hα1 ht (Nat.lt_succ_self n₀) hn).le
      (fun k hk ↦ l1Kernel_mono_on hα0 hα1 ht (Finset.mem_Icc.mp hk).1
        (by have := (Finset.mem_Icc.mp hk).2; omega)) hIn (fun k _ ↦ hI_le k)
    have hR : ∑ i ∈ s, u i n * l1CaputoFrom α t n₀ (u i) n =
        ∑ k ∈ Finset.Icc (n₀ + 1) n, l1Kernel α t n k * (I k - I (k - 1)) := by
      simp only [l1CaputoFrom_def, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [I, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_comm, hR]; simpa only [l1CaputoFrom_def, smul_eq_mul] using hcs

/-- Nonuniform $L1$ discrete Caputo derivative:
$(\mathbb{D}_\tau^\alpha v)^n = \sum_{k=1}^n A_{n-k}^{(n)} (v_k - v_{k-1})$. -/
@[expose] noncomputable def l1Caputo
    (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  l1CaputoFrom α t 0 v n

/-- Definitional unfolding of `NumericalAnalysis.l1Caputo`. -/
theorem l1Caputo_def (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t v n = ∑ k ∈ Finset.Icc 1 n, l1Kernel α t n k * (v k - v (k - 1)) := rfl

/-- At `n = 0`, `l1Caputo α t v 0 = 0`. -/
@[simp, grind =] theorem l1Caputo_zero (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) :
    l1Caputo α t v 0 = 0 := by simp [l1Caputo_def]

/-- At `n = 1`, `l1Caputo α t v 1 = l1Kernel α t 1 1 * (v 1 - v 0)`. -/
@[simp, grind =] theorem l1Caputo_one (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) :
    l1Caputo α t v 1 = l1Kernel α t 1 1 * (v 1 - v 0) := by simp [l1Caputo_def]

/-- `l1Caputo` annihilates constant sequences. -/
@[simp] theorem l1Caputo_const (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    l1Caputo α t (fun _ ↦ c) n = 0 :=
  l1CaputoFrom_const α t 0 c n

/-- Additivity of `l1Caputo`. -/
theorem l1Caputo_add (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (u + v) n = l1Caputo α t u n + l1Caputo α t v n :=
  l1CaputoFrom_add α t 0 u v n

/-- Subtractivity of `l1Caputo`. -/
theorem l1Caputo_sub (α : ℝ) (t : ℕ → ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (u - v) n = l1Caputo α t u n - l1Caputo α t v n :=
  l1CaputoFrom_sub α t 0 u v n

/-- Scalar homogeneity of `l1Caputo`. -/
theorem l1Caputo_smul (α : ℝ) (t : ℕ → ℝ) (c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    l1Caputo α t (c • v) n = c * l1Caputo α t v n :=
  l1CaputoFrom_smul α t 0 c v n

/-- Prefix congruence for `l1Caputo`: `l1Caputo α t v n` depends only on `v k` for `k ≤ n`. -/
theorem l1Caputo_congr (α : ℝ) (t : ℕ → ℝ) {u v : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≤ n, u k = v k) : l1Caputo α t u n = l1Caputo α t v n :=
  l1CaputoFrom_congr α t fun k hk ↦ h k (Finset.mem_Icc.mp hk).2

private lemma Icc_one_insert_right {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · intro hk; omega
  · rintro (rfl | hk) <;> omega

private lemma sum_Icc_sub_mul_sub (K v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    K n * v (n - 1) - ∑ k ∈ Finset.Icc 1 (n - 1), K k * (v k - v (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (K (k + 1) - K k) * v k + K 1 * v 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Icc_one_insert_right hm, Finset.sum_insert hnot, Finset.sum_insert hnot]
    linarith

/-- Discrete summation-by-parts identity for the $L1$ history operator:
$A_0^{(n)} v_{n-1} - \sum_{k=1}^{n-1} A_{n-k}^{(n)} (v_k - v_{k-1})
= \sum_{k=1}^{n-1} (A_{n-k-1}^{(n)} - A_{n-k}^{(n)}) v_k + A_{n-1}^{(n)} v_0$
for every $n \ge 1$. -/
theorem l1History_eq_sum (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l1Kernel α t n n * v (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (v k - v (k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
        l1Kernel α t n 1 * v 0 :=
  sum_Icc_sub_mul_sub (l1Kernel α t n) v hn

/-- Discrete summation-by-parts identity for the nonuniform $L1$ Caputo derivative:
$(\mathbb{D}_\tau^\alpha v)^n = A_0^{(n)} v_n
- \left(\sum_{k=1}^{n-1} (A_{n-k-1}^{(n)} - A_{n-k}^{(n)}) v_k + A_{n-1}^{(n)} v_0\right)$
for every $n \ge 1$. -/
theorem l1Caputo_eq_sum (α : ℝ) (t : ℕ → ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    l1Caputo α t v n = l1Kernel α t n n * v n -
      (∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
        l1Kernel α t n 1 * v 0) := by
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
  rw [l1Caputo_def, Icc_one_insert_right hn, Finset.sum_insert hnot, ← l1History_eq_sum α t v hn]
  ring

private lemma sum_Icc_kernel_diff_add (K : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (K (k + 1) - K k) + K 1 = K n := by
  have h := sum_Icc_sub_mul_sub K (fun _ ↦ (1 : ℝ)) hn
  simpa using h.symm

/-- $\ell^\infty$ upper bound for the $L1$ history operator: if $|v_k| \le \beta$ for all
$k \le n - 1$, then
$\left|A_0^{(n)} v_{n-1} - \sum_{k=1}^{n-1} A_{n-k}^{(n)} (v_k - v_{k-1})\right|
\le A_0^{(n)} \beta$. -/
theorem abs_l1History_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {β : ℝ}
    (hv : ∀ k ≤ n - 1, |v k| ≤ β) :
    |l1Kernel α t n n * v (n - 1) -
        ∑ k ∈ Finset.Icc 1 (n - 1), l1Kernel α t n k * (v k - v (k - 1))| ≤
      l1Kernel α t n n * β := by
  rw [l1History_eq_sum α t v hn]
  have h1_pos : 0 < l1Kernel α t n 1 := l1Kernel_pos hα1 ht le_rfl hn
  have hdiff_pos : ∀ k ∈ Finset.Icc 1 (n - 1),
      0 < l1Kernel α t n (k + 1) - l1Kernel α t n k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_pos.mpr (l1Kernel_strictMono hα0 hα1 ht (k := k + 1) (by omega) (by omega))
  have htri : |∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
      l1Kernel α t n 1 * v 0| ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), |(l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k| +
        |l1Kernel α t n 1 * v 0| :=
    (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)
  have habs :
      ∑ k ∈ Finset.Icc 1 (n - 1), |(l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k| +
        |l1Kernel α t n 1 * v 0| ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * β +
        l1Kernel α t n 1 * β := by
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hd := hdiff_pos k hk
      rw [abs_mul, abs_of_pos hd]
      rw [Finset.mem_Icc] at hk
      exact mul_le_mul_of_nonneg_left (hv k hk.2) hd.le
    · rw [abs_mul, abs_of_pos h1_pos]
      exact mul_le_mul_of_nonneg_left (hv 0 (Nat.zero_le _)) h1_pos.le
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * β +
      l1Kernel α t n 1 * β = l1Kernel α t n n * β := by
    rw [← Finset.sum_mul, ← add_mul, sum_Icc_kernel_diff_add (l1Kernel α t n) hn]
  exact htri.trans (habs.trans_eq hsum)

/-- Discrete maximum principle for `l1Caputo`: if $v_k \le v_n$ for all $k \le n$, then
$0 \le (\mathbb{D}_\tau^\alpha v)^n$. -/
theorem l1Caputo_nonneg_of_max {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hmax : ∀ k ≤ n, v k ≤ v n) : 0 ≤ l1Caputo α t v n := by
  rw [l1Caputo_eq_sum α t v hn]
  have h1_pos : 0 < l1Kernel α t n 1 := l1Kernel_pos hα1 ht le_rfl hn
  have hdiff_pos : ∀ k ∈ Finset.Icc 1 (n - 1),
      0 < l1Kernel α t n (k + 1) - l1Kernel α t n k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact sub_pos.mpr (l1Kernel_strictMono hα0 hα1 ht (k := k + 1) (by omega) (by omega))
  have hle : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v k +
      l1Kernel α t n 1 * v 0 ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v n +
        l1Kernel α t n 1 * v n := by
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hd := hdiff_pos k hk
      rw [Finset.mem_Icc] at hk
      exact mul_le_mul_of_nonneg_left (hmax k (by omega)) hd.le
    · exact mul_le_mul_of_nonneg_left (hmax 0 (Nat.zero_le _)) h1_pos.le
  have hsum : ∑ k ∈ Finset.Icc 1 (n - 1), (l1Kernel α t n (k + 1) - l1Kernel α t n k) * v n +
      l1Kernel α t n 1 * v n = l1Kernel α t n n * v n := by
    rw [← Finset.sum_mul, ← add_mul, sum_Icc_kernel_diff_add (l1Kernel α t n) hn]
  linarith

end L1CaputoAndMBP

/-! ### 4. Laplace Representation and Positive Semidefiniteness of the $L1$ Kernel -/

section L1PositiveSemidefinite

/-- Laplace integral representation of $\omega_{1-\alpha}(u)$ for $0 < \alpha < 1$ and $u > 0$:
$\omega_{1-\alpha}(u) = \frac{1}{\Gamma(\alpha)\Gamma(1 - \alpha)}
\int_0^\infty z^{\alpha - 1} e^{-u z}\,\mathrm{d}z$. -/
theorem rlKernel_eq_laplace {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    rlKernel (1 - α) u =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-u * z)) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  have hint := integral_rpow_mul_exp_neg_mul_Ioi hα hu
  have hcongr : (∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-u * z)) =
      ∫ z in Ioi (0 : ℝ), z ^ (α - 1) * Real.exp (-(u * z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    ring_nf
  rw [hcongr, hint, one_div, inv_rpow hu.le, ← rpow_neg hu.le, rlKernel_def,
    show (1 - α) - 1 = -α by ring]
  have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  field_simp

private lemma exp_sub_intervalIntegral {a b z : ℝ} (hab : a ≤ b) (hz : 0 < z) :
    (∫ x in Ioo a b, Real.exp (-(x * z))) = (Real.exp (-(a * z)) - Real.exp (-(b * z))) / z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-(y * z)) / z) (Real.exp (-(x * z))) x := by
    intro x _
    have h0 : HasDerivAt (fun y : ℝ ↦ y * z) z x := by
      simpa using (hasDerivAt_id' x).mul_const z
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y * z)) (-z) x := h0.neg
    have h2 : HasDerivAt (fun y : ℝ ↦ -Real.exp (-(y * z))) (-(Real.exp (-(x * z)) * -z)) x :=
      h1.exp.neg
    simpa [hz.ne'] using h2.div_const z
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.exp (-(x * z))) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integrableOn_rpow_neg_indicator_Ioo {α a b : ℝ}
    (hα1 : α < 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (-α) • ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)) (Ioi 0) := by
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hint_ab : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo a b) := by
    have hi : IntervalIntegrable (fun x : ℝ ↦ x ^ ((1 - α) - 1)) volume a b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    simpa [show (1 - α) - 1 = -α by ring] using
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi
  have hcongr : EqOn (fun x : ℝ ↦ x ^ (-α) • ((Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x))
      ((Ioo a b).indicator (fun x : ℝ ↦ x ^ (-α))) (Ioi 0) := by
    intro x _
    by_cases hx : x ∈ Ioo a b <;> simp [hx]
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact (integrableOn_indicator_iff (s := Ioo a b) (t := Ioi (0 : ℝ))
    measurableSet_Ioo.nullMeasurableSet).mpr (by rwa [inter_eq_left.mpr hsub])

private lemma l1Kernel_laplace_integrand_integrable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) {k j : ℕ} (hjk : j ≤ k) :
    IntegrableOn (fun z : ℝ ↦ z ^ (α - 1) *
      (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
        (gridStep t j * z))) (Ioi 0) := by
  set a : ℝ := t k - t j
  set b : ℝ := t k - t (j - 1)
  have ha : 0 ≤ a := sub_nonneg.mpr (ht.monotone hjk)
  have hab : a ≤ b := sub_le_sub_left (ht.monotone (Nat.sub_le j 1)) (t k)
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hint := TauCeti.integrableOn_rpow_smul_integral_exp_neg_mul_smul (α := α - 1)
    (g := (Ioo a b).indicator (fun _ ↦ (1 : ℝ))) (by linarith)
    (by simpa [show -((α - 1) + 1) = -α by ring] using
      integrableOn_rpow_neg_indicator_Ioo hα1 ha hab)
  have hdiv : IntegrableOn (fun z : ℝ ↦ (z ^ (α - 1) •
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) • (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) /
      gridStep t j) (Ioi 0) := hint.div_const (gridStep t j)
  refine hdiv.congr_fun (fun z (hz : 0 < z) ↦ ?_) measurableSet_Ioi
  have hind : (∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) •
      (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Real.exp (-(a * z)) - Real.exp (-(b * z))) / z := by
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(x * z)) •
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ Real.exp (-(x * z)))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      exp_sub_intervalIntegral hab hz]
  simp only [smul_eq_mul] at hind ⊢
  rw [hind]
  have hexp : Real.exp (-(a * z)) - Real.exp (-(b * z)) =
      Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) := by
    dsimp [a, b]
    rw [show -((t k - t j) * z) = -t k * z + t j * z by ring,
      show -((t k - t (j - 1)) * z) = -t k * z + t (j - 1) * z by ring,
      Real.exp_add, Real.exp_add, ← mul_sub]
  rw [hexp]
  ring

/-- Laplace-transform representation of the nonuniform $L1$ discrete convolution kernel
for $0 < \alpha < 1$ and $1 \le j \le k$:
$A_{k-j}^{(k)} = \frac{1}{\Gamma(\alpha)\Gamma(1 - \alpha)}
\int_0^\infty z^{\alpha - 1} \frac{e^{-t_k z}(e^{t_j z} - e^{t_{j-1} z})}{\tau_j z}
\,\mathrm{d}z$. -/
theorem l1Kernel_eq_laplace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) {k j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    l1Kernel α t k j =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z))) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  set a : ℝ := t k - t j
  set b : ℝ := t k - t (j - 1)
  have ha : 0 ≤ a := sub_nonneg.mpr (ht.monotone hjk)
  have hab : a ≤ b := sub_le_sub_left (ht.monotone (Nat.sub_le j 1)) (t k)
  have hsub : Ioo a b ⊆ Ioi 0 := Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)
  have hton := TauCeti.integral_Ioi_rpow_neg_smul (α := α - 1)
    (g := (Ioo a b).indicator (fun _ ↦ (1 : ℝ))) (by linarith)
    (by simpa [show -((α - 1) + 1) = -α by ring] using
      integrableOn_rpow_neg_indicator_Ioo hα1 ha hab)
  simp only [show (α - 1) + 1 = α by ring, smul_eq_mul] at hton
  have hlhs : (∫ x in Ioi (0 : ℝ), x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      Real.Gamma (1 - α) * gridStep t j * l1Kernel α t k j := by
    have hcongr : EqOn (fun x : ℝ ↦ x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ x ^ (-α))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      show (fun x : ℝ ↦ x ^ (-α)) = fun x : ℝ ↦ x ^ ((1 - α) - 1) by ext x; ring_nf,
      integral_rpow (Or.inl (by linarith)), show (1 - α) - 1 + 1 = 1 - α by ring,
      l1Kernel_def, rlKernel_def, rlKernel_def]
    have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
    have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    have hΓ2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
      simpa [show (1 - α) + 1 = 2 - α by ring] using Real.Gamma_add_one h1α
    rw [hΓ2, show 2 - α - 1 = 1 - α by ring]
    change (b ^ (1 - α) - a ^ (1 - α)) / (1 - α) =
      Real.Gamma (1 - α) * gridStep t j *
        ((b ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α)) -
          a ^ (1 - α) / ((1 - α) * Real.Gamma (1 - α))) / gridStep t j)
    field_simp
  have hrhs : (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
      ∫ x in Ioi (0 : ℝ), Real.exp (-(x * z)) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      gridStep t j * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-(x * z)) *
        (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x)
        ((Ioo a b).indicator (fun x : ℝ ↦ Real.exp (-(x * z)))) (Ioi 0) := by
      intro x _
      by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      exp_sub_intervalIntegral hab hz]
    have hexp : Real.exp (-(a * z)) - Real.exp (-(b * z)) =
        Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) := by
      dsimp [a, b]
      rw [show -((t k - t j) * z) = -t k * z + t j * z by ring,
        show -((t k - t (j - 1)) * z) = -t k * z + t (j - 1) * z by ring,
        Real.exp_add, Real.exp_add, ← mul_sub]
    rw [hexp]
    have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
    field_simp
  have hton' : (∫ x in Ioi (0 : ℝ), x ^ (-α) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x) =
      (Real.Gamma α)⁻¹ * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        ∫ x in Ioi (0 : ℝ),
          Real.exp (-(x * z)) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x := by
    simpa [show -α = -α by rfl] using hton
  rw [hlhs, hrhs] at hton'
  have hτ : gridStep t j ≠ 0 := (gridStep_pos ht hj).ne'
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hΓ1 : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
  rw [eq_div_iff (mul_ne_zero hΓα hΓ1)]
  have hstep : gridStep t j * (l1Kernel α t k j * (Real.Gamma α * Real.Gamma (1 - α))) =
      gridStep t j * ∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
          (gridStep t j * z)) := by
    have hmul := congrArg (Real.Gamma α * ·) hton'
    rw [mul_inv_cancel_left₀ hΓα] at hmul
    linarith
  exact mul_left_cancel₀ hτ hstep

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    IntegrableOn (fun z ↦ ∑ i ∈ s, f i z) (Ioi (0 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi (0 : ℝ))) :
    (∫ z in Ioi (0 : ℝ), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in Ioi (0 : ℝ), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma quad_rankOne_lowerTri_nonneg (a b w : ℕ → ℝ)
    (ha : ∀ k, 1 ≤ k → 0 < a k) (hb : ∀ k, 1 ≤ k → 0 < b k)
    (hmono : ∀ k, 1 ≤ k → b (k + 1) / a (k + 1) ≤ b k / a k) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k, (b k * a j) * w j := by
  let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, a j * w j
  have hS0 : S 0 = 0 := by simp [S]
  have hS_succ : ∀ k, S (k + 1) = S k + a (k + 1) * w (k + 1) := by
    intro k
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [S]
    rw [hsp, Finset.sum_insert hnot, add_comm]
  have hid : ∀ m, ∑ k ∈ Finset.Icc 1 m, w k * ∑ j ∈ Finset.Icc 1 k, (b k * a j) * w j =
      (1 / 2) * (b m / a m) * (S m) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 (m - 1), (b k / a k - b (k + 1) / a (k + 1)) * (S k) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 m, (b k / a k) * (S k - S (k - 1)) ^ 2 := by
    intro m
    induction m with
    | zero => simp [S]
    | succ k ih =>
      have hsp1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hsp1, Finset.sum_insert hnot1, ih, Finset.sum_insert hnot1]
      have hinner : ∑ j ∈ Finset.Icc 1 (k + 1), (b (k + 1) * a j) * w j =
          b (k + 1) * S (k + 1) := by
        dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      have ha1 : a (k + 1) ≠ 0 := (ha (k + 1) (by omega)).ne'
      have hw1 : w (k + 1) = (S (k + 1) - S k) / a (k + 1) := by
        rw [hS_succ k]; field_simp; ring
      rw [hinner, hw1]
      rcases k with _ | k'
      · simp [hS0]
        field_simp
        ring
      · have hsp2 : Finset.Icc 1 (k' + 1) = insert (k' + 1) (Finset.Icc 1 k') := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot2 : k' + 1 ∉ Finset.Icc 1 k' := by simp
        have hsub : k' + 1 - 1 = k' := by omega
        have hsub2 : k' + 1 + 1 - 1 = k' + 1 := by omega
        rw [hsub, hsub2]
        have hsplit :
            ∑ x ∈ Finset.Icc 1 (k' + 1), (b x / a x - b (x + 1) / a (x + 1)) * S x ^ 2 =
            (b (k' + 1) / a (k' + 1) - b (k' + 1 + 1) / a (k' + 1 + 1)) * S (k' + 1) ^ 2 +
              ∑ x ∈ Finset.Icc 1 k', (b x / a x - b (x + 1) / a (x + 1)) * S x ^ 2 := by
          rw [hsp2, Finset.sum_insert hnot2]
        rw [hsplit]
        field_simp
        ring
  rw [hid n]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · rcases n with _ | m
    · simp [hS0]
    · exact mul_nonneg (mul_nonneg (by norm_num) (div_pos (hb _ (by omega)) (ha _ (by omega))).le)
        (sq_nonneg _)
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (sub_nonneg.mpr (hmono k hk.1)) (sq_nonneg _)
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (div_pos (hb k hk.1) (ha k hk.1)).le (sq_nonneg _)

private lemma l1Kernel_laplace_double_sum {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℕ → ℝ} (ht : StrictMono t) (n : ℕ) (u v : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * v j) =
      (∫ z in Ioi (0 : ℝ), z ^ (α - 1) *
        ∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k,
          (Real.exp (-t k * z) *
            ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z))) * v j) /
        (Real.Gamma α * Real.Gamma (1 - α)) := by
  let g : ℕ → ℕ → ℝ → ℝ := fun k j z ↦
    z ^ (α - 1) * (Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) /
      (gridStep t j * z))
  have hint : ∀ k ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 k,
      IntegrableOn (fun z ↦ (u k * v j) * g k j z) (Ioi 0) := by
    intro k _ j hj
    rw [Finset.mem_Icc] at hj
    exact (l1Kernel_laplace_integrand_integrable hα0 hα1 ht hj.2).const_mul _
  have h1 : (∑ k ∈ Finset.Icc 1 n, u k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * v j) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
        (∫ z in Ioi (0 : ℝ), (u k * v j) * g k j z) /
          (Real.Gamma α * Real.Gamma (1 - α)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [l1Kernel_eq_laplace hα0 hα1 ht hj.1 hj.2, integral_const_mul]
    ring
  have h2 :
      (∫ z in Ioi (0 : ℝ),
          ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, (u k * v j) * g k j z) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k,
        ∫ z in Ioi (0 : ℝ), (u k * v j) * g k j z := by
    rw [setIntegral_finset_sum_Ioi _ _ fun k hk ↦
      integrableOn_finset_sum_Ioi _ _ fun j hj ↦ hint k hk j hj]
    exact Finset.sum_congr rfl fun k hk ↦
      setIntegral_finset_sum_Ioi _ _ fun j hj ↦ hint k hk j hj
  rw [h1]
  simp_rw [← Finset.sum_div]
  rw [← h2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [g]; ring

/-- **Positive semidefiniteness of the nonuniform $L1$ convolution kernel** (Liao–Li–Zhang):
for $0 < \alpha < 1$, any strictly increasing grid $t$, any $n \in \mathbb{N}$, and any real
sequence $w : \mathbb{N} \to \mathbb{R}$,
$0 \le \sum_{k=1}^n w_k \sum_{j=1}^k A_{k-j}^{(k)} w_j$. -/
theorem l1Kernel_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k, l1Kernel α t k j * w j := by
  rw [l1Kernel_laplace_double_sum hα0 hα1 ht n w w]
  have hΓ : 0 < Real.Gamma α * Real.Gamma (1 - α) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_) hΓ.le
  refine mul_nonneg (Real.rpow_pos_of_pos hz _).le ?_
  let a : ℕ → ℝ :=
    fun j ↦ (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z)
  let b : ℕ → ℝ := fun k ↦ Real.exp (-t k * z)
  have ha_pos : ∀ k, 1 ≤ k → 0 < a k := by
    intro k hk
    have hlt : t (k - 1) < t k := ht (Nat.sub_lt hk one_pos)
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hz)))
      (mul_pos (gridStep_pos ht hk) hz)
  have hb_pos : ∀ k, 1 ≤ k → 0 < b k := fun k _ ↦ Real.exp_pos _
  have hmono : ∀ k, 1 ≤ k → b (k + 1) / a (k + 1) ≤ b k / a k := by
    intro k hk
    have hlt1 : t (k - 1) < t k := ht (Nat.sub_lt hk one_pos)
    have hlt2 : t k < t (k + 1) := ht (Nat.lt_succ_self k)
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.exp (s * z)) (Real.exp (x * z) * z) x := by
      intro x
      have hlin : HasDerivAt (fun s : ℝ ↦ s * z) z x := by
        simpa using (hasDerivAt_id' x).mul_const z
      exact (Real.hasDerivAt_exp (x * z)).comp x hlin
    obtain ⟨ξ₁, hξ₁, hmvt1⟩ :=
      exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (s * z))
        (fun s ↦ Real.exp (s * z) * z) hlt1
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hderiv x)
    obtain ⟨ξ₂, hξ₂, hmvt2⟩ :=
      exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.exp (s * z))
        (fun s ↦ Real.exp (s * z) * z) hlt2
        (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ hderiv x)
    have ha_eq : a k = Real.exp (ξ₁ * z) := by
      dsimp only [a]
      rw [gridStep_def, div_mul_eq_div_div, ← hmvt1, mul_div_cancel_right₀ _ hz.ne']
    have ha1_eq : a (k + 1) = Real.exp (ξ₂ * z) := by
      dsimp only [a]
      rw [gridStep_def, Nat.add_sub_cancel, div_mul_eq_div_div, ← hmvt2,
        mul_div_cancel_right₀ _ hz.ne']
    have hratio1 : b k / a k = Real.exp (-(t k + ξ₁) * z) := by
      dsimp [b]; rw [ha_eq, ← Real.exp_sub]; congr 1; ring
    have hratio2 : b (k + 1) / a (k + 1) = Real.exp (-(t (k + 1) + ξ₂) * z) := by
      dsimp [b]; rw [ha1_eq, ← Real.exp_sub]; congr 1; ring
    rw [hratio1, hratio2, Real.exp_le_exp]
    have hsum_lt : t k + ξ₁ < t (k + 1) + ξ₂ := by linarith [hξ₁.2, hξ₂.1, hlt2]
    nlinarith
  exact quad_rankOne_lowerTri_nonneg a b w ha_pos hb_pos hmono n

/-- **Positive semidefiniteness of the nonuniform $L1$ Caputo inner product**:
for $0 < \alpha < 1$, any strictly increasing grid $t$, any $n \in \mathbb{N}$, and any sequence
$w : \mathbb{N} \to \mathbb{R}$,
$0 \le \sum_{k=1}^n (w_k - w_{k-1}) (\mathbb{D}_\tau^\alpha w)^k$. -/
theorem l1Caputo_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) * l1Caputo α t w k := by
  simp_rw [l1Caputo_def]
  exact l1Kernel_inner_nonneg hα0 hα1 ht n (fun j ↦ w j - w (j - 1))

private lemma geom_lowerTri_diff_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (w : ℕ → ℝ) (hw0 : w 0 = 0) (n : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k *
      ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1)) := by
  let T : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * w j
  have hT0 : T 0 = 0 := by simp [T]
  have hT_rec : ∀ k, T (k + 1) = r * T k + w (k + 1) := by
    intro k
    have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    dsimp [T]
    rw [hsp, Finset.sum_insert hnot, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ']
    ring
  have hw_eq : ∀ k, 1 ≤ k → w k = T k - r * T (k - 1) := by
    intro k hk
    rcases k with _ | m
    · omega
    · rw [Nat.succ_sub_one, hT_rec m]; ring
  have hinner : ∀ k, 1 ≤ k →
      (∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1))) = T k - T (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [T, hw0]
    | succ m hm ih =>
      have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsp, Finset.sum_insert hnot, Nat.sub_self, pow_zero, one_mul]
      have hshift : (∑ j ∈ Finset.Icc 1 m, r ^ (m + 1 - j) * (w j - w (j - 1))) =
          r * ∑ j ∈ Finset.Icc 1 m, r ^ (m - j) * (w j - w (j - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
        ring
      have hsub : m + 1 - 1 = m := by omega
      rw [hshift, ih, hsub, hw_eq (m + 1) (by omega), hw_eq m hm, hsub]
      ring
  have hid : ∀ m,
      (∑ k ∈ Finset.Icc 1 m, w k * ∑ j ∈ Finset.Icc 1 k, r ^ (k - j) * (w j - w (j - 1))) =
      ((1 + r) / 2) * ∑ k ∈ Finset.Icc 1 m, (T k - T (k - 1)) ^ 2 +
        ((1 - r) / 2) * (T m) ^ 2 := by
    intro m
    induction m with
    | zero => simp [T]
    | succ k ih =>
      have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hsub : k + 1 - 1 = k := by omega
      rw [hsp, Finset.sum_insert hnot, ih, Finset.sum_insert hnot,
        hw_eq (k + 1) (by omega), hinner (k + 1) (by omega), hsub]
      ring
  rw [hid n]
  exact add_nonneg
    (mul_nonneg (by linarith) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _))
    (mul_nonneg (by linarith) (sq_nonneg _))

/-- On a **uniform** grid $t_k = t_0 + k \tau$ ($\tau > 0$) with $w_0 = 0$, the state-paired
$L1$ inner product $\sum_{k=1}^n w_k (\mathbb{D}_\tau^\alpha w)^k$ is also nonnegative. -/
theorem l1Caputo_uniform_inner_nonneg {α t₀ τ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hτ : 0 < τ) (n : ℕ) {w : ℕ → ℝ} (hw0 : w 0 = 0) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * l1Caputo α (fun k ↦ t₀ + k * τ) w k := by
  let t : ℕ → ℝ := fun k ↦ t₀ + k * τ
  have ht : StrictMono t := fun i j hij ↦ by
    dsimp [t]
    linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hτ]
  simp_rw [l1Caputo_def]
  rw [l1Kernel_laplace_double_sum hα0 hα1 ht n w (fun j ↦ w j - w (j - 1))]
  have hΓ : 0 < Real.Gamma α * Real.Gamma (1 - α) :=
    mul_pos (Real.Gamma_pos_of_pos hα0) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_) hΓ.le
  have hker_uni : ∀ k j, 1 ≤ j → j ≤ k →
      Real.exp (-t k * z) *
        ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z)) =
        ((1 - Real.exp (-(τ * z))) / (τ * z)) * (Real.exp (-(τ * z))) ^ (k - j) := by
    intro k j hj hjk
    have hstep : gridStep t j = τ := by
      rw [gridStep_def]; dsimp [t]
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hexp : Real.exp (-t k * z) * (Real.exp (t j * z) - Real.exp (t (j - 1) * z)) =
        (1 - Real.exp (-(τ * z))) * (Real.exp (-(τ * z))) ^ (k - j) := by
      dsimp [t]
      have h1 : -(t₀ + (k : ℝ) * τ) * z + (t₀ + (j : ℝ) * τ) * z =
          ((k - j : ℕ) : ℝ) * -(τ * z) := by
        rw [Nat.cast_sub hjk]; ring
      have h2 : -(t₀ + (k : ℝ) * τ) * z + (t₀ + ((j - 1 : ℕ) : ℝ) * τ) * z =
          -(τ * z) + ((k - j : ℕ) : ℝ) * -(τ * z) := by
        rw [Nat.cast_sub hj, Nat.cast_sub hjk]; push_cast; ring
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add, h1, h2, Real.exp_add, exp_natCast_mul]
      ring
    rw [hstep, ← mul_div_assoc, hexp]
    ring
  have hrew : (z ^ (α - 1) * ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k,
      (Real.exp (-t k * z) *
        ((Real.exp (t j * z) - Real.exp (t (j - 1) * z)) / (gridStep t j * z))) *
        (w j - w (j - 1))) =
      z ^ (α - 1) * ((1 - Real.exp (-(τ * z))) / (τ * z)) *
        ∑ k ∈ Finset.Icc 1 n, w k * ∑ j ∈ Finset.Icc 1 k,
          (Real.exp (-(τ * z))) ^ (k - j) * (w j - w (j - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hker_uni k j hj.1 hj.2]
    ring
  rw [hrew]
  have hpref : 0 ≤ z ^ (α - 1) * ((1 - Real.exp (-(τ * z))) / (τ * z)) := by
    refine mul_nonneg (Real.rpow_pos_of_pos hz _).le ?_
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by nlinarith)
  exact mul_nonneg hpref
    (geom_lowerTri_diff_nonneg (Real.exp (-(τ * z))) (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith)) w hw0 n)

/-- On a **nonuniform** grid, pairing $(\mathbb{D}_\tau^\alpha w)^k$ with $w_k$ (instead of
$w_k - w_{k-1}$) can fail to be nonnegative even when $w_0 = 0$: explicit counterexample at
$\alpha = 1/2$ on $t_0 = 0, t_1 = 1, t_2 = 101/100$ with $w = (0, 9/2, 1)$. -/
theorem exists_neg_l1Caputo_state_inner :
    ∃ (α : ℝ) (t w : ℕ → ℝ),
      0 < α ∧ α < 1 ∧ StrictMono t ∧ w 0 = 0 ∧
        ∑ k ∈ Finset.Icc 1 2, w k * l1Caputo α t w k < 0 := by
  let t : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else 1 + (k - 1 : ℝ) / 100
  let w : ℕ → ℝ := fun k ↦ if k = 1 then 9 / 2 else if k = 2 then 1 else 0
  refine ⟨1 / 2, t, w, by norm_num, by norm_num, strictMono_nat_of_lt_succ ?_, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · norm_num [t]
    · norm_num [t]
    · simp only [t, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show k + 1 + 1 ≠ 1 by omega, show k + 1 + 1 + 1 ≠ 1 by omega]
      push_cast
      linarith
  · simp [w]
  · have hsp1 : Finset.Icc 1 1 = {1} := rfl
    have hsp2 : Finset.Icc 1 2 = {1, 2} := rfl
    have ht0 : t 0 = 0 := rfl
    have ht1 : t 1 = 1 := rfl
    have ht2 : t 2 = 101 / 100 := by norm_num [t]
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = 9 / 2 := rfl
    have hw2 : w 2 = 1 := rfl
    have hs1 : gridStep t 1 = 1 := by rw [gridStep_def]; simp [ht1, ht0]
    have hs2 : gridStep t 2 = 1 / 100 := by rw [gridStep_def]; simp [ht2, ht1]; norm_num
    have h10 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by norm_num
    have hk11 : l1Kernel (1 / 2) t 1 1 = 1 / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs1, ht1, ht0, sub_zero, sub_self, rlKernel_def, rlKernel_def]
      norm_num
    have hk21 : l1Kernel (1 / 2) t 2 1 =
        ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs1, ht2, ht0, ht1, sub_zero, rlKernel_def, rlKernel_def]
      norm_num [h10]
      ring
    have hk22 : l1Kernel (1 / 2) t 2 2 = 10 / Real.Gamma (3 / 2) := by
      rw [l1Kernel_def, hs2, ht2, ht1, sub_self, rlKernel_def, rlKernel_def]
      norm_num [h10]
      ring
    rw [hsp2, Finset.sum_pair (by decide), l1Caputo_def, l1Caputo_def, hsp1, hsp2,
      Finset.sum_singleton, Finset.sum_pair (by decide), hw0, hw1, hw2, hk11, hk21, hk22]
    have hsqrt : (101 / 100 : ℝ) ^ (1 / 2 : ℝ) < 11 / 10 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]
      norm_num
    have hΓ : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hnum : (9 / 2 : ℝ) * (9 / 2) +
        ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) * (9 / 2) + 10 * (1 - 9 / 2) < 0 := by
      linarith
    have heq : (9 / 2 : ℝ) * (1 / Real.Gamma (3 / 2) * (9 / 2 - 0)) +
        1 * (((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) / Real.Gamma (3 / 2) * (9 / 2 - 0) +
          10 / Real.Gamma (3 / 2) * (1 - 9 / 2)) =
        ((9 / 2 : ℝ) * (9 / 2) +
          ((101 / 100 : ℝ) ^ (1 / 2 : ℝ) - 1 / 10) * (9 / 2) + 10 * (1 - 9 / 2)) /
          Real.Gamma (3 / 2) := by
      ring
    rw [heq]
    exact div_neg_of_neg_of_pos hnum hΓ

end L1PositiveSemidefinite

end NumericalAnalysis
