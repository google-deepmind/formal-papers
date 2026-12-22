module

public import PaperLib.NumericalAnalysis.TimeIntegration.CaputoL21Sigma.Energy

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonuniform $L2$-$1_\sigma$ Caputo Discretization: Energy Dissipation, Coercivity, and Sharpness

Establishes the discrete energy dissipation and positive semidefiniteness theorems for the
variable-step Alikhanov $L2$-$1_\sigma$ Caputo fractional derivative operator
$\tilde{\mathbb{D}}_\tau^\alpha$ ($0 < \alpha < 1$) on strictly increasing temporal grids
$t_0 < t_1 < \cdots < t_N$ satisfying the adjacent step-ratio condition
$r_k \ge r_* = 4036 / 10000$:

- universal ratio threshold bracketing `NumericalAnalysis.l21RatioThreshold_mem_Ioo` and
  `NumericalAnalysis.l21RatioThreshold_le_four_sevenths`;
- step-level discrete energy dissipation inequality for arbitrary increment sequences
  `NumericalAnalysis.l21Kernel_mul_sum_ge` and for the $L2$-$1_\sigma$ Caputo operator
  `NumericalAnalysis.l21Caputo_mul_diff_ge`;
- summed discrete energy dissipation `NumericalAnalysis.sum_l21Caputo_mul_diff_ge` and
  unconditional gradient-paired positive semidefiniteness
  `NumericalAnalysis.l21Kernel_inner_nonneg`, `NumericalAnalysis.l21Caputo_inner_nonneg`, and
  `NumericalAnalysis.sum_l21Caputo_mul_diff_nonneg`;
- uniform-grid off-diagonal sharpness witness
  `NumericalAnalysis.l21Kernel_uniform_offdiag_lt_four_elevenths_diag` (demonstrating why the
  lower bound $\frac{4}{11} A_{n-k}^{(n)} \le B_{n-k}^{(n)}$ must use the local step $\tau_k$
  rather than the final step $\tau_n$ for $k < n$) and strict positive-dissipation witness
  `NumericalAnalysis.exists_l21Caputo_dissipation_strict`.

## Main declarations

- `NumericalAnalysis.l21RatioThreshold_mem_Ioo`,
  `NumericalAnalysis.l21RatioThreshold_le_four_sevenths`.
- `NumericalAnalysis.l21Kernel_mul_sum_ge`, `NumericalAnalysis.l21Caputo_mul_diff_ge`,
  `NumericalAnalysis.sum_l21Caputo_mul_diff_ge`, `NumericalAnalysis.l21Kernel_inner_nonneg`,
  `NumericalAnalysis.l21Caputo_inner_nonneg`, `NumericalAnalysis.sum_l21Caputo_mul_diff_nonneg`.
- `NumericalAnalysis.l21Kernel_uniform_offdiag_lt_four_elevenths_diag`,
  `NumericalAnalysis.exists_l21Caputo_dissipation_strict`.

## References

* Bingyin Zhang, Hong Wang, Hongfei Fu, *High-order nonuniform time-stepping and MBP-preserving
  linear schemes for the time-fractional Allen-Cahn equation*, arXiv:2508.19965 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators Topology

namespace NumericalAnalysis

/-! ### 1. Ratio Threshold Bounds and Step-Level Energy Dissipation -/

section DiscreteEnergyDissipation

/-- The universal step-ratio threshold $r_* = 4036 / 10000$ lies strictly in $(0.3865, 0.4037)$,
uniformly dominating the sharp cubic critical roots $r_*(\alpha)$ for $\alpha \in (0, 1)$. -/
theorem l21RatioThreshold_mem_Ioo :
    l21RatioThreshold ∈ Ioo (3865 / 10000 : ℝ) (4037 / 10000) := by
  rw [l21RatioThreshold_def, mem_Ioo]; norm_num

/-- Comparison `l21RatioThreshold ≤ 4 / 7`. -/
theorem l21RatioThreshold_le_four_sevenths :
    l21RatioThreshold ≤ 4 / 7 := by
  rw [l21RatioThreshold_def]; norm_num

private lemma Icc_one_insert_right {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma sum_Icc_kernel_diff_add (K : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (n - 1), (K (j + 1) - K j) + K 1 = K n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Icc_one_insert_right hm, Finset.sum_insert hnot]; linarith

private lemma sum_Icc_diff_mul_tail_sum (K v : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (K (j + 1) - K j) * (∑ l ∈ Finset.Icc (j + 1) m, v l) +
        K 1 * (∑ l ∈ Finset.Icc 1 m, v l) =
      ∑ l ∈ Finset.Icc 1 m, K l * v l := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnot_m : m + 1 ∉ Finset.Icc 1 m := by simp
    have htail1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) :=
      Icc_one_insert_right (Nat.succ_pos m)
    have hsum1 : ∑ j ∈ Finset.Icc 1 (m + 1),
        (K (j + 1) - K j) * (∑ l ∈ Finset.Icc (j + 1) (m + 1), v l) =
        ∑ j ∈ Finset.Icc 1 m,
          (K (j + 1) - K j) * (∑ l ∈ Finset.Icc (j + 1) m, v l + v (m + 1)) := by
      rw [htail1, Finset.sum_insert hnot_m,
        show Finset.Icc (m + 1 + 1) (m + 1) = ∅ by simp, Finset.sum_empty, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : Finset.Icc (j + 1) (m + 1) = insert (m + 1) (Finset.Icc (j + 1) m) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc (j + 1) m := by simp
      rw [hsub, Finset.sum_insert hnot, add_comm (v (m + 1))]
    rw [hsum1, htail1, Finset.sum_insert hnot_m, Finset.sum_insert hnot_m]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have htele : (∑ j ∈ Finset.Icc 1 m, (K (j + 1) - K j)) * v (m + 1) + K 1 * v (m + 1) =
        K (m + 1) * v (m + 1) := by
      rw [← add_mul]
      simpa using congrArg (· * v (m + 1))
        (sum_Icc_kernel_diff_add K (Nat.succ_pos m))
    linarith [ih]

/-- **Step-level $L2$-$1_\sigma$ quadratic dissipation inequality**:
for $0 < \alpha < 1$, strictly increasing grid $t$, $n \ge 1$, and $r_k \ge 4036 / 10000$
($2 \le k \le n$),
$\mathcal{G}[v^n] - \mathcal{G}[v^{n-1}] + \frac{\alpha}{2 - \alpha} a_0^{(n)} v_n^2
\le v_n \sum_{k=1}^n B_{n-k}^{(n)} v_k$. -/
theorem l21Kernel_mul_sum_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyFunctional α t v n - l21EnergyFunctional α t v (n - 1) +
        (α * l21CoeffA α t n n / (2 - α)) * v n ^ 2 ≤
      v n * ∑ k ∈ Finset.Icc 1 n, l21Kernel α t n k * v k := by
  have hdiag := l21Kernel_diag_eq_half_l21EnergyKernel (α := α) (by linarith) t n
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [l21EnergyFunctional_def, l21EnergyFunctional_zero]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, show Finset.Icc 1 0 = ∅ by simp,
      Finset.sum_empty, mul_zero, zero_add, show Finset.Icc 1 1 = {1} by rfl,
      Finset.sum_singleton, sub_zero]
    nlinarith
  · set m := n - 1
    have hm1 : 1 ≤ m := by omega
    have hm_succ : m + 1 = n := by omega
    set C : ℕ → ℕ → ℝ := l21EnergyKernel α t
    set P : ℕ → ℕ → ℝ := fun q j ↦ ∑ l ∈ Finset.Icc j q, v l
    have hP_split : ∀ j, 1 ≤ j → j ≤ m → P n j = P m j + v n := fun j hj1 hjm ↦ by
      dsimp only [P]
      have hins : Finset.Icc j n = insert n (Finset.Icc j m) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Icc j m := by simp; omega
      rw [hins, Finset.sum_insert hnot, add_comm]
    have hP_empty : P m (m + 1) = 0 := by simp [P]
    have hsum_P : ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P n (j + 1) ^ 2 =
        ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * (P m (j + 1) + v n) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.2 with rfl | hjm
      · rw [hm_succ]; simp [P, show Finset.Icc n m = ∅ by simp; omega]
      · rw [hP_split (j + 1) (by omega) hjm]
    have hn_eq : l21EnergyFunctional α t v n =
        (1 / 2) * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * (P m (j + 1) + v n) ^ 2 +
          (1 / 2) * C n 1 * (P m 1 + v n) ^ 2 := by
      rw [l21EnergyFunctional_def]
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n - 1 = m from rfl]
      change (1 / 2) * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P n (j + 1) ^ 2 +
          (1 / 2) * C n 1 * P n 1 ^ 2 = _
      rw [hsum_P, hP_split 1 le_rfl hm1]
    have hexpand : l21EnergyFunctional α t v n + (α * l21CoeffA α t n n / (2 - α)) * v n ^ 2 =
        v n * (∑ k ∈ Finset.Icc 1 n, l21Kernel α t n k * v k) +
          ((1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1),
              (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
            (1 / 2) * C n 1 * P m 1 ^ 2) := by
      have hdiag_sq : ((1 / 2) * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) +
            (1 / 2) * C n 1 + α * l21CoeffA α t n n / (2 - α)) * v n ^ 2 =
          l21Kernel α t n n * v n ^ 2 := by
        have htele : ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) + C n 1 = C n n := by
          simpa [m] using sum_Icc_kernel_diff_add (C n) hn
        have hsum_eq : (1 / 2) * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) + (1 / 2) * C n 1 =
            (1 / 2) * C n n := by
          linarith [htele]
        rw [hsum_eq, hdiag]
      have hcross : ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) + C n 1 * P m 1 =
          ∑ l ∈ Finset.Icc 1 m, l21Kernel α t n l * v l := by
        have hs := sum_Icc_diff_mul_tail_sum (C n) v m
        change ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) + C n 1 * P m 1 =
          ∑ l ∈ Finset.Icc 1 m, C n l * v l at hs
        rw [hs]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [Finset.mem_Icc] at hl
        dsimp only [C]
        rw [l21EnergyKernel_offdiag α t (by omega)]
      have hq_split : ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) ^ 2 =
          ∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2 := by
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
        rw [Icc_one_insert_right hm1, Finset.sum_insert hnot, hP_empty]; ring
      have hsum_n : ∑ k ∈ Finset.Icc 1 n, l21Kernel α t n k * v k =
          l21Kernel α t n n * v n + ∑ l ∈ Finset.Icc 1 m, l21Kernel α t n l * v l := by
        have hnot : n ∉ Finset.Icc 1 m := by simp [m]; omega
        rw [Icc_one_insert_right hn, Finset.sum_insert hnot]
      have hsum_quad :
          ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * (P m (j + 1) + v n) ^ 2 =
            ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
              2 * v n * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) +
              (∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j)) * v n ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hn_eq, hsum_quad, hq_split, hsum_n]
      calc
        (1 / 2) * ((∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2) +
              2 * v n * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) +
              (∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j)) * v n ^ 2) +
            (1 / 2) * C n 1 * (P m 1 + v n) ^ 2 +
            (α * l21CoeffA α t n n / (2 - α)) * v n ^ 2
          = ((1 / 2) * ∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) + (1 / 2) * C n 1 +
                α * l21CoeffA α t n n / (2 - α)) * v n ^ 2 +
              v n * (∑ j ∈ Finset.Icc 1 m, (C n (j + 1) - C n j) * P m (j + 1) + C n 1 * P m 1) +
              ((1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
                (1 / 2) * C n 1 * P m 1 ^ 2) := by ring
        _ = l21Kernel α t n n * v n ^ 2 + v n * ∑ l ∈ Finset.Icc 1 m, l21Kernel α t n l * v l +
              ((1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
                (1 / 2) * C n 1 * P m 1 ^ 2) := by rw [hdiag_sq, hcross]
        _ = v n * (l21Kernel α t n n * v n + ∑ l ∈ Finset.Icc 1 m, l21Kernel α t n l * v l) +
              ((1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
                (1 / 2) * C n 1 * P m 1 ^ 2) := by ring
    have hprev : l21EnergyFunctional α t v m =
        (1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (C m (j + 1) - C m j) * P m (j + 1) ^ 2 +
          (1 / 2) * C m 1 * P m 1 ^ 2 := by
      rw [l21EnergyFunctional_def]; simp only [show m ≠ 0 by omega, ↓reduceIte]; rfl
    have hQ_le : (1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (C n (j + 1) - C n j) * P m (j + 1) ^ 2 +
          (1 / 2) * C n 1 * P m 1 ^ 2 ≤
        l21EnergyFunctional α t v m := by
      rw [hprev]
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
        rw [Finset.mem_Icc] at hj
        exact mul_le_mul_of_nonneg_right
          (l21EnergyKernel_diff_antitone hα0 hα1 ht (by omega) hj.1 hj.2 hr) (sq_nonneg _)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (sq_nonneg _)
        exact l21EnergyKernel_first_le_prev hα0 hα1 ht hn2 hr
    linarith

/-- **Step-level discrete energy dissipation for the $L2$-$1_\sigma$ Caputo operator**
(Lemma 4.2 scalar form): for $0 < \alpha < 1$, strictly increasing grid $t$, sequence
$w : \mathbb{N} \to \mathbb{R}$, $n \ge 1$, and $r_k \ge 4036 / 10000$ ($2 \le k \le n$),
setting $v_k := w_k - w_{k-1}$,
$\mathcal{G}[v^n] - \mathcal{G}[v^{n-1}] + \frac{\alpha}{2 - \alpha} a_0^{(n)} (w_n - w_{n-1})^2
\le (w_n - w_{n-1}) (\tilde{\mathbb{D}}_\tau^\alpha w)^n$. -/
theorem l21Caputo_mul_diff_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyFunctional α t (fun k ↦ w k - w (k - 1)) n -
        l21EnergyFunctional α t (fun k ↦ w k - w (k - 1)) (n - 1) +
        (α * l21CoeffA α t n n / (2 - α)) * (w n - w (n - 1)) ^ 2 ≤
      (w n - w (n - 1)) * l21Caputo α t w n := by
  simpa only [l21Caputo_def] using
    l21Kernel_mul_sum_ge hα0 hα1 ht (fun k ↦ w k - w (k - 1)) hn hr

/-- **Telescoped discrete energy dissipation for `l21Caputo`**:
$\mathcal{G}[v^n] + \sum_{k=1}^n \frac{\alpha}{2 - \alpha} a_0^{(k)} (w_k - w_{k-1})^2
\le \sum_{k=1}^n (w_k - w_{k-1}) (\tilde{\mathbb{D}}_\tau^\alpha w)^k$
whenever $r_k \ge 4036 / 10000$ for $2 \le k \le n$. -/
theorem sum_l21Caputo_mul_diff_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (w : ℕ → ℝ) (n : ℕ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    l21EnergyFunctional α t (fun j ↦ w j - w (j - 1)) n +
        ∑ k ∈ Finset.Icc 1 n, (α * l21CoeffA α t k k / (2 - α)) * (w k - w (k - 1)) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) * l21Caputo α t w k := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih fun k hk2 hkm ↦ hr k hk2 (by omega)
    have hstep := l21Caputo_mul_diff_ge hα0 hα1 ht w (n := m + 1) (Nat.succ_pos m) hr
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) :=
      Icc_one_insert_right (Nat.succ_pos m)
    rw [hins, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel] at hstep ⊢
    linarith

/-- **Positive semidefiniteness of the nonuniform $L2$-$1_\sigma$ convolution kernel**
whenever $r_k \ge 4036 / 10000$ ($2 \le k \le n$):
$0 \le \sum_{k=1}^n v_k \sum_{j=1}^k B_{k-j}^{(k)} v_j$. -/
theorem l21Kernel_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (v : ℕ → ℝ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, v k * ∑ j ∈ Finset.Icc 1 k, l21Kernel α t k j * v j := by
  have hsum : l21EnergyFunctional α t v n +
      ∑ k ∈ Finset.Icc 1 n, (α * l21CoeffA α t k k / (2 - α)) * v k ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 n, v k * ∑ j ∈ Finset.Icc 1 k, l21Kernel α t k j * v j := by
    induction n with
    | zero => simp
    | succ m ih =>
      have hm := ih fun k hk2 hkm ↦ hr k hk2 (by omega)
      have hstep := l21Kernel_mul_sum_ge hα0 hα1 ht v (n := m + 1) (Nat.succ_pos m) hr
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) :=
        Icc_one_insert_right (Nat.succ_pos m)
      rw [hins, Finset.sum_insert hnot, Finset.sum_insert hnot]
      simp only [Nat.add_sub_cancel] at hstep
      linarith
  have hG := l21EnergyFunctional_nonneg hα0 hα1 ht v n hr
  have hpos : 0 ≤ ∑ k ∈ Finset.Icc 1 n, (α * l21CoeffA α t k k / (2 - α)) * v k ^ 2 := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact mul_nonneg (div_nonneg (mul_nonneg hα0.le
      (l21CoeffA_diag_pos hα0 hα1 ht hk.1).le) (by linarith)) (sq_nonneg _)
  linarith

/-- **Positive semidefiniteness of the nonuniform $L2$-$1_\sigma$ Caputo inner product**:
for $0 < \alpha < 1$, strictly increasing grid $t$, $n \in \mathbb{N}$, any sequence
$w : \mathbb{N} \to \mathbb{R}$, and $r_k \ge 4036 / 10000$ ($2 \le k \le n$),
$0 \le \sum_{k=1}^n (w_k - w_{k-1}) (\tilde{\mathbb{D}}_\tau^\alpha w)^k$. -/
theorem l21Caputo_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → l21RatioThreshold ≤ gridRatio t k) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) * l21Caputo α t w k := by
  simp_rw [l21Caputo_def]
  exact l21Kernel_inner_nonneg hα0 hα1 ht n (fun j ↦ w j - w (j - 1)) hr

/-- **Nonnegativity of the accumulated $L2$-$1_\sigma$ gradient-paired sum** under the weaker
ratio hypothesis $r_k \ge 4 / 7$ ($2 \le k \le n$). -/
theorem sum_l21Caputo_mul_diff_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℕ → ℝ}
    (ht : StrictMono t) (n : ℕ) (w : ℕ → ℝ)
    (hr : ∀ k, 2 ≤ k → k ≤ n → 4 / 7 ≤ gridRatio t k) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, (w k - w (k - 1)) * l21Caputo α t w k :=
  l21Caputo_inner_nonneg hα0 hα1 ht n w fun k hk2 hkn ↦
    l21RatioThreshold_le_four_sevenths.trans (hr k hk2 hkn)

end DiscreteEnergyDissipation

/-! ### 2. Uniform-Grid Sharpness and Strict Dissipation Witnesses -/

section SharpnessAndWitnesses

/-- **Off-diagonal index sharpness witness**: on the uniform temporal grid $t_j = j$ with
$\alpha = 1 / 2$, $n = 4$, and $k = 1$,
$B_3^{(4)} < \frac{4}{11 \Gamma(2 - \alpha)} \tau_4^{-\alpha} = \frac{4}{11} A_0^{(4)}$,
demonstrating why the $L2$-$1_\sigma$ kernel lower bound for $k < n$ involves the local step
$\tau_k$ (i.e. $\frac{4}{11} A_{n-k}^{(n)}$) rather than the diagonal scale $\tau_n^{-\alpha}$.
-/
theorem l21Kernel_uniform_offdiag_lt_four_elevenths_diag :
    let t : ℕ → ℝ := fun j ↦ (j : ℝ)
    l21Kernel (1 / 2) t 4 1 <
      (4 / 11) * (gridStep t 4 ^ (-(1 / 2 : ℝ)) / Real.Gamma (2 - 1 / 2)) ∧
    l21Kernel (1 / 2) t 4 1 < (4 / 11) * l1Kernel (1 / 2) t 4 4 := by
  intro t
  have ht : StrictMono t := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hB_pos : 0 < l21CoeffB (1 / 2) t 4 1 :=
    l21CoeffB_pos (by norm_num) (by norm_num) ht le_rfl (by omega)
  have hkern : l21Kernel (1 / 2) t 4 1 = l21CoeffA (1 / 2) t 4 1 - l21CoeffB (1 / 2) t 4 1 :=
    l21Kernel_first_of_two_le (1 / 2) t (by omega)
  have hstep1 : gridStep t 1 = 1 := by rw [gridStep_def]; norm_num [t]
  have hstep4 : gridStep t 4 = 1 := by rw [gridStep_def]; norm_num [t]
  have hoff : l21Offset (1 / 2) t 4 = 15 / 4 := by rw [l21Offset_def]; norm_num [t]
  have hΓ32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hΓeq : Real.Gamma (2 - 1 / 2) = Real.Gamma (3 / 2) := by norm_num
  have hA_eq : l21CoeffA (1 / 2) t 4 1 =
      ((15 / 4 : ℝ) ^ (1 / 2 : ℝ) - (11 / 4 : ℝ) ^ (1 / 2 : ℝ)) / Real.Gamma (3 / 2) := by
    rw [l21CoeffA_eq_sub (by norm_num) ht (by omega), hstep1, hoff, div_one]
    simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one, t, rlKernel_def]
    norm_num; ring
  have h15_lt : (15 / 4 : ℝ) ^ (1 / 2 : ℝ) < 39 / 20 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_lt' (by norm_num)]; norm_num
  have h11_gt : (33 / 20 : ℝ) < (11 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by norm_num)]; norm_num
  have hA_lt : l21CoeffA (1 / 2) t 4 1 < (3 / 10 : ℝ) / Real.Gamma (3 / 2) := by
    rw [hA_eq]; exact div_lt_div_of_pos_right (by linarith) hΓ32
  have hB_lt : l21Kernel (1 / 2) t 4 1 < (4 / 11 : ℝ) * (1 / Real.Gamma (3 / 2)) := by
    have h34 : (3 / 10 : ℝ) / Real.Gamma (3 / 2) < (4 / 11 : ℝ) * (1 / Real.Gamma (3 / 2)) := by
      rw [← mul_one_div (3 / 10 : ℝ)]
      exact mul_lt_mul_of_pos_right (by norm_num) (one_div_pos.mpr hΓ32)
    linarith
  have hrhs1 : (4 / 11 : ℝ) * (gridStep t 4 ^ (-(1 / 2 : ℝ)) / Real.Gamma (2 - 1 / 2)) =
      (4 / 11 : ℝ) * (1 / Real.Gamma (3 / 2)) := by
    rw [hstep4, hΓeq, Real.one_rpow]
  have hrhs2 : (4 / 11 : ℝ) * l1Kernel (1 / 2) t 4 4 =
      (4 / 11 : ℝ) * (1 / Real.Gamma (3 / 2)) := by
    rw [l1Kernel_diag (by norm_num) ht (by omega), hstep4, hΓeq, Real.one_rpow]
  exact ⟨by linarith [hB_lt, hrhs1], by linarith [hB_lt, hrhs2]⟩

/-- **Non-vacuity and strict dissipation witness**: on the uniform grid $t_j = j$ with
$\alpha = 1 / 2$ and non-constant state $w_k = k$, the single-step discrete dissipation lower bound
holds and the accumulated pairing $\sum_{k=1}^2 (w_k - w_{k-1}) (\tilde{\mathbb{D}}_\tau^{1/2} w)^k$
is strictly positive. -/
theorem exists_l21Caputo_dissipation_strict :
    let α : ℝ := 1 / 2
    let t : ℕ → ℝ := fun j ↦ (j : ℝ)
    let w : ℕ → ℝ := fun k ↦ (k : ℝ)
    let v : ℕ → ℝ := fun k ↦ w k - w (k - 1)
    0 < α ∧ α < 1 ∧ StrictMono t ∧
      (∀ k, 2 ≤ k → k ≤ 2 → l21RatioThreshold ≤ gridRatio t k) ∧
      (l21EnergyFunctional α t v 2 - l21EnergyFunctional α t v 1 +
          (α * l21CoeffA α t 2 2 / (2 - α)) * v 2 ^ 2 ≤ v 2 * l21Caputo α t w 2) ∧
      0 < ∑ k ∈ Finset.Icc 1 2, (w k - w (k - 1)) * l21Caputo α t w k := by
  intro α t w v
  have ht : StrictMono t := fun i j hij ↦ Nat.cast_lt.mpr hij
  have hr : ∀ k, 2 ≤ k → k ≤ 2 → l21RatioThreshold ≤ gridRatio t k := fun k hk2 hk2' ↦ by
    have hk : k = 2 := by omega
    subst hk
    rw [gridRatio_def, gridStep_def, gridStep_def]
    norm_num [t, l21RatioThreshold_def]
  have hstep := l21Caputo_mul_diff_ge (α := α) (by norm_num) (by norm_num) ht w (n := 2)
    (by omega) hr
  have hsum := sum_l21Caputo_mul_diff_ge (α := α) (by norm_num) (by norm_num) ht w 2 hr
  have hG := l21EnergyFunctional_nonneg (α := α) (by norm_num) (by norm_num) ht v 2 hr
  have hdiag : ∀ k ∈ Finset.Icc 1 2, 0 < (α * l21CoeffA α t k k / (2 - α)) * v k ^ 2 :=
    fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      have hvk : v k = 1 := by
        dsimp [v, w]; rw [Nat.cast_sub hk.1]; push_cast; ring
      rw [hvk, one_pow, mul_one]
      exact div_pos (mul_pos (by norm_num) (l21CoeffA_diag_pos (by norm_num) (by norm_num) ht hk.1))
        (by norm_num)
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 2, (α * l21CoeffA α t k k / (2 - α)) * v k ^ 2 :=
    Finset.sum_pos hdiag ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine ⟨by norm_num, by norm_num, ht, hr, hstep, ?_⟩
  linarith

end SharpnessAndWitnesses

end NumericalAnalysis
