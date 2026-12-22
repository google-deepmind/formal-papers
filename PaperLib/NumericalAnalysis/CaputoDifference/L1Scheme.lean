module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Caputo L1 Finite-Difference Scheme and $O(\tau^{2 - \alpha})$ Truncation Error

Develops the piecewise-linear L1 quadrature discretization of the left-sided Caputo fractional
derivative $({}^C D_{0^+}^\alpha v)(t_n)$ of order $\alpha \in (0, 1)$ on a uniform temporal grid
$t_k = k \tau$ ($\tau > 0$):

- Normalized L1 quadrature weights $a_k^{(\alpha)}$ avoiding the $0^{1 - \alpha}$ degeneracy at
  $\alpha = 1$, together with strict positivity, strict monotonicity
  $a_{k + 1}^{(\alpha)} < a_k^{(\alpha)}$, telescoping partial sums, telescoping
  consecutive-difference sums, and first-order boundary collapse at $\alpha = 1$.
- The discrete L1 Caputo difference operator $D_\tau^\alpha V^n$ in discrete maximum-principle form,
  its summation-by-parts equivalence with weighted backward differences, linearity, constant
  annihilation, exact recovery of the backward Euler quotient $(V^n - V^{n - 1}) / \tau$ at
  $\alpha = 1$, and exactness on affine functions $t \mapsto c + m t$.
- The explicit Sun–Wu truncation error constant
  $C_\alpha = \frac{1}{\Gamma(2 - \alpha)} + \frac{1}{8\,\Gamma(1 - \alpha)}$, the uniform
  $O(\tau^{2 - \alpha})$ truncation residual bound on $C^2([0, t_n])$ via Peano-kernel integration
  by parts, and exact $O(\tau^{2 - \alpha})$ residual evaluation on $t \mapsto t^2$ witnessing
  exponent sharpness.

## Main declarations

- `NumericalAnalysis.caputoL1Weight`, `NumericalAnalysis.caputoL1Weight_eq_sub`,
  `NumericalAnalysis.caputoL1Weight_pos`, `NumericalAnalysis.caputoL1Weight_strictAnti`,
  `NumericalAnalysis.sum_caputoL1Weight`, `NumericalAnalysis.sum_caputoL1Weight_sub`,
  `NumericalAnalysis.caputoL1Weight_one_zero`, `NumericalAnalysis.caputoL1Weight_one_succ`:
  normalized L1 weights and their order, telescoping, and $\alpha = 1$ limit properties.
- `NumericalAnalysis.caputoL1Diff`, `NumericalAnalysis.caputoL1Diff_eq_sum_sub`,
  `NumericalAnalysis.caputoL1Diff_eq_sum_range`, `NumericalAnalysis.caputoL1Diff_one`,
  `NumericalAnalysis.caputoL1Diff_linear`: L1 backward difference operator, summation by parts,
  backward-Euler boundary limit, and affine exactness.
- `NumericalAnalysis.caputoL1ErrorConst`, `NumericalAnalysis.caputoL1Residual`,
  `NumericalAnalysis.abs_caputoL1Residual_le_of_iteratedDerivWithin_bound`,
  `NumericalAnalysis.abs_caputoL1Residual_le_sSup`, `NumericalAnalysis.abs_caputoL1Residual_le`,
  `NumericalAnalysis.exists_caputoL1ErrorConst`, `NumericalAnalysis.caputoL1Residual_sq_one`,
  `NumericalAnalysis.caputoL1Residual_sq_pos`: explicit Sun–Wu $O(\tau^{2 - \alpha})$ truncation
  error bound and quadratic sharpness witness.

## References

* Binghang Lu, Zhaopeng Hao, Christian Moya, Guang Lin, *fPINN-DeepONet: A Physics-Informed
  Operator Learning Framework for Multi-term Time-fractional Mixed Diffusion-wave Equations*,
  arXiv:2605.16594 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Interval Topology

namespace NumericalAnalysis

/-! ### Normalized L1 Quadrature Weights -/

/-- Normalized L1 quadrature weights $a_k^{(\alpha)}$ for the Caputo fractional derivative of order
$\alpha$: $a_0^{(\alpha)} = 1 / \Gamma(2 - \alpha)$ and
$a_{k + 1}^{(\alpha)} = ((k + 2)^{1 - \alpha} - (k + 1)^{1 - \alpha}) / \Gamma(2 - \alpha)$,
pattern-matched on $0$ versus $k + 1$ so the $\alpha = 1$ limit avoids $0^0 = 1$. -/
noncomputable def caputoL1Weight (α : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.Gamma (2 - α)
  | k + 1 => (((k + 2 : ℕ) : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / Real.Gamma (2 - α)

/-- Definitional unfolding of `NumericalAnalysis.caputoL1Weight`. -/
lemma caputoL1Weight_def (α : ℝ) (k : ℕ) :
    caputoL1Weight α k =
      match k with
      | 0 => 1 / Real.Gamma (2 - α)
      | k + 1 =>
        (((k + 2 : ℕ) : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) := by
  cases k <;> rfl

/-- Evaluation of `caputoL1Weight` at index `0`. -/
@[simp, grind =] theorem caputoL1Weight_zero (α : ℝ) :
    caputoL1Weight α 0 = 1 / Real.Gamma (2 - α) := rfl

/-- Evaluation of `caputoL1Weight` at successor index `k + 1`. -/
@[simp, grind =] theorem caputoL1Weight_succ (α : ℝ) (k : ℕ) :
    caputoL1Weight α (k + 1) =
      (((k + 2 : ℕ) : ℝ) ^ (1 - α) - ((k + 1 : ℕ) : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) := rfl

/-- For $\alpha < 1$, the unified difference formula
$a_k^{(\alpha)} = ((k + 1)^{1 - \alpha} - k^{1 - \alpha}) / \Gamma(2 - \alpha)$ holds for every
$k \in \mathbb{N}$, including $k = 0$. -/
theorem caputoL1Weight_eq_sub {α : ℝ} (hα : α < 1) (k : ℕ) :
    caputoL1Weight α k =
      (((k + 1 : ℕ) : ℝ) ^ (1 - α) - (k : ℝ) ^ (1 - α)) / Real.Gamma (2 - α) := by
  rcases k with _ | k
  · simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  · rfl

/-- At the first-order limit $\alpha = 1$, the leading L1 weight equals $1$. -/
theorem caputoL1Weight_one_zero : caputoL1Weight 1 0 = 1 := by
  rw [caputoL1Weight_zero, show (2 : ℝ) - 1 = 1 by ring, Real.Gamma_one, div_one]

/-- At the first-order limit $\alpha = 1$, all history L1 weights $a_{k + 1}^{(1)}$ vanish. -/
theorem caputoL1Weight_one_succ (k : ℕ) : caputoL1Weight 1 (k + 1) = 0 := by
  rw [caputoL1Weight_succ, sub_self, Real.rpow_zero, Real.rpow_zero, sub_self, zero_div]

/-- For $\alpha < 1$, every L1 quadrature weight $a_k^{(\alpha)}$ is strictly positive. -/
theorem caputoL1Weight_pos {α : ℝ} (hα : α < 1) (k : ℕ) : 0 < caputoL1Weight α k := by
  rw [caputoL1Weight_eq_sub hα]
  have hlt : (k : ℝ) ^ (1 - α) < ((k + 1 : ℕ) : ℝ) ^ (1 - α) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.lt_succ_self k) (by linarith)
  exact div_pos (sub_pos.mpr hlt) (Real.Gamma_pos_of_pos (by linarith))

/-- For $0 < \alpha < 1$, the L1 weights are strictly decreasing:
$a_{k + 1}^{(\alpha)} < a_k^{(\alpha)}$ for every $k \in \mathbb{N}$. -/
theorem caputoL1Weight_strictAnti {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StrictAnti (caputoL1Weight α) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [caputoL1Weight_eq_sub hα1 (k + 1), caputoL1Weight_eq_sub hα1 k]
  refine div_lt_div_of_pos_right ?_ (Real.Gamma_pos_of_pos (by linarith))
  let f : ℝ → ℝ := fun t ↦ t ^ (1 - α)
  have hf_cont : Continuous f := continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  have hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f ((1 - α) * t ^ (-α)) t := fun t ht ↦ by
    have hd := (hasDerivAt_id t).rpow_const (p := 1 - α) (Or.inl ht.ne')
    rwa [one_mul, show 1 - α - 1 = -α by ring] at hd
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ (1 - α) * t ^ (-α))
    (by linarith : (k : ℝ) < (k : ℝ) + 1) hf_cont.continuousOn
    fun t ht ↦ hf_deriv t (by linarith [ht.1])
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ (1 - α) * t ^ (-α))
    (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2) hf_cont.continuousOn
    fun t ht ↦ hf_deriv t (by linarith [ht.1])
  have hrpow : c₂ ^ (-α) < c₁ ^ (-α) :=
    Real.rpow_lt_rpow_of_neg (by linarith [hc₁.1]) (by linarith [hc₁.2, hc₂.1]) (by linarith)
  have hmul : (1 - α) * c₂ ^ (-α) < (1 - α) * c₁ ^ (-α) :=
    mul_lt_mul_of_pos_left hrpow (by linarith)
  rw [add_sub_cancel_left, div_one] at hslope₁
  rw [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring, div_one] at hslope₂
  dsimp only [f] at hslope₁ hslope₂
  rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
    show ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
  linarith

/-- Telescoping partial sum of L1 weights: for every $\alpha \in \mathbb{R}$ and $n \ge 1$,
$\sum_{k = 0}^{n - 1} a_k^{(\alpha)} = n^{1 - \alpha} / \Gamma(2 - \alpha)$. -/
theorem sum_caputoL1Weight {α : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, caputoL1Weight α k = (n : ℝ) ^ (1 - α) / Real.Gamma (2 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_add_left 1 m), caputoL1Weight_succ, ← add_div,
      add_sub_cancel]

/-- For $\alpha < 1$, the telescoping identity
$\sum_{k = 0}^{n - 1} a_k^{(\alpha)} = n^{1 - \alpha} / \Gamma(2 - \alpha)$ holds for all
$n \in \mathbb{N}$, including $n = 0$. -/
theorem sum_caputoL1Weight_of_lt_one {α : ℝ} (hα : α < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, caputoL1Weight α k = (n : ℝ) ^ (1 - α) / Real.Gamma (2 - α) := by
  rcases n with _ | m
  · simp [Real.zero_rpow (by linarith : 1 - α ≠ 0)]
  · exact sum_caputoL1Weight (Nat.succ_le_succ (Nat.zero_le m))

/-- Telescoping sum of consecutive L1 weight differences: for $n \ge 1$,
$\sum_{k = 1}^{n - 1} (a_{n - k - 1}^{(\alpha)} - a_{n - k}^{(\alpha)}) =
a_0^{(\alpha)} - a_{n - 1}^{(\alpha)}$. -/
theorem sum_caputoL1Weight_sub (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ico 1 n, (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) =
      caputoL1Weight α 0 - caputoL1Weight α (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hrefl := Finset.sum_range_reflect
    (fun j ↦ caputoL1Weight α j - caputoL1Weight α (j + 1)) m
  rw [Finset.sum_range_sub'] at hrefl
  rw [← hrefl]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxm : x < m := Finset.mem_range.mp hx
  congr 2 <;> omega

/-! ### L1 Backward Difference Operator and Summation by Parts -/

/-- The discrete Caputo L1 operator on a uniform temporal grid of step $\tau$:
$D_\tau^\alpha v^n = \tau^{-\alpha} \bigl(a_0^{(\alpha)} v^n -
\sum_{k = 1}^{n - 1} (a_{n - k - 1}^{(\alpha)} - a_{n - k}^{(\alpha)}) v^k -
a_{n - 1}^{(\alpha)} v^0\bigr)$. -/
noncomputable def caputoL1Diff (α τ : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (caputoL1Weight α 0 * v n -
    ∑ k ∈ Finset.Ico 1 n, (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * v k -
    caputoL1Weight α (n - 1) * v 0) / τ ^ α

/-- Definitional unfolding of `NumericalAnalysis.caputoL1Diff`. -/
lemma caputoL1Diff_def (α τ : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ v n =
      (caputoL1Weight α 0 * v n -
        ∑ k ∈ Finset.Ico 1 n, (caputoL1Weight α (n - k - 1) - caputoL1Weight α (n - k)) * v k -
        caputoL1Weight α (n - 1) * v 0) / τ ^ α := rfl

/-- At grid index $n = 0$, `caputoL1Diff` vanishes identically. -/
@[simp, grind =] theorem caputoL1Diff_zero_right (α τ : ℝ) (v : ℕ → ℝ) :
    caputoL1Diff α τ v 0 = 0 := by simp [caputoL1Diff_def]

/-- Summation-by-parts representation of `caputoL1Diff` indexed over `Finset.range n`:
$D_\tau^\alpha v^n = \tau^{-\alpha} \sum_{k = 0}^{n - 1} a_{n - 1 - k}^{(\alpha)}
(v^{k + 1} - v^k)$. -/
theorem caputoL1Diff_eq_sum_range (α τ : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ v n =
      (∑ k ∈ Finset.range n, caputoL1Weight α (n - 1 - k) * (v (k + 1) - v k)) / τ ^ α := by
  rcases n with _ | m
  · simp
  · rw [caputoL1Diff_def]; congr 1; simp only [Nat.add_sub_cancel]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_succ' _ m, Nat.sub_zero,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hmid : ∑ k ∈ Finset.range m,
        (caputoL1Weight α (m + 1 - (1 + k) - 1) - caputoL1Weight α (m + 1 - (1 + k))) *
          v (1 + k) = (∑ k ∈ Finset.range m, caputoL1Weight α (m - (k + 1)) * v (k + 1)) -
            ∑ k ∈ Finset.range m, caputoL1Weight α (m - k) * v (k + 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show m + 1 - (1 + k) - 1 = m - (k + 1) by omega,
        show m + 1 - (1 + k) = m - k by omega, Nat.add_comm 1 k, sub_mul]
    rw [hmid]; ring

/-- Summation-by-parts representation of `caputoL1Diff` indexed over `Finset.Icc 1 n`:
$D_\tau^\alpha v^n = \tau^{-\alpha} \sum_{k = 1}^n a_{n - k}^{(\alpha)} (v^k - v^{k - 1})$. -/
theorem caputoL1Diff_eq_sum_sub (α τ : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ v n =
      (∑ k ∈ Finset.Icc 1 n, caputoL1Weight α (n - k) * (v k - v (k - 1))) / τ ^ α := by
  rw [caputoL1Diff_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  congr 1; rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m + 1 := Finset.mem_range.mp hk
    rw [show m - k = m + 1 - (1 + k) by omega, Nat.add_comm k 1, Nat.add_sub_cancel_left]

/-- `caputoL1Diff` vanishes identically on constant sequences. -/
@[simp] theorem caputoL1Diff_const (α τ c : ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun _ ↦ c) n = 0 := by simp [caputoL1Diff_eq_sum_sub]

/-- Additivity of `caputoL1Diff` in the grid sequence. -/
theorem caputoL1Diff_add (α τ : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ u k + v k) n = caputoL1Diff α τ u n + caputoL1Diff α τ v n := by
  rw [caputoL1Diff_eq_sum_range, caputoL1Diff_eq_sum_range, caputoL1Diff_eq_sum_range, ← add_div,
    ← Finset.sum_add_distrib]
  exact congrArg (· / τ ^ α) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Subtractivity of `caputoL1Diff` in the grid sequence. -/
theorem caputoL1Diff_sub (α τ : ℝ) (u v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ u k - v k) n = caputoL1Diff α τ u n - caputoL1Diff α τ v n := by
  rw [caputoL1Diff_eq_sum_range, caputoL1Diff_eq_sum_range, caputoL1Diff_eq_sum_range, ← sub_div,
    ← Finset.sum_sub_distrib]
  exact congrArg (· / τ ^ α) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Homogeneity of `caputoL1Diff` under scalar multiplication. -/
theorem caputoL1Diff_const_mul (α τ c : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ c * v k) n = c * caputoL1Diff α τ v n := by
  rw [caputoL1Diff_eq_sum_range, caputoL1Diff_eq_sum_range, ← mul_div_assoc, Finset.mul_sum]
  exact congrArg (· / τ ^ α) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- `caputoL1Diff` commutes with negation of the grid sequence. -/
theorem caputoL1Diff_neg (α τ : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ -v k) n = -caputoL1Diff α τ v n := by
  simpa using caputoL1Diff_const_mul α τ (-1) v n

/-- At $\alpha = 1$, for $n \ge 1$, the L1 Caputo difference operator collapses to the standard
backward Euler difference quotient $(v^n - v^{n - 1}) / \tau$. -/
theorem caputoL1Diff_one (τ : ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    caputoL1Diff 1 τ v n = (v n - v (n - 1)) / τ := by
  rw [caputoL1Diff_eq_sum_sub, Real.rpow_one]
  congr 1
  rw [Finset.sum_eq_single n]
  · rw [Nat.sub_self, caputoL1Weight_one_zero, one_mul]
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
    rw [show n - k = (n - k - 1) + 1 by omega, caputoL1Weight_one_succ, zero_mul]
  · exact fun hn_mem ↦ False.elim (hn_mem (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))

/-- Closed-form evaluation of `caputoL1Diff` on sampled affine functions $k \mapsto c + m (k \tau)$
for $\alpha < 1$ and $\tau > 0$. -/
theorem caputoL1Diff_linear_eq {α τ : ℝ} (hα : α < 1) (hτ : 0 < τ) (c m : ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ c + m * ((k : ℝ) * τ)) n =
      m * ((n : ℝ) * τ) ^ (1 - α) / Real.Gamma (2 - α) := by
  rw [caputoL1Diff_eq_sum_range]
  have hdiff : ∑ k ∈ Finset.range n,
      caputoL1Weight α (n - 1 - k) *
        (c + m * (((k + 1 : ℕ) : ℝ) * τ) - (c + m * ((k : ℝ) * τ))) =
      (∑ k ∈ Finset.range n, caputoL1Weight α k) * (m * τ) := by
    rw [← Finset.sum_range_reflect (caputoL1Weight α) n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hdiff, sum_caputoL1Weight_of_lt_one hα, Real.mul_rpow (Nat.cast_nonneg n) hτ.le]
  have hτ_rpow : τ / τ ^ α = τ ^ (1 - α) := by rw [Real.rpow_sub hτ, Real.rpow_one]
  calc (n : ℝ) ^ (1 - α) / Real.Gamma (2 - α) * (m * τ) / τ ^ α
      = m * (n : ℝ) ^ (1 - α) * (τ / τ ^ α) / Real.Gamma (2 - α) := by ring
    _ = m * ((n : ℝ) ^ (1 - α) * τ ^ (1 - α)) / Real.Gamma (2 - α) := by rw [hτ_rpow]; ring

/-- Exactness of `caputoL1Diff` on affine functions: for $\alpha < 1$ and $\tau > 0$, the discrete
L1 operator applied to $k \mapsto c + m (k \tau)$ equals the exact Caputo fractional derivative of
$t \mapsto c + m t$ at $t_n = n \tau$. -/
theorem caputoL1Diff_linear {α τ : ℝ} (hα : α < 1) (hτ : 0 < τ) (c m : ℝ) (n : ℕ) :
    caputoL1Diff α τ (fun k ↦ c + m * ((k : ℝ) * τ)) n =
      MeasureTheory.caputoDeriv α 0 (fun t ↦ c + m * t) ((n : ℝ) * τ) := by
  rw [caputoL1Diff_linear_eq hα hτ, MeasureTheory.caputoDeriv_def]
  have hd : deriv (fun t : ℝ ↦ c + m * t) = fun _ ↦ m := by
    ext t
    have hdt : HasDerivAt (fun s : ℝ ↦ c + m * s) (0 + m * 1) t :=
      (hasDerivAt_const t c).fun_add ((hasDerivAt_id t).const_mul m)
    rw [zero_add, mul_one] at hdt; exact hdt.deriv
  have hnn : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg n) hτ.le
  rw [hd, MeasureTheory.riemannLiouvilleIntegral_const (by linarith) hnn m, sub_zero, smul_eq_mul,
    show 1 - α + 1 = 2 - α by ring]; ring

/-! ### Peano-Kernel Helpers and Subinterval Truncation Estimates -/

private lemma integral_hasDerivWithinAt_of_subset {S : Set ℝ} {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ S)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hf' : ContinuousOn f' S) :
    ∫ x in a..b, f' x = f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hf_cont : ContinuousOn f [[a, b]] := by
      rw [uIcc_of_le hab]; exact fun x hx ↦ ((hf x (hsub hx)).mono hsub).continuousWithinAt
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont (fun x hx ↦ ?_)
      ((hf'.mono hsub).intervalIntegrable_of_Icc hab)
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact (((hf x (hsub (Ioo_subset_Icc_self hx))).mono hsub).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt

private lemma abs_integral_le_of_le_on_Icc {f B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hB : ContinuousOn B (Icc a b)) (hle : ∀ x ∈ Icc a b, |f x| ≤ B x) :
    |∫ x in a..b, f x| ≤ ∫ x in a..b, B x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hB.intervalIntegrable_of_Icc hab).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  simpa only [Real.norm_eq_abs] using hle x (Ioc_subset_Icc_self hx)

private lemma abs_linearInterp_error_le {S : Set ℝ} {v g g2 : ℝ → ℝ} {M₂ a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ S) (hM₂_nn : 0 ≤ M₂)
    (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x) (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x)
    (hg2_cont : ContinuousOn g2 S) (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    ∀ s ∈ Icc a b,
      |v s - (v a + (s - a) / (b - a) * (v b - v a))| ≤ M₂ / 8 * (b - a) ^ 2 := by
  intro s hs
  have hg_cont : ContinuousOn g S := fun x hx ↦ (hg x hx).continuousWithinAt
  have hsub_as : Icc a s ⊆ S := (Icc_subset_Icc_right hs.2).trans hsub
  have hsub_sb : Icc s b ⊆ S := (Icc_subset_Icc_left hs.1).trans hsub
  have hI1 : ∫ u in a..s, (u - a) * g2 u = (s - a) * g s - (v s - v a) := by
    have hprod := integral_hasDerivWithinAt_of_subset hs.1 hsub_as
      (f := fun u ↦ (u - a) * g u) (f' := fun u ↦ g u + (u - a) * g2 u)
      (fun u hu ↦ by
        have hd := ((hasDerivWithinAt_id u S).sub_const a).fun_mul (hg u hu); rwa [one_mul] at hd)
      (hg_cont.add ((continuousOn_id.sub continuousOn_const).mul hg2_cont))
    have hint1 : IntervalIntegrable g volume a s :=
      (hg_cont.mono hsub_as).intervalIntegrable_of_Icc hs.1
    have hint2 : IntervalIntegrable (fun u ↦ (u - a) * g2 u) volume a s :=
      (((continuousOn_id.sub continuousOn_const).mul hg2_cont).mono
        hsub_as).intervalIntegrable_of_Icc hs.1
    rw [intervalIntegral.integral_add hint1 hint2,
      integral_hasDerivWithinAt_of_subset hs.1 hsub_as hv hg_cont] at hprod
    linarith [show (a - a) * g a = 0 by ring]
  have hI2 : ∫ u in s..b, (b - u) * g2 u = -(b - s) * g s + (v b - v s) := by
    have hprod := integral_hasDerivWithinAt_of_subset hs.2 hsub_sb
      (f := fun u ↦ (b - u) * g u) (f' := fun u ↦ -g u + (b - u) * g2 u)
      (fun u hu ↦ by
        have hd := ((hasDerivWithinAt_const u S b).fun_sub (hasDerivWithinAt_id u S)).fun_mul
          (hg u hu)
        rwa [zero_sub, neg_one_mul] at hd)
      (hg_cont.neg.add ((continuousOn_const.sub continuousOn_id).mul hg2_cont))
    have hint1 : IntervalIntegrable (fun u ↦ -g u) volume s b :=
      (hg_cont.neg.mono hsub_sb).intervalIntegrable_of_Icc hs.2
    have hint2 : IntervalIntegrable (fun u ↦ (b - u) * g2 u) volume s b :=
      (((continuousOn_const.sub continuousOn_id).mul hg2_cont).mono
        hsub_sb).intervalIntegrable_of_Icc hs.2
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
      integral_hasDerivWithinAt_of_subset hs.2 hsub_sb hv hg_cont] at hprod
    linarith [show (b - b) * g b = 0 by ring]
  have hB1 : |∫ u in a..s, (u - a) * g2 u| ≤ M₂ / 2 * (s - a) ^ 2 := by
    refine (abs_integral_le_of_le_on_Icc (B := fun u ↦ M₂ * (u - a)) hs.1
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) fun u hu ↦ ?_).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.1), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg2_le u (hsub_as hu)) (sub_nonneg.mpr hu.1)
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun x ↦ x) a, sub_self, integral_id]; ring
  have hB2 : |∫ u in s..b, (b - u) * g2 u| ≤ M₂ / 2 * (b - s) ^ 2 := by
    refine (abs_integral_le_of_le_on_Icc (B := fun u ↦ M₂ * (b - u)) hs.2
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) fun u hu ↦ ?_).trans_eq ?_
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg2_le u (hsub_sb hu)) (sub_nonneg.mpr hu.2)
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_left (fun x ↦ x) b, sub_self, integral_id]; ring
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hident : -(b - a) * (v s - (v a + (s - a) / (b - a) * (v b - v a))) =
      (b - s) * (∫ u in a..s, (u - a) * g2 u) + (s - a) * (∫ u in s..b, (b - u) * g2 u) := by
    rw [hI1, hI2]; field_simp [hba_pos.ne']; ring
  have habs_comb : (b - a) * |v s - (v a + (s - a) / (b - a) * (v b - v a))| ≤
      M₂ / 2 * (s - a) * (b - s) * (b - a) := by
    rw [show (b - a) * |v s - (v a + (s - a) / (b - a) * (v b - v a))| =
        |-(b - a) * (v s - (v a + (s - a) / (b - a) * (v b - v a)))| by
      rw [abs_mul, abs_neg, abs_of_pos hba_pos], hident]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hB1 (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left hB2 (sub_nonneg.mpr hs.1))).trans_eq (by ring)
  have hw_le : |v s - (v a + (s - a) / (b - a) * (v b - v a))| ≤ M₂ / 2 * (s - a) * (b - s) :=
    le_of_mul_le_mul_left (by linarith) hba_pos
  nlinarith [sq_nonneg ((s - a) - (b - s))]

private lemma abs_history_subinterval_integral_le {S : Set ℝ} {v g g2 : ℝ → ℝ}
    {α M₂ a b T : ℝ} (hα0 : 0 < α) (hab : a < b) (hbT : b < T) (hsub : Icc a b ⊆ S)
    (hM₂_nn : 0 ≤ M₂) (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x) (hg2_cont : ContinuousOn g2 S)
    (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    |∫ s in a..b, (T - s) ^ (-α) * (g s - (v b - v a) / (b - a))| ≤
      M₂ / 8 * (b - a) ^ 2 * ((T - b) ^ (-α) - (T - a) ^ (-α)) := by
  let w : ℝ → ℝ := fun s ↦ v s - (v a + (s - a) / (b - a) * (v b - v a))
  let w' : ℝ → ℝ := fun s ↦ g s - (v b - v a) / (b - a)
  let K : ℝ → ℝ := fun s ↦ (T - s) ^ (-α)
  let K' : ℝ → ℝ := fun s ↦ α * (T - s) ^ (-α - 1)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hg_cont : ContinuousOn g S := fun x hx ↦ (hg x hx).continuousWithinAt
  have hK_deriv : ∀ s ∈ Icc a b, HasDerivAt K (K' s) s := fun s hs ↦ by
    have hTs : 0 < T - s := by linarith [hs.2]
    have hd : HasDerivAt K ((0 - 1) * (-α) * (T - s) ^ (-α - 1)) s :=
      ((hasDerivAt_const s T).fun_sub (hasDerivAt_id s)).rpow_const (p := -α) (Or.inl hTs.ne')
    rwa [show (0 - 1) * (-α) * (T - s) ^ (-α - 1) = K' s by dsimp only [K']; ring] at hd
  have hK_cont : ContinuousOn K (Icc a b) :=
    fun s hs ↦ (hK_deriv s hs).continuousAt.continuousWithinAt
  have hK'_cont : ContinuousOn K' (Icc a b) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun s hs ↦ Or.inl (by linarith [hs.2]))
  have hw_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt w (w' s) (Icc a b) s := fun s hs ↦ by
    have hd : HasDerivAt (fun u ↦ v a + (u - a) / (b - a) * (v b - v a))
        (0 + (1 - 0) / (b - a) * (v b - v a)) s :=
      (hasDerivAt_const s (v a)).fun_add
        ((((hasDerivAt_id s).fun_sub (hasDerivAt_const s a)).div_const (b - a)).mul_const
          (v b - v a))
    rw [show 0 + (1 - 0) / (b - a) * (v b - v a) = (v b - v a) / (b - a) by ring] at hd
    exact ((hv s (hsub hs)).mono hsub).fun_sub hd.hasDerivWithinAt
  have hw_cont : ContinuousOn w (Icc a b) := fun s hs ↦ (hw_deriv s hs).continuousWithinAt
  have hw'_cont : ContinuousOn w' (Icc a b) := (hg_cont.mono hsub).sub continuousOn_const
  have hibp : ∫ s in a..b, (K' s * w s + K s * w' s) = K b * w b - K a * w a :=
    integral_hasDerivWithinAt_of_subset hab.le Subset.rfl
      (fun s hs ↦ ((hK_deriv s hs).hasDerivWithinAt).fun_mul (hw_deriv s hs))
      ((hK'_cont.mul hw_cont).add (hK_cont.mul hw'_cont))
  have hint1 : IntervalIntegrable (fun s ↦ K' s * w s) volume a b :=
    (hK'_cont.mul hw_cont).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun s ↦ K s * w' s) volume a b :=
    (hK_cont.mul hw'_cont).intervalIntegrable_of_Icc hab.le
  have hwb : w b = 0 := by dsimp only [w]; rw [div_self hba_pos.ne', one_mul]; ring
  rw [show w a = 0 by simp [w], hwb, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint1 hint2] at hibp
  have hw_le := abs_linearInterp_error_le hab hsub hM₂_nn hv hg hg2_cont hg2_le
  have hK_int : ∫ s in a..b, K' s = K b - K a :=
    integral_hasDerivWithinAt_of_subset hab.le Subset.rfl
      (fun s hs ↦ (hK_deriv s hs).hasDerivWithinAt) hK'_cont
  change |∫ s in a..b, K s * w' s| ≤ M₂ / 8 * (b - a) ^ 2 * (K b - K a)
  rw [show ∫ s in a..b, K s * w' s = -∫ s in a..b, K' s * w s by linarith, abs_neg]
  refine (abs_integral_le_of_le_on_Icc (B := fun s ↦ (M₂ / 8 * (b - a) ^ 2) * K' s) hab.le
    (continuousOn_const.mul hK'_cont) fun s hs ↦ ?_).trans
    (by rw [intervalIntegral.integral_const_mul, hK_int])
  have hK'_nn : 0 ≤ K' s := mul_nonneg hα0.le (Real.rpow_nonneg (by linarith [hs.2]) _)
  rw [abs_mul, abs_of_nonneg hK'_nn, mul_comm]
  exact mul_le_mul_of_nonneg_right (hw_le s hs) hK'_nn

private lemma intervalIntegrable_sub_rpow_neg {α a b T : ℝ} (hα1 : α < 1) (hab : a ≤ b)
    (hbT : b ≤ T) : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-α)) volume a b := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (T - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ (-α)) volume a T := by
    simpa [sub_self] using (h0.comp_sub_left T).symm
  exact h1.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbT)]; exact Icc_subset_Icc_right hbT)

private lemma integral_sub_rpow_neg {α a b T : ℝ} (hα1 : α < 1) :
    ∫ s in a..b, (T - s) ^ (-α) = ((T - a) ^ (1 - α) - (T - b) ^ (1 - α)) / (1 - α) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ (-α)) T,
    integral_rpow (Or.inl (by linarith)), show -α + 1 = 1 - α by ring]

private lemma abs_last_subinterval_integral_le {S : Set ℝ} {v g g2 : ℝ → ℝ}
    {α M₂ a T : ℝ} (hα1 : α < 1) (haT : a < T) (hsub : Icc a T ⊆ S) (hM₂_nn : 0 ≤ M₂)
    (hv : ∀ x ∈ S, HasDerivWithinAt v (g x) S x) (hg : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x)
    (hg2_cont : ContinuousOn g2 S) (hg2_le : ∀ x ∈ S, |g2 x| ≤ M₂) :
    |∫ s in a..T, (T - s) ^ (-α) * (g s - (v T - v a) / (T - a))| ≤
      M₂ * (T - a) ^ (2 - α) / (1 - α) := by
  have hg_cont : ContinuousOn g S := fun x hx ↦ (hg x hx).continuousWithinAt
  have hTa_pos : 0 < T - a := sub_pos.mpr haT
  have hg_ord : ∀ {u s}, u ∈ Icc a T → s ∈ Icc a T → u ≤ s → |g s - g u| ≤ M₂ * (T - a) := by
    intro u s hu hs hus
    have hsub_us : Icc u s ⊆ S := (Icc_subset_Icc hu.1 hs.2).trans hsub
    rw [← integral_hasDerivWithinAt_of_subset hus hsub_us hg hg2_cont]
    exact (abs_integral_le_of_le_on_Icc hus continuousOn_const
      fun ξ hξ ↦ hg2_le ξ (hsub_us hξ)).trans
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; nlinarith [hu.1, hs.2])
  have hw'_le : ∀ s ∈ Icc a T, |g s - (v T - v a) / (T - a)| ≤ M₂ * (T - a) := by
    intro s hs
    have hdiff : g s - (v T - v a) / (T - a) = (∫ u in a..T, (g s - g u)) / (T - a) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hg_cont.mono hsub).intervalIntegrable_of_Icc haT.le),
        intervalIntegral.integral_const, smul_eq_mul,
        integral_hasDerivWithinAt_of_subset haT.le hsub hv hg_cont]
      field_simp [hTa_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hTa_pos, div_le_iff₀ hTa_pos]
    refine (abs_integral_le_of_le_on_Icc haT.le continuousOn_const fun u hu ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    rcases le_total u s with hus | hsu
    · exact hg_ord hu hs hus
    · rw [abs_sub_comm]; exact hg_ord hs hu hsu
  have hK_int := intervalIntegrable_sub_rpow_neg hα1 haT.le le_rfl
  rw [intervalIntegral.integral_of_le haT.le, ← Real.norm_eq_abs]
  calc ‖∫ s in Ioc a T, (T - s) ^ (-α) * (g s - (v T - v a) / (T - a))‖
      ≤ ∫ s in Ioc a T, (T - s) ^ (-α) * (M₂ * (T - a)) := by
        refine norm_integral_le_of_norm_le ((hK_int.mul_const (M₂ * (T - a))).1) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hTs _)]
        exact mul_le_mul_of_nonneg_left (hw'_le s (Ioc_subset_Icc_self hs))
          (Real.rpow_nonneg hTs _)
    _ = (∫ s in a..T, (T - s) ^ (-α)) * (M₂ * (T - a)) := by
        rw [← intervalIntegral.integral_of_le haT.le, intervalIntegral.integral_mul_const]
    _ = M₂ * (T - a) ^ (2 - α) / (1 - α) := by
        rw [integral_sub_rpow_neg hα1, sub_self, Real.zero_rpow (by linarith : 1 - α ≠ 0), sub_zero]
        have hrpow : (T - a) ^ (1 - α) * (T - a) = (T - a) ^ (2 - α) := by
          calc (T - a) ^ (1 - α) * (T - a) = (T - a) ^ (1 - α) * (T - a) ^ (1 : ℝ) := by
                rw [Real.rpow_one]
            _ = (T - a) ^ (2 - α) := by rw [← Real.rpow_add hTa_pos, show 1 - α + 1 = 2 - α by ring]
        rw [show (T - a) ^ (1 - α) / (1 - α) * (M₂ * (T - a)) =
          M₂ * ((T - a) ^ (1 - α) * (T - a)) / (1 - α) by ring, hrpow]

/-! ### Explicit Error Constant, Truncation Residual, and Sun–Wu $O(\tau^{2 - \alpha})$ Theorem -/

/-- Explicit Sun–Wu truncation error constant
$C_\alpha = \frac{1}{\Gamma(2 - \alpha)} + \frac{1}{8\,\Gamma(1 - \alpha)}$
for the Caputo L1 finite-difference scheme of order $\alpha \in (0, 1)$. -/
noncomputable def caputoL1ErrorConst (α : ℝ) : ℝ :=
  1 / Real.Gamma (2 - α) + 1 / (8 * Real.Gamma (1 - α))

/-- Definitional unfolding of `NumericalAnalysis.caputoL1ErrorConst`. -/
lemma caputoL1ErrorConst_def (α : ℝ) :
    caputoL1ErrorConst α = 1 / Real.Gamma (2 - α) + 1 / (8 * Real.Gamma (1 - α)) := rfl

/-- For $\alpha < 1$, the Sun–Wu error constant `caputoL1ErrorConst α` is strictly positive. -/
theorem caputoL1ErrorConst_pos {α : ℝ} (hα : α < 1) : 0 < caputoL1ErrorConst α := by
  rw [caputoL1ErrorConst_def]
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Pointwise truncation residual $R^n(v) = ({}^C D_{0^+}^\alpha v)(n \tau) - D_\tau^\alpha V^n$
comparing the exact Caputo fractional derivative at $t_n = n \tau$ against the L1 backward
difference approximation on the sampled grid values $V^k = v(k \tau)$. -/
noncomputable def caputoL1Residual (α τ : ℝ) (v : ℝ → ℝ) (n : ℕ) : ℝ :=
  MeasureTheory.caputoDeriv α 0 v ((n : ℝ) * τ) - caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) n

/-- Definitional unfolding of `NumericalAnalysis.caputoL1Residual`. -/
lemma caputoL1Residual_def (α τ : ℝ) (v : ℝ → ℝ) (n : ℕ) :
    caputoL1Residual α τ v n = MeasureTheory.caputoDeriv α 0 v ((n : ℝ) * τ) -
      caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) n := rfl

/-- Exact decomposition of the Caputo fractional derivative at $t_n = n \tau$ into the L1
backward difference operator plus `caputoL1Residual`. -/
theorem caputoDeriv_eq_caputoL1Diff_add_residual (α τ : ℝ) (v : ℝ → ℝ) (n : ℕ) :
    MeasureTheory.caputoDeriv α 0 v ((n : ℝ) * τ) =
      caputoL1Diff α τ (fun k ↦ v ((k : ℝ) * τ)) n + caputoL1Residual α τ v n := by
  rw [caputoL1Residual_def]; ring

/-- The L1 truncation residual vanishes identically on constant functions. -/
@[simp] theorem caputoL1Residual_const (α τ c : ℝ) (n : ℕ) :
    caputoL1Residual α τ (fun _ ↦ c) n = 0 := by simp [caputoL1Residual_def]

/-- For $\alpha < 1$ and $\tau > 0$, the L1 truncation residual vanishes on every affine
function $t \mapsto c + m t$. -/
theorem caputoL1Residual_linear {α τ : ℝ} (hα : α < 1) (hτ : 0 < τ) (c m : ℝ) (n : ℕ) :
    caputoL1Residual α τ (fun t ↦ c + m * t) n = 0 := by
  rw [caputoL1Residual_def, caputoL1Diff_linear hα hτ, sub_self]

private lemma caputoL1Residual_eq_sum_integral {α τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv_diff : DifferentiableOn ℝ v (Icc 0 ((n : ℝ) * τ)))
    (hg_cont : ContinuousOn (derivWithin v (Icc 0 ((n : ℝ) * τ))) (Icc 0 ((n : ℝ) * τ))) :
    caputoL1Residual α τ v n =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n,
          ∫ s in ((k : ℝ) * τ)..(((k + 1 : ℕ) : ℝ) * τ),
            ((n : ℝ) * τ - s) ^ (-α) *
              (derivWithin v (Icc 0 ((n : ℝ) * τ)) s -
                (v (((k + 1 : ℕ) : ℝ) * τ) - v ((k : ℝ) * τ)) / τ) := by
  let T : ℝ := (n : ℝ) * τ
  let g : ℝ → ℝ := derivWithin v (Icc 0 T)
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ
  have hT : 0 < T := mul_pos (by exact_mod_cast hn) hτ
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_eq : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [← Real.Gamma_add_one (by linarith : 1 - α ≠ 0), show 1 - α + 1 = 2 - α by ring]
  have htk_le : ∀ k, t k ≤ t (k + 1) := fun k ↦ by dsimp only [t]; push_cast; linarith
  have htk_T : ∀ k ≤ n, t k ≤ T := fun k hk ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hτ.le
  have hcaputo_sum : MeasureTheory.caputoDeriv α 0 v T =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n, ∫ s in t k..t (k + 1), (T - s) ^ (-α) * g s := by
    rw [MeasureTheory.caputoDeriv_def,
      MeasureTheory.riemannLiouvilleIntegral_congr (g := g) fun s hs ↦
        (((hv_diff s (Ioo_subset_Icc_self hs)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)).deriv,
      MeasureTheory.riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le]
    have hpull : (∫ s in (0 : ℝ)..T, ((T - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) • g s) =
        (1 / Real.Gamma (1 - α)) * ∫ s in (0 : ℝ)..T, (T - s) ^ (-α) * g s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [smul_eq_mul, show 1 - α - 1 = -α by ring]; ring
    rw [hpull, show (0 : ℝ) = t 0 by simp [t], show T = t n from rfl]
    congr 1; symm
    refine intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ ?_
    refine (intervalIntegrable_sub_rpow_neg hα1 (htk_le k) (htk_T (k + 1) hk)).mul_continuousOn ?_
    rw [uIcc_of_le (htk_le k)]
    exact hg_cont.mono (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) hτ.le) (htk_T (k + 1) hk))
  have hl1_sum : caputoL1Diff α τ (fun k ↦ v (t k)) n =
      (1 / Real.Gamma (1 - α)) *
        ∑ k ∈ Finset.range n,
          ∫ s in t k..t (k + 1), (T - s) ^ (-α) * ((v (t (k + 1)) - v (t k)) / τ) := by
    rw [caputoL1Diff_eq_sum_range, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    let j : ℕ := n - 1 - k
    have hj1 : T - t k = ((j + 1 : ℕ) : ℝ) * τ := by
      dsimp only [T, t]; rw [show j + 1 = n - k by omega, Nat.cast_sub hk_lt.le]; ring
    have hj0 : T - t (k + 1) = (j : ℝ) * τ := by
      dsimp only [T, t]
      rw [show j = n - (k + 1) by omega, Nat.cast_sub hk_lt, Nat.cast_add, Nat.cast_one]; ring
    rw [intervalIntegral.integral_mul_const, integral_sub_rpow_neg hα1, hj1, hj0,
      Real.mul_rpow (Nat.cast_nonneg (j + 1)) hτ.le, Real.mul_rpow (Nat.cast_nonneg j) hτ.le]
    change (τ ^ α)⁻¹ * (caputoL1Weight α j * (v (t (k + 1)) - v (t k))) = _
    rw [caputoL1Weight_eq_sub hα1 j, ← hG2_eq]
    have hτ_pow : τ ^ (1 - α) * τ ^ α = τ := by
      rw [← Real.rpow_add hτ, show 1 - α + α = 1 by ring, Real.rpow_one]
    have hτ_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    field_simp [hG1.ne', (by linarith : 1 - α ≠ 0), hτ_pos.ne', hτ.ne']
    calc (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) * (v (t (k + 1)) - v (t k)) * τ
        = (((j + 1 : ℕ) : ℝ) ^ (1 - α) - (j : ℝ) ^ (1 - α)) * (v (t (k + 1)) - v (t k)) *
            (τ ^ (1 - α) * τ ^ α) := by rw [hτ_pow]
      _ = _ := by ring
  rw [caputoL1Residual_def]
  change MeasureTheory.caputoDeriv α 0 v T - caputoL1Diff α τ (fun k ↦ v (t k)) n = _
  rw [hcaputo_sum, hl1_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : k + 1 ≤ n := Finset.mem_range.mp hk
  have hK_k := intervalIntegrable_sub_rpow_neg hα1 (htk_le k) (htk_T (k + 1) hk1)
  have hint_g : IntervalIntegrable (fun s ↦ (T - s) ^ (-α) * g s) volume (t k) (t (k + 1)) := by
    refine hK_k.mul_continuousOn ?_
    rw [uIcc_of_le (htk_le k)]
    exact hg_cont.mono (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) hτ.le) (htk_T (k + 1) hk1))
  rw [← intervalIntegral.integral_sub hint_g (hK_k.mul_const _)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- **Sun–Wu L1 truncation error theorem** (with explicit second-derivative bound on $[0, n\tau]$):
for $0 < \alpha < 1$, $\tau > 0$, $n \ge 1$, $v \in C^2([0, n\tau])$, and any upper bound
$M_2$ on $|v''|$ within $[0, n\tau]$,
$|R^n(v)| \le \bigl(\frac{1}{\Gamma(2 - \alpha)} + \frac{1}{8\,\Gamma(1 - \alpha)}\bigr)
M_2 \tau^{2 - \alpha}$. -/
theorem abs_caputoL1Residual_le_of_iteratedDerivWithin_bound {α τ M₂ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv : ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ)))
    (hM₂ : ∀ t ∈ Icc 0 ((n : ℝ) * τ),
      |iteratedDerivWithin 2 v (Icc 0 ((n : ℝ) * τ)) t| ≤ M₂) :
    |caputoL1Residual α τ v n| ≤ caputoL1ErrorConst α * M₂ * τ ^ (2 - α) := by
  let T : ℝ := (n : ℝ) * τ
  let S : Set ℝ := Icc 0 T
  let g : ℝ → ℝ := derivWithin v S
  let g2 : ℝ → ℝ := iteratedDerivWithin 2 v S
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * τ
  have hT : 0 < T := mul_pos (by exact_mod_cast hn) hτ
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hT
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT.le⟩)
  have hv_diff : DifferentiableOn ℝ v S := hv.differentiableOn (by norm_num)
  have hg_diff : DifferentiableOn ℝ g S := by
    dsimp only [g]; rw [← iteratedDerivWithin_one]
    exact hv.differentiableOn_iteratedDerivWithin (by norm_cast) hUD
  have hv_has : ∀ x ∈ S, HasDerivWithinAt v (g x) S x := fun x hx ↦ (hv_diff x hx).hasDerivWithinAt
  have hg_has : ∀ x ∈ S, HasDerivWithinAt g (g2 x) S x := fun x hx ↦ by
    dsimp only [g2]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hg_diff x hx).hasDerivWithinAt
  have hg2_cont : ContinuousOn g2 S := hv.continuousOn_iteratedDerivWithin le_rfl hUD
  have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hG2_eq : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [← Real.Gamma_add_one (by linarith : 1 - α ≠ 0), show 1 - α + 1 = 2 - α by ring]
  have htk_sub : ∀ k, t (k + 1) - t k = τ := fun k ↦ by dsimp only [t]; push_cast; ring
  have hres := caputoL1Residual_eq_sum_integral hα1 hτ hn hv_diff hg_diff.continuousOn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hres]
  change |1 / Real.Gamma (1 - α) *
      ∑ k ∈ Finset.range (m + 1),
        ∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)| ≤ _
  rw [Finset.sum_range_succ, abs_mul, abs_of_pos (div_pos one_pos hG1)]
  have hhist_le : |∑ k ∈ Finset.range m,
      ∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)| ≤
      M₂ / 8 * τ ^ (2 - α) := by
    have hterm_le : ∀ k ∈ Finset.range m,
        |∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)| ≤
          M₂ / 8 * τ ^ 2 * ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) := by
      intro k hk
      have hk_lt : t k < t (k + 1) := by linarith [htk_sub k]
      have hkt_T : t (k + 1) < T :=
        mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le (Finset.mem_range.mp hk)) hτ
      have hsub_k : Icc (t k) (t (k + 1)) ⊆ S :=
        Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg k) hτ.le) hkt_T.le
      simpa [htk_sub k] using abs_history_subinterval_integral_le hα0 hk_lt hkt_T hsub_k hM₂_nn
        hv_has hg_has hg2_cont hM₂
    have htele : ∑ k ∈ Finset.range m, ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) =
        τ ^ (-α) - T ^ (-α) := by
      rw [Finset.sum_range_sub (fun k ↦ (T - t k) ^ (-α)) m,
        show T - t m = τ by dsimp only [T, t]; push_cast; ring, show T - t 0 = T by simp [t] ]
    have hT_rpow_pos : 0 < T ^ (-α) := Real.rpow_pos_of_pos hT (-α)
    have hτ_combine : τ ^ 2 * τ ^ (-α) = τ ^ (2 - α) := by
      rw [← Real.rpow_two τ, ← Real.rpow_add hτ, show 2 + -α = 2 - α by ring]
    calc |∑ k ∈ Finset.range m,
            ∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)|
        ≤ ∑ k ∈ Finset.range m,
            M₂ / 8 * τ ^ 2 * ((T - t (k + 1)) ^ (-α) - (T - t k) ^ (-α)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      _ = M₂ / 8 * τ ^ 2 * (τ ^ (-α) - T ^ (-α)) := by rw [← Finset.mul_sum, htele]
      _ ≤ M₂ / 8 * τ ^ 2 * τ ^ (-α) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M₂ / 8 * τ ^ (2 - α) := by rw [mul_assoc, hτ_combine]
  have hlast_le : |∫ s in t m..t (m + 1),
      (T - s) ^ (-α) * (g s - (v (t (m + 1)) - v (t m)) / τ)| ≤
      M₂ * τ ^ (2 - α) / (1 - α) := by
    have hTm : T - t m = τ := by dsimp only [T, t]; push_cast; ring
    have hsub_m : Icc (t m) T ⊆ S := Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg m) hτ.le) le_rfl
    simpa [show t (m + 1) = T from rfl, hTm] using
      abs_last_subinterval_integral_le hα1 (by linarith) hsub_m hM₂_nn hv_has hg_has hg2_cont hM₂
  calc 1 / Real.Gamma (1 - α) *
        |(∑ k ∈ Finset.range m,
            ∫ s in t k..t (k + 1), (T - s) ^ (-α) * (g s - (v (t (k + 1)) - v (t k)) / τ)) +
          ∫ s in t m..t (m + 1), (T - s) ^ (-α) * (g s - (v (t (m + 1)) - v (t m)) / τ)|
      ≤ 1 / Real.Gamma (1 - α) * (M₂ / 8 * τ ^ (2 - α) + M₂ * τ ^ (2 - α) / (1 - α)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhist_le hlast_le))
          (by positivity)
    _ = caputoL1ErrorConst α * M₂ * τ ^ (2 - α) := by
        rw [caputoL1ErrorConst_def, ← hG2_eq]; field_simp [hG1.ne', (by linarith : 1 - α ≠ 0)]; ring

/-- **Sun–Wu L1 truncation error theorem** (supremum form on $C^2([0, n\tau])$):
for $0 < \alpha < 1$, $\tau > 0$, $n \ge 1$, and $v \in C^2([0, n\tau])$,
$|R^n(v)| \le C_\alpha \bigl(\sup_{t \in [0, n\tau]} |v''(t)|\bigr) \tau^{2 - \alpha}$. -/
theorem abs_caputoL1Residual_le_sSup {α τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv : ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ))) :
    |caputoL1Residual α τ v n| ≤ caputoL1ErrorConst α *
        sSup ((fun t ↦ |iteratedDerivWithin 2 v (Icc 0 ((n : ℝ) * τ)) t|) ''
          Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α) := by
  have hT : 0 < (n : ℝ) * τ := mul_pos (by exact_mod_cast hn) hτ
  have hcont := (hv.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)).abs
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  exact abs_caputoL1Residual_le_of_iteratedDerivWithin_bound hα0 hα1 hτ hn hv fun t ht ↦
    le_csSup hbdd (mem_image_of_mem _ ht)

/-- **Sun–Wu L1 truncation error theorem** for globally $C^2$ functions with an explicit bound on
`iteratedDeriv 2 v` over $[0, n\tau]$. -/
theorem abs_caputoL1Residual_le_of_iteratedDeriv_bound {α τ M₂ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n)
    (hv : ContDiff ℝ 2 v) (hM₂ : ∀ t ∈ Icc 0 ((n : ℝ) * τ), |iteratedDeriv 2 v t| ≤ M₂) :
    |caputoL1Residual α τ v n| ≤ caputoL1ErrorConst α * M₂ * τ ^ (2 - α) := by
  have hT : 0 < (n : ℝ) * τ := mul_pos (by exact_mod_cast hn) hτ
  refine abs_caputoL1Residual_le_of_iteratedDerivWithin_bound hα0 hα1 hτ hn hv.contDiffOn
    fun t ht ↦ ?_
  simpa only [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hv.contDiffAt ht] using
    hM₂ t ht

/-- **Sun–Wu L1 truncation error theorem** for globally $C^2$ functions in supremum form:
$|R^n(v)| \le C_\alpha \bigl(\sup_{t \in [0, n\tau]} |v''(t)|\bigr) \tau^{2 - \alpha}$. -/
theorem abs_caputoL1Residual_le {α τ : ℝ} {v : ℝ → ℝ} {n : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hτ : 0 < τ) (hn : 1 ≤ n) (hv : ContDiff ℝ 2 v) :
    |caputoL1Residual α τ v n| ≤ caputoL1ErrorConst α *
        sSup ((fun t ↦ |iteratedDeriv 2 v t|) '' Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α) := by
  have hbdd : BddAbove ((fun t ↦ |iteratedDeriv 2 v t|) '' Icc 0 ((n : ℝ) * τ)) :=
    (isCompact_Icc.image ((hv.continuous_iteratedDeriv 2 le_rfl).abs)).bddAbove
  exact abs_caputoL1Residual_le_of_iteratedDeriv_bound hα0 hα1 hτ hn hv fun t ht ↦
    le_csSup hbdd (mem_image_of_mem _ ht)

/-- Uniform existential formulation of the Sun–Wu $O(\tau^{2 - \alpha})$ truncation bound: for
every $\alpha \in (0, 1)$, there exists a strictly positive constant $C > 0$ depending only on
$\alpha$ such that $|R^n(v)| \le C (\sup_{t \in [0, n\tau]} |v''(t)|) \tau^{2 - \alpha}$ for all
$\tau > 0$, $n \ge 1$, and $v \in C^2([0, n\tau])$. -/
theorem exists_caputoL1ErrorConst {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (τ : ℝ), 0 < τ → ∀ (n : ℕ), 1 ≤ n → ∀ (v : ℝ → ℝ),
      ContDiffOn ℝ 2 v (Icc 0 ((n : ℝ) * τ)) → |caputoL1Residual α τ v n| ≤
        C * sSup ((fun t ↦ |iteratedDerivWithin 2 v (Icc 0 ((n : ℝ) * τ)) t|) ''
          Icc 0 ((n : ℝ) * τ)) * τ ^ (2 - α) :=
  ⟨caputoL1ErrorConst α, caputoL1ErrorConst_pos hα1,
    fun _ hτ _ hn _ hv ↦ abs_caputoL1Residual_le_sSup hα0 hα1 hτ hn hv⟩

/-! ### Exact Quadratic Residual and Exponent Sharpness Witness -/

/-- Exact first-step L1 residual on $v(t) = t^2$: for $\alpha < 1$ and $\tau > 0$,
$R^1(t \mapsto t^2) = \frac{\alpha}{(2 - \alpha)\,\Gamma(2 - \alpha)} \tau^{2 - \alpha}$,
demonstrating that the $O(\tau^{2 - \alpha})$ convergence rate is sharp on smooth functions. -/
theorem caputoL1Residual_sq_one {α τ : ℝ} (hα : α < 1) (hτ : 0 < τ) :
    caputoL1Residual α τ (fun t ↦ t ^ 2) 1 =
      α / ((2 - α) * Real.Gamma (2 - α)) * τ ^ (2 - α) := by
  rw [caputoL1Residual_def, Nat.cast_one, one_mul]
  have hcap : MeasureTheory.caputoDeriv α 0 (fun t : ℝ ↦ t ^ 2) τ =
      Real.Gamma 3 / Real.Gamma (3 - α) * τ ^ (2 - α) := by
    rw [show (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ (t - 0) ^ (2 : ℝ) from
      funext fun t ↦ by rw [sub_zero, Real.rpow_two],
      MeasureTheory.caputoDeriv_sub_rpow hα (by norm_num) hτ]; norm_num
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = 1 + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
  have hG3α : Real.Gamma (3 - α) = (2 - α) * Real.Gamma (2 - α) := by
    rw [show 3 - α = (2 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hl1 : caputoL1Diff α τ (fun k ↦ ((k : ℝ) * τ) ^ 2) 1 =
      1 / Real.Gamma (2 - α) * τ ^ (2 - α) := by
    rw [caputoL1Diff_eq_sum_range, Finset.sum_range_one, Nat.sub_self, Nat.zero_add,
      Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sq 0, mul_zero, sub_zero,
      caputoL1Weight_zero, mul_div_assoc, ← Real.rpow_two τ, ← Real.rpow_sub hτ]
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  rw [hcap, hG3, hG3α, hl1]; field_simp [hG2.ne', (by linarith : 2 - α ≠ 0)]; ring

/-- Non-vanishing strict positivity witness: at $\alpha = 1 / 2$, $\tau = 1$, and $n = 1$,
`caputoL1Residual (1 / 2) 1 (fun t ↦ t ^ 2) 1 > 0`. -/
theorem caputoL1Residual_sq_pos : 0 < caputoL1Residual (1 / 2) 1 (fun t ↦ t ^ 2) 1 := by
  rw [caputoL1Residual_sq_one (by norm_num) one_pos]
  have hG : 0 < Real.Gamma (2 - 1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  positivity

end NumericalAnalysis
