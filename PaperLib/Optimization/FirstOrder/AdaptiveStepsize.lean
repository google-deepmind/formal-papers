module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Adaptive Stepsize Sums, Epoch Reindexing, and Power-Law Recurrences

Deterministic scalar inequalities and discrete summation identities underlying adaptive
(AdaGrad-Norm) first-order optimization, periodic variance-reduced epoch analyses, and
diminishing power-law error recurrences:

1. **AdaGrad-Norm cumulative sum bounds**: square-root and logarithmic/fractional-power upper
   bounds on $\sum a_i / \sqrt{c + S_i}$ and $\sum a_i / (c + S_i)$ where
   $S_i = \sum_{j \le i} a_j$, together with the inverse-stepsize telescoping lower bound
   $2(\eta_T^{-1} - \eta_0^{-1}) \le \sum_{t=0}^{T-1} \eta_t d_t$.
2. **Nondecreasing-weight Abel summation**: upper bounds for
   $\sum_{t} A_t (B_t - B_{t+1})$ when $A$ is nonnegative and nondecreasing and $B$ is nonnegative.
3. **Periodic epoch double-sum reindexing**: weighted (with bounded step growth) and unweighted
   interchange bounds for double sums over periodic epochs of length $q \ge 1$.
4. **Diminishing power-law error recurrences, harmonic-logarithmic sum, and quadratic-root
   decoupling**: one-step inequalities for $E_{t+1} \le (1 - \tau_{t+1}) E_t + A_{t+1}$ with
   $\tau_t = t^{-p}$ ($0 < p \le 1$), the harmonic sum bound
   $\sum_{t=1}^{T} 1 / (t + 1) \le \log (T + 1)$, and the self-referential bound
   $x \le w_1 + w_2 \sqrt{x} \implies x \le 2 w_1 + w_2^2$.
5. **Nontrivial positive and sharpness witnesses**: concrete numerical witnesses demonstrating
   non-vacuity and sharpness of the positivity and monotonicity hypotheses.

## Main declarations

- **AdaGrad-Norm cumulative sum bounds**:
  `Optimization.sum_div_sqrt_add_partialSum_le_sub`,
  `Optimization.sum_div_sqrt_add_partialSum_le`,
  `Optimization.sum_range_div_sqrt_add_partialSum_le_sub`,
  `Optimization.sum_range_div_sqrt_add_partialSum_le`,
  `Optimization.sum_div_add_partialSum_le_log`,
  `Optimization.sum_range_div_add_partialSum_le_log`,
  `Optimization.log_one_add_div_le_rpow_sub_rpow`,
  `Optimization.log_one_add_div_le_rpow_sub_one`,
  `Optimization.sum_div_add_partialSum_le_rpow`,
  `Optimization.sum_range_div_add_partialSum_le_rpow`,
  `Optimization.two_mul_sub_le_div_mul_sq_sub_sq`,
  `Optimization.two_mul_inv_sub_inv_le_step_mul_sq`,
  `Optimization.two_mul_sub_le_sum_adaGrad_weighted`.
- **Nondecreasing-weight Abel summation**:
  `Optimization.sum_mul_sub_le_mul_of_bdd`,
  `Optimization.sum_range_mul_sub_le_mul_of_bdd`,
  `Optimization.sum_mul_sub_le_mul_sup`,
  `Optimization.sum_range_mul_sub_le_mul_sup`.
- **Periodic epoch double-sum reindexing**:
  `Optimization.epochStart`,
  `Optimization.epochStart_def`,
  `Optimization.epochStart_le`,
  `Optimization.lt_epochStart_add`,
  `Optimization.epochStart_eq_self_of_dvd`,
  `Optimization.epochStart_eq_of_mem_epoch`,
  `Optimization.sum_epoch_weighted_double_le`,
  `Optimization.sum_range_epoch_weighted_double_le`,
  `Optimization.sum_epoch_double_le`,
  `Optimization.sum_range_epoch_double_le`.
- **Diminishing power-law recurrences, harmonic bound, and quadratic-root bound**:
  `Optimization.powerDecay_linear_recurrence_bound`,
  `Optimization.powerDecay_sqrt_recurrence_bound`,
  `Optimization.sum_inv_succ_le_log`,
  `Optimization.sum_range_inv_add_two_le_log`,
  `Optimization.sqrt_sub_quad_bound`.
- **Nontrivial positive and sharpness witnesses**:
  `Optimization.adaGrad_sum_witness`,
  `Optimization.not_sum_mul_sub_le_mul_sup_without_monotone`,
  `Optimization.not_sum_div_sqrt_add_partialSum_le_sub_of_nonpos`,
  `Optimization.epoch_double_sum_sharp_witness`.

## References

* Zehao Dou, Yuanzhi Li, *On the One-sided Convergence of Adam-type Algorithms in Non-convex
  Non-concave Min-max Optimization*, arXiv:2109.14213 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Optimization

/-! ### AdaGrad-Norm cumulative sum bounds -/

private lemma div_sqrt_le_two_mul_sqrt_sub {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (huv : u ≤ v) :
    (v - u) / Real.sqrt v ≤ 2 * (Real.sqrt v - Real.sqrt u) := by
  have hsqrt_v_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsqrt_u_le : Real.sqrt u ≤ Real.sqrt v := Real.sqrt_le_sqrt huv
  rw [div_le_iff₀ hsqrt_v_pos]
  have hdiff : v - u = (Real.sqrt v - Real.sqrt u) * (Real.sqrt v + Real.sqrt u) := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv.le]
  have hsub_nonneg : 0 ≤ Real.sqrt v - Real.sqrt u := sub_nonneg.mpr hsqrt_u_le
  nlinarith

/-- Tight AdaGrad-Norm square-root cumulative sum bound over `Finset.range T`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range T, a i / √(c + ∑ j ∈ Finset.range (i + 1), a j) ≤
2 * (√(c + ∑ j ∈ Finset.range T, a j) - √c)`. -/
theorem sum_range_div_sqrt_add_partialSum_le_sub {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ i ∈ Finset.range T, a i / Real.sqrt (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * (Real.sqrt (c + ∑ j ∈ Finset.range T, a j) - Real.sqrt c) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    set S_k : ℝ := ∑ j ∈ Finset.range k, a j
    have hSk : 0 ≤ S_k := Finset.sum_nonneg fun j _ ↦ ha j
    have hS_succ : ∑ j ∈ Finset.range (k + 1), a j = S_k + a k := Finset.sum_range_succ a k
    rw [hS_succ]
    have hstep :
        a k / Real.sqrt (c + (S_k + a k)) ≤
          2 * (Real.sqrt (c + (S_k + a k)) - Real.sqrt (c + S_k)) := by
      have h := div_sqrt_le_two_mul_sqrt_sub (u := c + S_k) (v := c + (S_k + a k))
        (by linarith) (by linarith [ha k]) (by linarith [ha k])
      have hsub : c + (S_k + a k) - (c + S_k) = a k := by ring
      rwa [hsub] at h
    linarith

/-- AdaGrad-Norm square-root cumulative sum bound over `Finset.range T`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range T, a i / √(c + ∑ j ∈ Finset.range (i + 1), a j) ≤
2 * √(c + ∑ j ∈ Finset.range T, a j)`. -/
theorem sum_range_div_sqrt_add_partialSum_le {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ i ∈ Finset.range T, a i / Real.sqrt (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * Real.sqrt (c + ∑ j ∈ Finset.range T, a j) := by
  have h := sum_range_div_sqrt_add_partialSum_le_sub hc ha T
  have hsqrt : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c
  linarith

/-- Tight AdaGrad-Norm square-root cumulative sum bound over `0..t`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range (t + 1), a i / √(c + ∑ j ∈ Finset.range (i + 1), a j) ≤
2 * (√(c + ∑ j ∈ Finset.range (t + 1), a j) - √c)`. -/
theorem sum_div_sqrt_add_partialSum_le_sub {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), a i / Real.sqrt (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * (Real.sqrt (c + ∑ j ∈ Finset.range (t + 1), a j) - Real.sqrt c) :=
  sum_range_div_sqrt_add_partialSum_le_sub hc ha (t + 1)

/-- AdaGrad-Norm square-root cumulative sum bound over `0..t`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range (t + 1), a i / √(c + ∑ j ∈ Finset.range (i + 1), a j) ≤
2 * √(c + ∑ j ∈ Finset.range (t + 1), a j)`. -/
theorem sum_div_sqrt_add_partialSum_le {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), a i / Real.sqrt (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      2 * Real.sqrt (c + ∑ j ∈ Finset.range (t + 1), a j) :=
  sum_range_div_sqrt_add_partialSum_le hc ha (t + 1)

private lemma div_le_log_div {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / v ≤ Real.log v - Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  have h1 : 1 - u / v = (v - u) / v := by
    field_simp [hv.ne']
  linarith

/-- Logarithmic AdaGrad-Norm cumulative sum bound over `Finset.range T`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range T, a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
Real.log (1 + (∑ j ∈ Finset.range T, a j) / c)`. -/
theorem sum_range_div_add_partialSum_le_log {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ i ∈ Finset.range T, a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      Real.log (1 + (∑ j ∈ Finset.range T, a j) / c) := by
  have hmain :
      ∑ i ∈ Finset.range T, a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
        Real.log (c + ∑ j ∈ Finset.range T, a j) - Real.log c := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      set S_k : ℝ := ∑ j ∈ Finset.range k, a j
      have hSk : 0 ≤ S_k := Finset.sum_nonneg fun j _ ↦ ha j
      have hS_succ : ∑ j ∈ Finset.range (k + 1), a j = S_k + a k := Finset.sum_range_succ a k
      rw [hS_succ]
      have hstep :
          a k / (c + (S_k + a k)) ≤ Real.log (c + (S_k + a k)) - Real.log (c + S_k) := by
        have h := div_le_log_div (u := c + S_k) (v := c + (S_k + a k))
          (by linarith) (by linarith [ha k])
        have hsub : c + (S_k + a k) - (c + S_k) = a k := by ring
        rwa [hsub] at h
      linarith
  have hS_nonneg : 0 ≤ ∑ j ∈ Finset.range T, a j := Finset.sum_nonneg fun j _ ↦ ha j
  have hlog :
      Real.log (c + ∑ j ∈ Finset.range T, a j) - Real.log c =
        Real.log (1 + (∑ j ∈ Finset.range T, a j) / c) := by
    rw [← Real.log_div (by linarith) hc.ne']
    congr 1
    field_simp [hc.ne']
  rwa [hlog] at hmain

/-- Logarithmic AdaGrad-Norm cumulative sum bound over `0..t`:
for `c > 0` and any nonnegative sequence `a : ℕ → ℝ`,
`∑ i ∈ Finset.range (t + 1), a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
Real.log (1 + (∑ j ∈ Finset.range (t + 1), a j) / c)`. -/
theorem sum_div_add_partialSum_le_log {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      Real.log (1 + (∑ j ∈ Finset.range (t + 1), a j) / c) :=
  sum_range_div_add_partialSum_le_log hc ha (t + 1)

/-- Sharp fractional-power upper bound for the logarithm: for `c > 0`, `s ≥ 0`, and `p > 0`,
`Real.log (1 + s / c) ≤ ((c + s) ^ p - c ^ p) / (p * c ^ p)`. -/
theorem log_one_add_div_le_rpow_sub_rpow {c s p : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hp : 0 < p) :
    Real.log (1 + s / c) ≤ ((c + s) ^ p - c ^ p) / (p * c ^ p) := by
  have hx_pos : 0 < (c + s) / c := div_pos (by linarith) hc
  have hx_eq : 1 + s / c = (c + s) / c := by field_simp [hc.ne']
  rw [hx_eq]
  have hlog : Real.log (((c + s) / c) ^ p) ≤ ((c + s) / c) ^ p - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos p)
  rw [Real.log_rpow hx_pos] at hlog
  have hdiv : Real.log ((c + s) / c) ≤ (((c + s) / c) ^ p - 1) / p := by
    rw [le_div_iff₀ hp]
    linarith
  have hrpow : ((c + s) / c) ^ p = (c + s) ^ p / c ^ p :=
    Real.div_rpow (by linarith) hc.le p
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hrhs : (((c + s) / c) ^ p - 1) / p = ((c + s) ^ p - c ^ p) / (p * c ^ p) := by
    rw [hrpow]
    field_simp [hp.ne', hcp_pos.ne']
  rwa [hrhs] at hdiv

/-- Fractional-power upper bound for the logarithm when `0 < p ≤ 1`:
for `c > 0`, `s ≥ 0`, and `p ∈ (0, 1]`,
`Real.log (1 + s / c) ≤ (c + s) ^ p / (p * c ^ p) - 1`. -/
theorem log_one_add_div_le_rpow_sub_one {c s p : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Real.log (1 + s / c) ≤ (c + s) ^ p / (p * c ^ p) - 1 := by
  have h := log_one_add_div_le_rpow_sub_rpow hc hs hp0
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  have hsplit : ((c + s) ^ p - c ^ p) / (p * c ^ p) = (c + s) ^ p / (p * c ^ p) - 1 / p := by
    field_simp [hp0.ne', hcp_pos.ne']
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  linarith

/-- Fractional-power AdaGrad-Norm cumulative sum bound over `Finset.range T`:
for `c > 0`, `a i ≥ 0`, and `p ∈ (0, 1]`,
`∑ i ∈ Finset.range T, a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
(c + ∑ j ∈ Finset.range T, a j) ^ p / (p * c ^ p) - 1`. -/
theorem sum_range_div_add_partialSum_le_rpow {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ i ∈ Finset.range T, a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      (c + ∑ j ∈ Finset.range T, a j) ^ p / (p * c ^ p) - 1 :=
  (sum_range_div_add_partialSum_le_log hc ha T).trans <|
    log_one_add_div_le_rpow_sub_one hc (Finset.sum_nonneg fun j _ ↦ ha j) hp0 hp1

/-- Fractional-power AdaGrad-Norm cumulative sum bound over `0..t`:
for `c > 0`, `a i ≥ 0`, and `p ∈ (0, 1]`,
`∑ i ∈ Finset.range (t + 1), a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
(c + ∑ j ∈ Finset.range (t + 1), a j) ^ p / (p * c ^ p) - 1`. -/
theorem sum_div_add_partialSum_le_rpow {c p : ℝ} (hc : 0 < c) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), a i / (c + ∑ j ∈ Finset.range (i + 1), a j) ≤
      (c + ∑ j ∈ Finset.range (t + 1), a j) ^ p / (p * c ^ p) - 1 :=
  sum_range_div_add_partialSum_le_rpow hc hp0 hp1 ha (t + 1)

/-- Elementary difference-of-squares inequality: for `0 < u ≤ v`,
`2 * (v - u) ≤ (v ^ 2 - u ^ 2) / u`. -/
theorem two_mul_sub_le_div_mul_sq_sub_sq {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    2 * (v - u) ≤ (v ^ 2 - u ^ 2) / u := by
  rw [le_div_iff₀ hu]
  nlinarith

/-- One-step inverse-stepsize bound for AdaGrad-Norm updates: for `η > 0` and `q ≥ 0`, setting
`η' = 1 / √(1 / η ^ 2 + q)`, we have `2 * (1 / η' - 1 / η) ≤ η * q`. -/
theorem two_mul_inv_sub_inv_le_step_mul_sq {η q : ℝ} (hη : 0 < η) (hq : 0 ≤ q) :
    2 * (1 / (1 / Real.sqrt (1 / η ^ 2 + q)) - 1 / η) ≤ η * q := by
  have hu_pos : 0 < 1 / η := div_pos one_pos hη
  have hv_sq : (1 / η) ^ 2 ≤ 1 / η ^ 2 + q := by
    have : (1 / η) ^ 2 = 1 / η ^ 2 := by ring
    linarith
  have hv_le : 1 / η ≤ Real.sqrt (1 / η ^ 2 + q) := by
    calc 1 / η = Real.sqrt ((1 / η) ^ 2) := (Real.sqrt_sq hu_pos.le).symm
      _ ≤ Real.sqrt (1 / η ^ 2 + q) := Real.sqrt_le_sqrt hv_sq
  have hbase := two_mul_sub_le_div_mul_sq_sub_sq hu_pos hv_le
  have hsq : (Real.sqrt (1 / η ^ 2 + q)) ^ 2 = 1 / η ^ 2 + q :=
    Real.sq_sqrt (by positivity)
  have hsimp :
      ((Real.sqrt (1 / η ^ 2 + q)) ^ 2 - (1 / η) ^ 2) / (1 / η) = η * q := by
    rw [hsq]
    field_simp [hη.ne']
    ring
  rw [one_div_one_div]
  rwa [hsimp] at hbase

/-- Telescoping inverse-stepsize lower bound for AdaGrad-Norm updates: if `η : ℕ → ℝ` is
positive, `d : ℕ → ℝ` is nonnegative, and `1 / η (t + 1) ^ 2 = 1 / η t ^ 2 + d t` for all
`t < T`, then `2 * (1 / η T - 1 / η 0) ≤ ∑ t ∈ Finset.range T, η t * d t`. -/
theorem two_mul_sub_le_sum_adaGrad_weighted {η d : ℕ → ℝ} {T : ℕ}
    (hη_pos : ∀ t ≤ T, 0 < η t) (hd : ∀ t < T, 0 ≤ d t)
    (hrec : ∀ t < T, 1 / η (t + 1) ^ 2 = 1 / η t ^ 2 + d t) :
    2 * (1 / η T - 1 / η 0) ≤ ∑ t ∈ Finset.range T, η t * d t := by
  have hstep : ∀ t ∈ Finset.range T,
      2 * (1 / η (t + 1) - 1 / η t) ≤ η t * d t := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hηt : 0 < η t := hη_pos t ht_lt.le
    have hηs : 0 < η (t + 1) := hη_pos (t + 1) ht_lt
    have hu_pos : 0 < 1 / η t := div_pos one_pos hηt
    have hv_pos : 0 < 1 / η (t + 1) := div_pos one_pos hηs
    have hsq_eq : (1 / η (t + 1)) ^ 2 = (1 / η t) ^ 2 + d t := by
      have h1 : (1 / η (t + 1)) ^ 2 = 1 / η (t + 1) ^ 2 := by ring
      have h2 : (1 / η t) ^ 2 = 1 / η t ^ 2 := by ring
      rw [h1, h2, hrec t ht_lt]
    have huv : 1 / η t ≤ 1 / η (t + 1) := by
      nlinarith [hd t ht_lt]
    have hbase := two_mul_sub_le_div_mul_sq_sub_sq hu_pos huv
    have hrhs : ((1 / η (t + 1)) ^ 2 - (1 / η t) ^ 2) / (1 / η t) = η t * d t := by
      rw [hsq_eq]
      field_simp [hηt.ne']
      ring
    rwa [hrhs] at hbase
  have hsum := Finset.sum_le_sum hstep
  have htel :
      ∑ t ∈ Finset.range T, 2 * (1 / η (t + 1) - 1 / η t) = 2 * (1 / η T - 1 / η 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun t ↦ 1 / η t) T]
  linarith

/-! ### Nondecreasing-weight Abel summation -/

/-- Nondecreasing-weight Abel summation bound over `0..n` with a uniform upper bound `M` on `B`:
if `A` is nonnegative and nondecreasing on `0..n`, `0 ≤ B (n + 1)`, and `B t ≤ M` for all
`t ≤ n`, then `∑ t ∈ Finset.range (n + 1), A t * (B t - B (t + 1)) ≤ A n * M`. -/
theorem sum_mul_sub_le_mul_of_bdd {A B : ℕ → ℝ} {n : ℕ} {M : ℝ}
    (hA_nonneg : 0 ≤ A 0) (hA_mono : ∀ i < n, A i ≤ A (i + 1))
    (hB_last : 0 ≤ B (n + 1)) (hB_le : ∀ t ≤ n, B t ≤ M) :
    ∑ t ∈ Finset.range (n + 1), A t * (B t - B (t + 1)) ≤ A n * M := by
  have hA_ge : ∀ k ≤ n, 0 ≤ A k := by
    intro k hk
    induction k with
    | zero => exact hA_nonneg
    | succ m ih => exact (ih (Nat.le_of_succ_le hk)).trans (hA_mono m (Nat.lt_of_succ_le hk))
  have hAbel :
      ∀ m : ℕ,
        ∑ t ∈ Finset.range (m + 1), A t * (B t - B (t + 1)) =
          A 0 * B 0 + (∑ t ∈ Finset.range m, (A (t + 1) - A t) * B (t + 1)) -
            A m * B (m + 1) := by
    intro m
    induction m with
    | zero => simp; ring
    | succ j ihj =>
      rw [Finset.sum_range_succ, ihj, Finset.sum_range_succ]
      ring
  rw [hAbel n]
  have hterm :
      ∑ t ∈ Finset.range n, (A (t + 1) - A t) * B (t + 1) ≤
        ∑ t ∈ Finset.range n, (A (t + 1) - A t) * M := by
    apply Finset.sum_le_sum
    intro t ht
    have ht_lt : t < n := Finset.mem_range.mp ht
    have hdiff : 0 ≤ A (t + 1) - A t := sub_nonneg.mpr (hA_mono t ht_lt)
    exact mul_le_mul_of_nonneg_left (hB_le (t + 1) ht_lt) hdiff
  have htel :
      ∑ t ∈ Finset.range n, (A (t + 1) - A t) * M = (A n - A 0) * M := by
    rw [← Finset.sum_mul, Finset.sum_range_sub A n]
  have h0 : A 0 * B 0 ≤ A 0 * M := mul_le_mul_of_nonneg_left (hB_le 0 (Nat.zero_le _)) hA_nonneg
  have hlast : 0 ≤ A n * B (n + 1) := mul_nonneg (hA_ge n le_rfl) hB_last
  linarith

/-- Nondecreasing-weight Abel summation bound over `Finset.range T` (valid for all `T : ℕ`,
including `T = 0`) with a uniform upper bound `M ≥ 0` on `B`. -/
theorem sum_range_mul_sub_le_mul_of_bdd {A B : ℕ → ℝ} {T : ℕ} {M : ℝ}
    (hA_nonneg : 0 ≤ A 0) (hA_mono : ∀ i < T, A i ≤ A (i + 1))
    (hB_last : 0 ≤ B T) (hM : 0 ≤ M) (hB_le : ∀ t < T, B t ≤ M) :
    ∑ t ∈ Finset.range T, A t * (B t - B (t + 1)) ≤ A T * M := by
  cases T with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg hA_nonneg hM
  | succ n =>
    have h := sum_mul_sub_le_mul_of_bdd (A := A) (B := B) (n := n) (M := M)
      hA_nonneg (fun i hi ↦ hA_mono i (Nat.lt_succ_of_lt hi)) hB_last
      (fun t ht ↦ hB_le t (Nat.lt_succ_of_le ht))
    have hmono_last : A n ≤ A (n + 1) := hA_mono n (Nat.lt_succ_self n)
    have hmul : A n * M ≤ A (n + 1) * M := mul_le_mul_of_nonneg_right hmono_last hM
    exact h.trans hmul

/-- Nondecreasing-weight Abel summation max-product bound over `0..n`:
for nonnegative `A`, `B` with `A` nondecreasing on `0..n`,
`∑ t ∈ Finset.range (n + 1), A t * (B t - B (t + 1)) ≤
A n * (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) B`. -/
theorem sum_mul_sub_le_mul_sup {A B : ℕ → ℝ} {n : ℕ}
    (hA_nonneg : 0 ≤ A 0) (hA_mono : ∀ i < n, A i ≤ A (i + 1))
    (hB_last : 0 ≤ B (n + 1)) :
    ∑ t ∈ Finset.range (n + 1), A t * (B t - B (t + 1)) ≤
      A n * (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) B :=
  sum_mul_sub_le_mul_of_bdd hA_nonneg hA_mono hB_last fun _t ht ↦
    Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Nondecreasing-weight Abel summation max-product bound over `Finset.range T` (`0 < T`):
for nonnegative `A`, `B` with `A` nondecreasing on `0..T-1`,
`∑ t ∈ Finset.range T, A t * (B t - B (t + 1)) ≤
A (T - 1) * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne') B`. -/
theorem sum_range_mul_sub_le_mul_sup {A B : ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hA_nonneg : 0 ≤ A 0) (hA_mono : ∀ i < T - 1, A i ≤ A (i + 1))
    (hB_last : 0 ≤ B T) :
    ∑ t ∈ Finset.range T, A t * (B t - B (t + 1)) ≤
      A (T - 1) * (Finset.range T).sup' (Finset.nonempty_range_iff.mpr hT.ne') B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  simpa using sum_mul_sub_le_mul_sup (A := A) (B := B) (n := n) hA_nonneg hA_mono hB_last

/-! ### Periodic epoch double-sum reindexing -/

/-- Starting index of the periodic epoch of length `q` containing iteration `t`, namely
`(t / q) * q`. -/
def epochStart (q t : ℕ) : ℕ := (t / q) * q

/-- Definitional unfolding of `epochStart`. -/
theorem epochStart_def (q t : ℕ) : epochStart q t = (t / q) * q := rfl

@[simp, grind =]
theorem epochStart_zero_left (t : ℕ) : epochStart 0 t = 0 := by
  simp [epochStart]

@[simp, grind =]
theorem epochStart_zero_right (q : ℕ) : epochStart q 0 = 0 := by
  simp [epochStart]

/-- Every index `t` satisfies `epochStart q t ≤ t`. -/
@[simp]
theorem epochStart_le (q t : ℕ) : epochStart q t ≤ t := by
  simpa [epochStart, Nat.mul_comm] using Nat.mul_div_le t q

/-- For `q > 0`, every index `t` satisfies `t < epochStart q t + q`. -/
theorem lt_epochStart_add {q : ℕ} (hq : 0 < q) (t : ℕ) : t < epochStart q t + q := by
  have hmod : t % q < q := Nat.mod_lt t hq
  have hdiv : (t / q) * q + t % q = t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t q
  rw [epochStart]
  omega

/-- If `q ∣ t`, then `epochStart q t = t`. -/
theorem epochStart_eq_self_of_dvd {q t : ℕ} (h : q ∣ t) : epochStart q t = t := by
  rw [epochStart, Nat.mul_comm, Nat.mul_div_cancel' h]

/-- If `k * q ≤ t < (k + 1) * q`, then `epochStart q t = k * q`. -/
theorem epochStart_eq_of_mem_epoch {q k t : ℕ} (hlo : k * q ≤ t) (hhi : t < (k + 1) * q) :
    epochStart q t = k * q := by
  have hq : 0 < q := by
    by_contra h
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos h
    subst hq0
    simp at hhi
  have hdiv : t / q = k := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hhi)
    · exact (Nat.le_div_iff_mul_le hq).mpr hlo
  rw [epochStart, hdiv]

private lemma weight_le_pow_mul_of_step {c : ℝ} (hc : 0 ≤ c) {w : ℕ → ℝ}
    (hw_step : ∀ j, w (j + 1) ≤ c * w j) :
    ∀ {i j : ℕ}, i ≤ j → w j ≤ c ^ (j - i) * w i := by
  intro i j hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  clear hij
  induction d with
  | zero => simp
  | succ m ih =>
    calc w (i + (m + 1)) = w ((i + m) + 1) := by rw [Nat.add_assoc]
      _ ≤ c * w (i + m) := hw_step (i + m)
      _ ≤ c * (c ^ m * w i) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (m + 1) * w i := by rw [pow_succ']; ring

/-- Single-epoch weighted double-sum reindexing bound: given epoch length `q ≥ 1`, step growth
factor `c ≥ 1`, nonnegative weights `w` with `w (j + 1) ≤ c * w j`, and nonnegative terms `x`,
for any `t` in epoch `k` (`k * q ≤ t < (k + 1) * q`),
`∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
(q * c ^ (q - 1)) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i`. -/
theorem sum_epoch_weighted_double_le {q k t : ℕ} (hq : 1 ≤ q)
    (hlo : k * q ≤ t) (hhi : t < (k + 1) * q)
    {c : ℝ} (hc : 1 ≤ c) {w x : ℕ → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hx_nonneg : ∀ i, 0 ≤ x i)
    (hw_step : ∀ j, w (j + 1) ≤ c * w j) :
    ∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
      ((q : ℝ) * c ^ (q - 1)) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
  have hterm_le :
      ∑ j ∈ Finset.Icc (k * q) t, w j * (∑ i ∈ Finset.Ico (k * q) j, x i) ≤
        ∑ j ∈ Finset.Icc (k * q) t,
          ∑ i ∈ Finset.Ico (k * q) j, (c ^ (q - 1) * w i) * x i := by
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
    have hi_lo : k * q ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_lt : i < j := (Finset.mem_Ico.mp hi).2
    have hdiff_le : j - i ≤ q - 1 := by
      have h1 : (k + 1) * q = k * q + q := by ring
      omega
    have hw_ji : w j ≤ c ^ (j - i) * w i :=
      weight_le_pow_mul_of_step (by linarith) hw_step hi_lt.le
    have hpow_le : c ^ (j - i) ≤ c ^ (q - 1) := pow_le_pow_right₀ hc hdiff_le
    have hw_bound : w j ≤ c ^ (q - 1) * w i :=
      hw_ji.trans (mul_le_mul_of_nonneg_right hpow_le (hw_nonneg i))
    exact mul_le_mul_of_nonneg_right hw_bound (hx_nonneg i)
  have hinner_le :
      ∑ j ∈ Finset.Icc (k * q) t,
          ∑ i ∈ Finset.Ico (k * q) j, (c ^ (q - 1) * w i) * x i ≤
        ∑ j ∈ Finset.Icc (k * q) t,
          ∑ i ∈ Finset.Ico (k * q) t, (c ^ (q - 1) * w i) * x i := by
    apply Finset.sum_le_sum
    intro j hj
    have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Ico_subset_Ico_right hj_le
    · intro i _ _
      exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (hw_nonneg i)) (hx_nonneg i)
  have hconst :
      ∑ _j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) t, (c ^ (q - 1) * w i) * x i =
        (((Finset.Icc (k * q) t).card : ℝ) * c ^ (q - 1)) *
          ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hfactor :
        ∑ i ∈ Finset.Ico (k * q) t, (c ^ (q - 1) * w i) * x i =
          c ^ (q - 1) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hfactor]
    ring
  have hcard_le : ((Finset.Icc (k * q) t).card : ℝ) ≤ (q : ℝ) := by
    have hcard_nat : (Finset.Icc (k * q) t).card ≤ q := by
      rw [Nat.card_Icc]
      have h1 : (k + 1) * q = k * q + q := by ring
      omega
    exact_mod_cast hcard_nat
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.Ico (k * q) t, w i * x i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i) (hx_nonneg i)
  have hfinal :
      (((Finset.Icc (k * q) t).card : ℝ) * c ^ (q - 1)) *
          ∑ i ∈ Finset.Ico (k * q) t, w i * x i ≤
        ((q : ℝ) * c ^ (q - 1)) * ∑ i ∈ Finset.Ico (k * q) t, w i * x i := by
    refine mul_le_mul_of_nonneg_right ?_ hsum_nonneg
    exact mul_le_mul_of_nonneg_right hcard_le (pow_nonneg (by linarith) _)
  exact (hterm_le.trans hinner_le).trans (hconst.le.trans hfinal)

/-- Full-horizon weighted epoch double-sum reindexing bound over `0..T-1`: given `q ≥ 1`,
`c ≥ 1`, nonnegative `w, x : ℕ → ℝ` with `w (j + 1) ≤ c * w j`,
`∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
(q * c ^ (q - 1)) * ∑ i ∈ Finset.range T, w i * x i`. -/
theorem sum_range_epoch_weighted_double_le {q : ℕ} (hq : 1 ≤ q)
    {c : ℝ} (hc : 1 ≤ c) {w x : ℕ → ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hx_nonneg : ∀ i, 0 ≤ x i)
    (hw_step : ∀ j, w (j + 1) ≤ c * w j) (T : ℕ) :
    ∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
      ((q : ℝ) * c ^ (q - 1)) * ∑ i ∈ Finset.range T, w i * x i := by
  classical
  have hterm_le :
      ∑ j ∈ Finset.range T, w j * (∑ i ∈ Finset.Ico (epochStart q j) j, x i) ≤
        ∑ j ∈ Finset.range T,
          ∑ i ∈ Finset.range T,
            if epochStart q j ≤ i ∧ i < j then (c ^ (q - 1) * w i) * x i else 0 := by
    apply Finset.sum_le_sum
    intro j hj
    have hj_lt : j < T := Finset.mem_range.mp hj
    rw [Finset.mul_sum]
    have hfilter :
        ∑ i ∈ Finset.range T,
            (if epochStart q j ≤ i ∧ i < j then (c ^ (q - 1) * w i) * x i else 0) =
          ∑ i ∈ Finset.Ico (epochStart q j) j, (c ^ (q - 1) * w i) * x i := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hfilter]
    apply Finset.sum_le_sum
    intro i hi
    have hi_lo : epochStart q j ≤ i := (Finset.mem_Ico.mp hi).1
    have hi_lt : i < j := (Finset.mem_Ico.mp hi).2
    have hj_hi : j < epochStart q j + q := lt_epochStart_add hq j
    have hdiff_le : j - i ≤ q - 1 := by omega
    have hw_ji : w j ≤ c ^ (j - i) * w i :=
      weight_le_pow_mul_of_step (by linarith) hw_step hi_lt.le
    have hpow_le : c ^ (j - i) ≤ c ^ (q - 1) := pow_le_pow_right₀ hc hdiff_le
    exact mul_le_mul_of_nonneg_right
      (hw_ji.trans (mul_le_mul_of_nonneg_right hpow_le (hw_nonneg i))) (hx_nonneg i)
  have hswap :
      ∑ j ∈ Finset.range T,
          ∑ i ∈ Finset.range T,
            (if epochStart q j ≤ i ∧ i < j then (c ^ (q - 1) * w i) * x i else 0) =
        ∑ i ∈ Finset.range T,
          ∑ j ∈ Finset.range T,
            (if epochStart q j ≤ i ∧ i < j then (c ^ (q - 1) * w i) * x i else 0) :=
    Finset.sum_comm
  have hinner :
      ∑ i ∈ Finset.range T,
          ∑ j ∈ Finset.range T,
            (if epochStart q j ≤ i ∧ i < j then (c ^ (q - 1) * w i) * x i else 0) ≤
        ∑ i ∈ Finset.range T, ((q : ℝ) * c ^ (q - 1)) * (w i * x i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub :
        (Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j) ⊆
          Finset.Ioo i (epochStart q i + q) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      have hj_lo : epochStart q j ≤ i := hj.2.1
      have hi_lt_j : i < j := hj.2.2
      have hdiv_le : j / q ≤ i / q := by
        have h1 : (j / q) * q ≤ i := hj_lo
        exact (Nat.le_div_iff_mul_le hq).mpr h1
      have hj_lt_bound : j < epochStart q i + q := by
        have h1 : j < (j / q) * q + q := lt_epochStart_add hq j
        have h2 : (j / q) * q ≤ (i / q) * q := Nat.mul_le_mul_right q hdiv_le
        rw [epochStart]
        omega
      exact Finset.mem_Ioo.mpr ⟨hi_lt_j, hj_lt_bound⟩
    have hcard_nat :
        ((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card ≤ q := by
      calc ((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card
          ≤ (Finset.Ioo i (epochStart q i + q)).card := Finset.card_le_card hsub
        _ = epochStart q i + q - (i + 1) := Nat.card_Ioo i (epochStart q i + q)
        _ ≤ q := by
          have := epochStart_le q i
          omega
    have hcard_real :
        (((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card : ℝ) ≤
          (q : ℝ) := by
      exact_mod_cast hcard_nat
    have hterm_nonneg : 0 ≤ (c ^ (q - 1) * w i) * x i :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (hw_nonneg i)) (hx_nonneg i)
    calc (((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card : ℝ) *
            ((c ^ (q - 1) * w i) * x i)
        ≤ (q : ℝ) * ((c ^ (q - 1) * w i) * x i) :=
          mul_le_mul_of_nonneg_right hcard_real hterm_nonneg
      _ = ((q : ℝ) * c ^ (q - 1)) * (w i * x i) := by ring
  rw [Finset.mul_sum]
  exact (hterm_le.trans hswap.le).trans hinner

/-- Tight single-epoch unweighted double-sum reindexing bound with factor `q - 1`:
for `q ≥ 1`, `t < (k + 1) * q`, and any nonnegative sequence `x : ℕ → ℝ`,
`∑ j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) j, x i ≤
((q - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico (k * q) t, x i`. -/
theorem sum_epoch_double_le {q k t : ℕ} (hq : 1 ≤ q)
    (hhi : t < (k + 1) * q)
    {x : ℕ → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) :
    ∑ j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) j, x i ≤
      ((q - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico (k * q) t, x i := by
  classical
  have hrewrite :
      ∑ j ∈ Finset.Icc (k * q) t, ∑ i ∈ Finset.Ico (k * q) j, x i =
        ∑ j ∈ Finset.Icc (k * q) t,
          ∑ i ∈ Finset.Ico (k * q) t, if i < j then x i else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ t := (Finset.mem_Icc.mp hj).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hi_lo : k * q ≤ i := (Finset.mem_Ico.mp hi).1
  have hsub :
      (Finset.Icc (k * q) t).filter (fun j ↦ i < j) ⊆ Finset.Ioc i t := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    exact Finset.mem_Ioc.mpr ⟨hj.2, hj.1.2⟩
  have hcard_nat : ((Finset.Icc (k * q) t).filter (fun j ↦ i < j)).card ≤ q - 1 := by
    calc ((Finset.Icc (k * q) t).filter (fun j ↦ i < j)).card
        ≤ (Finset.Ioc i t).card := Finset.card_le_card hsub
      _ = t - i := Nat.card_Ioc i t
      _ ≤ q - 1 := by
        have h1 : (k + 1) * q = k * q + q := by ring
        omega
  have hcard_real : (((Finset.Icc (k * q) t).filter (fun j ↦ i < j)).card : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  exact mul_le_mul_of_nonneg_right hcard_real (hx_nonneg i)

/-- Tight full-horizon unweighted epoch double-sum reindexing bound over `0..T-1` with factor
`q - 1`: for `q ≥ 1` and any nonnegative sequence `x : ℕ → ℝ`,
`∑ j ∈ Finset.range T, ∑ i ∈ Finset.Ico (epochStart q j) j, x i ≤
((q - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range T, x i`. -/
theorem sum_range_epoch_double_le {q : ℕ} (hq : 1 ≤ q)
    {x : ℕ → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) (T : ℕ) :
    ∑ j ∈ Finset.range T, ∑ i ∈ Finset.Ico (epochStart q j) j, x i ≤
      ((q - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range T, x i := by
  classical
  have hrewrite :
      ∑ j ∈ Finset.range T, ∑ i ∈ Finset.Ico (epochStart q j) j, x i =
        ∑ j ∈ Finset.range T,
          ∑ i ∈ Finset.range T, if epochStart q j ≤ i ∧ i < j then x i else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < T := Finset.mem_range.mp hj
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub :
      (Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j) ⊆
        Finset.Ioo i (epochStart q i + q) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hj_lo : epochStart q j ≤ i := hj.2.1
    have hi_lt_j : i < j := hj.2.2
    have hdiv_le : j / q ≤ i / q := (Nat.le_div_iff_mul_le hq).mpr hj_lo
    have hj_lt_bound : j < epochStart q i + q := by
      have h1 : j < (j / q) * q + q := lt_epochStart_add hq j
      have h2 : (j / q) * q ≤ (i / q) * q := Nat.mul_le_mul_right q hdiv_le
      rw [epochStart]
      omega
    exact Finset.mem_Ioo.mpr ⟨hi_lt_j, hj_lt_bound⟩
  have hcard_nat :
      ((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card ≤ q - 1 := by
    calc ((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card
        ≤ (Finset.Ioo i (epochStart q i + q)).card := Finset.card_le_card hsub
      _ = epochStart q i + q - (i + 1) := Nat.card_Ioo i (epochStart q i + q)
      _ ≤ q - 1 := by
        have := epochStart_le q i
        omega
  have hcard_real :
      (((Finset.range T).filter (fun j ↦ epochStart q j ≤ i ∧ i < j)).card : ℝ) ≤
        ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  exact mul_le_mul_of_nonneg_right hcard_real (hx_nonneg i)

/-! ### Diminishing power-law error recurrences, harmonic-log bound, and quadratic-root bound -/

/-- One-step linear error recurrence bound for power-law diminishing weights `τ_k = k ^ (-p)`
with `0 < p ≤ 1`: if `1 ≤ t`, `0 ≤ E_t`, and `E_next ≤ (1 - (t + 1) ^ (-p)) * E_t + A_next`, then
`t ^ (-p) * E_t ≤ 2 * (E_t - E_next + A_next)`. -/
theorem powerDecay_linear_recurrence_bound {p t E_t E_next A_next : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht : 1 ≤ t)
    (hEt : 0 ≤ E_t) (hrec : E_next ≤ (1 - (t + 1) ^ (-p)) * E_t + A_next) :
    t ^ (-p) * E_t ≤ 2 * (E_t - E_next + A_next) := by
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t + 1 := by linarith
  have htau_next_pos : 0 < (t + 1) ^ (-p) := Real.rpow_pos_of_pos ht1_pos (-p)
  have htau_next_le : (t + 1) ^ (-p) * E_t ≤ E_t - E_next + A_next := by linarith
  have hratio : t ^ (-p) / (t + 1) ^ (-p) ≤ 2 := by
    have hdiv_eq : t ^ (-p) / (t + 1) ^ (-p) = ((t + 1) / t) ^ p := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg ht1_pos.le,
        div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv, Real.div_rpow ht1_pos.le ht_pos.le]
    rw [hdiv_eq]
    have hfrac_le : (t + 1) / t ≤ 2 := by rw [div_le_iff₀ ht_pos]; linarith
    calc ((t + 1) / t) ^ p
        ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (by positivity) hfrac_le hp0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
      _ = 2 := Real.rpow_one 2
  have hrew :
      t ^ (-p) * E_t = (t ^ (-p) / (t + 1) ^ (-p)) * ((t + 1) ^ (-p) * E_t) := by
    field_simp [htau_next_pos.ne']
  have hrhs_nonneg : 0 ≤ E_t - E_next + A_next :=
    (mul_nonneg htau_next_pos.le hEt).trans htau_next_le
  have hratio_nonneg : 0 ≤ t ^ (-p) / (t + 1) ^ (-p) := by positivity
  rw [hrew]
  calc (t ^ (-p) / (t + 1) ^ (-p)) * ((t + 1) ^ (-p) * E_t)
      ≤ (t ^ (-p) / (t + 1) ^ (-p)) * (E_t - E_next + A_next) :=
        mul_le_mul_of_nonneg_left htau_next_le hratio_nonneg
    _ ≤ 2 * (E_t - E_next + A_next) :=
        mul_le_mul_of_nonneg_right hratio hrhs_nonneg

private lemma rpow_add_one_sub_le {x p : ℝ} (hx : 1 ≤ x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (x + 1) ^ p - x ^ p ≤ x ^ (p - 1) := by
  have hx_pos : 0 < x := by linarith
  have hu : 0 ≤ 1 / x := by positivity
  have hamgm : (1 + 1 / x) ^ p ≤ 1 + p * (1 / x) := by
    have hp1' : 0 ≤ 1 + 1 / x := by positivity
    have h := Real.geom_mean_le_arith_mean2_weighted
      hp0.le (show 0 ≤ 1 - p by linarith) hp1' zero_le_one (show p + (1 - p) = 1 by ring)
    rw [Real.one_rpow, mul_one] at h
    linarith
  have h1u : (1 + 1 / x) ^ p ≤ 1 + 1 / x := by
    have : p * (1 / x) ≤ 1 * (1 / x) := mul_le_mul_of_nonneg_right hp1 hu
    linarith
  have hmul : x ^ p * (1 + 1 / x) ^ p ≤ x ^ p * (1 + 1 / x) :=
    mul_le_mul_of_nonneg_left h1u (Real.rpow_nonneg hx_pos.le p)
  have hlhs : x ^ p * (1 + 1 / x) ^ p = (x + 1) ^ p := by
    rw [← Real.mul_rpow hx_pos.le (by positivity)]
    congr 1
    field_simp [hx_pos.ne']
  have hrhs : x ^ p * (1 + 1 / x) = x ^ p + x ^ (p - 1) := by
    rw [mul_add, mul_one, one_div, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos,
      sub_eq_add_neg]
  linarith

/-- One-step square-root weighted error recurrence bound for power-law diminishing weights
`τ_k = k ^ (-p)` with `0 < p ≤ 1`: if `1 ≤ t`, `0 ≤ E_t`, and
`E_next ≤ (1 - (t + 1) ^ (-p)) * E_t + A_next`, then
`√(t ^ (-p)) * E_t ≤ 4 * (E_t / √(t ^ (-p)) - E_next / √((t + 1) ^ (-p)) +
A_next / √((t + 1) ^ (-p)))`. -/
theorem powerDecay_sqrt_recurrence_bound {p t E_t E_next A_next : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht : 1 ≤ t)
    (hEt : 0 ≤ E_t) (hrec : E_next ≤ (1 - (t + 1) ^ (-p)) * E_t + A_next) :
    Real.sqrt (t ^ (-p)) * E_t ≤
      4 * (E_t / Real.sqrt (t ^ (-p)) - E_next / Real.sqrt ((t + 1) ^ (-p)) +
        A_next / Real.sqrt ((t + 1) ^ (-p))) := by
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t + 1 := by linarith
  set τ : ℝ := t ^ (-p)
  set τ' : ℝ := (t + 1) ^ (-p)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos ht_pos (-p)
  have hτ'_pos : 0 < τ' := Real.rpow_pos_of_pos ht1_pos (-p)
  have hsτ_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ_pos
  have hsτ'_pos : 0 < Real.sqrt τ' := Real.sqrt_pos.mpr hτ'_pos
  have hdiv :
      (1 / Real.sqrt τ - 1 / Real.sqrt τ' + Real.sqrt τ') * E_t ≤
        E_t / Real.sqrt τ - E_next / Real.sqrt τ' + A_next / Real.sqrt τ' := by
    have h1 : E_next / Real.sqrt τ' ≤ ((1 - τ') * E_t + A_next) / Real.sqrt τ' :=
      div_le_div_of_nonneg_right hrec hsτ'_pos.le
    have hsq : τ' / Real.sqrt τ' = Real.sqrt τ' := by
      rw [div_eq_iff hsτ'_pos.ne', Real.mul_self_sqrt hτ'_pos.le]
    have h2 :
        ((1 - τ') * E_t + A_next) / Real.sqrt τ' =
          E_t / Real.sqrt τ' - Real.sqrt τ' * E_t + A_next / Real.sqrt τ' := by
      calc ((1 - τ') * E_t + A_next) / Real.sqrt τ'
          = E_t / Real.sqrt τ' - (τ' / Real.sqrt τ') * E_t + A_next / Real.sqrt τ' := by ring
        _ = E_t / Real.sqrt τ' - Real.sqrt τ' * E_t + A_next / Real.sqrt τ' := by rw [hsq]
    have h3 :
        (1 / Real.sqrt τ - 1 / Real.sqrt τ' + Real.sqrt τ') * E_t =
          E_t / Real.sqrt τ - E_t / Real.sqrt τ' + Real.sqrt τ' * E_t := by ring
    linarith
  have hsτ_eq : Real.sqrt τ = t ^ (-(p / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
  have hsτ'_eq : Real.sqrt τ' = (t + 1) ^ (-(p / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht1_pos.le]; congr 1; ring
  have hinv_sτ : 1 / Real.sqrt τ = t ^ (p / 2) := by
    rw [hsτ_eq, one_div, ← Real.rpow_neg ht_pos.le, neg_neg]
  have hinv_sτ' : 1 / Real.sqrt τ' = (t + 1) ^ (p / 2) := by
    rw [hsτ'_eq, one_div, ← Real.rpow_neg ht1_pos.le, neg_neg]
  have hC : (1 / 4) * Real.sqrt τ ≤ 1 / Real.sqrt τ - 1 / Real.sqrt τ' + Real.sqrt τ' := by
    rw [hinv_sτ, hinv_sτ', hsτ_eq, hsτ'_eq]
    have htp2_pos : 0 < t ^ (p / 2) := Real.rpow_pos_of_pos ht_pos (p / 2)
    have ht1p2_pos : 0 < (t + 1) ^ (p / 2) := Real.rpow_pos_of_pos ht1_pos (p / 2)
    have hdenom_pos : 0 < (t + 1) ^ (p / 2) + t ^ (p / 2) := by linarith
    have hdiff_id :
        (t + 1) ^ (p / 2) - t ^ (p / 2) =
          ((t + 1) ^ p - t ^ p) / ((t + 1) ^ (p / 2) + t ^ (p / 2)) := by
      rw [eq_div_iff hdenom_pos.ne']
      have hsq1 : (t + 1) ^ (p / 2) * (t + 1) ^ (p / 2) = (t + 1) ^ p := by
        rw [← Real.rpow_add ht1_pos]; congr 1; ring
      have hsq2 : t ^ (p / 2) * t ^ (p / 2) = t ^ p := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      linarith [hsq1, hsq2]
    have hnum_le_one : (t + 1) ^ p - t ^ p ≤ 1 :=
      (rpow_add_one_sub_le ht hp0 hp1).trans
        (Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith))
    have hlhs_le :
        (t + 1) ^ (p / 2) - t ^ (p / 2) ≤ 1 / ((t + 1) ^ (p / 2) + t ^ (p / 2)) := by
      rw [hdiff_id]; exact div_le_div_of_nonneg_right hnum_le_one hdenom_pos.le
    set v : ℝ := ((t + 1) / t) ^ (-(p / 2))
    have hratio_pos : 0 < (t + 1) / t := div_pos ht1_pos ht_pos
    have hv_pos : 0 < v := Real.rpow_pos_of_pos hratio_pos (-(p / 2))
    have hv_inv : 1 / v = ((t + 1) / t) ^ (p / 2) := by
      rw [one_div, ← Real.rpow_neg hratio_pos.le, neg_neg]
    have hv_mul : t ^ (-(p / 2)) * v = (t + 1) ^ (-(p / 2)) := by
      rw [← Real.mul_rpow ht_pos.le hratio_pos.le]; congr 1; field_simp [ht_pos.ne']
    have hinv_v_mul : t ^ (p / 2) * (1 / v) = (t + 1) ^ (p / 2) := by
      rw [hv_inv, ← Real.mul_rpow ht_pos.le hratio_pos.le]; congr 1; field_simp [ht_pos.ne']
    have hfrac_v :
        1 / ((t + 1) ^ (p / 2) + t ^ (p / 2)) = t ^ (-(p / 2)) * (v / (v + 1)) := by
      have htm : t ^ (-(p / 2)) = 1 / t ^ (p / 2) := by rw [Real.rpow_neg ht_pos.le, one_div]
      rw [← hinv_v_mul, htm]
      field_simp [htp2_pos.ne', hv_pos.ne', (show v + 1 ≠ 0 by linarith)]; ring
    have hv_ge : 1 / Real.sqrt 2 ≤ v := by
      have hfrac_le2 : (t + 1) / t ≤ 2 := by rw [div_le_iff₀ ht_pos]; linarith
      have h1 : (2 : ℝ) ^ (-(p / 2)) ≤ v :=
        Real.rpow_le_rpow_of_nonpos hratio_pos hfrac_le2 (by linarith)
      have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(p / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsqrt2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
      linarith
    have hv_ineq : v / (v + 1) ≤ v - 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      set s : ℝ := 1 / Real.sqrt 2
      have hsq2 : s ^ 2 = 1 / 2 := by
        dsimp [s]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hs_lt_one : s < 1 := by
        dsimp [s]; rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt zero_le_one]
        norm_num
      have hquad : 0 ≤ v ^ 2 - (1 / 4) * v - 1 / 4 := by
        have hdiff_v : 0 ≤ (v - s) * (v + s - 1 / 4) := by
          apply mul_nonneg (sub_nonneg.mpr hv_ge)
          have : 1 / 4 < s := by
            have h14 : (1 / 4 : ℝ) ^ 2 < s ^ 2 := by rw [hsq2]; norm_num
            have hs_nn : 0 ≤ s := by dsimp [s]; positivity
            nlinarith
          linarith
        have hquad_s : 0 ≤ s ^ 2 - (1 / 4) * s - 1 / 4 := by rw [hsq2]; linarith
        linarith
      linarith
    have htm_pos : 0 < t ^ (-(p / 2)) := Real.rpow_pos_of_pos ht_pos (-(p / 2))
    have hscaled : t ^ (-(p / 2)) * (v / (v + 1)) ≤ t ^ (-(p / 2)) * (v - 1 / 4) :=
      mul_le_mul_of_nonneg_left hv_ineq htm_pos.le
    have hrhs_eq :
        t ^ (-(p / 2)) * (v - 1 / 4) = (t + 1) ^ (-(p / 2)) - (1 / 4) * t ^ (-(p / 2)) := by
      rw [mul_sub, hv_mul]; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hC hEt
  linarith

/-- Harmonic-logarithmic upper bound over `1..T`:
`∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t + 1 : ℝ) ≤ Real.log (T + 1 : ℝ)`. -/
theorem sum_inv_succ_le_log (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / ((t : ℝ) + 1) ≤ Real.log ((T : ℝ) + 1) := by
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      (1 : ℝ) / ((t : ℝ) + 1) ≤ Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      exact_mod_cast this
    have h := div_le_log_div (u := (t : ℝ)) (v := (t : ℝ) + 1) ht_pos (by linarith)
    have hsub : ((t : ℝ) + 1) - (t : ℝ) = 1 := by ring
    rwa [hsub] at h
  have hsum := Finset.sum_le_sum hstep
  have htel :
      ∀ n : ℕ,
        ∑ t ∈ Finset.Icc 1 n, (Real.log ((t : ℝ) + 1) - Real.log (t : ℝ)) =
          Real.log ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      push_cast
      ring
  linarith [htel T]

/-- Shifted harmonic-logarithmic upper bound over `Finset.range T`:
`∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 2) ≤ Real.log ((T : ℝ) + 1)`. -/
theorem sum_range_inv_add_two_le_log (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 2) ≤ Real.log ((T : ℝ) + 1) := by
  have hbij :
      ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 2) =
        ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_bij (fun t _ ↦ t + 1) ?_ ?_ ?_ ?_
    · intro t ht
      have ht' : t < T := Finset.mem_range.mp ht
      exact Finset.mem_Icc.mpr ⟨Nat.succ_pos t, ht'⟩
    · intro t₁ _ t₂ _ h
      exact Nat.succ.inj h
    · intro s hs
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hs
      refine ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      push_cast
      ring
  rw [hbij]
  exact sum_inv_succ_le_log T

/-- Quadratic square-root decoupling bound: if `x ≥ 0` and
`x ≤ w₁ + w₂ * √x`, then `x ≤ 2 * w₁ + w₂ ^ 2`. -/
theorem sqrt_sub_quad_bound {x w₁ w₂ : ℝ} (hx : 0 ≤ x)
    (h : x ≤ w₁ + w₂ * Real.sqrt x) :
    x ≤ 2 * w₁ + w₂ ^ 2 := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have ham : w₂ * Real.sqrt x ≤ (1 / 2) * w₂ ^ 2 + (1 / 2) * x := by
    have : 0 ≤ (w₂ - Real.sqrt x) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-! ### Nontrivial positive and sharpness witnesses -/

/-- Concrete positive witness for the AdaGrad-Norm square-root and logarithmic sum bounds with
`c = 1` and the constant-unit sequence `a ≡ 1` over two steps (`T = 2`):
`1 / √2 + 1 / √3 ≤ 2 * (√3 - 1)` and `1 / 2 + 1 / 3 ≤ Real.log 3`. -/
theorem adaGrad_sum_witness :
    (1 : ℝ) / Real.sqrt 2 + 1 / Real.sqrt 3 ≤ 2 * (Real.sqrt 3 - 1) ∧
      (1 : ℝ) / 2 + 1 / 3 ≤ Real.log 3 := by
  constructor
  · have h := sum_range_div_sqrt_add_partialSum_le_sub (c := 1) one_pos
      (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h ⊢
    exact h
  · have h := sum_range_div_add_partialSum_le_log (c := 1) one_pos
      (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h ⊢
    exact h

/-- Sharpness counterexample showing that monotonicity of `A` in `sum_mul_sub_le_mul_sup` cannot
be dropped: with `A = ![2, 1]` (decreasing) and `B = ![1, 0, 0]`, the Abel sum equals `2` while
`A 1 * max(B 0, B 1) = 1 < 2`. -/
theorem not_sum_mul_sub_le_mul_sup_without_monotone :
    ∃ A B : ℕ → ℝ,
      (∀ i, 0 ≤ A i) ∧ (∀ i, 0 ≤ B i) ∧
        A 1 * (Finset.range 2).sup' (Finset.nonempty_range_iff.mpr (by decide)) B <
          ∑ t ∈ Finset.range 2, A t * (B t - B (t + 1)) := by
  refine ⟨fun i ↦ if i = 0 then 2 else 1, fun i ↦ if i = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · intro i; dsimp only; split_ifs <;> norm_num
  · have hsup :
        (Finset.range 2).sup' (Finset.nonempty_range_iff.mpr (by decide))
          (fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 0) = 1 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        split_ifs <;> norm_num
      · exact Finset.le_sup' (fun i : ℕ ↦ if i = 0 then (1 : ℝ) else 0)
          (Finset.mem_range.mpr (show 0 < 2 by decide))
    rw [hsup, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num

/-- Sharpness counterexample showing that strict positivity `c > 0` in
`sum_range_div_sqrt_add_partialSum_le_sub` is essential under totalized real square roots:
at `c = -3` and `a ≡ 4` over `T = 1`, the left-hand side equals `4` while
`2 * (√(c + a 0) - √c) = 2 < 4`. -/
theorem not_sum_div_sqrt_add_partialSum_le_sub_of_nonpos :
    ∃ (c : ℝ) (a : ℕ → ℝ),
      c ≤ 0 ∧ (∀ i, 0 ≤ a i) ∧
        2 * (Real.sqrt (c + ∑ j ∈ Finset.range 1, a j) - Real.sqrt c) <
          ∑ i ∈ Finset.range 1, a i / Real.sqrt (c + ∑ j ∈ Finset.range (i + 1), a j) := by
  refine ⟨-3, fun _ ↦ 4, by norm_num, fun _ ↦ by norm_num, ?_⟩
  simp only [Finset.range_one, Finset.sum_singleton]
  have h1 : (-3 : ℝ) + 4 = 1 := by norm_num
  have h2 : Real.sqrt (-3 : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by norm_num)
  rw [h1, Real.sqrt_one, h2]
  norm_num

/-- Sharpness witness for the unweighted epoch double-sum bound `sum_epoch_double_le`:
for `q = 3`, `k = 0`, `t = 2`, and `x = ![1, 0, 0]`, equality holds with factor `q - 1 = 2`. -/
theorem epoch_double_sum_sharp_witness :
    ∑ j ∈ Finset.Icc 0 2, ∑ i ∈ Finset.Ico 0 j, (if i = 0 then (1 : ℝ) else 0) =
      ((3 - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 2, (if i = 0 then (1 : ℝ) else 0) := by
  have h1 : Finset.Icc 0 2 = {0, 1, 2} := by decide
  have h0 : Finset.Ico 0 0 = ∅ := by decide
  have h01 : Finset.Ico 0 1 = {0} := by decide
  have h02 : Finset.Ico 0 2 = {0, 1} := by decide
  rw [h1, h02]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h0, h01, Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_singleton]
  norm_num

end Optimization
