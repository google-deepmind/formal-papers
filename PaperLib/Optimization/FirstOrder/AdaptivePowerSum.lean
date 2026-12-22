module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-!
# Adaptive Power-Law Cumulative Sums and Two-Stage Step-Size Absorption

Reusable scalar inequalities for McMahan–Streeter fractional-power cumulative sums, Young-exponent
decoupling into minimum-power envelopes, two-stage adaptive clipped step-size absorption bounds,
and unclipped adaptive power step-size absorption bounds:

1. **McMahan–Streeter fractional-power cumulative sum-of-ratios**: two-sided bounds
   `(∑_{i=0}^{n-1} c_i)^{1-p} ≤ ∑_{i=0}^{n-1} c_i / (∑_{j=0}^i c_j)^p ≤ (1-p)⁻¹ (∑ c_i)^{1-p}`
   for `0 < p < 1` and nonnegative `c`, together with shifted `Finset.Ico s T` analogues.
2. **Young-exponent decoupling and minimum-power bounds**: single-exponent decoupling
   `K S^p ≤ C(p, q, ε) K^{q/(q-p)} + ε S^q`, two-regime decoupling into `min A (A^{1-α})`, and
   square-root domination `√A ≤ max (Γ^{1/2}) (Γ^{1/(2(1-α))}) ≤ Γ^{1/2} + Γ^{1/(2(1-α))}` where
   `Γ = min A (A^{1-α})`.
3. **Two-stage adaptive clipped stepsize**: `Optimization.adaptiveClippedStep`, threshold cutoff
   `Optimization.adaptiveClippedCutoff`, positivity, upper envelope, antitonicity, minimum form,
   first-order lower bound `M⁻¹ S₁ + (1/2) Γ ≤ ∑ η_t a_t`, higher-power upper bounds
   `∑ η_t^k a_t ≤ M^{1-k} (1 + (1 - k α)⁻¹ A^{1 - k α})`, self-bounding absorption, and the
   `(T : ℝ)⁻¹ ∑ √(a_t) = O(T^{-1/3})` rate at `M = T^{1/3}`.
4. **Unclipped adaptive power stepsize**: `Optimization.adaptivePowerStep`, nonnegativity,
   positivity, antitonicity (when `0 < a 0`), McMahan–Streeter lower and `k`-th-moment upper
   bounds, and self-bounding absorption yielding the `(M / T)^{1/2}` average root bound.
5. **Nontrivial positive and sharpness witnesses**: exact two-sided evaluation on `(1, 3)` at
   `p = 1/2`, non-concavity of `t ↦ max (t^{1/2}) (t^{1/(2(1-α))})` at `α = 1/3`, negative-entry
   failure of the fractional-power lower bound, `p = 1` harmonic divergence, and non-antitonicity
   of unclipped adaptive power steps when `a 0 = 0`.

## Main declarations

- **McMahan–Streeter cumulative sum-of-ratios**:
  `Optimization.sum_range_rpow_le_sum_div_rpow`, `Optimization.sum_range_div_rpow_le`,
  `Optimization.sum_range_div_rpow_two_sided`, `Optimization.sum_Ico_rpow_le_sum_div_rpow`,
  `Optimization.sum_Ico_div_rpow_le`.
- **Young-exponent decoupling and minimum-power bounds**:
  `Optimization.mul_rpow_le_young`, `Optimization.mul_rpow_le_const_add_min`,
  `Optimization.sqrt_le_max_rpow_min`, `Optimization.sqrt_le_rpow_min_add_rpow_min`.
- **Two-stage adaptive clipped stepsize**:
  `Optimization.adaptiveClippedStep`, `Optimization.adaptiveClippedStep_def`,
  `Optimization.adaptiveClippedStep_nonneg`, `Optimization.adaptiveClippedStep_pos`,
  `Optimization.adaptiveClippedStep_le_inv`, `Optimization.adaptiveClippedStep_antitone`,
  `Optimization.adaptiveClippedStep_eq_min`, `Optimization.adaptiveClippedCutoff`,
  `Optimization.adaptiveClippedCutoff_def`, `Optimization.adaptiveClippedCutoff_zero`,
  `Optimization.adaptiveClippedCutoff_le`, `Optimization.sum_range_lt_cutoff_le`,
  `Optimization.adaptiveClippedStep_eq_inv_of_lt_cutoff`,
  `Optimization.adaptiveClippedStep_eq_rpow_of_cutoff_le`,
  `Optimization.sum_range_adaptiveClippedStep_mul_ge`,
  `Optimization.sum_range_adaptiveClippedStep_pow_mul_le`,
  `Optimization.adaptiveClippedAbsorbConst`, `Optimization.adaptiveClippedAbsorbConst_def`,
  `Optimization.adaptiveClippedAbsorbConst_nonneg`, `Optimization.adaptiveClippedAbsorbConst_zero`,
  `Optimization.adaptiveClippedStep_absorption`, `Optimization.adaptiveClippedStep_avg_sqrt_le`.
- **Unclipped adaptive power stepsize**:
  `Optimization.adaptivePowerStep`, `Optimization.adaptivePowerStep_def`,
  `Optimization.adaptivePowerStep_nonneg`, `Optimization.adaptivePowerStep_pos`,
  `Optimization.adaptivePowerStep_antitone`, `Optimization.adaptivePowerStep_zero_exp`,
  `Optimization.sum_range_adaptivePowerStep_mul_ge`,
  `Optimization.sum_range_adaptivePowerStep_pow_mul_le`,
  `Optimization.adaptivePowerAbsorbConst`, `Optimization.adaptivePowerAbsorbConst_def`,
  `Optimization.adaptivePowerAbsorbConst_nonneg`, `Optimization.adaptivePowerAbsorbConst_zero`,
  `Optimization.adaptivePowerStep_absorption`.
- **Nontrivial positive and sharpness witnesses**:
  `Optimization.sum_range_div_rpow_two_sided_witness`,
  `Optimization.not_concaveOn_max_rpow_witness`,
  `Optimization.not_sum_range_rpow_le_sum_div_rpow_of_neg`,
  `Optimization.harmonic_sum_div_rpow_one_gt_two`,
  `Optimization.not_antitone_adaptivePowerStep_of_zero`.

## References

* Wei Jiang, Sifan Yang, Yibo Wang, Lijun Zhang, *Adaptive Variance Reduction for Stochastic
  Optimization under Weaker Assumptions*, arXiv:2406.01959 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Shared private algebraic helpers -/

private lemma min_rpow_eq_left_of_le_one {A α : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α < 1) : min A (A ^ (1 - α)) = A := by
  refine min_eq_left ?_
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  rcases hA0.eq_or_lt with rfl | hA_pos
  · rw [Real.zero_rpow h1α_pos.ne']
  · simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hA_pos hA1 (by linarith : 1 - α ≤ 1)

private lemma min_rpow_eq_right_of_one_le {A α : ℝ} (hA1 : 1 ≤ A) (hα0 : 0 ≤ α) :
    min A (A ^ (1 - α)) = A ^ (1 - α) := by
  refine min_eq_right ?_
  simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : 1 - α ≤ 1)

private lemma rpow_neg_one_sub_mul_rpow_neg {M : ℝ} (hM : 0 < M) (α : ℝ) :
    M ^ (-(1 - α)) * M ^ (-α) = M⁻¹ := by
  rw [← Real.rpow_add hM, show -(1 - α) + -α = (-1 : ℝ) by ring, Real.rpow_neg_one]

private lemma rpow_one_sub_cast_cancel {M α : ℝ} (hM : 0 < M) (k : ℕ) :
    M ^ (-(k : ℝ) * (1 - α)) * M ^ (-((k : ℝ) * α)) * M = M ^ (1 - (k : ℝ)) := by
  conv_lhs => rhs; rw [← Real.rpow_one M]
  rw [← Real.rpow_add hM, ← Real.rpow_add hM]
  congr 1; ring

private lemma sum_sqrt_le_sqrt_mul_sum {I : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {T : ℕ}
    (hcard : (I.card : ℝ) ≤ (T : ℝ)) :
    ∑ t ∈ I, Real.sqrt (a t) ≤ Real.sqrt ((T : ℝ) * ∑ t ∈ I, a t) := by
  have hsq := sq_sum_le_card_mul_sum_sq (s := I) (f := fun t ↦ Real.sqrt (a t))
  have hsq_eq : ∑ t ∈ I, (Real.sqrt (a t)) ^ 2 = ∑ t ∈ I, a t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (ha t)
  rw [hsq_eq] at hsq
  have hle : (I.card : ℝ) * ∑ t ∈ I, a t ≤ (T : ℝ) * ∑ t ∈ I, a t :=
    mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun t _ ↦ ha t)
  exact Real.le_sqrt_of_sq_le (hsq.trans hle)

private lemma rpow_one_sub_three_cancel {K M : ℝ} (hM : 0 < M) :
    K * M ^ 2 * M ^ (1 - ((3 : ℕ) : ℝ)) = K := by
  have hexp : M ^ (1 - ((3 : ℕ) : ℝ)) = (M ^ 2)⁻¹ := by
    rw [show (1 - ((3 : ℕ) : ℝ)) = -(2 : ℝ) by norm_num, Real.rpow_neg hM.le, Real.rpow_two]
  rw [hexp]
  field_simp [hM.ne']

private lemma rpow_one_sub_two_le_one {M : ℝ} (hM : 1 ≤ M) : M ^ (1 - ((2 : ℕ) : ℝ)) ≤ 1 := by
  rw [show (1 - ((2 : ℕ) : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  exact inv_le_one_of_one_le₀ hM

/-! ### 1. McMahan–Streeter fractional-power cumulative sum-of-ratios -/

section McMahanStreeter

private lemma rpow_sub_div_mul_eq {v p : ℝ} (hv : 0 < v) :
    v ^ (1 - p) / v = (v ^ p)⁻¹ := by
  rw [div_eq_mul_inv, ← Real.rpow_neg_one v, ← Real.rpow_add hv, ← Real.rpow_neg hv.le]
  congr 1; ring

private lemma div_rpow_le_sub_div {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (v - u) / v ^ p ≤ (v ^ (1 - p) - u ^ (1 - p)) / (1 - p) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have huv_nn : 0 ≤ u / v := div_nonneg hu hv.le
  have hamgm := Real.geom_mean_le_arith_mean2_weighted h1p_pos.le hp0.le huv_nn zero_le_one
    (by ring : (1 - p) + p = 1)
  simp only [Real.one_rpow, mul_one] at hamgm
  have hmul : (u / v) ^ (1 - p) * v ^ (1 - p) = u ^ (1 - p) := by
    rw [← Real.mul_rpow huv_nn hv.le, div_mul_cancel₀ u hv.ne']
  have hv1p_pos : 0 < v ^ (1 - p) := Real.rpow_pos_of_pos hv (1 - p)
  have hmul_lhs : ((1 - p) * (u / v) + p) * v ^ (1 - p) =
      v ^ (1 - p) - (1 - p) * ((v - u) / v ^ p) := by
    calc
      ((1 - p) * (u / v) + p) * v ^ (1 - p)
          = v ^ (1 - p) - (1 - p) * (v - u) * (v ^ (1 - p) / v) := by
              field_simp [hv.ne']; ring
      _ = v ^ (1 - p) - (1 - p) * (v - u) * (v ^ p)⁻¹ := by
              rw [rpow_sub_div_mul_eq hv]
      _ = v ^ (1 - p) - (1 - p) * ((v - u) / v ^ p) := by rw [div_eq_mul_inv]; ring
  have hscaled := mul_le_mul_of_nonneg_right hamgm hv1p_pos.le
  rw [hmul, hmul_lhs] at hscaled
  rw [le_div_iff₀ h1p_pos]
  linarith

private lemma rpow_sub_rpow_le_div_rpow {u v p : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    v ^ (1 - p) - u ^ (1 - p) ≤ (v - u) / v ^ p := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have huv_nn : 0 ≤ u / v := div_nonneg hu hv.le
  have huv_le : u / v ≤ 1 := (div_le_one hv).mpr huv
  have hx_le : u / v ≤ (u / v) ^ (1 - p) := by
    rcases huv_nn.eq_or_lt with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow h1p_pos.ne']
    · simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hx_pos huv_le (by linarith : 1 - p ≤ 1)
  have h1m : 1 - (u / v) ^ (1 - p) ≤ 1 - u / v := by linarith
  have hv1p_pos : 0 < v ^ (1 - p) := Real.rpow_pos_of_pos hv (1 - p)
  have hscaled := mul_le_mul_of_nonneg_right h1m hv1p_pos.le
  have hmul : (u / v) ^ (1 - p) * v ^ (1 - p) = u ^ (1 - p) := by
    rw [← Real.mul_rpow huv_nn hv.le, div_mul_cancel₀ u hv.ne']
  have hleft : (1 - (u / v) ^ (1 - p)) * v ^ (1 - p) = v ^ (1 - p) - u ^ (1 - p) := by
    rw [sub_mul, one_mul, hmul]
  have hright : (1 - u / v) * v ^ (1 - p) = (v - u) / v ^ p := by
    calc
      (1 - u / v) * v ^ (1 - p) = (v - u) * (v ^ (1 - p) / v) := by field_simp [hv.ne']
      _ = (v - u) * (v ^ p)⁻¹ := by rw [rpow_sub_div_mul_eq hv]
      _ = (v - u) / v ^ p := (div_eq_mul_inv _ _).symm
  rwa [hleft, hright] at hscaled

/-- Lower bound for McMahan–Streeter fractional-power cumulative sums of ratios:
for $0 < p < 1$, a nonnegative sequence $(c_i)$, and $n \in \mathbb{N}$,
$\bigl(\sum_{i=0}^{n-1} c_i\bigr)^{1 - p} \le
\sum_{i=0}^{n-1} c_i / \bigl(\sum_{j=0}^{i} c_j\bigr)^p$. -/
theorem sum_range_rpow_le_sum_div_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i) ^ (1 - p) ≤
      ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ p := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  induction n with
  | zero => simp [Real.zero_rpow h1p_pos.ne']
  | succ k ih =>
    set S_k : ℝ := ∑ i ∈ Finset.range k, c i
    have hSk : 0 ≤ S_k := Finset.sum_nonneg fun i _ ↦ hc i
    rw [Finset.sum_range_succ (fun i ↦ c i / _) k, Finset.sum_range_succ c k]
    change (S_k + c k) ^ (1 - p) ≤ _ + c k / (S_k + c k) ^ p
    rcases (add_nonneg hSk (hc k)).eq_or_lt with hzero | hpos
    · have hck0 : c k = 0 := by linarith [hc k]
      have hSk0 : S_k = 0 := by linarith
      rw [hSk0, hck0, add_zero, Real.zero_rpow h1p_pos.ne', zero_div, add_zero]
      rw [hSk0, Real.zero_rpow h1p_pos.ne'] at ih
      exact ih
    · have hstep := rpow_sub_rpow_le_div_rpow hSk (le_add_of_nonneg_right (hc k)) hpos hp0.le hp1
      rw [add_sub_cancel_left] at hstep
      linarith

/-- Upper bound for McMahan–Streeter fractional-power cumulative sums of ratios:
for $0 < p < 1$, a nonnegative sequence $(c_i)$, and $n \in \mathbb{N}$,
$\sum_{i=0}^{n-1} c_i / \bigl(\sum_{j=0}^{i} c_j\bigr)^p \le
(1 - p)^{-1} \bigl(\sum_{i=0}^{n-1} c_i\bigr)^{1 - p}$. -/
theorem sum_range_div_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ p ≤
      (1 / (1 - p)) * (∑ i ∈ Finset.range n, c i) ^ (1 - p) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hmain :
      ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ p ≤
        (∑ i ∈ Finset.range n, c i) ^ (1 - p) / (1 - p) := by
    induction n with
    | zero => simp [Real.zero_rpow h1p_pos.ne']
    | succ k ih =>
      set S_k : ℝ := ∑ i ∈ Finset.range k, c i
      have hSk : 0 ≤ S_k := Finset.sum_nonneg fun i _ ↦ hc i
      rw [Finset.sum_range_succ (fun i ↦ c i / _) k, Finset.sum_range_succ c k]
      change _ + c k / (S_k + c k) ^ p ≤ (S_k + c k) ^ (1 - p) / (1 - p)
      rcases (add_nonneg hSk (hc k)).eq_or_lt with hzero | hpos
      · have hck0 : c k = 0 := by linarith [hc k]
        have hSk0 : S_k = 0 := by linarith
        rw [hSk0, hck0, add_zero, Real.zero_rpow h1p_pos.ne', zero_div, add_zero, zero_div]
        rw [hSk0, Real.zero_rpow h1p_pos.ne', zero_div] at ih
        exact ih
      · have hstep := div_rpow_le_sub_div hSk hpos hp0 hp1
        rw [add_sub_cancel_left] at hstep
        have hadd : S_k ^ (1 - p) / (1 - p) +
            ((S_k + c k) ^ (1 - p) - S_k ^ (1 - p)) / (1 - p) =
            (S_k + c k) ^ (1 - p) / (1 - p) := by ring
        linarith
  simpa [one_div, div_eq_mul_inv, mul_comm] using hmain

/-- Two-sided McMahan–Streeter fractional-power cumulative sum bound for $0 < p < 1$ and
nonnegative $(c_i)$ over $0 \le i < n$. -/
theorem sum_range_div_rpow_two_sided {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i) ^ (1 - p) ≤
        ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ p ∧
      ∑ i ∈ Finset.range n, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ p ≤
        (1 / (1 - p)) * (∑ i ∈ Finset.range n, c i) ^ (1 - p) :=
  ⟨sum_range_rpow_le_sum_div_rpow hp0 hp1 hc n, sum_range_div_rpow_le hp0 hp1 hc n⟩

private lemma sum_Ico_div_rpow_eq_sum_range (p : ℝ) (c : ℕ → ℝ) (s T : ℕ) :
    ∑ i ∈ Finset.Ico s T, c i / (∑ j ∈ Finset.Icc s i, c j) ^ p =
      ∑ k ∈ Finset.range (T - s),
        c (s + k) / (∑ j ∈ Finset.range (k + 1), c (s + j)) ^ p := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hset : Finset.Icc s (s + k) = Finset.Ico s (s + k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range, show s + k + 1 - s = k + 1 by omega]

/-- Shifted lower bound for McMahan–Streeter fractional-power cumulative sums of ratios over
$[s, T)$: for $0 < p < 1$ and nonnegative $(c_i)$,
$\bigl(\sum_{i = s}^{T - 1} c_i\bigr)^{1 - p} \le
\sum_{i = s}^{T - 1} c_i / \bigl(\sum_{j = s}^{i} c_j\bigr)^p$. -/
theorem sum_Ico_rpow_le_sum_div_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (s T : ℕ) :
    (∑ i ∈ Finset.Ico s T, c i) ^ (1 - p) ≤
      ∑ i ∈ Finset.Ico s T, c i / (∑ j ∈ Finset.Icc s i, c j) ^ p := by
  rw [sum_Ico_div_rpow_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  exact sum_range_rpow_le_sum_div_rpow hp0 hp1 (fun k ↦ hc (s + k)) (T - s)

/-- Shifted upper bound for McMahan–Streeter fractional-power cumulative sums of ratios over
$[s, T)$: for $0 < p < 1$ and nonnegative $(c_i)$,
$\sum_{i = s}^{T - 1} c_i / \bigl(\sum_{j = s}^{i} c_j\bigr)^p \le
(1 - p)^{-1} \bigl(\sum_{i = s}^{T - 1} c_i\bigr)^{1 - p}$. -/
theorem sum_Ico_div_rpow_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i) (s T : ℕ) :
    ∑ i ∈ Finset.Ico s T, c i / (∑ j ∈ Finset.Icc s i, c j) ^ p ≤
      (1 / (1 - p)) * (∑ i ∈ Finset.Ico s T, c i) ^ (1 - p) := by
  rw [sum_Ico_div_rpow_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  exact sum_range_div_rpow_le hp0 hp1 (fun k ↦ hc (s + k)) (T - s)

end McMahanStreeter

/-! ### 2. Young-exponent decoupling and minimum-power bounds -/

section YoungDecoupling

/-- Young's inequality decoupling $K S^p$ into $K^{q/(q-p)}$ and $\varepsilon S^q$ for exponents
$0 < p < q$, tolerance $\varepsilon > 0$, and $K, S \ge 0$. -/
theorem mul_rpow_le_young {p q ε K S : ℝ} (hp : 0 < p) (hpq : p < q) (hε : 0 < ε)
    (hK : 0 ≤ K) (hS : 0 ≤ S) :
    K * S ^ p ≤
      ((q - p) / q) * (p / (q * ε)) ^ (p / (q - p)) * K ^ (q / (q - p)) + ε * S ^ q := by
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  set r₁ : ℝ := q / (q - p)
  set r₂ : ℝ := q / p
  have hconj : r₁.HolderConjugate r₂ :=
    ⟨by dsimp only [r₁, r₂]; rw [inv_div, inv_div]; field_simp [hq.ne']; ring,
      div_pos hq hqp, div_pos hq hp⟩
  have hcoef_nn : 0 ≤ p / (q * ε) := div_nonneg hp.le (mul_pos hq hε).le
  have hcoef2_nn : 0 ≤ q * ε / p := div_nonneg (mul_pos hq hε).le hp.le
  set a : ℝ := K * (p / (q * ε)) ^ (p / q)
  set b : ℝ := (q * ε / p) ^ (p / q) * S ^ p
  have hyoung := Real.young_inequality_of_nonneg (a := a) (b := b)
    (mul_nonneg hK (Real.rpow_nonneg hcoef_nn _))
    (mul_nonneg (Real.rpow_nonneg hcoef2_nn _) (Real.rpow_nonneg hS _)) hconj
  have hab : a * b = K * S ^ p := by
    dsimp only [a, b]
    have hprod_pow : (p / (q * ε)) ^ (p / q) * (q * ε / p) ^ (p / q) = 1 := by
      rw [← Real.mul_rpow hcoef_nn hcoef2_nn,
        show p / (q * ε) * (q * ε / p) = 1 by field_simp [hp.ne', hq.ne', hε.ne'],
        Real.one_rpow]
    calc
      K * (p / (q * ε)) ^ (p / q) * ((q * ε / p) ^ (p / q) * S ^ p)
          = K * ((p / (q * ε)) ^ (p / q) * (q * ε / p) ^ (p / q)) * S ^ p := by ring
      _ = K * S ^ p := by rw [hprod_pow, mul_one]
  have har₁ : a ^ r₁ / r₁ =
      ((q - p) / q) * (p / (q * ε)) ^ (p / (q - p)) * K ^ (q / (q - p)) := by
    dsimp only [a]
    rw [Real.mul_rpow hK (Real.rpow_nonneg hcoef_nn _), ← Real.rpow_mul hcoef_nn,
      show p / q * r₁ = p / (q - p) by dsimp only [r₁]; field_simp [hq.ne', hqp.ne'],
      div_eq_mul_inv, ← one_div, show 1 / r₁ = (q - p) / q by dsimp only [r₁]; rw [one_div_div]]
    ring
  have hbr₂ : b ^ r₂ / r₂ = ε * S ^ q := by
    dsimp only [b]
    rw [Real.mul_rpow (Real.rpow_nonneg hcoef2_nn _) (Real.rpow_nonneg hS _),
      ← Real.rpow_mul hcoef2_nn, ← Real.rpow_mul hS,
      show p / q * r₂ = 1 by dsimp only [r₂]; field_simp [hp.ne', hq.ne'],
      Real.rpow_one, show p * r₂ = q by dsimp only [r₂]; field_simp [hp.ne']]
    dsimp only [r₂]; field_simp [hp.ne', hq.ne']
  dsimp only [r₁] at har₁
  rw [hab, har₁, hbr₂] at hyoung
  exact hyoung

/-- Two-regime Young decoupling of $K A^p$ into $\varepsilon \min(A, A^{1 - \alpha})$ for
$\alpha > 0$, $0 < p < 1 - \alpha$, $\varepsilon > 0$, and $K, A \ge 0$. -/
theorem mul_rpow_le_const_add_min {α p ε K A : ℝ} (hα : 0 < α) (hp : 0 < p) (hpq : p < 1 - α)
    (hε : 0 < ε) (hK : 0 ≤ K) (hA : 0 ≤ A) :
    K * A ^ p ≤
      (((1 - p) * (p / ε) ^ (p / (1 - p)) * K ^ (1 / (1 - p))) +
        ((1 - α - p) / (1 - α)) * (p / ((1 - α) * ε)) ^ (p / (1 - α - p)) *
          K ^ ((1 - α) / (1 - α - p))) +
        ε * min A (A ^ (1 - α)) := by
  have h1α_pos : 0 < 1 - α := hp.trans hpq
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1αmp_pos : 0 < 1 - α - p := sub_pos.mpr hpq
  have hc1_nn : 0 ≤ (1 - p) * (p / ε) ^ (p / (1 - p)) * K ^ (1 / (1 - p)) := by positivity
  have hc2_nn : 0 ≤ ((1 - α - p) / (1 - α)) *
      (p / ((1 - α) * ε)) ^ (p / (1 - α - p)) * K ^ ((1 - α) / (1 - α - p)) := by positivity
  rcases le_total A 1 with hA1 | h1A
  · have hy := mul_rpow_le_young hp (by linarith : p < 1) hε hK hA
    rw [Real.rpow_one, one_mul, div_one] at hy
    rw [min_rpow_eq_left_of_le_one hA hA1 hα.le (by linarith)]
    linarith
  · have hy := mul_rpow_le_young hp hpq hε hK hA
    rw [min_rpow_eq_right_of_one_le h1A hα.le]
    linarith

/-- Square-root domination by the maximum of fractional powers of $\Gamma = \min(A, A^{1 - \alpha})$
for $0 \le \alpha < 1$ and $A \ge 0$. -/
theorem sqrt_le_max_rpow_min {α A : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 ≤ A) :
    Real.sqrt A ≤
      max (min A (A ^ (1 - α)) ^ (1 / 2 : ℝ))
        (min A (A ^ (1 - α)) ^ (1 / (2 * (1 - α)))) := by
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  rw [Real.sqrt_eq_rpow]
  rcases le_total A 1 with hA1 | h1A
  · rw [min_rpow_eq_left_of_le_one hA hA1 hα0 hα1]
    exact le_max_left _ _
  · rw [min_rpow_eq_right_of_one_le h1A hα0]
    conv_rhs => rhs; rw [← Real.rpow_mul hA,
      show (1 - α) * (1 / (2 * (1 - α))) = 1 / 2 by field_simp [h1α_pos.ne']]
    exact le_max_right _ _

/-- Additive square-root domination $\sqrt{A} \le \Gamma^{1/2} + \Gamma^{1/(2(1 - \alpha))}$ where
$\Gamma = \min(A, A^{1 - \alpha})$, for $0 \le \alpha < 1$ and $A \ge 0$. -/
theorem sqrt_le_rpow_min_add_rpow_min {α A : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hA : 0 ≤ A) :
    Real.sqrt A ≤
      min A (A ^ (1 - α)) ^ (1 / 2 : ℝ) + min A (A ^ (1 - α)) ^ (1 / (2 * (1 - α))) := by
  have hΓ_nn : 0 ≤ min A (A ^ (1 - α)) := le_min hA (Real.rpow_nonneg hA _)
  exact (sqrt_le_max_rpow_min hα0 hα1 hA).trans
    (max_le (le_add_of_nonneg_right (Real.rpow_nonneg hΓ_nn _))
      (le_add_of_nonneg_left (Real.rpow_nonneg hΓ_nn _)))

end YoungDecoupling

/-! ### 3. Two-stage adaptive clipped stepsize -/

section AdaptiveClippedStep

/-- Two-stage adaptive clipped stepsize: equals $M^{-1}$ while the cumulative sum
$\sum_{i=0}^{t} a_i \le M$, and switches to
$M^{-(1 - \alpha)} \bigl(\sum_{i=0}^{t} a_i\bigr)^{-\alpha}$ once $M$ is exceeded. -/
noncomputable def adaptiveClippedStep (M α : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  if ∑ i ∈ Finset.range (t + 1), a i ≤ M then M⁻¹
  else M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)

/-- Definitional unfolding of the two-stage adaptive clipped stepsize. -/
theorem adaptiveClippedStep_def (M α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    adaptiveClippedStep M α a t =
      if ∑ i ∈ Finset.range (t + 1), a i ≤ M then M⁻¹
      else M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α) := rfl

/-- Nonnegativity of the two-stage adaptive clipped stepsize for $M \ge 0$ and $(a_i) \ge 0$. -/
theorem adaptiveClippedStep_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (t : ℕ) :
    0 ≤ adaptiveClippedStep M α a t := by
  rw [adaptiveClippedStep_def]
  split_ifs
  · exact inv_nonneg.mpr hM
  · exact mul_nonneg (Real.rpow_nonneg hM _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ha i) _)

/-- Strict positivity of the two-stage adaptive clipped stepsize whenever $M > 0$. -/
theorem adaptiveClippedStep_pos {M : ℝ} (hM : 0 < M) (α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    0 < adaptiveClippedStep M α a t := by
  rw [adaptiveClippedStep_def]
  split_ifs with hle
  · exact inv_pos.mpr hM
  · exact mul_pos (Real.rpow_pos_of_pos hM _)
      (Real.rpow_pos_of_pos (hM.trans (not_le.mp hle)) _)

/-- Uniform upper envelope $\eta_t \le M^{-1}$ for the two-stage adaptive clipped stepsize when
$M > 0$ and $\alpha \ge 0$. -/
theorem adaptiveClippedStep_le_inv {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) (a : ℕ → ℝ) (t : ℕ) :
    adaptiveClippedStep M α a t ≤ M⁻¹ := by
  rw [adaptiveClippedStep_def]
  split_ifs with hle
  · exact le_rfl
  · have hpow := Real.rpow_le_rpow_of_nonpos hM (not_le.mp hle).le (neg_nonpos.mpr hα)
    calc
      M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)
          ≤ M ^ (-(1 - α)) * M ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM.le _)
      _ = M⁻¹ := rpow_neg_one_sub_mul_rpow_neg hM α

/-- Antitonicity of the two-stage adaptive clipped stepsize in time $t$ for $M > 0$, $\alpha \ge 0$,
and nonnegative $(a_i)$. -/
theorem adaptiveClippedStep_antitone {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    Antitone (adaptiveClippedStep M α a) := by
  intro t₁ t₂ ht
  have hS_le : ∑ i ∈ Finset.range (t₁ + 1), a i ≤ ∑ i ∈ Finset.range (t₂ + 1), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ ht))
      fun i _ _ ↦ ha i
  rw [adaptiveClippedStep_def, adaptiveClippedStep_def]
  by_cases h1 : ∑ i ∈ Finset.range (t₁ + 1), a i ≤ M <;>
    by_cases h2 : ∑ i ∈ Finset.range (t₂ + 1), a i ≤ M
  · simp only [h1, h2, ↓reduceIte, le_rfl]
  · simp only [h1, h2, ↓reduceIte]
    have hpow := Real.rpow_le_rpow_of_nonpos hM (not_le.mp h2).le (neg_nonpos.mpr hα)
    calc
      M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t₂ + 1), a i) ^ (-α)
          ≤ M ^ (-(1 - α)) * M ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM.le _)
      _ = M⁻¹ := rpow_neg_one_sub_mul_rpow_neg hM α
  · exact absurd (hS_le.trans h2) h1
  · simp only [h1, h2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hM.trans (not_le.mp h1)) hS_le (neg_nonpos.mpr hα))
      (Real.rpow_nonneg hM.le _)

/-- Minimum characterization of the two-stage adaptive clipped stepsize when $M > 0$,
$\alpha \ge 0$, and the partial sum $\sum_{i=0}^t a_i > 0$. -/
theorem adaptiveClippedStep_eq_min {M α : ℝ} (hM : 0 < M) (hα : 0 ≤ α) {a : ℕ → ℝ} {t : ℕ}
    (hS : 0 < ∑ i ∈ Finset.range (t + 1), a i) :
    adaptiveClippedStep M α a t =
      min M⁻¹ (M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)) := by
  rw [adaptiveClippedStep_def]
  split_ifs with hle
  · refine (min_eq_left ?_).symm
    have hpow := Real.rpow_le_rpow_of_nonpos hS hle (neg_nonpos.mpr hα)
    calc
      M⁻¹ = M ^ (-(1 - α)) * M ^ (-α) := (rpow_neg_one_sub_mul_rpow_neg hM α).symm
      _ ≤ M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM.le _)
  · refine (min_eq_right ?_).symm
    have hpow := Real.rpow_le_rpow_of_nonpos hM (not_le.mp hle).le (neg_nonpos.mpr hα)
    calc
      M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)
          ≤ M ^ (-(1 - α)) * M ^ (-α) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hM.le _)
      _ = M⁻¹ := rpow_neg_one_sub_mul_rpow_neg hM α

/-- First time $s < T$ at which the cumulative sum $\sum_{i=0}^s a_i$ exceeds $M$, or $T$ if no
such index exists. -/
noncomputable def adaptiveClippedCutoff (M : ℝ) (a : ℕ → ℝ) (T : ℕ) : ℕ := by
  classical
  exact if h : ∃ s < T, M < ∑ i ∈ Finset.range (s + 1), a i then Nat.find h else T

/-- Definitional characterization of the adaptive clipped cutoff index. -/
theorem adaptiveClippedCutoff_def (M : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    adaptiveClippedCutoff M a T = by
      classical
      exact if h : ∃ s < T, M < ∑ i ∈ Finset.range (s + 1), a i then Nat.find h else T := rfl

@[simp, grind =]
theorem adaptiveClippedCutoff_zero (M : ℝ) (a : ℕ → ℝ) :
    adaptiveClippedCutoff M a 0 = 0 := by
  classical
  simp [adaptiveClippedCutoff_def]

/-- The adaptive clipped cutoff index never exceeds the horizon $T$. -/
theorem adaptiveClippedCutoff_le (M : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    adaptiveClippedCutoff M a T ≤ T := by
  classical
  rw [adaptiveClippedCutoff_def]
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

private lemma sum_range_succ_le_of_lt_cutoff {M : ℝ} {a : ℕ → ℝ} {T t : ℕ}
    (ht : t < adaptiveClippedCutoff M a T) :
    ∑ i ∈ Finset.range (t + 1), a i ≤ M := by
  classical
  have ht_lt_T : t < T := lt_of_lt_of_le ht (adaptiveClippedCutoff_le M a T)
  rw [adaptiveClippedCutoff_def] at ht
  split_ifs at ht with h
  · have hmin := Nat.find_min h ht
    push Not at hmin
    exact hmin ht_lt_T
  · push Not at h
    exact h t ht_lt_T

private lemma sum_range_gt_of_cutoff_lt {M : ℝ} {a : ℕ → ℝ} {T : ℕ}
    (hs : adaptiveClippedCutoff M a T < T) :
    M < ∑ i ∈ Finset.range (adaptiveClippedCutoff M a T + 1), a i := by
  classical
  rw [adaptiveClippedCutoff_def] at hs ⊢
  split_ifs at hs with h
  · simp only [h, ↓reduceDIte]
    exact (Nat.find_spec h).2
  · exact absurd hs (lt_irrefl T)

/-- Cumulative sum prior to the cutoff index is bounded by $M$ whenever $M \ge 0$. -/
theorem sum_range_lt_cutoff_le {M : ℝ} (hM : 0 ≤ M) (a : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range (adaptiveClippedCutoff M a T), a i ≤ M := by
  cases hs : adaptiveClippedCutoff M a T with
  | zero => simpa using hM
  | succ k => exact sum_range_succ_le_of_lt_cutoff (by omega : k < adaptiveClippedCutoff M a T)

/-- Before the cutoff index, the two-stage adaptive clipped stepsize equals $M^{-1}$. -/
theorem adaptiveClippedStep_eq_inv_of_lt_cutoff {M α : ℝ} {a : ℕ → ℝ} {T t : ℕ}
    (ht : t < adaptiveClippedCutoff M a T) :
    adaptiveClippedStep M α a t = M⁻¹ := by
  rw [adaptiveClippedStep_def]
  split_ifs with h
  · rfl
  · exact absurd (sum_range_succ_le_of_lt_cutoff ht) h

/-- From the cutoff index onward (for $t < T$), under nonnegativity of $(a_i)$, the two-stage
adaptive clipped stepsize takes the unclipped power form. -/
theorem adaptiveClippedStep_eq_rpow_of_cutoff_le {M α : ℝ} {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    {T t : ℕ} (hs : adaptiveClippedCutoff M a T ≤ t) (ht : t < T) :
    adaptiveClippedStep M α a t =
      M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α) := by
  have hgt_s := sum_range_gt_of_cutoff_lt (lt_of_le_of_lt hs ht)
  have hmono : ∑ i ∈ Finset.range (adaptiveClippedCutoff M a T + 1), a i ≤
      ∑ i ∈ Finset.range (t + 1), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hs))
      fun i _ _ ↦ ha i
  have hgt_t : M < ∑ i ∈ Finset.range (t + 1), a i := hgt_s.trans_le hmono
  rw [adaptiveClippedStep_def]
  split_ifs with h
  · exact absurd h hgt_t.not_ge
  · rfl

private lemma sum_range_split_at_cutoff (f : ℕ → ℝ) (M : ℝ) (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, f t =
      ∑ t ∈ Finset.range (adaptiveClippedCutoff M a T), f t +
        ∑ t ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, f t :=
  (Finset.sum_range_add_sum_Ico f (adaptiveClippedCutoff_le M a T)).symm

/-- Two-stage lower bound for the weighted sum $\sum_{t=0}^{T-1} \eta_t a_t$ of the adaptive
clipped stepsize: for $M > 0$, $0 < \alpha < 1$, and nonnegative $(a_i)$, letting $s$ be the cutoff
index and $A = M^{-1} \sum_{i = s}^{T - 1} a_i$,
$M^{-1} \sum_{i=0}^{s-1} a_i + \tfrac{1}{2} \min(A, A^{1-\alpha}) \le
\sum_{t=0}^{T-1} \eta_t a_t$. -/
theorem sum_range_adaptiveClippedStep_mul_ge {M α : ℝ} (hM : 0 < M) (hα0 : 0 < α)
    (hα1 : α < 1) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    M⁻¹ * (∑ i ∈ Finset.range (adaptiveClippedCutoff M a T), a i) +
        (1 / 2 : ℝ) *
          min (M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i)
            ((M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i) ^ (1 - α)) ≤
      ∑ t ∈ Finset.range T, adaptiveClippedStep M α a t * a t := by
  set s : ℕ := adaptiveClippedCutoff M a T
  set S₁ : ℝ := ∑ i ∈ Finset.range s, a i
  set B : ℝ := ∑ i ∈ Finset.Ico s T, a i
  set A : ℝ := M⁻¹ * B
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hS₁_le : S₁ ≤ M := sum_range_lt_cutoff_le hM.le a T
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hM.le) (Finset.sum_nonneg fun i _ ↦ ha i)
  have hsplit :
      ∑ t ∈ Finset.range T, adaptiveClippedStep M α a t * a t =
        M⁻¹ * S₁ + ∑ t ∈ Finset.Ico s T, adaptiveClippedStep M α a t * a t := by
    rw [sum_range_split_at_cutoff (fun t ↦ adaptiveClippedStep M α a t * a t) M a T]
    congr 1
    calc
      ∑ t ∈ Finset.range s, adaptiveClippedStep M α a t * a t
          = ∑ t ∈ Finset.range s, M⁻¹ * a t :=
              Finset.sum_congr rfl fun t ht ↦ by
                rw [adaptiveClippedStep_eq_inv_of_lt_cutoff (Finset.mem_range.mp ht)]
      _ = M⁻¹ * S₁ := (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  refine add_le_add le_rfl ?_
  have htwo_pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-α) := by
    simpa [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -1 ≤ -α)
  by_cases hsT : s = T
  · have hIco : Finset.Ico s T = ∅ := by rw [hsT, Finset.Ico_self]
    have hA0 : A = 0 := by simp [A, B, hIco]
    simp [hIco, hA0, Real.zero_rpow h1α_pos.ne']
  · have hstep_bound : ∀ t ∈ Finset.Ico s T,
        M⁻¹ * (2 : ℝ) ^ (-α) * (max 1 A) ^ (-α) * a t ≤
          adaptiveClippedStep M α a t * a t := by
      intro t ht
      have hst : s ≤ t := (Finset.mem_Ico.mp ht).1
      have htT : t < T := (Finset.mem_Ico.mp ht).2
      rw [adaptiveClippedStep_eq_rpow_of_cutoff_le ha hst htT]
      refine mul_le_mul_of_nonneg_right ?_ (ha t)
      have hpart_le : ∑ i ∈ Finset.range (t + 1), a i ≤ M * (1 + A) := by
        have hsum_split : ∑ i ∈ Finset.range (t + 1), a i = S₁ + ∑ i ∈ Finset.Ico s (t + 1), a i :=
          (Finset.sum_range_add_sum_Ico a (hst.trans (Nat.le_succ t))).symm
        have htail_le : ∑ i ∈ Finset.Ico s (t + 1), a i ≤ B :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Nat.succ_le_of_lt htT)) fun i _ _ ↦ ha i
        have hMA : M * A = B := by dsimp only [A]; field_simp [hM.ne']
        linarith
      have h1A_le : 1 + A ≤ 2 * max 1 A := by
        linarith [le_max_left (1 : ℝ) A, le_max_right (1 : ℝ) A]
      have hsum_gt : M < ∑ i ∈ Finset.range (t + 1), a i := by
        have hgt_s := sum_range_gt_of_cutoff_lt (lt_of_le_of_lt hst htT)
        have hmono := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hst)) fun i _ _ ↦ ha i
        exact hgt_s.trans_le hmono
      have hmax_pos : 0 < max 1 A := lt_of_lt_of_le zero_lt_one (le_max_left 1 A)
      have hpow_ge := Real.rpow_le_rpow_of_nonpos (hM.trans hsum_gt)
        (hpart_le.trans (mul_le_mul_of_nonneg_left h1A_le hM.le)) (neg_nonpos.mpr hα0.le)
      have hpow_eq : (M * (2 * max 1 A)) ^ (-α) =
          M ^ (-α) * (2 : ℝ) ^ (-α) * (max 1 A) ^ (-α) := by
        rw [Real.mul_rpow hM.le (by positivity), Real.mul_rpow (by norm_num) hmax_pos.le]
        ring
      calc
        M⁻¹ * (2 : ℝ) ^ (-α) * (max 1 A) ^ (-α)
            = M ^ (-(1 - α)) * (M ^ (-α) * (2 : ℝ) ^ (-α) * (max 1 A) ^ (-α)) := by
                rw [← rpow_neg_one_sub_mul_rpow_neg hM α]; ring
        _ = M ^ (-(1 - α)) * (M * (2 * max 1 A)) ^ (-α) := by rw [← hpow_eq]
        _ ≤ M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α) :=
              mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg hM.le _)
    have hsum_ge :
        (2 : ℝ) ^ (-α) * (max 1 A) ^ (-α) * A ≤
          ∑ t ∈ Finset.Ico s T, adaptiveClippedStep M α a t * a t := by
      have h := Finset.sum_le_sum hstep_bound
      rw [← Finset.mul_sum] at h
      refine le_trans (le_of_eq ?_) h
      dsimp only [A, B]; ring
    have hhalf_ge :
        (1 / 2 : ℝ) * ((max 1 A) ^ (-α) * A) ≤
          ∑ t ∈ Finset.Ico s T, adaptiveClippedStep M α a t * a t := by
      have hnn : 0 ≤ (max 1 A) ^ (-α) * A := mul_nonneg (Real.rpow_nonneg (by positivity) _) hA_nn
      exact (mul_le_mul_of_nonneg_right htwo_pow hnn).trans (by simpa [mul_assoc] using hsum_ge)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hhalf_ge
    rcases le_total A 1 with hA1 | h1A
    · rw [min_rpow_eq_left_of_le_one hA_nn hA1 hα0.le hα1, max_eq_left hA1,
        Real.one_rpow, one_mul]
    · have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one h1A
      rw [min_rpow_eq_right_of_one_le h1A hα0.le, max_eq_right h1A]
      exact (calc
        A ^ (1 - α) = A ^ (-α) * A ^ (1 : ℝ) := by rw [← Real.rpow_add hA_pos]; congr 1; ring
        _ = A ^ (-α) * A := by rw [Real.rpow_one]).le

/-- Upper bound for higher-order weighted sums $\sum_{t=0}^{T-1} \eta_t^k a_t$ of the adaptive
clipped stepsize: for $k \ge 1$, $M > 0$, $\alpha > 0$, $k \alpha < 1$, and nonnegative $(a_i)$,
$\sum_{t=0}^{T-1} \eta_t^k a_t \le M^{1 - k} \bigl(1 + (1 - k \alpha)^{-1} A^{1 - k \alpha}\bigr)$,
where $A = M^{-1} \sum_{i = s}^{T - 1} a_i$. -/
theorem sum_range_adaptiveClippedStep_pow_mul_le {k : ℕ} (hk : 1 ≤ k) {M α : ℝ} (hM : 0 < M)
    (hα0 : 0 < α) (hkα : (k : ℝ) * α < 1) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ k * a t ≤
      M ^ (1 - (k : ℝ)) *
        (1 + (1 / (1 - (k : ℝ) * α)) *
          (M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i) ^ (1 - (k : ℝ) * α)) := by
  set s : ℕ := adaptiveClippedCutoff M a T
  set S₁ : ℝ := ∑ i ∈ Finset.range s, a i
  set c : ℕ → ℝ := fun i ↦ M⁻¹ * a i
  have hc : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (inv_nonneg.mpr hM.le) (ha i)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hp0 : 0 < (k : ℝ) * α := mul_pos hk_pos hα0
  have hM1k_nn : 0 ≤ M ^ (1 - (k : ℝ)) := Real.rpow_nonneg hM.le _
  rw [sum_range_split_at_cutoff (fun t ↦ (adaptiveClippedStep M α a t) ^ k * a t) M a T]
  have hhead :
      ∑ t ∈ Finset.range s, (adaptiveClippedStep M α a t) ^ k * a t ≤ M ^ (1 - (k : ℝ)) := by
    calc
      ∑ t ∈ Finset.range s, (adaptiveClippedStep M α a t) ^ k * a t
          = ∑ t ∈ Finset.range s, (M⁻¹) ^ k * a t :=
              Finset.sum_congr rfl fun t ht ↦ by
                rw [adaptiveClippedStep_eq_inv_of_lt_cutoff (Finset.mem_range.mp ht)]
      _ = (M⁻¹) ^ k * S₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ (M⁻¹) ^ k * M :=
          mul_le_mul_of_nonneg_left (sum_range_lt_cutoff_le hM.le a T)
            (pow_nonneg (inv_nonneg.mpr hM.le) k)
      _ = M ^ (1 - (k : ℝ)) := by
          rw [← Real.rpow_natCast (M⁻¹) k, ← Real.rpow_neg_one M, ← Real.rpow_mul hM.le]
          conv_lhs => rhs; rw [← Real.rpow_one M]
          rw [← Real.rpow_add hM]
          congr 1; ring
  have htail_term : ∀ t ∈ Finset.Ico s T,
      (adaptiveClippedStep M α a t) ^ k * a t ≤
        M ^ (1 - (k : ℝ)) * (c t / (∑ j ∈ Finset.Icc s t, c j) ^ ((k : ℝ) * α)) := by
    intro t ht
    have hst : s ≤ t := (Finset.mem_Ico.mp ht).1
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    rw [adaptiveClippedStep_eq_rpow_of_cutoff_le ha hst htT]
    set B_t : ℝ := ∑ j ∈ Finset.Icc s t, a j
    have hB_t_nn : 0 ≤ B_t := Finset.sum_nonneg fun j _ ↦ ha j
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ ha i
    have hsum_eq : ∑ i ∈ Finset.range (t + 1), a i = S₁ + B_t := by
      have hIcc : Finset.Ico s (t + 1) = Finset.Icc s t := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [← Finset.sum_range_add_sum_Ico a (hst.trans (Nat.le_succ t)), hIcc]
    have hB_t_pos : 0 < B_t := by
      have hgt := sum_range_gt_of_cutoff_lt (lt_of_le_of_lt hst htT)
      have hmono := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hst)) fun i _ _ ↦ ha i
      have hS₁_le : S₁ ≤ M := sum_range_lt_cutoff_le hM.le a T
      linarith
    have hBt_le_sum : B_t ≤ ∑ i ∈ Finset.range (t + 1), a i := by linarith
    have hpowk : (M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)) ^ k ≤
        (M ^ (-(1 - α)) * B_t ^ (-α)) ^ k := by
      have hpow_le := Real.rpow_le_rpow_of_nonpos hB_t_pos hBt_le_sum (neg_nonpos.mpr hα0.le)
      have hbase := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hM.le (-(1 - α)))
      have hnn := mul_nonneg (Real.rpow_nonneg hM.le (-(1 - α)))
        (Real.rpow_nonneg (hB_t_pos.le.trans hBt_le_sum) (-α))
      exact pow_le_pow_left₀ hnn hbase k
    refine (mul_le_mul_of_nonneg_right hpowk (ha t)).trans_eq ?_
    have hBt_c : B_t = M * ∑ j ∈ Finset.Icc s t, c j := by
      dsimp only [c, B_t]; rw [← Finset.mul_sum]; field_simp [hM.ne']
    have hsum_c_pos : 0 < ∑ j ∈ Finset.Icc s t, c j :=
      pos_of_mul_pos_right (hBt_c ▸ hB_t_pos) hM.le
    have ha_eq : a t = M * c t := by dsimp only [c]; field_simp [hM.ne']
    rw [← Real.rpow_natCast (M ^ (-(1 - α)) * B_t ^ (-α)) k,
      Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hB_t_nn _),
      ← Real.rpow_mul hM.le, ← Real.rpow_mul hB_t_nn, hBt_c,
      Real.mul_rpow hM.le hsum_c_pos.le, ha_eq,
      show -(1 - α) * (k : ℝ) = -(k : ℝ) * (1 - α) by ring,
      show -α * (k : ℝ) = -((k : ℝ) * α) by ring,
      Real.rpow_neg hsum_c_pos.le, div_eq_mul_inv]
    calc
      M ^ (-(k : ℝ) * (1 - α)) * (M ^ (-((k : ℝ) * α)) *
          ((∑ j ∈ Finset.Icc s t, c j) ^ ((k : ℝ) * α))⁻¹) * (M * c t)
          = (M ^ (-(k : ℝ) * (1 - α)) * M ^ (-((k : ℝ) * α)) * M) *
              (c t * ((∑ j ∈ Finset.Icc s t, c j) ^ ((k : ℝ) * α))⁻¹) := by ring
      _ = M ^ (1 - (k : ℝ)) * (c t * ((∑ j ∈ Finset.Icc s t, c j) ^ ((k : ℝ) * α))⁻¹) := by
            rw [rpow_one_sub_cast_cancel hM k]
  have htail :
      ∑ t ∈ Finset.Ico s T, (adaptiveClippedStep M α a t) ^ k * a t ≤
        M ^ (1 - (k : ℝ)) *
          ((1 / (1 - (k : ℝ) * α)) * (M⁻¹ * ∑ i ∈ Finset.Ico s T, a i) ^ (1 - (k : ℝ) * α)) := by
    have h1 := Finset.sum_le_sum htail_term
    rw [← Finset.mul_sum] at h1
    have h2 := sum_Ico_div_rpow_le hp0 hkα hc s T
    have hc_sum : ∑ i ∈ Finset.Ico s T, c i = M⁻¹ * ∑ i ∈ Finset.Ico s T, a i := by
      dsimp only [c]; rw [← Finset.mul_sum]
    rw [hc_sum] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM1k_nn)
  linarith

/-- Explicit absorption constant for the two-stage adaptive clipped stepsize decoupling with
tolerance $\varepsilon = 1 / 8$. -/
noncomputable def adaptiveClippedAbsorbConst (α Cbase KA KB : ℝ) : ℝ :=
  Cbase + KA + KB +
    ((3 * α * ((8 * (1 - 3 * α)) ^ ((1 - 3 * α) / (3 * α))) *
        (KA / (1 - 3 * α)) ^ (1 / (3 * α))) +
      ((2 * α) / (1 - α)) * ((8 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))) *
        (KA / (1 - 3 * α)) ^ ((1 - α) / (2 * α))) +
    ((2 * α * ((8 * (1 - 2 * α)) ^ ((1 - 2 * α) / (2 * α))) *
        (KB / (1 - 2 * α)) ^ (1 / (2 * α))) +
      (α / (1 - α)) * ((8 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) *
        (KB / (1 - 2 * α)) ^ ((1 - α) / α))

/-- Definitional unfolding of the two-stage adaptive clipped absorption constant. -/
theorem adaptiveClippedAbsorbConst_def (α Cbase KA KB : ℝ) :
    adaptiveClippedAbsorbConst α Cbase KA KB =
      Cbase + KA + KB +
        ((3 * α * ((8 * (1 - 3 * α)) ^ ((1 - 3 * α) / (3 * α))) *
            (KA / (1 - 3 * α)) ^ (1 / (3 * α))) +
          ((2 * α) / (1 - α)) * ((8 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))) *
            (KA / (1 - 3 * α)) ^ ((1 - α) / (2 * α))) +
        ((2 * α * ((8 * (1 - 2 * α)) ^ ((1 - 2 * α) / (2 * α))) *
            (KB / (1 - 2 * α)) ^ (1 / (2 * α))) +
          (α / (1 - α)) * ((8 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) *
            (KB / (1 - 2 * α)) ^ ((1 - α) / α)) := rfl

/-- Nonnegativity of the two-stage adaptive clipped absorption constant for $0 < \alpha < 1/3$ and
nonnegative coefficients. -/
theorem adaptiveClippedAbsorbConst_nonneg {α Cbase KA KB : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hCbase : 0 ≤ Cbase) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) :
    0 ≤ adaptiveClippedAbsorbConst α Cbase KA KB := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  rw [adaptiveClippedAbsorbConst_def]
  positivity

@[simp, grind =]
theorem adaptiveClippedAbsorbConst_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    adaptiveClippedAbsorbConst α 0 0 0 = 0 := by
  have h1α : 0 < 1 - α := by linarith
  have h3α : 1 / (3 * α) ≠ 0 := by positivity
  have h2α : (1 - α) / (2 * α) ≠ 0 := by positivity
  have h1_2α : 1 / (2 * α) ≠ 0 := by positivity
  have hα : (1 - α) / α ≠ 0 := by positivity
  rw [adaptiveClippedAbsorbConst_def]
  simp only [zero_div, Real.zero_rpow h3α, Real.zero_rpow h2α, Real.zero_rpow h1_2α,
    Real.zero_rpow hα, mul_zero, add_zero]

/-- Self-bounding absorption theorem for the two-stage adaptive clipped stepsize: from
$\sum \eta_t a_t \le C_{\mathrm{base}} + K_A M^2 \sum \eta_t^3 a_t + K_B \sum \eta_t^2 a_t$
with $M \ge 1$ and $0 < \alpha < 1/3$, both $M^{-1} S_1 \le C_0$ and
$\min(A, A^{1 - \alpha}) \le 4 C_0$ hold for the explicit constant $C_0$. -/
theorem adaptiveClippedStep_absorption {M α Cbase KA KB : ℝ} (hM : 1 ≤ M)
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ)
    (hbound :
      ∑ t ∈ Finset.range T, adaptiveClippedStep M α a t * a t ≤
        Cbase +
          KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 3 * a t +
          KB * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 2 * a t) :
    M⁻¹ * (∑ i ∈ Finset.range (adaptiveClippedCutoff M a T), a i) ≤
        adaptiveClippedAbsorbConst α Cbase KA KB ∧
      min (M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i)
          ((M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i) ^ (1 - α)) ≤
        4 * adaptiveClippedAbsorbConst α Cbase KA KB := by
  set s : ℕ := adaptiveClippedCutoff M a T
  set S₁ : ℝ := ∑ i ∈ Finset.range s, a i
  set A : ℝ := M⁻¹ * ∑ i ∈ Finset.Ico s T, a i
  set Γ : ℝ := min A (A ^ (1 - α))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h13α : 0 < 1 - 3 * α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hS₁_nn : 0 ≤ M⁻¹ * S₁ :=
    mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun i _ ↦ ha i)
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun i _ ↦ ha i)
  have hΓ_nn : 0 ≤ Γ := le_min hA_nn (Real.rpow_nonneg hA_nn _)
  have hlow := sum_range_adaptiveClippedStep_mul_ge hM_pos hα0 (by linarith : α < 1) ha T
  have hk3 := sum_range_adaptiveClippedStep_pow_mul_le (k := 3) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T
  have hk2 := sum_range_adaptiveClippedStep_pow_mul_le (k := 2) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T
  push_cast at hk3 hk2
  have hk3_scaled :
      KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 3 * a t ≤
        KA + (KA / (1 - 3 * α)) * A ^ (1 - 3 * α) := by
    have hmul := mul_le_mul_of_nonneg_left hk3 (mul_nonneg hKA (sq_nonneg M))
    have hcancel := rpow_one_sub_three_cancel (K := KA) hM_pos
    push_cast at hcancel
    calc
      KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 3 * a t
          ≤ KA * M ^ 2 *
              (M ^ (1 - (3 : ℝ)) * (1 + (1 / (1 - 3 * α)) * A ^ (1 - 3 * α))) := hmul
      _ = (KA * M ^ 2 * M ^ (1 - (3 : ℝ))) *
              (1 + (1 / (1 - 3 * α)) * A ^ (1 - 3 * α)) := by ring
      _ = KA + (KA / (1 - 3 * α)) * A ^ (1 - 3 * α) := by rw [hcancel]; ring
  have hk2_scaled :
      KB * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 2 * a t ≤
        KB + (KB / (1 - 2 * α)) * A ^ (1 - 2 * α) := by
    have hmul := mul_le_mul_of_nonneg_left hk2 hKB
    have hM_inv_le := rpow_one_sub_two_le_one hM
    push_cast at hM_inv_le
    have h1 := mul_le_mul_of_nonneg_right hM_inv_le
      (by positivity : 0 ≤ 1 + (1 / (1 - 2 * α)) * A ^ (1 - 2 * α))
    calc
      KB * ∑ t ∈ Finset.range T, (adaptiveClippedStep M α a t) ^ 2 * a t
          ≤ KB * (M ^ (1 - (2 : ℝ)) * (1 + (1 / (1 - 2 * α)) * A ^ (1 - 2 * α))) := hmul
      _ ≤ KB * (1 * (1 + (1 / (1 - 2 * α)) * A ^ (1 - 2 * α))) :=
            mul_le_mul_of_nonneg_left h1 hKB
      _ = KB + (KB / (1 - 2 * α)) * A ^ (1 - 2 * α) := by ring
  have hy3 := mul_rpow_le_const_add_min hα0 h13α (by linarith : 1 - 3 * α < 1 - α)
    (by norm_num : (0 : ℝ) < 1 / 8) (div_nonneg hKA h13α.le) hA_nn
  have hy2 := mul_rpow_le_const_add_min hα0 h12α (by linarith : 1 - 2 * α < 1 - α)
    (by norm_num : (0 : ℝ) < 1 / 8) (div_nonneg hKB h12α.le) hA_nn
  rw [show 1 - (1 - 3 * α) = 3 * α by ring, show 1 - α - (1 - 3 * α) = 2 * α by ring,
    show (1 - 3 * α) / (1 / 8 : ℝ) = 8 * (1 - 3 * α) by ring,
    show (1 - 3 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 3 * α) / (1 - α) by
      field_simp [h1α.ne']] at hy3
  rw [show 1 - (1 - 2 * α) = 2 * α by ring, show 1 - α - (1 - 2 * α) = α by ring,
    show (1 - 2 * α) / (1 / 8 : ℝ) = 8 * (1 - 2 * α) by ring,
    show (1 - 2 * α) / ((1 - α) * (1 / 8 : ℝ)) = 8 * (1 - 2 * α) / (1 - α) by
      field_simp [h1α.ne']] at hy2
  have hcomb :
      M⁻¹ * S₁ + (1 / 4 : ℝ) * Γ ≤ adaptiveClippedAbsorbConst α Cbase KA KB := by
    rw [adaptiveClippedAbsorbConst_def]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Average square-root bound at the canonical horizon scaling $M = T^{1/3}$ ($T \ge 1$):
from $M^{-1} S_1 \le C_0$,
$T^{-1} \sum_{t=0}^{T-1} \sqrt{a_t} \le
(\sqrt{C_0} + \Gamma^{1/2} + \Gamma^{1/(2(1-\alpha))}) T^{-1/3}$. -/
theorem adaptiveClippedStep_avg_sqrt_le {M α C₀ : ℝ} {a : ℕ → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hM : M = (T : ℝ) ^ (1 / 3 : ℝ)) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha : ∀ i, 0 ≤ a i)
    (hS₁ : M⁻¹ * (∑ i ∈ Finset.range (adaptiveClippedCutoff M a T), a i) ≤ C₀) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (a t) ≤
      (Real.sqrt C₀ +
          min (M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i)
            ((M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i) ^ (1 - α)) ^
              (1 / 2 : ℝ) +
          min (M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i)
            ((M⁻¹ * ∑ i ∈ Finset.Ico (adaptiveClippedCutoff M a T) T, a i) ^ (1 - α)) ^
              (1 / (2 * (1 - α)))) *
        (T : ℝ) ^ (-1 / 3 : ℝ) := by
  set s : ℕ := adaptiveClippedCutoff M a T
  set S₁ : ℝ := ∑ i ∈ Finset.range s, a i
  set B : ℝ := ∑ i ∈ Finset.Ico s T, a i
  set A : ℝ := M⁻¹ * B
  set Γ : ℝ := min A (A ^ (1 - α))
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hM_pos : 0 < M := by rw [hM]; exact Real.rpow_pos_of_pos hT_pos _
  have hs_le : s ≤ T := adaptiveClippedCutoff_le M a T
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun i _ ↦ ha i)
  have hS₁_le_MC₀ : S₁ ≤ M * C₀ := by
    have := mul_le_mul_of_nonneg_left hS₁ hM_pos.le
    rwa [mul_inv_cancel_left₀ hM_pos.ne'] at this
  have hB_eq_MA : B = M * A := by dsimp only [A]; field_simp [hM_pos.ne']
  have hhead : ∑ t ∈ Finset.range s, Real.sqrt (a t) ≤
      Real.sqrt ((T : ℝ) * M) * Real.sqrt C₀ := by
    have h1 := sum_sqrt_le_sqrt_mul_sum ha (I := Finset.range s) (T := T)
      (by rw [Finset.card_range]; exact Nat.cast_le.mpr hs_le)
    have h2 : (T : ℝ) * S₁ ≤ (T : ℝ) * M * C₀ := by
      have := mul_le_mul_of_nonneg_left hS₁_le_MC₀ hT_pos.le; linarith
    exact h1.trans ((Real.sqrt_le_sqrt h2).trans_eq
      (Real.sqrt_mul (mul_nonneg hT_pos.le hM_pos.le) C₀))
  have htail : ∑ t ∈ Finset.Ico s T, Real.sqrt (a t) ≤
      Real.sqrt ((T : ℝ) * M) * Real.sqrt A := by
    have h1 := sum_sqrt_le_sqrt_mul_sum ha (I := Finset.Ico s T) (T := T)
      (by rw [Nat.card_Ico]; exact Nat.cast_le.mpr (Nat.sub_le T s))
    have hB_eq : ∑ t ∈ Finset.Ico s T, a t = B := rfl
    rw [hB_eq, hB_eq_MA, ← mul_assoc, Real.sqrt_mul (mul_nonneg hT_pos.le hM_pos.le) A] at h1
    exact h1
  have hTM_pow : (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * M) = (T : ℝ) ^ (-1 / 3 : ℝ) := by
    rw [hM, Real.sqrt_eq_rpow]
    conv_lhs => rhs; arg 1; lhs; rw [← Real.rpow_one (T : ℝ)]
    rw [← Real.rpow_add hT_pos, ← Real.rpow_mul hT_pos.le, ← Real.rpow_neg_one (T : ℝ),
      ← Real.rpow_add hT_pos]
    congr 1; norm_num
  have hsplit := sum_range_split_at_cutoff (fun t ↦ Real.sqrt (a t)) M a T
  have hsqrt_A := sqrt_le_rpow_min_add_rpow_min hα0 hα1 hA_nn
  calc
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (a t)
        = (T : ℝ)⁻¹ * (∑ t ∈ Finset.range s, Real.sqrt (a t) +
            ∑ t ∈ Finset.Ico s T, Real.sqrt (a t)) := by rw [hsplit]
    _ ≤ (T : ℝ)⁻¹ * (Real.sqrt ((T : ℝ) * M) * Real.sqrt C₀ +
            Real.sqrt ((T : ℝ) * M) * Real.sqrt A) :=
          mul_le_mul_of_nonneg_left (add_le_add hhead htail) (inv_nonneg.mpr hT_pos.le)
    _ = ((T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * M)) * (Real.sqrt C₀ + Real.sqrt A) := by ring
    _ = (Real.sqrt C₀ + Real.sqrt A) * (T : ℝ) ^ (-1 / 3 : ℝ) := by rw [hTM_pow, mul_comm]
    _ ≤ (Real.sqrt C₀ + Γ ^ (1 / 2 : ℝ) + Γ ^ (1 / (2 * (1 - α)))) * (T : ℝ) ^ (-1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT_pos.le _)

end AdaptiveClippedStep

/-! ### 4. Unclipped adaptive power stepsize -/

section AdaptivePowerStep

/-- Unclipped adaptive power stepsize
$\eta_t = M^{-(1 - \alpha)} \bigl(\sum_{i=0}^t a_i\bigr)^{-\alpha}$. -/
noncomputable def adaptivePowerStep (M α : ℝ) (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α)

/-- Definitional unfolding of the unclipped adaptive power stepsize. -/
theorem adaptivePowerStep_def (M α : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    adaptivePowerStep M α a t =
      M ^ (-(1 - α)) * (∑ i ∈ Finset.range (t + 1), a i) ^ (-α) := rfl

/-- Nonnegativity of the unclipped adaptive power stepsize for $M \ge 0$ and nonnegative $(a_i)$. -/
theorem adaptivePowerStep_nonneg {M : ℝ} (hM : 0 ≤ M) (α : ℝ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (t : ℕ) :
    0 ≤ adaptivePowerStep M α a t := by
  rw [adaptivePowerStep_def]
  exact mul_nonneg (Real.rpow_nonneg hM _) (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ha i) _)

/-- Strict positivity of the unclipped adaptive power stepsize whenever $M > 0$ and
$\sum_{i=0}^t a_i > 0$. -/
theorem adaptivePowerStep_pos {M : ℝ} (hM : 0 < M) (α : ℝ) {a : ℕ → ℝ} {t : ℕ}
    (hS : 0 < ∑ i ∈ Finset.range (t + 1), a i) :
    0 < adaptivePowerStep M α a t := by
  rw [adaptivePowerStep_def]
  exact mul_pos (Real.rpow_pos_of_pos hM _) (Real.rpow_pos_of_pos hS _)

@[simp, grind =]
theorem adaptivePowerStep_zero_exp (M : ℝ) (a : ℕ → ℝ) (t : ℕ) :
    adaptivePowerStep M 0 a t = M⁻¹ := by
  rw [adaptivePowerStep_def]
  simp [Real.rpow_neg_one]

/-- Antitonicity of the unclipped adaptive power stepsize in time $t$ for $M \ge 0$, $\alpha \ge 0$,
$a_0 > 0$, and nonnegative $(a_i)$. -/
theorem adaptivePowerStep_antitone {M α : ℝ} (hM : 0 ≤ M) (hα : 0 ≤ α) {a : ℕ → ℝ}
    (ha0 : 0 < a 0) (ha : ∀ i, 0 ≤ a i) :
    Antitone (adaptivePowerStep M α a) := by
  intro t₁ t₂ ht
  have hS1_pos : 0 < ∑ i ∈ Finset.range (t₁ + 1), a i :=
    ha0.trans_le (Finset.single_le_sum (fun i _ ↦ ha i)
      (Finset.mem_range.mpr (Nat.zero_lt_succ t₁)))
  have hS_le : ∑ i ∈ Finset.range (t₁ + 1), a i ≤ ∑ i ∈ Finset.range (t₂ + 1), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ ht))
      fun i _ _ ↦ ha i
  rw [adaptivePowerStep_def, adaptivePowerStep_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hS1_pos hS_le (neg_nonpos.mpr hα)) (Real.rpow_nonneg hM _)

private lemma adaptivePowerStep_pow_mul_eq {M α : ℝ} (hM : 0 < M) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (k : ℕ) (t : ℕ) :
    (adaptivePowerStep M α a t) ^ k * a t =
      M ^ (1 - (k : ℝ)) *
        ((M⁻¹ * a t) / (∑ j ∈ Finset.range (t + 1), M⁻¹ * a j) ^ ((k : ℝ) * α)) := by
  set c : ℕ → ℝ := fun i ↦ M⁻¹ * a i
  have hc : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (inv_nonneg.mpr hM.le) (ha i)
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (t + 1), c j := Finset.sum_nonneg fun j _ ↦ hc j
  rcases hS_nn.eq_or_lt with h0 | hpos
  · have hct0 : c t = 0 := by
      have hle := Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_range.mpr (Nat.lt_succ_self t))
      linarith [hc t]
    have hat0 : a t = 0 := (mul_eq_zero.mp hct0).resolve_left (inv_ne_zero hM.ne')
    change (adaptivePowerStep M α a t) ^ k * a t = M ^ (1 - (k : ℝ)) * (c t / (∑ j ∈ _, c j) ^ _)
    rw [← h0, hct0, zero_div, mul_zero, hat0, mul_zero]
  · have hsum_a : ∑ j ∈ Finset.range (t + 1), a j = M * ∑ j ∈ Finset.range (t + 1), c j := by
      dsimp only [c]; rw [← Finset.mul_sum]; field_simp [hM.ne']
    have ha_t : a t = M * c t := by dsimp only [c]; field_simp [hM.ne']
    change (adaptivePowerStep M α a t) ^ k * a t = M ^ (1 - (k : ℝ)) * (c t / (∑ j ∈ _, c j) ^ _)
    rw [adaptivePowerStep_def, hsum_a, ha_t,
      ← Real.rpow_natCast (M ^ (-(1 - α)) * (M * ∑ j ∈ Finset.range (t + 1), c j) ^ (-α)) k,
      Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg (mul_nonneg hM.le hpos.le) _),
      ← Real.rpow_mul hM.le, ← Real.rpow_mul (mul_nonneg hM.le hpos.le),
      Real.mul_rpow hM.le hpos.le,
      show -(1 - α) * (k : ℝ) = -(k : ℝ) * (1 - α) by ring,
      show -α * (k : ℝ) = -((k : ℝ) * α) by ring,
      Real.rpow_neg hpos.le, div_eq_mul_inv]
    calc
      M ^ (-(k : ℝ) * (1 - α)) *
          (M ^ (-((k : ℝ) * α)) * ((∑ j ∈ Finset.range (t + 1), c j) ^ ((k : ℝ) * α))⁻¹) *
          (M * c t)
          = (M ^ (-(k : ℝ) * (1 - α)) * M ^ (-((k : ℝ) * α)) * M) *
              (c t * ((∑ j ∈ Finset.range (t + 1), c j) ^ ((k : ℝ) * α))⁻¹) := by ring
      _ = M ^ (1 - (k : ℝ)) * (c t * ((∑ j ∈ Finset.range (t + 1), c j) ^ ((k : ℝ) * α))⁻¹) := by
            rw [rpow_one_sub_cast_cancel hM k]

/-- Lower bound for the weighted sum $\sum_{t=0}^{T-1} \eta_t a_t$ of the unclipped adaptive power
stepsize: for $M > 0$, $0 < \alpha < 1$, and nonnegative $(a_i)$,
$\bigl(M^{-1} \sum_{i=0}^{T-1} a_i\bigr)^{1 - \alpha} \le \sum_{t=0}^{T-1} \eta_t a_t$. -/
theorem sum_range_adaptivePowerStep_mul_ge {M α : ℝ} (hM : 0 < M) (hα0 : 0 < α) (hα1 : α < 1)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    (M⁻¹ * ∑ i ∈ Finset.range T, a i) ^ (1 - α) ≤
      ∑ t ∈ Finset.range T, adaptivePowerStep M α a t * a t := by
  set c : ℕ → ℝ := fun i ↦ M⁻¹ * a i
  have hc : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (inv_nonneg.mpr hM.le) (ha i)
  have hbase := sum_range_rpow_le_sum_div_rpow hα0 hα1 hc T
  have hsum_c : ∑ i ∈ Finset.range T, c i = M⁻¹ * ∑ i ∈ Finset.range T, a i := by
    dsimp only [c]; rw [← Finset.mul_sum]
  rw [hsum_c] at hbase
  refine hbase.trans_eq ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 := adaptivePowerStep_pow_mul_eq (α := α) hM ha 1 t
  simpa using h1.symm

/-- Upper bound for higher-order weighted sums $\sum_{t=0}^{T-1} \eta_t^k a_t$ of the unclipped
adaptive power stepsize: for $k \ge 1$, $M > 0$, $\alpha > 0$, $k \alpha < 1$, and nonnegative
$(a_i)$, $\sum_{t=0}^{T-1} \eta_t^k a_t \le
(1 - k \alpha)^{-1} M^{1 - k} \bigl(M^{-1} \sum_{i=0}^{T-1} a_i\bigr)^{1 - k \alpha}$. -/
theorem sum_range_adaptivePowerStep_pow_mul_le {k : ℕ} (hk : 1 ≤ k) {M α : ℝ} (hM : 0 < M)
    (hα0 : 0 < α) (hkα : (k : ℝ) * α < 1) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ) :
    ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ k * a t ≤
      (1 / (1 - (k : ℝ) * α)) * M ^ (1 - (k : ℝ)) *
        (M⁻¹ * ∑ i ∈ Finset.range T, a i) ^ (1 - (k : ℝ) * α) := by
  set c : ℕ → ℝ := fun i ↦ M⁻¹ * a i
  have hc : ∀ i, 0 ≤ c i := fun i ↦ mul_nonneg (inv_nonneg.mpr hM.le) (ha i)
  have hp0 : 0 < (k : ℝ) * α := mul_pos (Nat.cast_pos.mpr hk) hα0
  have heq :
      ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ k * a t =
        M ^ (1 - (k : ℝ)) *
          ∑ t ∈ Finset.range T, c t / (∑ j ∈ Finset.range (t + 1), c j) ^ ((k : ℝ) * α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ adaptivePowerStep_pow_mul_eq hM ha k t
  have hbase := sum_range_div_rpow_le hp0 hkα hc T
  have hsum_c : ∑ i ∈ Finset.range T, c i = M⁻¹ * ∑ i ∈ Finset.range T, a i := by
    dsimp only [c]; rw [← Finset.mul_sum]
  rw [hsum_c] at hbase
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hM.le _)).trans_eq (by ring)

/-- Explicit absorption constant for the unclipped adaptive power stepsize decoupling with
tolerance $\varepsilon = 1 / 4$. -/
noncomputable def adaptivePowerAbsorbConst (α Cbase KA KB : ℝ) : ℝ :=
  Cbase +
    ((2 * α) / (1 - α)) * ((4 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))) *
      (KA / (1 - 3 * α)) ^ ((1 - α) / (2 * α)) +
    (α / (1 - α)) * ((4 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) *
      (KB / (1 - 2 * α)) ^ ((1 - α) / α)

/-- Definitional unfolding of the unclipped adaptive power absorption constant. -/
theorem adaptivePowerAbsorbConst_def (α Cbase KA KB : ℝ) :
    adaptivePowerAbsorbConst α Cbase KA KB =
      Cbase +
        ((2 * α) / (1 - α)) * ((4 * (1 - 3 * α) / (1 - α)) ^ ((1 - 3 * α) / (2 * α))) *
          (KA / (1 - 3 * α)) ^ ((1 - α) / (2 * α)) +
        (α / (1 - α)) * ((4 * (1 - 2 * α) / (1 - α)) ^ ((1 - 2 * α) / α)) *
          (KB / (1 - 2 * α)) ^ ((1 - α) / α) := rfl

/-- Nonnegativity of the unclipped adaptive power absorption constant for $0 < \alpha < 1/3$ and
nonnegative coefficients. -/
theorem adaptivePowerAbsorbConst_nonneg {α Cbase KA KB : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 3)
    (hCbase : 0 ≤ Cbase) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) :
    0 ≤ adaptivePowerAbsorbConst α Cbase KA KB := by
  have h1α : 0 < 1 - α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h13α : 0 < 1 - 3 * α := by linarith
  rw [adaptivePowerAbsorbConst_def]
  positivity

@[simp, grind =]
theorem adaptivePowerAbsorbConst_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    adaptivePowerAbsorbConst α 0 0 0 = 0 := by
  have h1α : 0 < 1 - α := by linarith
  have h2α : (1 - α) / (2 * α) ≠ 0 := by positivity
  have hα : (1 - α) / α ≠ 0 := by positivity
  rw [adaptivePowerAbsorbConst_def]
  simp only [zero_div, Real.zero_rpow h2α, Real.zero_rpow hα, mul_zero, add_zero]

/-- Self-bounding absorption theorem for the unclipped adaptive power stepsize: from
$\sum \eta_t a_t \le C_{\mathrm{base}} + K_A M^2 \sum \eta_t^3 a_t + K_B \sum \eta_t^2 a_t$
with $M \ge 1$ and $0 < \alpha < 1/3$, both
$\bigl(M^{-1} \sum_{t=0}^{T-1} a_t\bigr)^{1 - \alpha} \le 2 C_3$ and
$T^{-1} \sum_{t=0}^{T-1} \sqrt{a_t} \le (2 C_3)^{1/(2(1 - \alpha))} (M / T)^{1/2}$
hold for the explicit constant $C_3$. -/
theorem adaptivePowerStep_absorption {M α Cbase KA KB : ℝ} (hM : 1 ≤ M)
    (hα0 : 0 < α) (hα1 : α < 1 / 3) (hCbase : 0 ≤ Cbase) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (T : ℕ)
    (hbound :
      ∑ t ∈ Finset.range T, adaptivePowerStep M α a t * a t ≤
        Cbase +
          KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 3 * a t +
          KB * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 2 * a t) :
    (M⁻¹ * ∑ t ∈ Finset.range T, a t) ^ (1 - α) ≤
        2 * adaptivePowerAbsorbConst α Cbase KA KB ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (a t) ≤
        (2 * adaptivePowerAbsorbConst α Cbase KA KB) ^ (1 / (2 * (1 - α))) *
          (M / (T : ℝ)) ^ (1 / 2 : ℝ) := by
  set S : ℝ := ∑ t ∈ Finset.range T, a t
  set B : ℝ := M⁻¹ * S
  set C₃ : ℝ := adaptivePowerAbsorbConst α Cbase KA KB
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h13α : 0 < 1 - 3 * α := by linarith
  have h12α : 0 < 1 - 2 * α := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ ha i
  have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr hM_pos.le) hS_nn
  have hC₃_nn : 0 ≤ C₃ := adaptivePowerAbsorbConst_nonneg hα0 hα1 hCbase hKA hKB
  have hlow := sum_range_adaptivePowerStep_mul_ge hM_pos hα0 (by linarith : α < 1) ha T
  have hk3 := sum_range_adaptivePowerStep_pow_mul_le (k := 3) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T
  have hk2 := sum_range_adaptivePowerStep_pow_mul_le (k := 2) (by omega) hM_pos hα0
    (by norm_num; linarith) ha T
  push_cast at hk3 hk2
  have hk3_scaled :
      KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 3 * a t ≤
        (KA / (1 - 3 * α)) * B ^ (1 - 3 * α) := by
    have hmul := mul_le_mul_of_nonneg_left hk3 (mul_nonneg hKA (sq_nonneg M))
    have hcancel := rpow_one_sub_three_cancel (K := KA) hM_pos
    push_cast at hcancel
    calc
      KA * M ^ 2 * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 3 * a t
          ≤ KA * M ^ 2 * ((1 / (1 - 3 * α)) * M ^ (1 - (3 : ℝ)) * B ^ (1 - 3 * α)) := hmul
      _ = (KA * M ^ 2 * M ^ (1 - (3 : ℝ))) * ((1 / (1 - 3 * α)) * B ^ (1 - 3 * α)) := by ring
      _ = (KA / (1 - 3 * α)) * B ^ (1 - 3 * α) := by rw [hcancel]; ring
  have hk2_scaled :
      KB * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 2 * a t ≤
        (KB / (1 - 2 * α)) * B ^ (1 - 2 * α) := by
    have hmul := mul_le_mul_of_nonneg_left hk2 hKB
    have hM_inv_le := rpow_one_sub_two_le_one hM
    push_cast at hM_inv_le
    have h1 := mul_le_mul_of_nonneg_right hM_inv_le
      (by positivity : 0 ≤ (1 / (1 - 2 * α)) * B ^ (1 - 2 * α))
    calc
      KB * ∑ t ∈ Finset.range T, (adaptivePowerStep M α a t) ^ 2 * a t
          ≤ KB * ((1 / (1 - 2 * α)) * M ^ (1 - (2 : ℝ)) * B ^ (1 - 2 * α)) := hmul
      _ = KB * (M ^ (1 - (2 : ℝ)) * ((1 / (1 - 2 * α)) * B ^ (1 - 2 * α))) := by ring
      _ ≤ KB * (1 * ((1 / (1 - 2 * α)) * B ^ (1 - 2 * α))) := mul_le_mul_of_nonneg_left h1 hKB
      _ = (KB / (1 - 2 * α)) * B ^ (1 - 2 * α) := by ring
  have hy3 := mul_rpow_le_young h13α (by linarith : 1 - 3 * α < 1 - α)
    (by norm_num : (0 : ℝ) < 1 / 4) (div_nonneg hKA h13α.le) hB_nn
  have hy2 := mul_rpow_le_young h12α (by linarith : 1 - 2 * α < 1 - α)
    (by norm_num : (0 : ℝ) < 1 / 4) (div_nonneg hKB h12α.le) hB_nn
  rw [show 1 - α - (1 - 3 * α) = 2 * α by ring,
    show (1 - 3 * α) / ((1 - α) * (1 / 4 : ℝ)) = 4 * (1 - 3 * α) / (1 - α) by
      field_simp [h1α.ne']] at hy3
  rw [show 1 - α - (1 - 2 * α) = α by ring,
    show (1 - 2 * α) / ((1 - α) * (1 / 4 : ℝ)) = 4 * (1 - 2 * α) / (1 - α) by
      field_simp [h1α.ne']] at hy2
  have hmain : B ^ (1 - α) ≤ 2 * C₃ := by
    have hcomb : B ^ (1 - α) ≤ C₃ + (1 / 2 : ℝ) * B ^ (1 - α) := by
      dsimp only [C₃]; rw [adaptivePowerAbsorbConst_def]; linarith
    linarith
  refine ⟨hmain, ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT_pos_nat
  · simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
    have hB_le : B ≤ (2 * C₃) ^ (1 / (1 - α)) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB_nn _) hmain
        (div_nonneg zero_le_one h1α.le)
      rwa [← Real.rpow_mul hB_nn, mul_one_div_cancel h1α.ne', Real.rpow_one] at hpow
    have hS_le : S ≤ M * (2 * C₃) ^ (1 / (1 - α)) := by
      have h1 := mul_le_mul_of_nonneg_left hB_le hM_pos.le
      have hMB : M * B = S := by dsimp only [B]; field_simp [hM_pos.ne']
      rwa [hMB] at h1
    have hcs := sum_sqrt_le_sqrt_mul_sum ha (I := Finset.range T) (T := T)
      (by rw [Finset.card_range])
    have hsqrt_le : Real.sqrt ((T : ℝ) * S) ≤
        Real.sqrt ((T : ℝ) * M) * (2 * C₃) ^ (1 / (2 * (1 - α))) := by
      have hmul : (T : ℝ) * S ≤ (T : ℝ) * M * (2 * C₃) ^ (1 / (1 - α)) := by
        have := mul_le_mul_of_nonneg_left hS_le hT_pos.le; linarith
      calc
        Real.sqrt ((T : ℝ) * S)
            ≤ Real.sqrt ((T : ℝ) * M * (2 * C₃) ^ (1 / (1 - α))) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt ((T : ℝ) * M) * Real.sqrt ((2 * C₃) ^ (1 / (1 - α))) :=
            Real.sqrt_mul (mul_nonneg hT_pos.le hM_pos.le) _
        _ = Real.sqrt ((T : ℝ) * M) * (2 * C₃) ^ (1 / (2 * (1 - α))) := by
            conv_lhs =>
              rhs
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg zero_le_two hC₃_nn)]
            congr 2; field_simp [h1α.ne']
    have hTM : (T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * M) = (M / (T : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hT_pos.le hM_pos.le,
        Real.div_rpow hM_pos.le hT_pos.le, ← Real.rpow_neg_one (T : ℝ)]
      calc
        (T : ℝ) ^ (-1 : ℝ) * ((T : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ))
            = ((T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by ring
        _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hT_pos]; congr 1; norm_num
        _ = M ^ (1 / 2 : ℝ) / (T : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_neg hT_pos.le, div_eq_mul_inv]; ring
    calc
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, Real.sqrt (a t)
          ≤ (T : ℝ)⁻¹ * (Real.sqrt ((T : ℝ) * M) * (2 * C₃) ^ (1 / (2 * (1 - α)))) :=
            mul_le_mul_of_nonneg_left (hcs.trans hsqrt_le) (inv_nonneg.mpr hT_pos.le)
      _ = (2 * C₃) ^ (1 / (2 * (1 - α))) * ((T : ℝ)⁻¹ * Real.sqrt ((T : ℝ) * M)) := by ring
      _ = (2 * C₃) ^ (1 / (2 * (1 - α))) * (M / (T : ℝ)) ^ (1 / 2 : ℝ) := by rw [hTM]

end AdaptivePowerStep

/-! ### 5. Nontrivial positive and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness verifying the two-sided McMahan–Streeter fractional-power cumulative
sum bound for $(c_0, c_1) = (1, 3)$ and $p = 1/2$, with exact values $2 \le 5/2 \le 4$. -/
theorem sum_range_div_rpow_two_sided_witness :
    let c : ℕ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 3 else 0
    (∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) = 2 ∧
      ∑ i ∈ Finset.range 2, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 / 2 : ℝ) = 5 / 2 ∧
      (1 / (1 - (1 / 2 : ℝ))) * (∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) = 4 ∧
      ((∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) ≤
          ∑ i ∈ Finset.range 2, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 / 2 : ℝ) ∧
        ∑ i ∈ Finset.range 2, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 / 2 : ℝ) ≤
          (1 / (1 - (1 / 2 : ℝ))) * (∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ))) := by
  intro c
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hfour : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [c, one_ne_zero, ↓reduceIte]
    norm_num [hfour]
  have h2 :
      ∑ i ∈ Finset.range 2, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 / 2 : ℝ) = 5 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, ↓reduceIte,
      one_ne_zero]
    norm_num [Real.one_rpow, hfour]
  have h3 : (1 / (1 - (1 / 2 : ℝ))) * (∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) = 4 := by
    rw [h1]; norm_num
  exact ⟨h1, h2, h3, sum_range_div_rpow_two_sided (by norm_num) (by norm_num) hc 2⟩

/-- Two-point counterexample proving that the maximum-power envelope
$t \mapsto \max\bigl(t^{1/2}, t^{1/(2(1-\alpha))}\bigr)$ fails concavity at $\alpha = 1/3$ across
$(4/5, 6/5)$: $f(1) = 1 < \tfrac{1}{2}(f(4/5) + f(6/5))$. -/
theorem not_concaveOn_max_rpow_witness :
    let f : ℝ → ℝ := fun t ↦ max (t ^ (1 / 2 : ℝ)) (t ^ (1 / (2 * (1 - (1 / 3 : ℝ)))))
    f 1 = 1 ∧ 1 < (1 / 2 : ℝ) * (f (4 / 5) + f (6 / 5)) ∧ ¬ ConcaveOn ℝ (Set.Ici (0 : ℝ)) f := by
  intro f
  have hf1 : f 1 = 1 := by
    dsimp only [f]; rw [Real.one_rpow, Real.one_rpow, max_self]
  have hleft : (8 / 9 : ℝ) < f (4 / 5) := by
    have hlt := Real.lt_sqrt_of_sq_lt (by norm_num : (8 / 9 : ℝ) ^ 2 < 4 / 5)
    rw [Real.sqrt_eq_rpow] at hlt
    exact lt_of_lt_of_le hlt (le_max_left _ _)
  have hright : (8 / 7 : ℝ) < f (6 / 5) := by
    have hexp : (1 / (2 * (1 - (1 / 3 : ℝ))) : ℝ) = 3 / 4 := by norm_num
    have hpow : (8 / 7 : ℝ) ^ (4 : ℝ) < ((6 / 5 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num), show (3 / 4 : ℝ) * 4 = 3 by norm_num]
      norm_cast; norm_num
    have hlt : (8 / 7 : ℝ) < (6 / 5 : ℝ) ^ (3 / 4 : ℝ) := by
      by_contra hle; push Not at hle
      have hmono := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hle
        (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    rw [← hexp] at hlt
    exact lt_of_lt_of_le hlt (le_max_right _ _)
  have havg : 1 < (1 / 2 : ℝ) * (f (4 / 5) + f (6 / 5)) := by linarith
  refine ⟨hf1, havg, ?_⟩
  intro hconc
  have hineq := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4 / 5))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 6 / 5))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hpt : (1 / 2 : ℝ) • (4 / 5 : ℝ) + (1 / 2 : ℝ) • (6 / 5 : ℝ) = 1 := by
    simp only [smul_eq_mul]; norm_num
  rw [hpt, hf1] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- Sharpness of the nonnegativity hypothesis in the McMahan–Streeter fractional-power lower bound:
allowing a single negative term $(c_0, c_1) = (4, -3)$ yields $1 > -1$ at $p = 1/2$. -/
theorem not_sum_range_rpow_le_sum_div_rpow_of_neg :
    let c : ℕ → ℝ := fun i ↦ if i = 0 then 4 else if i = 1 then -3 else 0
    ¬ ((∑ i ∈ Finset.range 2, c i) ^ (1 - (1 / 2 : ℝ)) ≤
      ∑ i ∈ Finset.range 2, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 / 2 : ℝ)) := by
  intro c
  have hfour : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c, ↓reduceIte, one_ne_zero]
  norm_num [Real.one_rpow, hfour]

/-- Sharpness of $p < 1$ in the McMahan–Streeter upper bound: at the endpoint $p = 1$ on the
constant sequence $c_i = 1$, the $4$-term cumulative ratio sum equals $25/12 > 2$, exceeding
$\bigl(\sum_{i=0}^{3} c_i\bigr)^{1 - 1} = 1$. -/
theorem harmonic_sum_div_rpow_one_gt_two :
    let c : ℕ → ℝ := fun _ ↦ 1
    ∑ i ∈ Finset.range 4, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 : ℝ) = 25 / 12 ∧
      (2 : ℝ) < ∑ i ∈ Finset.range 4, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 : ℝ) := by
  intro c
  have hval :
      ∑ i ∈ Finset.range 4, c i / (∑ j ∈ Finset.range (i + 1), c j) ^ (1 : ℝ) = 25 / 12 := by
    simp only [c, Real.rpow_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Sharpness of $a_0 > 0$ for antitonicity of the unclipped adaptive power stepsize: when
$a_0 = 0$ and $a_1 = 1$, totalized division at $0$ gives $\eta_0 = 0 < 1 = \eta_1$. -/
theorem not_antitone_adaptivePowerStep_of_zero :
    let a : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
    adaptivePowerStep 1 (1 / 2) a 0 = 0 ∧ adaptivePowerStep 1 (1 / 2) a 1 = 1 ∧
      ¬ Antitone (adaptivePowerStep 1 (1 / 2) a) := by
  intro a
  have h0 : adaptivePowerStep 1 (1 / 2) a 0 = 0 := by
    rw [adaptivePowerStep_def, Finset.sum_range_one]
    simp [a]
  have h1 : adaptivePowerStep 1 (1 / 2) a 1 = 1 := by
    rw [adaptivePowerStep_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [a]
  refine ⟨h0, h1, ?_⟩
  intro hanti
  have hle := hanti (by norm_num : (0 : ℕ) ≤ 1)
  linarith

end Witnesses

end Optimization
