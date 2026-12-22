module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Azuma

/-!
# Harmonic Step-Size Product Envelopes and Thinned Martingale Concentration

This module develops deterministic step-decay product envelopes, Abel partial summation tools,
linear recursion unrolling, residue-class partitioning, and thinned-filtration Azuma–Hoeffding
tail bounds for stochastic approximation with harmonic schedules $\eta_t = h / (t + k_1)$:

1. **Harmonic step-decay products**:
   - `ProbabilityTheory.harmonicStepProd`: deterministic contraction envelope
     $\widetilde{\Pi}_{t, k}(a, k_1) = \prod_{\tau = t}^{k - 1} (1 - a / (\tau + k_1))$ with
     step identities, positivity, ratio bound `harmonicStepProd_le_ratio`, and telescoping bounds
     `sum_harmonicStepProd_diff_mul_le`, `sum_harmonicStepProd_diff_div_le`,
     `sum_harmonicStepProd_div_sq_le`, and `sum_harmonicStepProd_diff_div_sqrt_le`.
2. **Abel summation, recursion unrolling, and residue-class splitting**:
   - `ProbabilityTheory.sum_diff_mul_le_of_noninc`: monotonicity transfer from a stochastic
     envelope `p` to a deterministic upper envelope `q` weighted by a nonincreasing sequence `B`.
   - `ProbabilityTheory.abs_sum_mul_le_two_mul_of_mono`: Abel summation bound for monotone `[0, 1]`
     weights against prefix-bounded increments.
   - `ProbabilityTheory.unroll_linear_rec`: exact closed form for scalar inhomogeneous first-order
     linear recurrences.
   - `ProbabilityTheory.sum_Ico_eq_sum_residue_classes`: partitioning `Finset.Ico k₀ s` into
     $k_0 + 1$ congruence classes modulo $k_0 + 1$.
3. **Thinned-filtration Azuma–Hoeffding tail bound**:
   - `ProbabilityTheory.thinned_harmonicStepProd_martingale_tail_bound`: high-probability
     concentration for $k_0$-step lagged martingale differences along residue classes modulo
     $k_0 + 1$ under the harmonic step-decay weights.

## Main declarations

* `ProbabilityTheory.harmonicStepProd`, `ProbabilityTheory.harmonicStepProd_def`,
  `ProbabilityTheory.harmonicStepProd_self`, `ProbabilityTheory.harmonicStepProd_succ_top`,
  `ProbabilityTheory.harmonicStepProd_succ_bot`, `ProbabilityTheory.harmonicStepProd_pos`,
  `ProbabilityTheory.harmonicStepProd_le_ratio`, `ProbabilityTheory.harmonicStepProd_le_one`
* `ProbabilityTheory.sum_harmonicStepProd_diff_mul_le`,
  `ProbabilityTheory.sum_harmonicStepProd_diff_div_le`,
  `ProbabilityTheory.sum_harmonicStepProd_div_sq_le`,
  `ProbabilityTheory.sum_harmonicStepProd_diff_div_sqrt_le`
* `ProbabilityTheory.sum_diff_mul_le_of_noninc`,
  `ProbabilityTheory.abs_sum_mul_le_two_mul_of_mono`,
  `ProbabilityTheory.unroll_linear_rec`,
  `ProbabilityTheory.sum_Ico_eq_sum_residue_classes`
* `ProbabilityTheory.thinned_harmonicStepProd_martingale_tail_bound`
* `ProbabilityTheory.exists_nontrivial_harmonicStepProd_witness`

## References

* Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, Javad Lavaei, *Scalable Primal-Dual
  Actor-Critic Method for Safe Multi-Agent RL with General Utilities*, arXiv:2305.17568 (2023)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Deterministic harmonic step-decay product
$\widetilde{\Pi}_{t, k}(a, k_1) = \prod_{\tau = t}^{k - 1} \bigl(1 - a / (\tau + k_1)\bigr)$. -/
def harmonicStepProd (a k₁ : ℝ) (t k : ℕ) : ℝ :=
  ∏ τ ∈ Finset.Ico t k, (1 - a / ((τ : ℝ) + k₁))

/-- Definitional unfolding of `ProbabilityTheory.harmonicStepProd`. -/
lemma harmonicStepProd_def (a k₁ : ℝ) (t k : ℕ) :
    harmonicStepProd a k₁ t k = ∏ τ ∈ Finset.Ico t k, (1 - a / ((τ : ℝ) + k₁)) := by
  rfl

/-- Diagonal evaluation `harmonicStepProd a k₁ k k = 1`. -/
@[simp, grind =]
lemma harmonicStepProd_self (a k₁ : ℝ) (k : ℕ) : harmonicStepProd a k₁ k k = 1 := by
  simp [harmonicStepProd]

/-- Upper-endpoint recurrence for `harmonicStepProd` when `t ≤ k`. -/
lemma harmonicStepProd_succ_top (a k₁ : ℝ) {t k : ℕ} (htk : t ≤ k) :
    harmonicStepProd a k₁ t (k + 1) =
      harmonicStepProd a k₁ t k * (1 - a / ((k : ℝ) + k₁)) := by
  simp [harmonicStepProd, Finset.prod_Ico_succ_top htk]

/-- Lower-endpoint recurrence for `harmonicStepProd` when `t < k`. -/
lemma harmonicStepProd_succ_bot (a k₁ : ℝ) {t k : ℕ} (htk : t < k) :
    harmonicStepProd a k₁ t k =
      (1 - a / ((t : ℝ) + k₁)) * harmonicStepProd a k₁ (t + 1) k := by
  rw [harmonicStepProd, harmonicStepProd, ← Finset.insert_Ico_add_one_left_eq_Ico htk,
    Finset.prod_insert (by simp)]

/-- Strict positivity of `harmonicStepProd a k₁ t k` when `2 ≤ a` and `4 * a ≤ k₁`. -/
lemma harmonicStepProd_pos {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁) (t k : ℕ) :
    0 < harmonicStepProd a k₁ t k := by
  refine Finset.prod_pos fun τ _ ↦ ?_
  have hden : 0 < (τ : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) τ]
  have hlt : a / ((τ : ℝ) + k₁) < 1 :=
    (div_lt_one hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) τ])
  linarith

/-- Linear ratio upper bound `harmonicStepProd a k₁ k₀ k ≤ (k₀ + k₁) / (k + k₁)` for `k₀ ≤ k`,
`2 ≤ a`, and `4 * a ≤ k₁`. -/
lemma harmonicStepProd_le_ratio {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    harmonicStepProd a k₁ k₀ k ≤ ((k₀ : ℝ) + k₁) / ((k : ℝ) + k₁) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hden : 0 < (k₀ : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
    rw [harmonicStepProd_self, div_self hden.ne']
  | succ m hmk ih =>
    rw [harmonicStepProd_succ_top a k₁ hmk]
    set x : ℝ := (m : ℝ) + k₁
    have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hx1 : 0 < x + 1 := by linarith
    have hfac_nn : 0 ≤ 1 - a / x := by
      have hle : a / x ≤ 1 := (div_le_one hx).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
      linarith
    have hfac_le : 1 - a / x ≤ x / (x + 1) := by
      have h1 : 1 - a / x ≤ (x - 1) / x := by
        rw [one_sub_div hx.ne']
        exact div_le_div_of_nonneg_right (by linarith) hx.le
      refine h1.trans ?_
      rw [div_le_div_iff₀ hx hx1]
      nlinarith
    calc
      harmonicStepProd a k₁ k₀ m * (1 - a / x) ≤ (((k₀ : ℝ) + k₁) / x) * (x / (x + 1)) :=
        mul_le_mul ih hfac_le hfac_nn
          (div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k₀]) hx.le)
      _ = ((k₀ : ℝ) + k₁) / ((m + 1 : ℕ) + k₁) := by
        have hcast : ((m + 1 : ℕ) : ℝ) + k₁ = x + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hx.ne', hx1.ne']

/-- Uniform upper bound `harmonicStepProd a k₁ t k ≤ 1` when `2 ≤ a` and `4 * a ≤ k₁`. -/
lemma harmonicStepProd_le_one {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁) (t k : ℕ) :
    harmonicStepProd a k₁ t k ≤ 1 := by
  rcases le_or_gt t k with htk | hgt
  · refine (harmonicStepProd_le_ratio ha2 hk₁ htk).trans ((div_le_one ?_).mpr ?_)
    · linarith [Nat.cast_nonneg (α := ℝ) k]
    · linarith [Nat.cast_le (α := ℝ).mpr htk]
  · simp [harmonicStepProd, Finset.Ico_eq_empty (not_lt.mpr hgt.le)]

/-- Weighted difference envelope bound for any slowly decaying nonnegative sequence `f : ℕ → ℝ`
satisfying `f t - f (t + 1) ≤ f t / (t + k₁)`. -/
theorem sum_harmonicStepProd_diff_mul_le {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁)
    {k₀ k : ℕ} (hk : k₀ ≤ k) {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t)
    (hf_step : ∀ t, f t - f (t + 1) ≤ f t / ((t : ℝ) + k₁)) :
    harmonicStepProd a k₁ k₀ k * f k₀ +
        ∑ t ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) * f t ≤
      (a / (a - 1)) * f k := by
  have ha1 : 0 < a - 1 := by linarith
  have hstep : ∀ t ∈ Finset.Ico k₀ k,
      (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) * f t ≤
        (a / (a - 1)) *
          (harmonicStepProd a k₁ (t + 1) k * f (t + 1) -
            harmonicStepProd a k₁ t k * f t) := fun t ht ↦ by
    set x : ℝ := (t : ℝ) + k₁
    have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [harmonicStepProd_succ_bot a k₁ (Finset.mem_Ico.mp ht).2]
    set p : ℝ := harmonicStepProd a k₁ (t + 1) k
    have hp : 0 ≤ p := (harmonicStepProd_pos ha2 hk₁ (t + 1) k).le
    have hdiff_nn : 0 ≤ (a / (a - 1)) * (f t / x - (f t - f (t + 1))) :=
      mul_nonneg (div_nonneg (by linarith) ha1.le) (sub_nonneg.mpr (hf_step t))
    have hid : (a / (a - 1)) * (p * f (t + 1) - (1 - a / x) * p * f t) -
        (p - (1 - a / x) * p) * f t =
        p * ((a / (a - 1)) * (f t / x - (f t - f (t + 1)))) := by
      field_simp [ha1.ne', hx.ne']; ring
    linarith [mul_nonneg hp hdiff_nn]
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_Ico_sub (fun t ↦ harmonicStepProd a k₁ t k * f t) hk, harmonicStepProd_self,
    one_mul] at hsum_le
  have hinit : harmonicStepProd a k₁ k₀ k * f k₀ ≤
      (a / (a - 1)) * (harmonicStepProd a k₁ k₀ k * f k₀) :=
    le_mul_of_one_le_left (mul_nonneg (harmonicStepProd_pos ha2 hk₁ k₀ k).le (hf0 k₀))
      ((one_le_div ha1).mpr (by linarith))
  linarith

/-- Harmonic-rate `1 / (t + k₁)` weighted difference envelope bound. -/
theorem sum_harmonicStepProd_diff_div_le {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    harmonicStepProd a k₁ k₀ k / ((k₀ : ℝ) + k₁) +
        ∑ t ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) / ((t : ℝ) + k₁) ≤
      (a / (a - 1)) / ((k : ℝ) + k₁) := by
  let f : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + k₁)
  have hf_step : ∀ t, f t - f (t + 1) ≤ f t / ((t : ℝ) + k₁) := fun t ↦ by
    set x : ℝ := (t : ℝ) + k₁
    have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hx1 : 0 < x + 1 := by linarith
    have hcast : ((t + 1 : ℕ) : ℝ) + k₁ = x + 1 := by push_cast; ring
    have hid : f t / x - (f t - f (t + 1)) = 1 / (x ^ 2 * (x + 1)) := by
      dsimp [f]
      rw [hcast]
      change (1 / x) / x - (1 / x - 1 / (x + 1)) = 1 / (x ^ 2 * (x + 1))
      field_simp [hx.ne', hx1.ne']; ring
    have hpos : 0 ≤ 1 / (x ^ 2 * (x + 1)) := by positivity
    linarith
  simpa only [f, mul_one_div] using sum_harmonicStepProd_diff_mul_le ha2 hk₁ hk
    (fun t ↦ div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) t])) hf_step

/-- Quadratic-step weighted sum bound
$\sum_{t = k_0}^{k - 1} \widetilde{\Pi}_{t + 1, k} / (t + k_1)^2 \le \frac{2}{a (k + k_1)}$. -/
theorem sum_harmonicStepProd_div_sq_le {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ∑ t ∈ Finset.Ico k₀ k, harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 ≤
      2 / (a * ((k : ℝ) + k₁)) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hk_pos : 0 < (k : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hmain := sum_harmonicStepProd_diff_div_le ha2 hk₁ hk
  have hinit_nn : 0 ≤ harmonicStepProd a k₁ k₀ k / ((k₀ : ℝ) + k₁) :=
    div_nonneg (harmonicStepProd_pos ha2 hk₁ k₀ k).le (by linarith [Nat.cast_nonneg (α := ℝ) k₀])
  have hrew : ∑ t ∈ Finset.Ico k₀ k,
      (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) / ((t : ℝ) + k₁) =
      a * ∑ t ∈ Finset.Ico k₀ k, harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hx : 0 < (t : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) t]
    rw [harmonicStepProd_succ_bot a k₁ (Finset.mem_Ico.mp ht).2]
    field_simp [hx.ne']; ring
  have ha_rat : a / (a - 1) ≤ 2 := (div_le_iff₀ ha1).mpr (by linarith)
  have hbound : a * ∑ t ∈ Finset.Ico k₀ k,
      harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 ≤ 2 / ((k : ℝ) + k₁) :=
    (by linarith : a * ∑ t ∈ Finset.Ico k₀ k, _ ≤ (a / (a - 1)) / ((k : ℝ) + k₁)).trans
      (div_le_div_of_nonneg_right ha_rat hk_pos.le)
  rw [le_div_iff₀' (mul_pos ha0 hk_pos)]
  calc
    a * ((k : ℝ) + k₁) * ∑ t ∈ Finset.Ico k₀ k,
        harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2 =
        ((k : ℝ) + k₁) *
          (a * ∑ t ∈ Finset.Ico k₀ k,
            harmonicStepProd a k₁ (t + 1) k / ((t : ℝ) + k₁) ^ 2) := by ring
    _ ≤ ((k : ℝ) + k₁) * (2 / ((k : ℝ) + k₁)) := mul_le_mul_of_nonneg_left hbound hk_pos.le
    _ = 2 := mul_div_cancel₀ 2 hk_pos.ne'

private lemma inv_sqrt_sub_inv_sqrt_add_one_le {x : ℝ} (hx : 0 < x) :
    1 / Real.sqrt x - 1 / Real.sqrt (x + 1) ≤ 1 / (2 * x * Real.sqrt x) := by
  have hx1 : 0 < x + 1 := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsx1 : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr hx1
  have hsum_pos : 0 < Real.sqrt (x + 1) + Real.sqrt x := by positivity
  have hdiff : 1 / Real.sqrt x - 1 / Real.sqrt (x + 1) =
      1 / (Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x)) := by
    have hsq : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
      calc
        (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) =
            Real.sqrt (x + 1) ^ 2 - Real.sqrt x ^ 2 := by ring
        _ = (x + 1) - x := by rw [Real.sq_sqrt hx1.le, Real.sq_sqrt hx.le]
        _ = 1 := by ring
    field_simp [hsx.ne', hsx1.ne', hsum_pos.ne']; linarith
  rw [hdiff]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hle1 : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  calc
    2 * x * Real.sqrt x = Real.sqrt x * Real.sqrt x * (Real.sqrt x + Real.sqrt x) := by
      rw [← sq, Real.sq_sqrt hx.le]; ring
    _ ≤ Real.sqrt x * Real.sqrt (x + 1) * (Real.sqrt (x + 1) + Real.sqrt x) := by gcongr

/-- Square-root-rate `1 / √(t + k₁)` weighted difference envelope bound. -/
theorem sum_harmonicStepProd_diff_div_sqrt_le {a k₁ : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁)
    {k₀ k : ℕ} (hk : k₀ ≤ k) :
    harmonicStepProd a k₁ k₀ k / Real.sqrt ((k₀ : ℝ) + k₁) +
        ∑ t ∈ Finset.Ico k₀ k,
          (harmonicStepProd a k₁ (t + 1) k - harmonicStepProd a k₁ t k) /
            Real.sqrt ((t : ℝ) + k₁) ≤
      (a / (a - 1)) / Real.sqrt ((k : ℝ) + k₁) := by
  let f : ℕ → ℝ := fun t ↦ 1 / Real.sqrt ((t : ℝ) + k₁)
  have hf_step : ∀ t, f t - f (t + 1) ≤ f t / ((t : ℝ) + k₁) := fun t ↦ by
    set x : ℝ := (t : ℝ) + k₁
    have hx : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hcast : ((t + 1 : ℕ) : ℝ) + k₁ = x + 1 := by push_cast; ring
    have hle1 := inv_sqrt_sub_inv_sqrt_add_one_le hx
    have hle2 : 1 / (2 * x * Real.sqrt x) ≤ 1 / (x * Real.sqrt x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [mul_pos hx hsx])
    dsimp [f]
    rw [hcast]
    exact (hle1.trans hle2).trans_eq (by
      change 1 / (x * Real.sqrt x) = (1 / Real.sqrt x) / x
      field_simp [hx.ne', hsx.ne'])
  simpa only [f, mul_one_div] using sum_harmonicStepProd_diff_mul_le ha2 hk₁ hk
    (fun t ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _)) hf_step

/-- Abel partial-summation comparison for forward differences against a nonincreasing weight `B`:
if `0 ≤ p ≤ q`, `p k = q k`, and `B ≥ 0` is nonincreasing on `[k₀, k]`, then differences of `p`
weighted by `B` are dominated by differences of `q` plus the initial term `q k₀ * B k₀`. -/
theorem sum_diff_mul_le_of_noninc {p q B : ℕ → ℝ} {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hp0 : 0 ≤ p k₀) (hB0 : 0 ≤ B k₀) (hpq : ∀ t ∈ Finset.Icc k₀ k, p t ≤ q t)
    (htop : p k = q k) (hB_dec : ∀ t ∈ Finset.Ico k₀ k, B (t + 1) ≤ B t) :
    ∑ t ∈ Finset.Ico k₀ k, (p (t + 1) - p t) * B t ≤
      q k₀ * B k₀ + ∑ t ∈ Finset.Ico k₀ k, (q (t + 1) - q t) * B t := by
  have habel : ∀ r : ℕ → ℝ,
      r k₀ * B k₀ + ∑ t ∈ Finset.Ico k₀ k, (r (t + 1) - r t) * B t =
        r k * B k + ∑ t ∈ Finset.Ico k₀ k, r (t + 1) * (B t - B (t + 1)) := fun r ↦ by
    have htel := Finset.sum_Ico_sub (fun t ↦ r t * B t) hk
    have hpt : ∑ t ∈ Finset.Ico k₀ k, (r (t + 1) - r t) * B t =
        ∑ t ∈ Finset.Ico k₀ k,
          ((r (t + 1) * B (t + 1) - r t * B t) + r (t + 1) * (B t - B (t + 1))) :=
      Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hpt, Finset.sum_add_distrib, htel]; ring
  calc
    ∑ t ∈ Finset.Ico k₀ k, (p (t + 1) - p t) * B t ≤
        p k₀ * B k₀ + ∑ t ∈ Finset.Ico k₀ k, (p (t + 1) - p t) * B t :=
      le_add_of_nonneg_left (mul_nonneg hp0 hB0)
    _ = p k * B k + ∑ t ∈ Finset.Ico k₀ k, p (t + 1) * (B t - B (t + 1)) := habel p
    _ ≤ q k * B k + ∑ t ∈ Finset.Ico k₀ k, q (t + 1) * (B t - B (t + 1)) := by
      rw [htop]
      gcongr with t ht
      · exact sub_nonneg.mpr (hB_dec t ht)
      · have htm := Finset.mem_Ico.mp ht
        exact hpq (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    _ = q k₀ * B k₀ + ∑ t ∈ Finset.Ico k₀ k, (q (t + 1) - q t) * B t := (habel q).symm

/-- Abel partial-summation bound for nondecreasing weights `w : ℕ → [0, 1]` against a sequence `d`
whose partial sums `∑ t ∈ Finset.Ico k₀ s, d t` are uniformly bounded by `M`. -/
theorem abs_sum_mul_le_two_mul_of_mono {w d : ℕ → ℝ} {k₀ k : ℕ} {M : ℝ}
    (hk : k₀ ≤ k) (hM0 : 0 ≤ M) (hw0 : ∀ t ∈ Finset.Ico k₀ k, 0 ≤ w t)
    (hw1 : ∀ t ∈ Finset.Ico k₀ k, w t ≤ 1)
    (hw_mono : ∀ t, k₀ ≤ t → t + 1 < k → w t ≤ w (t + 1))
    (hS : ∀ s ∈ Finset.Icc k₀ k, |∑ t ∈ Finset.Ico k₀ s, d t| ≤ M) :
    |∑ t ∈ Finset.Ico k₀ k, w t * d t| ≤ 2 * M := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [hM0]
  · let S : ℕ → ℝ := fun s ↦ ∑ t ∈ Finset.Ico k₀ s, d t
    have hS_zero : S k₀ = 0 := by simp [S]
    have hS_succ : ∀ t, k₀ ≤ t → d t = S (t + 1) - S t := fun t ht ↦ by
      simp [S, Finset.sum_Ico_succ_top ht]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hm : k₀ ≤ m := by omega
    have habel : ∑ t ∈ Finset.Ico k₀ (m + 1), w t * d t =
        w m * S (m + 1) - ∑ t ∈ Finset.Ico k₀ m, (w (t + 1) - w t) * S (t + 1) := by
      have htel := Finset.sum_Ico_sub (fun t ↦ w t * S t) hm
      rw [Finset.sum_Ico_succ_top hm, hS_succ m hm]
      have hrew : ∑ t ∈ Finset.Ico k₀ m, w t * d t =
          ∑ t ∈ Finset.Ico k₀ m,
            ((w (t + 1) * S (t + 1) - w t * S t) - (w (t + 1) - w t) * S (t + 1)) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [hS_succ t (Finset.mem_Ico.mp ht).1]; ring
      rw [hrew, Finset.sum_sub_distrib, htel, hS_zero]; ring
    rw [habel]
    have hwm0 : 0 ≤ w m := hw0 m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
    have hwm1 : w m ≤ 1 := hw1 m (Finset.mem_Ico.mpr ⟨hm, by omega⟩)
    have hwk0 : 0 ≤ w k₀ := hw0 k₀ (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
    calc
      |w m * S (m + 1) - ∑ t ∈ Finset.Ico k₀ m, (w (t + 1) - w t) * S (t + 1)| ≤
          |w m * S (m + 1)| + |∑ t ∈ Finset.Ico k₀ m, (w (t + 1) - w t) * S (t + 1)| := abs_sub _ _
      _ ≤ w m * |S (m + 1)| + ∑ t ∈ Finset.Ico k₀ m, |(w (t + 1) - w t) * S (t + 1)| := by
        rw [abs_mul, abs_of_nonneg hwm0]
        exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ w m * M + ∑ t ∈ Finset.Ico k₀ m, (w (t + 1) - w t) * M := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (hS (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hwm0)
          (Finset.sum_le_sum fun t ht ↦ ?_)
        have htm := Finset.mem_Ico.mp ht
        have hw_diff : 0 ≤ w (t + 1) - w t := sub_nonneg.mpr (hw_mono t htm.1 (by omega))
        rw [abs_mul, abs_of_nonneg hw_diff]
        exact mul_le_mul_of_nonneg_left
          (hS (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hw_diff
      _ = (2 * w m - w k₀) * M := by
        rw [← Finset.sum_mul, Finset.sum_Ico_sub w hm]; ring
      _ ≤ 2 * M := by nlinarith

/-- Closed-form unrolling of a scalar inhomogeneous first-order linear recurrence
`x (t + 1) = α t * x t + u t` on `[k₀, k)`. -/
theorem unroll_linear_rec {x α u : ℕ → ℝ} {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hstep : ∀ t ∈ Finset.Ico k₀ k, x (t + 1) = α t * x t + u t) :
    x k = (∏ τ ∈ Finset.Ico k₀ k, α τ) * x k₀ +
      ∑ t ∈ Finset.Ico k₀ k, (∏ τ ∈ Finset.Ico (t + 1) k, α τ) * u t := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hmk ih =>
    have hm_step := hstep m (Finset.mem_Ico.mpr ⟨hmk, Nat.lt_succ_self m⟩)
    have hih := ih fun t ht ↦ hstep t (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp ht).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp ht).2⟩)
    rw [hm_step, hih, Finset.prod_Ico_succ_top hmk, Finset.sum_Ico_succ_top hmk,
      Finset.Ico_self, Finset.prod_empty, one_mul]
    have hsum_mul : α m * ∑ t ∈ Finset.Ico k₀ m, (∏ τ ∈ Finset.Ico (t + 1) m, α τ) * u t =
        ∑ t ∈ Finset.Ico k₀ m, (∏ τ ∈ Finset.Ico (t + 1) (m + 1), α τ) * u t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [Finset.prod_Ico_succ_top (Finset.mem_Ico.mp ht).2]; ring
    linarith

/-- Partitioning a finite sum over `Finset.Ico k₀ s` into `k₀ + 1` congruence classes modulo
`k₀ + 1`. -/
theorem sum_Ico_eq_sum_residue_classes (f : ℕ → ℝ) {k₀ s : ℕ} (hk : k₀ ≤ s) :
    ∑ t ∈ Finset.Ico k₀ s, f t =
      ∑ r₀ ∈ Finset.range (k₀ + 1),
        ∑ j ∈ Finset.range ((s - r₀) / (k₀ + 1)), f (j * (k₀ + 1) + k₀ + r₀) := by
  set L : ℕ := k₀ + 1
  have hL : 0 < L := Nat.succ_pos k₀
  induction s, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun r₀ hr₀ ↦ ?_
    have hr_le : r₀ ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
    simp [Nat.div_eq_of_lt (by omega : k₀ - r₀ < L)]
  | succ m hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    let rStar : ℕ := (m - k₀) % L
    let jStar : ℕ := (m - k₀) / L
    have hrStar_lt : rStar < L := Nat.mod_lt (m - k₀) hL
    have hdm : jStar * L + rStar = m - k₀ := Nat.div_add_mod' (m - k₀) L
    have hm_eq : jStar * L + k₀ + rStar = m := by omega
    have hterm : ∀ r₀ ∈ Finset.range L,
        ∑ j ∈ Finset.range ((m + 1 - r₀) / L), f (j * L + k₀ + r₀) =
          (∑ j ∈ Finset.range ((m - r₀) / L), f (j * L + k₀ + r₀)) +
            if r₀ = rStar then f m else 0 := fun r₀ hr₀ ↦ by
      have hr_le : r₀ ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀)
      by_cases hrr : r₀ = rStar
      · have h1 : m - r₀ = k₀ + jStar * L := by omega
        have hq1 : (m - r₀) / L = jStar := by
          rw [h1, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (Nat.lt_succ_self k₀), zero_add]
        have h2 : m + 1 - r₀ = (jStar + 1) * L := by
          have : (jStar + 1) * L = jStar * L + L := Nat.succ_mul jStar L; omega
        have hq2 : (m + 1 - r₀) / L = jStar + 1 := by rw [h2, Nat.mul_div_cancel _ hL]
        rw [hq1, hq2, Finset.sum_range_succ, (by omega : jStar * L + k₀ + r₀ = m),
          ite_eq_left_iff.mpr (fun hne ↦ absurd hrr hne)]
      · simp only [hrr, ↓reduceIte, add_zero]
        have hsucc_mul : (jStar + 1) * L = jStar * L + L := Nat.succ_mul jStar L
        have hq_eq : (m + 1 - r₀) / L = (m - r₀) / L := by
          rcases lt_or_gt_of_ne hrr with hlt | hgt
          · rw [(by omega : m + 1 - r₀ = (rStar - r₀) + (jStar + 1) * L),
              (by omega : m - r₀ = (rStar - r₀ - 1) + (jStar + 1) * L),
              Nat.add_mul_div_right _ _ hL, Nat.add_mul_div_right _ _ hL,
              Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
          · rw [(by omega : m + 1 - r₀ = (k₀ + 1 + rStar - r₀) + jStar * L),
              (by omega : m - r₀ = (k₀ + rStar - r₀) + jStar * L),
              Nat.add_mul_div_right _ _ hL, Nat.add_mul_div_right _ _ hL,
              Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
        rw [hq_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    simp [Finset.mem_range.mpr hrStar_lt]

/-- Two-sided Azuma–Hoeffding tail bound along a single thinned congruence class `t_j =
j (k₀ + 1) + k₀ + r₀` weighted by `harmonicStepProd a k₁ (t_j + 1) k * (h / (t_j + k₁))` for
`k₀`-step lagged martingale differences `m`. -/
theorem thinned_harmonicStepProd_martingale_tail_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {m : ℕ → Ω → ℝ}
    {k₀ r₀ k N : ℕ} {a k₁ h εBar L : ℝ} (ha2 : 2 ≤ a) (hk₁ : 4 * a ≤ k₁) (hh0 : 0 < h)
    (hεBar : 0 < εBar) (hL : 0 < L) (hN : 1 ≤ N)
    (hm_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (m t))
    (hm_bdd : ∀ t ω, |m t ω| ≤ εBar)
    (hm_ce : ∀ t, k₀ ≤ t → P[m t | ℱ (t - k₀)] =ᵐ[P] 0) :
    let tSeq : ℕ → ℕ := fun j ↦ j * (k₀ + 1) + k₀ + r₀
    let dSeq : ℕ → Ω → ℝ := fun j ω ↦
      harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁)) * m (tSeq j) ω
    let bSeq : ℕ → ℝ := fun j ↦
      harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁)) * εBar
    let V : ℝ := ∑ j ∈ Finset.range N, bSeq j ^ 2
    MeasurableSet {ω | Real.sqrt (2 * V * L) < |∑ j ∈ Finset.range N, dSeq j ω|} ∧
      P.real {ω | Real.sqrt (2 * V * L) < |∑ j ∈ Finset.range N, dSeq j ω|} ≤
        2 * Real.exp (-L) := by
  intro tSeq dSeq bSeq V
  let ℋ : Filtration ℕ mΩ :=
    { seq := fun j ↦ ℱ (j * (k₀ + 1) + r₀)
      mono' := fun i j hij ↦ ℱ.mono (by nlinarith)
      le' := fun j ↦ ℱ.le _ }
  have hb_pos : ∀ j, 0 < bSeq j := fun j ↦ by
    have hp := harmonicStepProd_pos ha2 hk₁ (tSeq j + 1) k
    have hden : 0 < (tSeq j : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) (tSeq j)]
    exact mul_pos (mul_pos hp (div_pos hh0 hden)) hεBar
  let bNN : ℕ → ℝ≥0 := fun j ↦ ⟨bSeq j, (hb_pos j).le⟩
  have hd_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (dSeq j) := fun j ↦ by
    have hidx : tSeq j + 1 = (j + 1) * (k₀ + 1) + r₀ := by dsimp [tSeq]; ring
    have hm_j : StronglyMeasurable[ℋ (j + 1)] (m (tSeq j)) := by
      change StronglyMeasurable[ℱ ((j + 1) * (k₀ + 1) + r₀)] (m (tSeq j))
      rw [← hidx]
      exact hm_meas (tSeq j)
    exact hm_j.const_mul _
  have hd_bdd : ∀ j ω, |dSeq j ω| ≤ bSeq j := fun j ω ↦ by
    have hp := (harmonicStepProd_pos ha2 hk₁ (tSeq j + 1) k).le
    have hden : 0 < (tSeq j : ℝ) + k₁ := by linarith [Nat.cast_nonneg (α := ℝ) (tSeq j)]
    have hc : 0 ≤ harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁)) :=
      mul_nonneg hp (div_nonneg hh0.le hden.le)
    dsimp only [dSeq, bSeq]
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hm_bdd (tSeq j) ω) hc
  have hd_int : ∀ j, Integrable (dSeq j) P := fun j ↦
    Integrable.of_bound ((hd_meas j).mono (ℋ.le _)).aestronglyMeasurable (bSeq j)
      (ae_of_all P fun ω ↦ by rw [Real.norm_eq_abs]; exact hd_bdd j ω)
  have hd_ce : ∀ j, P[dSeq j | ℋ j] =ᵐ[P] 0 := fun j ↦ by
    let c : ℝ := harmonicStepProd a k₁ (tSeq j + 1) k * (h / ((tSeq j : ℝ) + k₁))
    have ht_ge : k₀ ≤ tSeq j := by dsimp [tSeq]; omega
    have ht_sub : tSeq j - k₀ = j * (k₀ + 1) + r₀ := by dsimp [tSeq]; omega
    have hce_m : P[m (tSeq j) | ℋ j] =ᵐ[P] 0 := by
      change P[m (tSeq j) | ℱ (j * (k₀ + 1) + r₀)] =ᵐ[P] 0
      rw [← ht_sub]
      exact hm_ce (tSeq j) ht_ge
    have hsmul : P[dSeq j | ℋ j] =ᵐ[P] fun ω ↦ c * P[m (tSeq j) | ℋ j] ω :=
      condExp_smul c (m (tSeq j)) (ℋ j)
    filter_upwards [hsmul, hce_m] with ω h1 h2
    have h1' : P[dSeq j | ℋ j] ω = c * P[m (tSeq j) | ℋ j] ω := h1
    have h2' : P[m (tSeq j) | ℋ j] ω = 0 := h2
    simp [h1', h2']
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, dSeq j ω
  have hM_sub : Submartingale M ℋ P := by
    simpa only [mul_zero, sub_zero] using
      MeasureTheory.submartingale_sum_sub_mul_of_condExp_ge (p := 0) hd_meas hd_int
        (fun j ↦ (hd_ce j).symm.le)
  have hM_sup : Supermartingale M ℋ P := by
    simpa only [mul_zero, sub_zero] using
      MeasureTheory.supermartingale_sum_sub_mul_of_condExp_le (p := 0) hd_meas hd_int
        (fun j ↦ (hd_ce j).le)
  have hinc_bdd : ∀ j < N, ∀ᵐ ω ∂P, |M (j + 1) ω - M j ω| ≤ (bNN j : ℝ) := fun j _ ↦
    ae_of_all P fun ω ↦ by
      have hdiff : M (j + 1) ω - M j ω = dSeq j ω := by
        simp [M, Finset.sum_range_succ]
      rw [hdiff]
      exact hd_bdd j ω
  have hV_eq : ∑ j ∈ Finset.range N, (bNN j : ℝ) ^ 2 = V := rfl
  have hV_pos : 0 < V := by
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    exact lt_of_lt_of_le (sq_pos_of_pos (hb_pos 0))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (bSeq j)) h0)
  set thresh : ℝ := Real.sqrt (2 * V * L)
  have hM_meas : Measurable (M N) := ((hM_sub.stronglyMeasurable N).mono (ℋ.le N)).measurable
  have hmeas_set : MeasurableSet {ω | thresh < |M N ω|} :=
    measurableSet_lt measurable_const hM_meas.norm
  refine ⟨hmeas_set, ?_⟩
  have hthresh0 : 0 ≤ thresh := Real.sqrt_nonneg (2 * V * L)
  have htail_lo := hM_sub.measureReal_sub_le_neg_le_exp N hinc_bdd hthresh0
  have htail_hi := hM_sup.measureReal_sub_ge_le_exp N hinc_bdd hthresh0
  have hexp_eq : -thresh ^ 2 / (2 * ∑ j ∈ Finset.range N, (bNN j : ℝ) ^ 2) = -L := by
    rw [hV_eq]
    have hsq : thresh ^ 2 = 2 * V * L := Real.sq_sqrt (by positivity)
    rw [hsq]
    field_simp [hV_pos.ne']
  rw [hexp_eq] at htail_lo htail_hi
  have hsub_union : {ω | thresh < |M N ω|} ⊆
      {ω | thresh ≤ M N ω - M 0 ω} ∪ {ω | M N ω - M 0 ω ≤ -thresh} := fun ω hω ↦ by
    have hM0 : M 0 ω = 0 := by simp [M]
    rw [Set.mem_ofPred_eq, lt_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, hM0, sub_zero]
    rcases hω with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by linarith)
  calc
    P.real {ω | thresh < |M N ω|} ≤
        P.real ({ω | thresh ≤ M N ω - M 0 ω} ∪ {ω | M N ω - M 0 ω ≤ -thresh}) :=
      measureReal_mono hsub_union
    _ ≤ P.real {ω | thresh ≤ M N ω - M 0 ω} + P.real {ω | M N ω - M 0 ω ≤ -thresh} :=
      measureReal_union_le _ _
    _ ≤ Real.exp (-L) + Real.exp (-L) := add_le_add htail_hi htail_lo
    _ = 2 * Real.exp (-L) := by ring

/-- Concrete non-vacuity witness for `ProbabilityTheory.harmonicStepProd` and its quadratic-sum
bound at `a = 2`, `k₁ = 8`, `k₀ = 1`, `k = 3`. -/
theorem exists_nontrivial_harmonicStepProd_witness :
    0 < harmonicStepProd (2 : ℝ) 8 1 3 ∧
      harmonicStepProd (2 : ℝ) 8 1 3 < 1 ∧
      harmonicStepProd (2 : ℝ) 8 1 3 ≤ (1 + (8 : ℝ)) / (3 + 8) ∧
      ∑ t ∈ Finset.Ico 1 3, harmonicStepProd (2 : ℝ) 8 (t + 1) 3 / ((t : ℝ) + 8) ^ 2 ≤
        2 / (2 * ((3 : ℝ) + 8)) := by
  have hratio : harmonicStepProd (2 : ℝ) 8 1 3 ≤ (1 + (8 : ℝ)) / (3 + 8) := by
    have h := harmonicStepProd_le_ratio (a := 2) (k₁ := 8) (k₀ := 1) (k := 3)
      (by norm_num) (by norm_num) (by decide)
    norm_num at h ⊢
    exact h
  have hsq_sum : ∑ t ∈ Finset.Ico 1 3, harmonicStepProd (2 : ℝ) 8 (t + 1) 3 / ((t : ℝ) + 8) ^ 2 ≤
      2 / (2 * ((3 : ℝ) + 8)) := by
    have h := sum_harmonicStepProd_div_sq_le (a := 2) (k₁ := 8) (k₀ := 1) (k := 3)
      (by norm_num) (by norm_num) (by decide)
    norm_num at h ⊢
    exact h
  refine ⟨harmonicStepProd_pos (by norm_num) (by norm_num) 1 3, ?_, hratio, hsq_sum⟩
  have hprod : harmonicStepProd (2 : ℝ) 8 1 3 = (1 - 2 / 9) * (1 - 2 / 10) := by
    simp [harmonicStepProd, Finset.prod_Ico_succ_top (by decide : 1 ≤ 2)]
    norm_num
  rw [hprod]
  norm_num

end ProbabilityTheory

end
end
