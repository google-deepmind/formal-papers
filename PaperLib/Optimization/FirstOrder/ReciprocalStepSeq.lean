/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize

/-!
# Self-Reciprocal Step-Size Sequences and Logarithmic Square Asymptotics

Parameterized 1-based self-reciprocal step-size recurrences
`s_1(α) = α`, `s_{k + 1}(α) = s_k(α) + (s_k(α))⁻¹` (`α ≥ 1`), additive and quadratic telescoping
identities, strict parameter monotonicity and intermediate-value surjectivity onto `[s_k(1), ∞)`,
two-sided logarithmic square asymptotics `2 * k ≤ (s_k(1)) ^ 2 ≤ 2 * k + (1 / 2) * Real.log (k - 1)`
(`2 ≤ k`), and parameter/index sharpness counterexamples.

## Main declarations

- **Monotone rational helpers**:
  `Optimization.add_div_le_add_div`, `Optimization.add_inv_lt_add_inv`.
- **Reciprocal step-size sequences**:
  `Optimization.recipStepSeq`, `Optimization.recipStepSeq_def`, `Optimization.recipStepSeq_zero`,
  `Optimization.recipStepSeq_one`, `Optimization.recipStepSeq_add_two`,
  `Optimization.recipStepSeq_succ`, `Optimization.stdRecipStepSeq`,
  `Optimization.stdRecipStepSeq_def`, `Optimization.stdRecipStepSeq_zero`,
  `Optimization.stdRecipStepSeq_one`, `Optimization.stdRecipStepSeq_two`,
  `Optimization.stdRecipStepSeq_succ`.
- **Positivity, telescoping, and surjectivity**:
  `Optimization.recipStepSeq_pos`, `Optimization.le_recipStepSeq`,
  `Optimization.one_le_recipStepSeq`, `Optimization.recipStepSeq_lt_succ`,
  `Optimization.one_le_stdRecipStepSeq`, `Optimization.stdRecipStepSeq_pos`,
  `Optimization.one_lt_stdRecipStepSeq`, `Optimization.recipStepSeq_succ_eq_add_sum_inv`,
  `Optimization.recipStepSeq_succ_sq_eq`, `Optimization.two_mul_lt_recipStepSeq_succ_sq`,
  `Optimization.one_add_two_mul_le_stdRecipStepSeq_succ_sq`,
  `Optimization.recipStepSeq_strictMono_left`, `Optimization.recipStepSeq_mono_left`,
  `Optimization.continuousOn_recipStepSeq`, `Optimization.tendsto_recipStepSeq_atTop`,
  `Optimization.exists_recipStepSeq_eq`.
- **Logarithmic square asymptotics and sharpness witnesses**:
  `Optimization.two_mul_le_stdRecipStepSeq_sq`, `Optimization.sqrt_two_mul_le_stdRecipStepSeq`,
  `Optimization.stdRecipStepSeq_sq_le_two_mul_add_half_log`,
  `Optimization.stdRecipStepSeq_le_sqrt_two_mul_add_half_log`,
  `Optimization.two_mul_succ_le_stdRecipStepSeq_succ_sq`,
  `Optimization.stdRecipStepSeq_succ_sq_le_two_mul_succ_add_half_log`,
  `Optimization.stdRecipStepSeq_one_lt_sqrt_two`,
  `Optimization.exists_recipStepSeq_not_mono_below_one`.

## References

* Moslem Zamani, François Glineur, *Exact convergence rate of the last iterate in subgradient
  methods*, arXiv:2307.11134 (2023) (source licensed under CC BY 4.0).
-/

open Set BigOperators

namespace Optimization

private lemma finset_Icc_one_succ_recip (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Monotonicity of `t ↦ t + a / t` on `[√a, ∞)` coupled with numerator monotonicity `a ≤ b`:
if `0 ≤ a ≤ b`, `0 < x ≤ y`, and `a ≤ x ^ 2`, then `x + a / x ≤ y + b / y`. -/
public theorem add_div_le_add_div {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 < x)
    (hxy : x ≤ y) (hax : a ≤ x ^ 2) : x + a / x ≤ y + b / y := by
  have hy : 0 < y := hx.trans_le hxy
  have hxy_sq : x ^ 2 ≤ x * y := by rw [sq]; exact mul_le_mul_of_nonneg_left hxy hx.le
  have hquot_le : a / (x * y) ≤ 1 :=
    (div_le_div_of_nonneg_left ha (sq_pos_of_pos hx) hxy_sq).trans
      ((div_le_one (sq_pos_of_pos hx)).mpr hax)
  have hdiff : (y + a / y) - (x + a / x) = (y - x) * (1 - a / (x * y)) := by
    field_simp [hx.ne', hy.ne']; ring
  linarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hquot_le),
    div_le_div_of_nonneg_right hab hy.le]

/-- Strict monotonicity of `t ↦ t + t⁻¹` on `[1, ∞)`: for `1 ≤ x < y`, `x + x⁻¹ < y + y⁻¹`. -/
public theorem add_inv_lt_add_inv {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : x + x⁻¹ < y + y⁻¹ := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hy_pos : 0 < y := hx_pos.trans hxy
  have hdiff : (y + y⁻¹) - (x + x⁻¹) = (y - x) * (x * y - 1) / (x * y) := by
    field_simp [hx_pos.ne', hy_pos.ne']; ring
  have hpos : 0 < (y - x) * (x * y - 1) / (x * y) :=
    div_pos (mul_pos (sub_pos.mpr hxy) (by nlinarith)) (mul_pos hx_pos hy_pos)
  linarith

/-- Parameterized 1-based reciprocal step-size sequence `s_k(α)`:
`s_0(α) = α`, `s_1(α) = α`, and `s_{k + 2}(α) = s_{k + 1}(α) + (s_{k + 1}(α))⁻¹`. -/
@[expose] public noncomputable def recipStepSeq (α : ℝ) : ℕ → ℝ
  | 0 => α
  | 1 => α
  | k + 2 => recipStepSeq α (k + 1) + (recipStepSeq α (k + 1))⁻¹

/-- Case-split characterization of `recipStepSeq`. -/
public theorem recipStepSeq_def (α : ℝ) (k : ℕ) :
    recipStepSeq α k =
      if k ≤ 1 then α else recipStepSeq α (k - 1) + (recipStepSeq α (k - 1))⁻¹ := by
  match k with
  | 0 | 1 | _ + 2 => simp [recipStepSeq]

@[simp, grind =] public theorem recipStepSeq_zero (α : ℝ) : recipStepSeq α 0 = α := rfl

@[simp, grind =] public theorem recipStepSeq_one (α : ℝ) : recipStepSeq α 1 = α := rfl

@[simp, grind =]
public theorem recipStepSeq_add_two (α : ℝ) (k : ℕ) :
    recipStepSeq α (k + 2) = recipStepSeq α (k + 1) + (recipStepSeq α (k + 1))⁻¹ := rfl

/-- One-step recurrence `recipStepSeq α (k + 1) = recipStepSeq α k + (recipStepSeq α k)⁻¹` for
`1 ≤ k`. -/
public theorem recipStepSeq_succ {α : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    recipStepSeq α (k + 1) = recipStepSeq α k + (recipStepSeq α k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Standard reciprocal step-size sequence `s_k := recipStepSeq 1 k`. -/
@[expose] public noncomputable def stdRecipStepSeq (k : ℕ) : ℝ := recipStepSeq 1 k

/-- Definitional unfolding of `stdRecipStepSeq`. -/
public theorem stdRecipStepSeq_def (k : ℕ) : stdRecipStepSeq k = recipStepSeq 1 k := rfl

@[simp, grind =] public theorem stdRecipStepSeq_zero : stdRecipStepSeq 0 = 1 := rfl

@[simp, grind =] public theorem stdRecipStepSeq_one : stdRecipStepSeq 1 = 1 := rfl

@[simp, grind =]
public theorem stdRecipStepSeq_two : stdRecipStepSeq 2 = 2 := by
  simp [stdRecipStepSeq_def]; norm_num

/-- One-step recurrence for `stdRecipStepSeq` at `1 ≤ k`. -/
public theorem stdRecipStepSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    stdRecipStepSeq (k + 1) = stdRecipStepSeq k + (stdRecipStepSeq k)⁻¹ := by
  simp only [stdRecipStepSeq_def, recipStepSeq_succ hk]

/-- For `0 < α`, every iterate `recipStepSeq α k` is strictly positive. -/
public theorem recipStepSeq_pos {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 < recipStepSeq α k := by
  induction k with
  | zero => exact hα
  | succ m ih =>
    cases m with
    | zero => exact hα
    | succ n => rw [recipStepSeq_add_two]; exact add_pos ih (inv_pos.mpr ih)

/-- For `0 < α`, `α ≤ recipStepSeq α k` for every `k : ℕ`. -/
theorem le_recipStepSeq {α : ℝ} (hα : 0 < α) (k : ℕ) : α ≤ recipStepSeq α k := by
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ n =>
      rw [recipStepSeq_add_two]
      exact ih.trans (le_add_of_nonneg_right (inv_nonneg.mpr (recipStepSeq_pos hα (n + 1)).le))

/-- For `1 ≤ α`, `1 ≤ recipStepSeq α k` for every `k : ℕ`. -/
theorem one_le_recipStepSeq {α : ℝ} (hα : 1 ≤ α) (k : ℕ) : 1 ≤ recipStepSeq α k :=
  hα.trans (le_recipStepSeq (lt_of_lt_of_le zero_lt_one hα) k)

/-- For `0 < α` and `1 ≤ k`, `recipStepSeq α k < recipStepSeq α (k + 1)`. -/
theorem recipStepSeq_lt_succ {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    recipStepSeq α k < recipStepSeq α (k + 1) := by
  rw [recipStepSeq_succ hk]; exact lt_add_of_pos_right _ (inv_pos.mpr (recipStepSeq_pos hα k))

/-- Every term of `stdRecipStepSeq` is at least `1`. -/
theorem one_le_stdRecipStepSeq (k : ℕ) : 1 ≤ stdRecipStepSeq k := one_le_recipStepSeq le_rfl k

/-- Every term of `stdRecipStepSeq` is strictly positive. -/
theorem stdRecipStepSeq_pos (k : ℕ) : 0 < stdRecipStepSeq k := recipStepSeq_pos zero_lt_one k

/-- For `2 ≤ k`, `1 < stdRecipStepSeq k`. -/
theorem one_lt_stdRecipStepSeq {k : ℕ} (hk : 2 ≤ k) : 1 < stdRecipStepSeq k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    exact ih.trans (by
      rw [stdRecipStepSeq_def, stdRecipStepSeq_def]
      exact recipStepSeq_lt_succ zero_lt_one (by omega))

/-- Additive telescoping identity:
`recipStepSeq α (k + 1) = α + ∑ i ∈ Finset.Icc 1 k, (recipStepSeq α i)⁻¹` for all `k : ℕ`. -/
theorem recipStepSeq_succ_eq_add_sum_inv (α : ℝ) (k : ℕ) :
    recipStepSeq α (k + 1) = α + ∑ i ∈ Finset.Icc 1 k, (recipStepSeq α i)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [recipStepSeq_add_two, finset_Icc_one_succ_recip m, Finset.sum_insert (by simp)]
    linarith [ih]

/-- Quadratic telescoping identity for `0 < α`:
`(recipStepSeq α (k + 1)) ^ 2 =
α ^ 2 + 2 * k + ∑ i ∈ Finset.Icc 1 k, ((recipStepSeq α i) ^ 2)⁻¹`. -/
theorem recipStepSeq_succ_sq_eq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (recipStepSeq α (k + 1)) ^ 2 =
      α ^ 2 + 2 * (k : ℝ) + ∑ i ∈ Finset.Icc 1 k, ((recipStepSeq α i) ^ 2)⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hs_pos : 0 < recipStepSeq α (m + 1) := recipStepSeq_pos hα (m + 1)
    rw [recipStepSeq_add_two, add_sq, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one, inv_pow,
      finset_Icc_one_succ_recip m, Finset.sum_insert (by simp)]
    push_cast; linarith [ih]

/-- Strict quadratic lower bound `2 * k < (recipStepSeq α (k + 1)) ^ 2` for `0 < α`. -/
theorem two_mul_lt_recipStepSeq_succ_sq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    2 * (k : ℝ) < (recipStepSeq α (k + 1)) ^ 2 := by
  rw [recipStepSeq_succ_sq_eq hα k]
  linarith [sq_pos_of_pos hα, Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 k) ↦
    inv_nonneg.mpr (sq_nonneg (recipStepSeq α i))]

/-- Global lower bound `1 + 2 * k ≤ (stdRecipStepSeq (k + 1)) ^ 2` for all `k : ℕ`. -/
theorem one_add_two_mul_le_stdRecipStepSeq_succ_sq (k : ℕ) :
    1 + 2 * (k : ℝ) ≤ (stdRecipStepSeq (k + 1)) ^ 2 := by
  rw [stdRecipStepSeq_def, recipStepSeq_succ_sq_eq zero_lt_one k]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 1 k) ↦
    inv_nonneg.mpr (sq_nonneg (recipStepSeq 1 i))]

/-- Strict parameter monotonicity of `α ↦ recipStepSeq α k` on `[1, ∞)` for `1 ≤ k`. -/
theorem recipStepSeq_strictMono_left {α β : ℝ} (hα : 1 ≤ α) (hαβ : α < β) {k : ℕ} (hk : 1 ≤ k) :
    recipStepSeq α k < recipStepSeq β k := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hαβ
  | succ m hm ih =>
    rw [recipStepSeq_succ hm, recipStepSeq_succ hm]
    exact add_inv_lt_add_inv (one_le_recipStepSeq hα m) ih

/-- Weak parameter monotonicity of `α ↦ recipStepSeq α k` on `[1, ∞)` for all `k : ℕ`. -/
theorem recipStepSeq_mono_left {α β : ℝ} (hα : 1 ≤ α) (hαβ : α ≤ β) (k : ℕ) :
    recipStepSeq α k ≤ recipStepSeq β k := by
  cases k with
  | zero => simpa using hαβ
  | succ m =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · exact (recipStepSeq_strictMono_left hα hlt (Nat.succ_pos m)).le

/-- Continuity of `α ↦ recipStepSeq α k` on `Set.Ici 1`. -/
theorem continuousOn_recipStepSeq (k : ℕ) :
    ContinuousOn (fun α ↦ recipStepSeq α k) (Set.Ici 1) := by
  induction k with
  | zero => exact continuousOn_id
  | succ m ih =>
    cases m with
    | zero => exact continuousOn_id
    | succ n =>
      exact ih.add (ih.inv₀ fun α hα ↦
        (lt_of_lt_of_le zero_lt_one (one_le_recipStepSeq hα (n + 1))).ne')

/-- Divergence `recipStepSeq α k → +∞` as `α → +∞` for `1 ≤ k`. -/
theorem tendsto_recipStepSeq_atTop {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (fun α ↦ recipStepSeq α k) Filter.atTop Filter.atTop := by
  induction k, hk using Nat.le_induction with
  | base => exact Filter.tendsto_id
  | succ m hm ih =>
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ ih
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact (recipStepSeq_lt_succ hα hm).le

/-- **Intermediate-value surjectivity of `recipStepSeq` onto `[stdRecipStepSeq k, ∞)`**: for every
`1 ≤ k` and `y ≥ stdRecipStepSeq k`, there exists `α ≥ 1` with `recipStepSeq α k = y`. -/
theorem exists_recipStepSeq_eq {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : stdRecipStepSeq k ≤ y) :
    ∃ α ≥ 1, recipStepSeq α k = y := by
  obtain ⟨b, hyb, hb1⟩ := (((tendsto_recipStepSeq_atTop hk).eventually_ge_atTop y).and
    (Filter.eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨α, hαIcc, hα_eq⟩ := intermediate_value_Icc hb1
    ((continuousOn_recipStepSeq k).mono Set.Icc_subset_Ici_self) ⟨hy, hyb⟩
  exact ⟨α, hαIcc.1, hα_eq⟩

private lemma stdRecipStepSeq_succ_sq_eq_two_mul_add_sum {m : ℕ} (hm : 1 ≤ m) :
    (stdRecipStepSeq (m + 1)) ^ 2 =
      2 * ((m : ℝ) + 1) + ∑ i ∈ Finset.Icc 2 m, ((stdRecipStepSeq i) ^ 2)⁻¹ := by
  rw [stdRecipStepSeq_def, recipStepSeq_succ_sq_eq zero_lt_one m]
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [recipStepSeq_one, one_pow, inv_one, stdRecipStepSeq_def]; ring

/-- Sharp quadratic lower bound `2 * k ≤ (stdRecipStepSeq k) ^ 2` for `2 ≤ k`. -/
theorem two_mul_le_stdRecipStepSeq_sq {k : ℕ} (hk : 2 ≤ k) :
    2 * (k : ℝ) ≤ (stdRecipStepSeq k) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [stdRecipStepSeq_succ_sq_eq_two_mul_add_sum (by omega)]
  push_cast
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.Icc 2 m) ↦
    inv_nonneg.mpr (sq_nonneg (stdRecipStepSeq i))]

/-- Square-root lower bound `√(2 * k) ≤ stdRecipStepSeq k` for `2 ≤ k`. -/
theorem sqrt_two_mul_le_stdRecipStepSeq {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (2 * (k : ℝ)) ≤ stdRecipStepSeq k := by
  rw [← Real.sqrt_sq (stdRecipStepSeq_pos k).le]
  exact Real.sqrt_le_sqrt (two_mul_le_stdRecipStepSeq_sq hk)

/-- Sharp quadratic upper bound `(stdRecipStepSeq k) ^ 2 ≤ 2 * k + (1 / 2) * Real.log (k - 1)` for
`2 ≤ k` (where `k - 1 ≥ 1 > 0`). -/
theorem stdRecipStepSeq_sq_le_two_mul_add_half_log {k : ℕ} (hk : 2 ≤ k) :
    (stdRecipStepSeq k) ^ 2 ≤ 2 * (k : ℝ) + (1 / 2) * Real.log ((k : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  rw [stdRecipStepSeq_succ_sq_eq_two_mul_add_sum hm1]
  have hsum_le : ∑ i ∈ Finset.Icc 2 m, ((stdRecipStepSeq i) ^ 2)⁻¹ ≤
      (1 / 2) * ∑ i ∈ Finset.Icc 2 m, (1 : ℝ) / (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < 2 * (i : ℝ) := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      positivity
    have hinv := inv_anti₀ hi_pos (two_mul_le_stdRecipStepSeq_sq hi2)
    rwa [show (2 * (i : ℝ))⁻¹ = (1 / 2) * ((1 : ℝ) / (i : ℝ)) by ring] at hinv
  have hbij : ∑ i ∈ Finset.Icc 2 m, (1 : ℝ) / (i : ℝ) =
      ∑ t ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((t : ℝ) + 1) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := (Finset.mem_Icc.mp hi₁).1; have := (Finset.mem_Icc.mp hi₂).1; omega)
      (fun t ht ↦ by
        obtain ⟨a, b⟩ := Finset.mem_Icc.mp ht
        exact ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    rw [show ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) by exact_mod_cast Nat.sub_add_cancel hi1]
  have hlog := sum_inv_succ_le_log (m - 1)
  rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm1] at hlog
  rw [hbij] at hsum_le
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
  push_cast; linarith

/-- Square-root upper bound `stdRecipStepSeq k ≤ √(2 * k + (1 / 2) * Real.log (k - 1))` for
`2 ≤ k`. -/
theorem stdRecipStepSeq_le_sqrt_two_mul_add_half_log {k : ℕ} (hk : 2 ≤ k) :
    stdRecipStepSeq k ≤ Real.sqrt (2 * (k : ℝ) + (1 / 2) * Real.log ((k : ℝ) - 1)) := by
  rw [← Real.sqrt_sq (stdRecipStepSeq_pos k).le]
  exact Real.sqrt_le_sqrt (stdRecipStepSeq_sq_le_two_mul_add_half_log hk)

/-- Shifted quadratic lower bound `2 * (N + 1) ≤ (stdRecipStepSeq (N + 1)) ^ 2` for `1 ≤ N`. -/
theorem two_mul_succ_le_stdRecipStepSeq_succ_sq {N : ℕ} (hN : 1 ≤ N) :
    2 * ((N : ℝ) + 1) ≤ (stdRecipStepSeq (N + 1)) ^ 2 := by
  simpa [Nat.cast_add, Nat.cast_one] using two_mul_le_stdRecipStepSeq_sq (k := N + 1) (by omega)

/-- Shifted quadratic upper bound
`(stdRecipStepSeq (N + 1)) ^ 2 ≤ 2 * (N + 1) + (1 / 2) * Real.log N` for `1 ≤ N`. -/
theorem stdRecipStepSeq_succ_sq_le_two_mul_succ_add_half_log {N : ℕ} (hN : 1 ≤ N) :
    (stdRecipStepSeq (N + 1)) ^ 2 ≤ 2 * ((N : ℝ) + 1) + (1 / 2) * Real.log (N : ℝ) := by
  have h := stdRecipStepSeq_sq_le_two_mul_add_half_log (k := N + 1) (by omega)
  rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring] at h
  simpa [Nat.cast_add, Nat.cast_one] using h

/-- Sharpness witnesses for `1 ≤ α` in `recipStepSeq_strictMono_left` and `2 ≤ k` in
`sqrt_two_mul_le_stdRecipStepSeq`: `recipStepSeq (1 / 2) 2 = 5 / 2 > 2 = recipStepSeq 1 2`, and
`stdRecipStepSeq 1 = 1 < √(2 * 1)`. -/
theorem exists_recipStepSeq_not_mono_below_one :
    (∃ α β : ℝ, 0 < α ∧ α < β ∧ recipStepSeq β 2 < recipStepSeq α 2) ∧
      recipStepSeq (1 / 2) 2 = 5 / 2 ∧
      recipStepSeq 1 2 = 2 ∧
      stdRecipStepSeq 1 < Real.sqrt (2 * (1 : ℝ)) := by
  refine ⟨⟨1 / 2, 1, by norm_num, by norm_num, ?_⟩, ?_, ?_, ?_⟩
  · rw [recipStepSeq_add_two, recipStepSeq_one, recipStepSeq_add_two, recipStepSeq_one]; norm_num
  · rw [recipStepSeq_add_two, recipStepSeq_one]; norm_num
  · rw [recipStepSeq_add_two, recipStepSeq_one]; norm_num
  · rw [stdRecipStepSeq_one, mul_one, Real.lt_sqrt zero_le_one]; norm_num

end Optimization
