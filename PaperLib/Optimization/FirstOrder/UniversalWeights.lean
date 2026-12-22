/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Adaptive Cumulative-Product Weights and Power-Sum Estimates

Reusable 1-based cumulative-product weight recurrences, adaptive quadratic step-size roots, and
universal Hölder power-decay and power-sum estimates for conditional-gradient sliding and universal
first-order optimization:

1. **Cumulative-product weights (`Optimization.cumProdWeight`)**: 1-based sequence
   `Γ_0 = 1`, `Γ_1 = 1`, `Γ_{k + 2} = Γ_{k + 1} * (1 - γ_{k + 2})`, positivity, nonnegativity,
   antitonicity, exact reciprocal telescoping `∑_{i = 1}^k γ_i / Γ_i = Γ_k⁻¹`, and linear
   recurrence unrolling `a_k ≤ Γ_k ∑_{i = 1}^k (γ_i / Γ_i) b_i`.
2. **Canonical 1-based Frank–Wolfe step sizes (`Optimization.frankWolfe1Based`)**: `2 / (k + 1)`,
   index-shift bridge to `TauCeti.frankWolfeStepSize`, and closed-form cumulative weight identities
   `Γ_k = 2 / (k * (k + 1))` and `γ_k / Γ_k = k`.
3. **Monotone-weight difference telescoping**: summation-by-parts upper bounds for
   `∑_{i = 1}^k w_i * (d_{i - 1} - d_i)` under nondecreasing nonnegative weights `w`.
4. **Adaptive quadratic step-size root (`Optimization.adaptiveGamma`)**: closed-form positive
   solution of `Γ_{prev} * (1 - γ) = L * γ ^ 2 / k`, unit-interval bounds, antitonicity in `L`, and
   the halving-step doubling bound `adaptiveGamma k (L / 2) Γprev < 2 * adaptiveGamma k L Γprev`.
5. **Universal power-decay constant (`Optimization.universalDecayConst`) and `rpow` estimates**:
   the sharp uniform bound `universalDecayConst ν ^ ((1 + ν) / (1 + 3 * ν)) ≤ 16` on `[0, 1]`,
   the reciprocal-power step inequality `Γ_k⁻¹ ^ s - Γ_{prev}⁻¹ ^ s ≥ (γ_k / 2) * Γ_k⁻¹ ^ s` for
   `s ∈ [1 / 2, 1]`, and mean-value power-sum bounds over `Finset.Icc`.
6. **Non-vacuity and sharpness witnesses**: explicit evaluations of `cumProdWeight`,
   `adaptiveGamma`, and `universalDecayConst`, together with counterexamples demonstrating necessity
   of `γ_i < 1` (`i ≥ 2`) in recurrence unrolling and monotonicity of `w` in weighted difference
   telescoping.

## Main declarations

- **Cumulative-product weights and recurrence unrolling**:
  `Optimization.cumProdWeight`, `Optimization.cumProdWeight_def`,
  `Optimization.cumProdWeight_of_two_le`, `Optimization.cumProdWeight_pos`,
  `Optimization.cumProdWeight_nonneg`, `Optimization.cumProdWeight_le_one`,
  `Optimization.cumProdWeight_antitone`, `Optimization.div_cumProdWeight_eq_inv_sub_inv`,
  `Optimization.sum_Icc_div_cumProdWeight`, `Optimization.mul_sum_Icc_div_cumProdWeight`,
  `Optimization.telescoping_le_of_sub_mul_le`.
- **Canonical 1-based Frank–Wolfe step sizes**:
  `Optimization.frankWolfe1Based`, `Optimization.frankWolfe1Based_def`,
  `Optimization.frankWolfe1Based_succ`, `Optimization.frankWolfe1Based_pos`,
  `Optimization.frankWolfe1Based_le_one`, `Optimization.frankWolfe1Based_lt_one`,
  `Optimization.cumProdWeight_frankWolfe1Based`,
  `Optimization.frankWolfe1Based_div_cumProdWeight`.
- **Weighted difference telescoping**:
  `Optimization.sum_Icc_mul_sub_le_of_bdd`, `Optimization.sum_Icc_mul_sub_le_of_monotone`.
- **Adaptive quadratic step-size root**:
  `Optimization.adaptiveGamma`, `Optimization.adaptiveGamma_def`,
  `Optimization.adaptiveGamma_pos`, `Optimization.adaptiveGamma_le_one`,
  `Optimization.adaptiveGamma_lt_one`, `Optimization.mul_one_sub_eq_div_iff_eq_adaptiveGamma`,
  `Optimization.adaptiveGamma_antitone_left`, `Optimization.adaptiveGamma_half_lt_two_mul`,
  `Optimization.adaptiveGamma_half_le_two_mul`.
- **Universal power-decay constant and power-sum bounds**:
  `Optimization.universalDecayConst`, `Optimization.universalDecayConst_def`,
  `Optimization.universalDecayConst_nonneg`, `Optimization.universalDecayConst_rpow_le_sixteen`,
  `Optimization.inv_rpow_sub_inv_rpow_ge`, `Optimization.sum_Icc_two_rpow_ge`,
  `Optimization.sum_Icc_one_rpow_le_of_nonneg`, `Optimization.sum_Icc_one_rpow_le_of_neg_one_lt`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.cumProdWeight_frankWolfe1Based_two`, `Optimization.adaptiveGamma_two_one_one`,
  `Optimization.universalDecayConst_zero`, `Optimization.universalDecayConst_one`,
  `Optimization.exists_not_telescoping_le_of_eq_one`,
  `Optimization.exists_not_sum_Icc_mul_sub_le_without_monotone`.

## References

* Yuyuan Ouyang, Trevor Squires, *Universal Conditional Gradient Sliding for Convex
  Optimization*, arXiv:2103.11026 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set BigOperators

namespace Optimization

/-! ### 1. Cumulative-product decay weights and recurrence unrolling -/

section CumProdWeight

/-- 1-based cumulative-product decay weight sequence `Γ_k` associated with step sizes `γ : ℕ → ℝ`:
`Γ_0 = 1`, `Γ_1 = 1`, and `Γ_{k + 2} = Γ_{k + 1} * (1 - γ_{k + 2})`. -/
def cumProdWeight (γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => cumProdWeight γ (k + 1) * (1 - γ (k + 2))

/-- Case-split characterization of `cumProdWeight`. -/
theorem cumProdWeight_def (γ : ℕ → ℝ) (k : ℕ) :
    cumProdWeight γ k = if k ≤ 1 then 1 else cumProdWeight γ (k - 1) * (1 - γ k) := by
  match k with
  | 0 => simp [cumProdWeight]
  | 1 => simp [cumProdWeight]
  | m + 2 => simp [cumProdWeight]

@[simp, grind =]
theorem cumProdWeight_zero (γ : ℕ → ℝ) : cumProdWeight γ 0 = 1 := rfl

@[simp, grind =]
theorem cumProdWeight_one (γ : ℕ → ℝ) : cumProdWeight γ 1 = 1 := rfl

@[simp, grind =]
theorem cumProdWeight_succ_succ (γ : ℕ → ℝ) (k : ℕ) :
    cumProdWeight γ (k + 2) = cumProdWeight γ (k + 1) * (1 - γ (k + 2)) := rfl

/-- One-step recurrence `Γ_k = Γ_{k - 1} * (1 - γ_k)` for all `k ≥ 2`. -/
theorem cumProdWeight_of_two_le {γ : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k) :
    cumProdWeight γ k = cumProdWeight γ (k - 1) * (1 - γ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Strict positivity of `cumProdWeight γ k` whenever `γ i < 1` for all `2 ≤ i ≤ k`. -/
theorem cumProdWeight_pos {γ : ℕ → ℝ} {k : ℕ} (hγ : ∀ i, 2 ≤ i → i ≤ k → γ i < 1) :
    0 < cumProdWeight γ k := by
  induction k with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ n =>
      rw [cumProdWeight_succ_succ]
      refine mul_pos (ihm fun i hi2 hik ↦ hγ i hi2 (Nat.le_succ_of_le hik)) ?_
      linarith [hγ (n + 2) (by omega) le_rfl]

/-- Nonnegativity of `cumProdWeight γ k` whenever `γ i ≤ 1` for all `2 ≤ i ≤ k`. -/
theorem cumProdWeight_nonneg {γ : ℕ → ℝ} {k : ℕ} (hγ : ∀ i, 2 ≤ i → i ≤ k → γ i ≤ 1) :
    0 ≤ cumProdWeight γ k := by
  induction k with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ n =>
      rw [cumProdWeight_succ_succ]
      refine mul_nonneg (ihm fun i hi2 hik ↦ hγ i hi2 (Nat.le_succ_of_le hik)) ?_
      linarith [hγ (n + 2) (by omega) le_rfl]

/-- Upper bound `cumProdWeight γ k ≤ 1` whenever `γ i ∈ [0, 1]` for all `2 ≤ i ≤ k`. -/
theorem cumProdWeight_le_one {γ : ℕ → ℝ} {k : ℕ}
    (hγ : ∀ i, 2 ≤ i → i ≤ k → 0 ≤ γ i ∧ γ i ≤ 1) :
    cumProdWeight γ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ m ihm =>
    cases m with
    | zero => simp
    | succ n =>
      rw [cumProdWeight_succ_succ]
      have hprev_nn : 0 ≤ cumProdWeight γ (n + 1) :=
        cumProdWeight_nonneg fun i hi2 hik ↦ (hγ i hi2 (Nat.le_succ_of_le hik)).2
      have hprev_le : cumProdWeight γ (n + 1) ≤ 1 :=
        ihm fun i hi2 hik ↦ hγ i hi2 (Nat.le_succ_of_le hik)
      have hn := hγ (n + 2) (by omega) le_rfl
      nlinarith

/-- `cumProdWeight γ` is antitone on `ℕ` whenever `0 ≤ γ k ≤ 1` for all `k ≥ 2`. -/
theorem cumProdWeight_antitone {γ : ℕ → ℝ} (hγ : ∀ k ≥ 2, 0 ≤ γ k ∧ γ k ≤ 1) :
    Antitone (cumProdWeight γ) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => simp
  | succ n =>
    rw [cumProdWeight_succ_succ]
    have hnn : 0 ≤ cumProdWeight γ (n + 1) :=
      cumProdWeight_nonneg fun i hi2 _ ↦ (hγ i hi2).2
    have hn := hγ (n + 2) (by omega)
    nlinarith

/-- One-step reciprocal identity `γ_i / Γ_i = Γ_i⁻¹ - Γ_{i - 1}⁻¹` for `i ≥ 2` when `Γ_j > 0`
(`γ_j < 1` for `2 ≤ j ≤ i`). -/
theorem div_cumProdWeight_eq_inv_sub_inv {γ : ℕ → ℝ} {i : ℕ} (hi : 2 ≤ i)
    (hγ : ∀ j, 2 ≤ j → j ≤ i → γ j < 1) :
    γ i / cumProdWeight γ i = (cumProdWeight γ i)⁻¹ - (cumProdWeight γ (i - 1))⁻¹ := by
  have hpos_i : 0 < cumProdWeight γ i := cumProdWeight_pos hγ
  have hpos_prev : 0 < cumProdWeight γ (i - 1) :=
    cumProdWeight_pos fun j hj2 hji ↦ hγ j hj2 (hji.trans (Nat.sub_le i 1))
  have hrec := cumProdWeight_of_two_le (γ := γ) hi
  field_simp [hpos_i.ne', hpos_prev.ne']
  linarith

/-- **Reciprocal cumulative-weight sum identity.** If `γ 1 = 1` and `γ i < 1` for all `2 ≤ i ≤ k`,
then for every `k ≥ 1`, `∑ i ∈ Finset.Icc 1 k, γ i / cumProdWeight γ i = (cumProdWeight γ k)⁻¹`. -/
theorem sum_Icc_div_cumProdWeight {γ : ℕ → ℝ} {k : ℕ}
    (hγ1 : γ 1 = 1) (hγ : ∀ i, 2 ≤ i → i ≤ k → γ i < 1) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, γ i / cumProdWeight γ i = (cumProdWeight γ k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp [hγ1]
  | succ n ihn =>
    have hγ_prev : ∀ i, 2 ≤ i → i ≤ n + 1 → γ i < 1 :=
      fun i hi2 hik ↦ hγ i hi2 (Nat.le_succ_of_le hik)
    have hsplit : n + 1 + 1 = (n + 1) + 1 := rfl
    rw [hsplit, Finset.sum_Icc_succ_top (by omega), ihn hγ_prev (by omega),
      div_cumProdWeight_eq_inv_sub_inv (by omega) hγ]
    simp

/-- Normalized convexity-weight sum `Γ_k * ∑_{i = 1}^k γ_i / Γ_i = 1` for `k ≥ 1` under `γ 1 = 1`
and `γ i < 1` (`2 ≤ i ≤ k`). -/
theorem mul_sum_Icc_div_cumProdWeight {γ : ℕ → ℝ} {k : ℕ}
    (hγ1 : γ 1 = 1) (hγ : ∀ i, 2 ≤ i → i ≤ k → γ i < 1) (hk : 1 ≤ k) :
    cumProdWeight γ k * ∑ i ∈ Finset.Icc 1 k, γ i / cumProdWeight γ i = 1 := by
  rw [sum_Icc_div_cumProdWeight hγ1 hγ hk, mul_inv_cancel₀ (cumProdWeight_pos hγ).ne']

/-- **Linear recurrence telescoping bound.** If `γ 1 = 1`, `γ i < 1` for `2 ≤ i ≤ k`, and
`a i ≤ (1 - γ i) * a (i - 1) + γ i * b i` for all `i ∈ Finset.Icc 1 k`, then for `1 ≤ k`,
`a k ≤ cumProdWeight γ k * ∑ i ∈ Finset.Icc 1 k, (γ i / cumProdWeight γ i) * b i`. -/
theorem telescoping_le_of_sub_mul_le {a b γ : ℕ → ℝ} {k : ℕ}
    (hγ1 : γ 1 = 1) (hγ : ∀ i, 2 ≤ i → i ≤ k → γ i < 1)
    (hrec : ∀ i ∈ Finset.Icc 1 k, a i ≤ (1 - γ i) * a (i - 1) + γ i * b i)
    (hk : 1 ≤ k) :
    a k ≤ cumProdWeight γ k * ∑ i ∈ Finset.Icc 1 k, (γ i / cumProdWeight γ i) * b i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simpa [hγ1] using hrec 1 (by simp)
  | succ n ihn =>
    have hγ_prev : ∀ i, 2 ≤ i → i ≤ n + 1 → γ i < 1 :=
      fun i hi2 hik ↦ hγ i hi2 (Nat.le_succ_of_le hik)
    have hrec_prev : ∀ i ∈ Finset.Icc 1 (n + 1), a i ≤ (1 - γ i) * a (i - 1) + γ i * b i :=
      fun i hi ↦ hrec i (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hi).1,
        Nat.le_succ_of_le (Finset.mem_Icc.1 hi).2⟩)
    have ih := ihn hγ_prev hrec_prev (by omega)
    have hstep : a (n + 2) ≤ (1 - γ (n + 2)) * a (n + 1) + γ (n + 2) * b (n + 2) :=
      hrec (n + 2) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have h1mγ_pos : 0 < 1 - γ (n + 2) := sub_pos.2 (hγ (n + 2) (by omega) le_rfl)
    have hΓ_pos : 0 < cumProdWeight γ (n + 2) := cumProdWeight_pos hγ
    have hmul := mul_le_mul_of_nonneg_left ih h1mγ_pos.le
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega), mul_add]
    have hterm1 :
        (1 - γ (n + 2)) *
            (cumProdWeight γ (n + 1) *
              ∑ i ∈ Finset.Icc 1 (n + 1), γ i / cumProdWeight γ i * b i) =
          cumProdWeight γ (n + 2) *
            ∑ i ∈ Finset.Icc 1 (n + 1), γ i / cumProdWeight γ i * b i := by
      rw [cumProdWeight_succ_succ]
      ring
    have hterm2 :
        cumProdWeight γ (n + 2) * (γ (n + 2) / cumProdWeight γ (n + 2) * b (n + 2)) =
          γ (n + 2) * b (n + 2) := by
      field_simp [hΓ_pos.ne']
    change a (n + 2) ≤
      cumProdWeight γ (n + 2) * (∑ i ∈ Finset.Icc 1 (n + 1), γ i / cumProdWeight γ i * b i) +
        cumProdWeight γ (n + 2) * (γ (n + 2) / cumProdWeight γ (n + 2) * b (n + 2))
    linarith

end CumProdWeight

/-! ### 2. Canonical 1-based Frank–Wolfe step size -/

section FrankWolfe1Based

/-- Canonical 1-based conditional-gradient (Frank–Wolfe) step size `γ_k = 2 / (k + 1)`. -/
def frankWolfe1Based (k : ℕ) : ℝ := 2 / ((k : ℝ) + 1)

/-- Defining formula for `frankWolfe1Based`. -/
theorem frankWolfe1Based_def (k : ℕ) : frankWolfe1Based k = 2 / ((k : ℝ) + 1) := rfl

@[simp, grind =]
theorem frankWolfe1Based_zero : frankWolfe1Based 0 = 2 := by
  norm_num [frankWolfe1Based_def]

@[simp, grind =]
theorem frankWolfe1Based_one : frankWolfe1Based 1 = 1 := by
  norm_num [frankWolfe1Based_def]

/-- Index-shift bridge `frankWolfe1Based (k + 1) = TauCeti.frankWolfeStepSize k` connecting 1-based
and 0-based open-loop Frank–Wolfe step sizes. -/
theorem frankWolfe1Based_succ (k : ℕ) :
    frankWolfe1Based (k + 1) = TauCeti.frankWolfeStepSize k := by
  rw [frankWolfe1Based_def, TauCeti.frankWolfeStepSize_def]
  push_cast
  ring

/-- Strict positivity of `frankWolfe1Based k` for all `k : ℕ`. -/
theorem frankWolfe1Based_pos (k : ℕ) : 0 < frankWolfe1Based k := by
  rw [frankWolfe1Based_def]
  positivity

/-- Nonnegativity of `frankWolfe1Based k` for all `k : ℕ`. -/
theorem frankWolfe1Based_nonneg (k : ℕ) : 0 ≤ frankWolfe1Based k :=
  (frankWolfe1Based_pos k).le

/-- Upper bound `frankWolfe1Based k ≤ 1` for all `k ≥ 1`. -/
theorem frankWolfe1Based_le_one {k : ℕ} (hk : 1 ≤ k) : frankWolfe1Based k ≤ 1 := by
  rw [frankWolfe1Based_def, div_le_one (by positivity)]
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  linarith

/-- Strict upper bound `frankWolfe1Based k < 1` for all `k ≥ 2`. -/
theorem frankWolfe1Based_lt_one {k : ℕ} (hk : 2 ≤ k) : frankWolfe1Based k < 1 := by
  rw [frankWolfe1Based_def, div_lt_one (by positivity)]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Closed-form cumulative product `Γ_k = 2 / (k * (k + 1))` for `frankWolfe1Based` (`k ≥ 1`). -/
theorem cumProdWeight_frankWolfe1Based {k : ℕ} (hk : 1 ≤ k) :
    cumProdWeight frankWolfe1Based k = 2 / ((k : ℝ) * ((k : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    norm_num [cumProdWeight_one]
  | succ n ihn =>
    have ih := ihn (by omega)
    change cumProdWeight frankWolfe1Based (n + 2) =
      2 / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1))
    rw [cumProdWeight_succ_succ, ih, frankWolfe1Based_def]
    push_cast
    field_simp
    ring

/-- Closed-form ratio `frankWolfe1Based k / cumProdWeight frankWolfe1Based k = k` (`k ≥ 1`). -/
theorem frankWolfe1Based_div_cumProdWeight {k : ℕ} (hk : 1 ≤ k) :
    frankWolfe1Based k / cumProdWeight frankWolfe1Based k = k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  rw [frankWolfe1Based_def, cumProdWeight_frankWolfe1Based hk]
  field_simp [hk_pos.ne']

end FrankWolfe1Based

/-! ### 3. Monotone-weight difference telescoping -/

section WeightedDifferenceSum

/-- **Nondecreasing-weight difference summation bound (`M` form).** If `0 ≤ w 1`, `w` is
nondecreasing on `1..k`, `0 ≤ d k`, and `d i ≤ M` for all `i < k`, then for `1 ≤ k`,
`∑ i ∈ Finset.Icc 1 k, w i * (d (i - 1) - d i) ≤ w k * M`. -/
theorem sum_Icc_mul_sub_le_of_bdd {w d : ℕ → ℝ} {M : ℝ} {k : ℕ}
    (hw1 : 0 ≤ w 1) (hw : ∀ i, 1 ≤ i → i < k → w i ≤ w (i + 1))
    (hdk : 0 ≤ d k) (hdM : ∀ i < k, d i ≤ M) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, w i * (d (i - 1) - d i) ≤ w k * M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hwk_nn : 0 ≤ w (m + 1) := by
    clear hdk hdM hk
    induction m with
    | zero => exact hw1
    | succ n ihn =>
      have hprev := ihn fun i hi1 hin ↦ hw i hi1 (Nat.lt_succ_of_lt hin)
      exact hprev.trans (hw (n + 1) (by omega) (by omega))
  suffices hstrong :
      (∑ i ∈ Finset.Icc 1 (m + 1), w i * (d (i - 1) - d i)) + w (m + 1) * d (m + 1) ≤
        w (m + 1) * M by
    linarith [mul_nonneg hwk_nn hdk]
  clear hdk hwk_nn hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self]
    have hd0 : d 0 ≤ M := hdM 0 (by omega)
    linarith [mul_le_mul_of_nonneg_left hd0 hw1]
  | succ n ihn =>
    have ih := ihn (fun i hi1 hin ↦ hw i hi1 (Nat.lt_succ_of_lt hin))
      (fun i hin ↦ hdM i (Nat.lt_succ_of_lt hin))
    have hsplit : n + 1 + 1 = (n + 1) + 1 := rfl
    rw [hsplit, Finset.sum_Icc_succ_top (by omega)]
    have hstep_w : 0 ≤ w (n + 2) - w (n + 1) := sub_nonneg.2 (hw (n + 1) (by omega) (by omega))
    have hstep_d : d (n + 1) ≤ M := hdM (n + 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hstep_d hstep_w
    change (∑ i ∈ Finset.Icc 1 (n + 1), w i * (d (i - 1) - d i) +
      w (n + 2) * (d (n + 1) - d (n + 2))) + w (n + 2) * d (n + 2) ≤ w (n + 2) * M
    linarith

/-- **Weighted squared-diameter difference telescoping bound.** If `0 ≤ w 1`, `w` is nondecreasing
on `1..k`, and `0 ≤ d i ≤ D ^ 2` for all `i ≤ k`, then for `1 ≤ k`,
`∑ i ∈ Finset.Icc 1 k, w i * (d (i - 1) - d i) ≤ w k * D ^ 2`. -/
theorem sum_Icc_mul_sub_le_of_monotone {w d : ℕ → ℝ} {D : ℝ} {k : ℕ}
    (hw1 : 0 ≤ w 1) (hw : ∀ i, 1 ≤ i → i < k → w i ≤ w (i + 1))
    (hd : ∀ i ≤ k, 0 ≤ d i ∧ d i ≤ D ^ 2) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, w i * (d (i - 1) - d i) ≤ w k * D ^ 2 :=
  sum_Icc_mul_sub_le_of_bdd hw1 hw (hd k le_rfl).1 (fun i hi ↦ (hd i hi.le).2) hk

end WeightedDifferenceSum

/-! ### 4. Adaptive quadratic step-size root -/

section AdaptiveGamma

/-- Closed-form positive root `γ_k = 2 √(k Γ_{prev}) / (√(4 L + k Γ_{prev}) + √(k Γ_{prev}))` of
the adaptive step-size quadratic equation `Γ_{prev} * (1 - γ) = L * γ ^ 2 / k`. -/
def adaptiveGamma (k : ℕ) (L Γprev : ℝ) : ℝ :=
  2 * Real.sqrt (k * Γprev) / (Real.sqrt (4 * L + k * Γprev) + Real.sqrt (k * Γprev))

/-- Defining formula for `adaptiveGamma`. -/
theorem adaptiveGamma_def (k : ℕ) (L Γprev : ℝ) :
    adaptiveGamma k L Γprev =
      2 * Real.sqrt (k * Γprev) / (Real.sqrt (4 * L + k * Γprev) + Real.sqrt (k * Γprev)) :=
  rfl

/-- Strict positivity of `adaptiveGamma k L Γprev` when `1 ≤ k`, `0 ≤ L`, and `0 < Γprev`. -/
theorem adaptiveGamma_pos {k : ℕ} {L Γprev : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hΓ : 0 < Γprev) :
    0 < adaptiveGamma k L Γprev := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hK_pos : 0 < (k : ℝ) * Γprev := mul_pos hk_pos hΓ
  have hsqrt_pos : 0 < Real.sqrt (k * Γprev) := Real.sqrt_pos.2 hK_pos
  have hsqrt_L_pos : 0 < Real.sqrt (4 * L + k * Γprev) := Real.sqrt_pos.2 (by linarith)
  rw [adaptiveGamma_def]
  exact div_pos (mul_pos two_pos hsqrt_pos) (add_pos hsqrt_L_pos hsqrt_pos)

/-- Upper bound `adaptiveGamma k L Γprev ≤ 1` when `1 ≤ k`, `0 ≤ L`, and `0 < Γprev`. -/
theorem adaptiveGamma_le_one {k : ℕ} {L Γprev : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hΓ : 0 < Γprev) :
    adaptiveGamma k L Γprev ≤ 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hK_pos : 0 < (k : ℝ) * Γprev := mul_pos hk_pos hΓ
  have hsqrt_pos : 0 < Real.sqrt (k * Γprev) := Real.sqrt_pos.2 hK_pos
  have hle : Real.sqrt (k * Γprev) ≤ Real.sqrt (4 * L + k * Γprev) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [adaptiveGamma_def, div_le_one (by linarith)]
  linarith

/-- Strict upper bound `adaptiveGamma k L Γprev < 1` when `1 ≤ k`, `0 < L`, and `0 < Γprev`. -/
theorem adaptiveGamma_lt_one {k : ℕ} {L Γprev : ℝ}
    (hk : 1 ≤ k) (hL : 0 < L) (hΓ : 0 < Γprev) :
    adaptiveGamma k L Γprev < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hK_pos : 0 < (k : ℝ) * Γprev := mul_pos hk_pos hΓ
  have hsqrt_pos : 0 < Real.sqrt (k * Γprev) := Real.sqrt_pos.2 hK_pos
  have hlt : Real.sqrt (k * Γprev) < Real.sqrt (4 * L + k * Γprev) :=
    Real.sqrt_lt_sqrt hK_pos.le (by linarith)
  rw [adaptiveGamma_def, div_lt_one (by linarith)]
  linarith

/-- **Quadratic characterization of `adaptiveGamma`.** For `1 ≤ k`, `0 < L`, `0 < Γprev`, and
`0 < γ`, the step-size balance `Γprev * (1 - γ) = L * γ ^ 2 / k` holds if and only if
`γ = adaptiveGamma k L Γprev`. -/
theorem mul_one_sub_eq_div_iff_eq_adaptiveGamma {k : ℕ} {L Γprev γ : ℝ}
    (hk : 1 ≤ k) (hL : 0 < L) (hΓ : 0 < Γprev) (hγ : 0 < γ) :
    Γprev * (1 - γ) = L * γ ^ 2 / k ↔ γ = adaptiveGamma k L Γprev := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  set K : ℝ := (k : ℝ) * Γprev
  have hK_pos : 0 < K := mul_pos hk_pos hΓ
  set a : ℝ := Real.sqrt K
  set b : ℝ := Real.sqrt (4 * L + K)
  have ha_pos : 0 < a := Real.sqrt_pos.2 hK_pos
  have hb_pos : 0 < b := Real.sqrt_pos.2 (by linarith)
  have ha_sq : a ^ 2 = K := Real.sq_sqrt hK_pos.le
  have hb_sq : b ^ 2 = 4 * L + K := Real.sq_sqrt (by linarith)
  set γ₀ : ℝ := adaptiveGamma k L Γprev
  have hγ₀_pos : 0 < γ₀ := adaptiveGamma_pos hk hL.le hΓ
  have hγ₀_eq : γ₀ = 2 * a / (b + a) := rfl
  have hden_ne : b + a ≠ 0 := (add_pos hb_pos ha_pos).ne'
  have hroot : L * γ₀ ^ 2 + K * γ₀ - K = 0 := by
    rw [hγ₀_eq]
    have hL_eq : L = (b ^ 2 - a ^ 2) / 4 := by linarith
    have hK_eq : K = a ^ 2 := ha_sq.symm
    rw [hL_eq, hK_eq]
    field_simp [hden_ne]
    ring
  have heq_quad : ∀ x : ℝ, Γprev * (1 - x) = L * x ^ 2 / k ↔ L * x ^ 2 + K * x - K = 0 := by
    intro x
    rw [eq_div_iff hk_pos.ne']
    constructor <;> intro h <;> linarith [show Γprev * (1 - x) * k = K - K * x by
      simp only [K]; ring]
  rw [heq_quad γ]
  constructor
  · intro h
    have hdiff : (γ - γ₀) * (L * (γ + γ₀) + K) = 0 := by linarith
    have hpos_fac : 0 < L * (γ + γ₀) + K := by nlinarith
    rcases mul_eq_zero.1 hdiff with hsub | hfac
    · exact sub_eq_zero.1 hsub
    · linarith
  · rintro rfl
    exact hroot

/-- Antitonicity of `adaptiveGamma k L Γprev` with respect to `L ≥ 0` (`1 ≤ k`, `0 < Γprev`). -/
theorem adaptiveGamma_antitone_left {k : ℕ} {L₁ L₂ Γprev : ℝ}
    (hk : 1 ≤ k) (hL₁ : 0 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) (hΓ : 0 < Γprev) :
    adaptiveGamma k L₂ Γprev ≤ adaptiveGamma k L₁ Γprev := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hK_pos : 0 < (k : ℝ) * Γprev := mul_pos hk_pos hΓ
  have hsqrt_pos : 0 < Real.sqrt (k * Γprev) := Real.sqrt_pos.2 hK_pos
  have hsqrt₁_pos : 0 < Real.sqrt (4 * L₁ + k * Γprev) := Real.sqrt_pos.2 (by linarith)
  have hsqrt_le : Real.sqrt (4 * L₁ + k * Γprev) ≤ Real.sqrt (4 * L₂ + k * Γprev) :=
    Real.sqrt_le_sqrt (by linarith)
  rw [adaptiveGamma_def, adaptiveGamma_def]
  exact div_le_div_of_nonneg_left (by positivity) (add_pos hsqrt₁_pos hsqrt_pos) (by linarith)

/-- **Backtracking halving-step doubling bound (strict form).** Halving `L ≥ 0` increases
`adaptiveGamma` by strictly less than a factor of `2` whenever `1 ≤ k` and `0 < Γprev`. -/
theorem adaptiveGamma_half_lt_two_mul {k : ℕ} {L Γprev : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hΓ : 0 < Γprev) :
    adaptiveGamma k (L / 2) Γprev < 2 * adaptiveGamma k L Γprev := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  set K : ℝ := (k : ℝ) * Γprev
  have hK_pos : 0 < K := mul_pos hk_pos hΓ
  have ha_pos : 0 < Real.sqrt K := Real.sqrt_pos.2 hK_pos
  have hb_pos : 0 < Real.sqrt (4 * L + K) := Real.sqrt_pos.2 (by linarith)
  have hc_pos : 0 < Real.sqrt (4 * (L / 2) + K) := Real.sqrt_pos.2 (by linarith)
  have hsq_lt : Real.sqrt (4 * L + K) < 2 * Real.sqrt (4 * (L / 2) + K) := by
    have h1 : (Real.sqrt (4 * L + K)) ^ 2 = 4 * L + K := Real.sq_sqrt (by linarith)
    have h2 : (2 * Real.sqrt (4 * (L / 2) + K)) ^ 2 = 8 * L + 4 * K := by
      calc (2 * Real.sqrt (4 * (L / 2) + K)) ^ 2
          = 4 * (Real.sqrt (4 * (L / 2) + K)) ^ 2 := by ring
        _ = 4 * (4 * (L / 2) + K) := by rw [Real.sq_sqrt (by linarith)]
        _ = 8 * L + 4 * K := by ring
    nlinarith
  have hrhs : 2 * adaptiveGamma k L Γprev =
      (4 * Real.sqrt K) / (Real.sqrt (4 * L + K) + Real.sqrt K) := by
    rw [adaptiveGamma_def]
    ring
  rw [hrhs, adaptiveGamma_def]
  change 2 * Real.sqrt K / (Real.sqrt (4 * (L / 2) + K) + Real.sqrt K) <
    4 * Real.sqrt K / (Real.sqrt (4 * L + K) + Real.sqrt K)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Non-strict corollary `adaptiveGamma k (L / 2) Γprev ≤ 2 * adaptiveGamma k L Γprev`. -/
theorem adaptiveGamma_half_le_two_mul {k : ℕ} {L Γprev : ℝ}
    (hk : 1 ≤ k) (hL : 0 ≤ L) (hΓ : 0 < Γprev) :
    adaptiveGamma k (L / 2) Γprev ≤ 2 * adaptiveGamma k L Γprev :=
  (adaptiveGamma_half_lt_two_mul hk hL hΓ).le

end AdaptiveGamma

/-! ### 5. Universal Hölder power-decay constant and power-sum estimates -/

section UniversalPowerDecay

/-- Universal Hölder power-decay constant
`C_ν = ((1 + 2ν) / (1 + 3ν)) ^ ((1 + 3ν) / (1 + ν)) * ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) *
2 ^ ((4 + 10ν) / (1 + ν))`.
At `ν = 1`, `0 ^ (0 : ℝ) = 1` matches the continuous limit `lim_{ν → 1⁻} ((1 - ν) / (1 + ν)) ^
((1 - ν) / (1 + ν)) = 1`. -/
def universalDecayConst (ν : ℝ) : ℝ :=
  ((1 + 2 * ν) / (1 + 3 * ν)) ^ ((1 + 3 * ν) / (1 + ν)) *
    ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) *
    2 ^ ((4 + 10 * ν) / (1 + ν))

/-- Defining formula for `universalDecayConst`. -/
theorem universalDecayConst_def (ν : ℝ) :
    universalDecayConst ν =
      ((1 + 2 * ν) / (1 + 3 * ν)) ^ ((1 + 3 * ν) / (1 + ν)) *
        ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν)) *
        2 ^ ((4 + 10 * ν) / (1 + ν)) :=
  rfl

/-- Nonnegativity of `universalDecayConst ν` for all `ν ∈ [0, 1]`. -/
theorem universalDecayConst_nonneg {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ universalDecayConst ν := by
  rcases hν with ⟨hν0, hν1⟩
  rw [universalDecayConst_def]
  have h1 : 0 ≤ (1 + 2 * ν) / (1 + 3 * ν) := div_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - ν) / (1 + ν) := div_nonneg (by linarith) (by linarith)
  positivity

/-- **Uniform `16`-bound for `universalDecayConst`.** For every `ν ∈ [0, 1]`,
`universalDecayConst ν ^ ((1 + ν) / (1 + 3 * ν)) ≤ 16`. -/
theorem universalDecayConst_rpow_le_sixteen {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    universalDecayConst ν ^ ((1 + ν) / (1 + 3 * ν)) ≤ 16 := by
  rcases hν with ⟨hν0, hν1⟩
  have h1pν : 0 < 1 + ν := by linarith
  have h1p3ν : 0 < 1 + 3 * ν := by linarith
  set A : ℝ := ((1 + 2 * ν) / (1 + 3 * ν)) ^ ((1 + 3 * ν) / (1 + ν))
  set B : ℝ := ((1 - ν) / (1 + ν)) ^ ((1 - ν) / (1 + ν))
  set C : ℝ := (2 : ℝ) ^ ((4 + 10 * ν) / (1 + ν))
  have hA_nn : 0 ≤ A := Real.rpow_nonneg (div_nonneg (by linarith) h1p3ν.le) _
  have hA_le : A ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by linarith) h1p3ν.le)
      ((div_le_one h1p3ν).2 (by linarith)) (div_nonneg h1p3ν.le h1pν.le)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg (by linarith) h1pν.le) _
  have hB_le : B ≤ 1 :=
    Real.rpow_le_one (div_nonneg (by linarith) h1pν.le)
      ((div_le_one h1pν).2 (by linarith)) (div_nonneg (by linarith) h1pν.le)
  have hC_nn : 0 ≤ C := by positivity
  have hexp_le : (4 + 10 * ν) / (1 + ν) ≤ 4 * (1 + 3 * ν) / (1 + ν) :=
    div_le_div_of_nonneg_right (by linarith) h1pν.le
  have hC_le : C ≤ (2 : ℝ) ^ (4 * (1 + 3 * ν) / (1 + ν)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hprod_le : universalDecayConst ν ≤ (2 : ℝ) ^ (4 * (1 + 3 * ν) / (1 + ν)) := by
    change A * B * C ≤ _
    have hAB_le : A * B ≤ 1 := by nlinarith
    have hAB_nn : 0 ≤ A * B := mul_nonneg hA_nn hB_nn
    calc A * B * C
        ≤ 1 * C := mul_le_mul_of_nonneg_right hAB_le hC_nn
      _ = C := one_mul C
      _ ≤ (2 : ℝ) ^ (4 * (1 + 3 * ν) / (1 + ν)) := hC_le
  have hs_nn : 0 ≤ (1 + ν) / (1 + 3 * ν) := div_nonneg h1pν.le h1p3ν.le
  calc universalDecayConst ν ^ ((1 + ν) / (1 + 3 * ν))
      ≤ ((2 : ℝ) ^ (4 * (1 + 3 * ν) / (1 + ν))) ^ ((1 + ν) / (1 + 3 * ν)) :=
        Real.rpow_le_rpow (universalDecayConst_nonneg ⟨hν0, hν1⟩) hprod_le hs_nn
    _ = (2 : ℝ) ^ ((4 * (1 + 3 * ν) / (1 + ν)) * ((1 + ν) / (1 + 3 * ν))) :=
        (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (4 : ℝ) := by
        congr 1
        field_simp [h1pν.ne', h1p3ν.ne']
    _ = 16 := by norm_num

/-- **Abstract reciprocal-power step inequality.** If `s ∈ [1 / 2, 1]`, `0 < Γk`, `0 < Γprev`,
`γk ∈ (0, 1]`, and `Γk = Γprev * (1 - γk)`, then
`(γk / 2) * Γk⁻¹ ^ s ≤ Γk⁻¹ ^ s - Γprev⁻¹ ^ s`. -/
theorem inv_rpow_sub_inv_rpow_ge {s Γk Γprev γk : ℝ}
    (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) (hΓk : 0 < Γk) (hΓprev : 0 < Γprev)
    (hγk : γk ∈ Set.Ioc (0 : ℝ) 1) (hrel : Γk = Γprev * (1 - γk)) :
    (γk / 2) * Γk⁻¹ ^ s ≤ Γk⁻¹ ^ s - Γprev⁻¹ ^ s := by
  set r : ℝ := 1 - γk
  have hr_pos : 0 < r := by
    by_contra hle
    have hnp : r ≤ 0 := not_lt.1 hle
    have : Γprev * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΓprev.le hnp
    linarith
  have hr_lt_one : r < 1 := by simp only [r]; linarith [hγk.1]
  have hinv_rel : Γprev⁻¹ = r * Γk⁻¹ := by
    have hrel' : Γk = Γprev * r := hrel
    field_simp [hΓk.ne', hΓprev.ne']
    linarith
  have hr_pow_le_half : r ^ s ≤ r ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt_one.le hs.1
  have hr_half_le_amgm : r ^ (1 / 2 : ℝ) ≤ (1 + r) / 2 := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : 0 ≤ (Real.sqrt r - 1) ^ 2 := sq_nonneg _
    have hr_sq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr_pos.le
    linarith
  have h1mr : γk / 2 ≤ 1 - r ^ s := by
    have hγ_eq : γk = 1 - r := by simp [r]
    linarith
  have hΓ_rpow_nn : 0 ≤ Γk⁻¹ ^ s := Real.rpow_nonneg (inv_nonneg.2 hΓk.le) s
  have hprev_rpow : Γprev⁻¹ ^ s = r ^ s * Γk⁻¹ ^ s := by
    rw [hinv_rel, Real.mul_rpow hr_pos.le (inv_nonneg.2 hΓk.le)]
  rw [hprev_rpow]
  have hmul := mul_le_mul_of_nonneg_right h1mr hΓ_rpow_nn
  linarith

/-- Mean-value theorem witness on `[a, a + 1]` (`a > 0`, `p > -1`) for
`x ↦ x ^ (p + 1) / (p + 1)`. -/
private lemma exists_mem_Ioo_rpow_eq_sub_div {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    ∃ c ∈ Set.Ioo a (a + 1), c ^ p = ((a + 1) ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  let f : ℝ → ℝ := fun x ↦ x ^ (p + 1) / (p + 1)
  have hd : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt f (x ^ p) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hpow := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx_pos.ne')).div_const (p + 1)
    have hsimp : (p + 1) * x ^ (p + 1 - 1) / (p + 1) = x ^ p := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hp1]
    rwa [hsimp] at hpow
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ x ^ p)
    (by linarith : a < a + 1) hcont (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
  refine ⟨c, hc_mem, ?_⟩
  rw [hc_eq]
  simp only [f, add_sub_cancel_left, div_one]
  ring

private lemma sum_Icc_two_rpow_sub_prev (p : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 2 k, ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1)) =
      (k : ℝ) ^ (p + 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp
  | succ n ihn =>
    have ih := ihn (by omega)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega), ih]
    have hsub : (((n + 1 + 1 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub]
    ring

/-- **Power-sum lower bound over `2..k`.** For `0 ≤ p` and `2 ≤ k`,
`(1 / (2 * (p + 1))) * (k : ℝ) ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ p`. -/
theorem sum_Icc_two_rpow_ge {p : ℝ} {k : ℕ} (hp : 0 ≤ p) (hk : 2 ≤ k) :
    (1 / (2 * (p + 1))) * (k : ℝ) ^ (p + 1) ≤ ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ p := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hstep : ∀ i ∈ Finset.Icc 2 k,
      ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1)) / (p + 1) ≤ (i : ℝ) ^ p := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.1 hi).1
    have ha_pos : 0 < (i : ℝ) - 1 := by
      have hi_cast : (2 : ℝ) ≤ i := by exact_mod_cast hi2
      linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_rpow_eq_sub_div ha_pos (by linarith)
    rw [sub_add_cancel] at hc_mem hc_eq
    rw [← hc_eq]
    exact Real.rpow_le_rpow (ha_pos.trans hc_mem.1).le hc_mem.2.le hp
  have hsum_le : (((k : ℝ) ^ (p + 1) - 1) / (p + 1)) ≤ ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ p := by
    calc ((k : ℝ) ^ (p + 1) - 1) / (p + 1)
        = (∑ i ∈ Finset.Icc 2 k, ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1))) * (p + 1)⁻¹ := by
            rw [sum_Icc_two_rpow_sub_prev p (by omega), div_eq_mul_inv]
      _ = ∑ i ∈ Finset.Icc 2 k, ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1)) / (p + 1) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (div_eq_mul_inv _ _).symm
      _ ≤ ∑ i ∈ Finset.Icc 2 k, (i : ℝ) ^ p := Finset.sum_le_sum hstep
  refine le_trans ?_ hsum_le
  have hk_ge_two : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_rpow_ge_two : 2 ≤ (k : ℝ) ^ (p + 1) := by
    calc (2 : ℝ)
        = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ (k : ℝ) ^ (p + 1) := Real.rpow_le_rpow (by norm_num) hk_ge_two hp1_pos.le
  have hnum : (1 / 2 : ℝ) * (k : ℝ) ^ (p + 1) ≤ (k : ℝ) ^ (p + 1) - 1 := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum hp1_pos.le
  calc 1 / (2 * (p + 1)) * (k : ℝ) ^ (p + 1)
      = ((1 / 2 : ℝ) * (k : ℝ) ^ (p + 1)) / (p + 1) := by field_simp [hp1_pos.ne']
    _ ≤ ((k : ℝ) ^ (p + 1) - 1) / (p + 1) := hdiv

/-- **Power-sum upper bound over `1..N` for nonnegative exponents.** For `0 ≤ p` and `N : ℕ`,
`∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ p ≤ (1 / (p + 1)) * ((N : ℝ) + 1) ^ (p + 1)`. -/
theorem sum_Icc_one_rpow_le_of_nonneg {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ p ≤ (1 / (p + 1)) * ((N : ℝ) + 1) ^ (p + 1) := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hstep : ∀ i ∈ Finset.Icc 1 N,
      (i : ℝ) ^ p ≤ (((i : ℝ) + 1) ^ (p + 1) - (i : ℝ) ^ (p + 1)) / (p + 1) := by
    intro i hi
    have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by
      have := (Finset.mem_Icc.1 hi).1; omega))
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_rpow_eq_sub_div hi_pos (by linarith)
    rw [← hc_eq]
    exact Real.rpow_le_rpow hi_pos.le hc_mem.1.le hp
  have htel : ∀ n : ℕ,
      ∑ i ∈ Finset.Icc 1 n, (((i : ℝ) + 1) ^ (p + 1) - (i : ℝ) ^ (p + 1)) =
        ((n : ℝ) + 1) ^ (p + 1) - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_Icc_succ_top (by omega), ihm]
      push_cast
      ring
  calc ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ p
      ≤ ∑ i ∈ Finset.Icc 1 N, (((i : ℝ) + 1) ^ (p + 1) - (i : ℝ) ^ (p + 1)) / (p + 1) :=
        Finset.sum_le_sum hstep
    _ = (∑ i ∈ Finset.Icc 1 N, (((i : ℝ) + 1) ^ (p + 1) - (i : ℝ) ^ (p + 1))) / (p + 1) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
    _ = (((N : ℝ) + 1) ^ (p + 1) - 1) / (p + 1) := by rw [htel N]
    _ ≤ ((N : ℝ) + 1) ^ (p + 1) / (p + 1) :=
        div_le_div_of_nonneg_right (by linarith) hp1_pos.le
    _ = (1 / (p + 1)) * ((N : ℝ) + 1) ^ (p + 1) := by ring

/-- **Power-sum upper bound over `1..N` for negative exponents `p ∈ (-1, 0)`.** For `-1 < p`,
`p < 0`, and `1 ≤ N`,
`∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ p ≤ (1 + 1 / (p + 1)) * (N : ℝ) ^ (p + 1)`. -/
theorem sum_Icc_one_rpow_le_of_neg_one_lt {p : ℝ} {N : ℕ}
    (hp_gt : -1 < p) (hp_lt : p < 0) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ p ≤ (1 + 1 / (p + 1)) * (N : ℝ) ^ (p + 1) := by
  have hp1_pos : 0 < p + 1 := by linarith
  have hsplit_set : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_mem : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hstep : ∀ i ∈ Finset.Icc 2 N,
      (i : ℝ) ^ p ≤ ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1)) / (p + 1) := by
    intro i hi
    have hi2 : 2 ≤ i := (Finset.mem_Icc.1 hi).1
    have ha_pos : 0 < (i : ℝ) - 1 := by
      have hi_cast : (2 : ℝ) ≤ i := by exact_mod_cast hi2
      linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_rpow_eq_sub_div ha_pos hp_gt
    rw [sub_add_cancel] at hc_mem hc_eq
    rw [← hc_eq]
    exact Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc_mem.1) hc_mem.2.le hp_lt.le
  have hN_ge_one : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have h1_le_Npow : 1 ≤ (N : ℝ) ^ (p + 1) := by
    calc (1 : ℝ)
        = (1 : ℝ) ^ (p + 1) := (Real.one_rpow (p + 1)).symm
      _ ≤ (N : ℝ) ^ (p + 1) := Real.rpow_le_rpow zero_le_one hN_ge_one hp1_pos.le
  rw [hsplit_set, Finset.sum_insert hnot_mem, Nat.cast_one, Real.one_rpow]
  have htail :
      ∑ i ∈ Finset.Icc 2 N, (i : ℝ) ^ p ≤ ((N : ℝ) ^ (p + 1) - 1) / (p + 1) := by
    calc ∑ i ∈ Finset.Icc 2 N, (i : ℝ) ^ p
        ≤ ∑ i ∈ Finset.Icc 2 N, ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1)) / (p + 1) :=
          Finset.sum_le_sum hstep
      _ = (∑ i ∈ Finset.Icc 2 N, ((i : ℝ) ^ (p + 1) - ((i : ℝ) - 1) ^ (p + 1))) / (p + 1) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
      _ = ((N : ℝ) ^ (p + 1) - 1) / (p + 1) := by rw [sum_Icc_two_rpow_sub_prev p hN]
  have hdiv_le : ((N : ℝ) ^ (p + 1) - 1) / (p + 1) ≤ (1 / (p + 1)) * (N : ℝ) ^ (p + 1) := by
    calc ((N : ℝ) ^ (p + 1) - 1) / (p + 1)
        ≤ (N : ℝ) ^ (p + 1) / (p + 1) := div_le_div_of_nonneg_right (by linarith) hp1_pos.le
      _ = (1 / (p + 1)) * (N : ℝ) ^ (p + 1) := by ring
  linarith [show 1 * (N : ℝ) ^ (p + 1) + (1 / (p + 1)) * (N : ℝ) ^ (p + 1) =
    (1 + 1 / (p + 1)) * (N : ℝ) ^ (p + 1) by ring]

end UniversalPowerDecay

/-! ### 6. Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete evaluation `cumProdWeight frankWolfe1Based 2 = 1 / 3` and ratio
`frankWolfe1Based 2 / cumProdWeight frankWolfe1Based 2 = 2`. -/
theorem cumProdWeight_frankWolfe1Based_two :
    cumProdWeight frankWolfe1Based 2 = 1 / 3 ∧
      frankWolfe1Based 2 / cumProdWeight frankWolfe1Based 2 = 2 := by
  refine ⟨?_, ?_⟩
  · rw [cumProdWeight_frankWolfe1Based (by omega)]
    norm_num
  · rw [frankWolfe1Based_div_cumProdWeight (by omega)]
    norm_num

/-- Concrete evaluation `adaptiveGamma 2 1 1 = √3 - 1`, strict inclusion in `(0, 1)`, and
verification of the quadratic balance `1 * (1 - γ) = 1 * γ ^ 2 / 2`. -/
theorem adaptiveGamma_two_one_one :
    adaptiveGamma 2 1 1 = Real.sqrt 3 - 1 ∧
      adaptiveGamma 2 1 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 * (1 - adaptiveGamma 2 1 1) = 1 * (adaptiveGamma 2 1 1) ^ 2 / (2 : ℕ) := by
  have heq : adaptiveGamma 2 1 1 = Real.sqrt 3 - 1 := by
    rw [adaptiveGamma_def]
    push_cast
    have h6 : (4 * (1 : ℝ) + 2 * 1) = 3 * 2 := by norm_num
    have h2 : (2 : ℝ) * 1 = 2 := by norm_num
    rw [h6, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hden : Real.sqrt 3 * Real.sqrt 2 + Real.sqrt 2 = (Real.sqrt 3 + 1) * Real.sqrt 2 := by
      ring
    rw [hden, mul_div_mul_right _ _ hsqrt2_ne]
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hden3_ne : Real.sqrt 3 + 1 ≠ 0 := by linarith
    rw [div_eq_iff hden3_ne]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpos : 0 < adaptiveGamma 2 1 1 := adaptiveGamma_pos (by omega) (by norm_num) one_pos
  have hlt : adaptiveGamma 2 1 1 < 1 := adaptiveGamma_lt_one (by omega) one_pos one_pos
  refine ⟨heq, ⟨hpos, hlt⟩, ?_⟩
  exact (mul_one_sub_eq_div_iff_eq_adaptiveGamma (by omega) one_pos one_pos hpos).2 rfl

/-- Exact evaluation `universalDecayConst 0 = 16`, demonstrating sharpness of
`universalDecayConst_rpow_le_sixteen` at the nonsmooth endpoint `ν = 0`. -/
@[simp, grind =]
theorem universalDecayConst_zero : universalDecayConst 0 = 16 := by
  norm_num [universalDecayConst_def]

/-- Exact evaluation `universalDecayConst 1 = 72` at the smooth endpoint `ν = 1`. -/
theorem universalDecayConst_one : universalDecayConst 1 = 72 := by
  norm_num [universalDecayConst_def]

/-- **Sharpness of `γ i < 1` (`i ≥ 2`) in `telescoping_le_of_sub_mul_le`.** Allowing `γ 2 = 1`
within `γ i ∈ [0, 1]` collapses `cumProdWeight γ 2` to `0` and refutes the telescoping upper bound
at `k = 2`. -/
theorem exists_not_telescoping_le_of_eq_one :
    ∃ a b γ : ℕ → ℝ,
      γ 1 = 1 ∧
      (∀ i ∈ Finset.Icc 1 2, γ i ∈ Set.Icc 0 1) ∧
      (∀ i ∈ Finset.Icc 1 2, a i ≤ (1 - γ i) * a (i - 1) + γ i * b i) ∧
      ¬ (a 2 ≤ cumProdWeight γ 2 * ∑ i ∈ Finset.Icc 1 2, (γ i / cumProdWeight γ i) * b i) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, rfl, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun _ _ ↦ by norm_num, ?_⟩
  have hΓ2 : cumProdWeight (fun _ ↦ (1 : ℝ)) 2 = 0 := by
    simp [cumProdWeight_succ_succ]
  rw [hΓ2, zero_mul]
  norm_num

/-- **Sharpness of weight monotonicity in `sum_Icc_mul_sub_le_of_monotone`.** For the strictly
decreasing nonnegative weights `w 1 = 2, w 2 = 1` and bounded sequence `d 0 = 1, d 1 = d 2 = 0`
(`D = 1`), `∑ i ∈ Finset.Icc 1 2, w i * (d (i - 1) - d i) = 2 > 1 = w 2 * D ^ 2`. -/
theorem exists_not_sum_Icc_mul_sub_le_without_monotone :
    ∃ w d : ℕ → ℝ,
      0 ≤ w 1 ∧
      (∀ i ≤ 2, 0 ≤ d i ∧ d i ≤ (1 : ℝ) ^ 2) ∧
      ¬ (∑ i ∈ Finset.Icc 1 2, w i * (d (i - 1) - d i) ≤ w 2 * (1 : ℝ) ^ 2) := by
  refine ⟨fun i ↦ if i = 1 then 2 else 1, fun i ↦ if i = 0 then 1 else 0, by norm_num, ?_, ?_⟩
  · intro i _
    dsimp only
    split_ifs <;> norm_num
  · have hpair : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
    rw [hpair]
    norm_num

end Witnesses

end Optimization

end

end
