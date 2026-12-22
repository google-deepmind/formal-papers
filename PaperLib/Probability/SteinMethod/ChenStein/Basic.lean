module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Basic

import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Stein Operator, Canonical Solution, and Chen–Stein Characterization

Louis H. Y. Chen's discrete Stein method replaces the Gaussian differential operator on `ℝ` by the
first-order difference operator `(r : ℝ) * g (k + 1) - (k : ℝ) * g k` on `ℕ` at rate `r : ℝ≥0`.
This module defines the Poisson Stein operator, canonical Chen–Stein solution, and indicator
solution; proves the discrete forward-difference Lipschitz helper, exact Chen–Stein difference
equation, and upper-tail series representation; and establishes the Chen–Stein moment
characterization of `ProbabilityTheory.poissonMeasure` together with positive and negative
witnesses.

## Main declarations

* `ProbabilityTheory.poissonSteinOp`, `ProbabilityTheory.abs_sub_le_mul_abs_sub_of_fwdDiff_le`,
  `ProbabilityTheory.poissonSteinSol`, `ProbabilityTheory.poissonSteinSetSol`: Poisson Stein
  operator, discrete Lipschitz helper, canonical Chen–Stein solution, and indicator solution.
* `ProbabilityTheory.poissonSteinOp_poissonSteinSol`,
  `ProbabilityTheory.poissonSteinOp_poissonSteinSetSol`,
  `ProbabilityTheory.poissonSteinSol_succ_eq_neg_tsum`: exact Chen–Stein difference equation and
  upper-tail series representation.
* `ProbabilityTheory.SatisfiesPoissonStein`,
  `ProbabilityTheory.satisfiesPoissonStein_poissonMeasure`,
  `ProbabilityTheory.not_satisfiesPoissonStein_bernoulliMeasure`,
  `ProbabilityTheory.eq_poissonMeasure_iff_satisfiesPoissonStein`,
  `ProbabilityTheory.eq_poissonMeasure_iff_integral_poissonSteinOp_eq_zero`: Chen–Stein identity
  and characterization of `ProbabilityTheory.poissonMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Poisson Stein Operator, Forward-Difference Lipschitz Bound, and Canonical Solution -/

/-- The Poisson Stein difference operator `(poissonSteinOp r g) k = r * g (k + 1) - k * g k`. -/
def poissonSteinOp (r : ℝ≥0) (g : ℕ → ℝ) (k : ℕ) : ℝ := (r : ℝ) * g (k + 1) - (k : ℝ) * g k

/-- Definitional equation for the Poisson Stein difference operator `poissonSteinOp`. -/
theorem poissonSteinOp_def (r : ℝ≥0) (g : ℕ → ℝ) :
    poissonSteinOp r g = fun k ↦ (r : ℝ) * g (k + 1) - (k : ℝ) * g k := by rfl

/-- Pointwise evaluation of `poissonSteinOp r g` at `k : ℕ`. -/
@[simp, grind =] theorem poissonSteinOp_apply (r : ℝ≥0) (g : ℕ → ℝ) (k : ℕ) :
    poissonSteinOp r g k = (r : ℝ) * g (k + 1) - (k : ℝ) * g k := by rfl

/-- At rate `0`, `poissonSteinOp 0 g` reduces to `fun k ↦ -(k : ℝ) * g k`. -/
@[simp] theorem poissonSteinOp_zero_rate (g : ℕ → ℝ) :
    poissonSteinOp 0 g = fun k : ℕ ↦ -(k : ℝ) * g k := by ext k; simp [poissonSteinOp]

/-- Additivity of `poissonSteinOp r` in the test function. -/
theorem poissonSteinOp_add (r : ℝ≥0) (g₁ g₂ : ℕ → ℝ) (k : ℕ) :
    poissonSteinOp r (g₁ + g₂) k = poissonSteinOp r g₁ k + poissonSteinOp r g₂ k := by
  simp only [poissonSteinOp_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `poissonSteinOp r` in the test function. -/
theorem poissonSteinOp_const_mul (r : ℝ≥0) (c : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    poissonSteinOp r (fun n ↦ c * g n) k = c * poissonSteinOp r g k := by
  simp only [poissonSteinOp_apply]; ring

private lemma abs_sub_add_le_of_fwdDiff_le {g : ℕ → ℝ} {C : ℝ} (hC : ∀ k, |g (k + 1) - g k| ≤ C)
    (b d : ℕ) : |g (b + d) - g b| ≤ C * (d : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc |g (b + (d + 1)) - g b|
      _ = |(g (b + d + 1) - g (b + d)) + (g (b + d) - g b)| := by rw [← add_assoc]; ring_nf
      _ ≤ |g (b + d + 1) - g (b + d)| + |g (b + d) - g b| := abs_add_le _ _
      _ ≤ C + C * (d : ℝ) := add_le_add (hC (b + d)) ih
      _ = C * ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Finite-step discrete Lipschitz bound on `ℕ`: if `|g (k + 1) - g k| ≤ C` for all `k`, then
`|g a - g b| ≤ C * |(a : ℝ) - (b : ℝ)|` for all `a, b : ℕ`. -/
theorem abs_sub_le_mul_abs_sub_of_fwdDiff_le {g : ℕ → ℝ} {C : ℝ}
    (hC : ∀ k, |g (k + 1) - g k| ≤ C) (a b : ℕ) :
    |g a - g b| ≤ C * |(a : ℝ) - (b : ℝ)| := by
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hd : |((b + d : ℕ) : ℝ) - (b : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa [hd] using abs_sub_add_le_of_fwdDiff_le hC b d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [abs_sub_comm (g a), abs_sub_comm (a : ℝ)]
    have hd : |((a + d : ℕ) : ℝ) - (a : ℝ)| = (d : ℝ) := by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg d)]
    simpa [hd] using abs_sub_add_le_of_fwdDiff_le hC a d

/-- The canonical Chen–Stein solution `g_{r, h} : ℕ → ℝ` at rate `r : ℝ≥0`, normalized by
`g_{r, h}(0) = 0`. -/
noncomputable def poissonSteinSol (r : ℝ≥0) (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if r = 0 then -(h (k + 1) - h 0) / ((k + 1 : ℕ) : ℝ)
    else ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
      ∑ j ∈ Finset.range (k + 1),
        (h j - ∫ m, h m ∂poissonMeasure r) * (r : ℝ) ^ j / (j ! : ℝ)

/-- Definitional equation for the canonical Chen–Stein solution `poissonSteinSol`. -/
theorem poissonSteinSol_def (r : ℝ≥0) (h : ℕ → ℝ) (n : ℕ) :
    poissonSteinSol r h n = match n with
      | 0 => 0
      | k + 1 =>
        if r = 0 then -(h (k + 1) - h 0) / ((k + 1 : ℕ) : ℝ)
        else ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
          ∑ j ∈ Finset.range (k + 1),
            (h j - ∫ m, h m ∂poissonMeasure r) * (r : ℝ) ^ j / (j ! : ℝ) := by
  cases n <;> rfl

/-- Normalization `poissonSteinSol r h 0 = 0` at `k = 0`. -/
@[simp, grind =] theorem poissonSteinSol_zero (r : ℝ≥0) (h : ℕ → ℝ) :
    poissonSteinSol r h 0 = 0 := by rfl

/-- Explicit value of `poissonSteinSol 0 h (k + 1)` at zero rate. -/
@[simp] theorem poissonSteinSol_succ_zero_rate (h : ℕ → ℝ) (k : ℕ) :
    poissonSteinSol 0 h (k + 1) = -(h (k + 1) - h 0) / ((k + 1 : ℕ) : ℝ) := by
  simp [poissonSteinSol]

/-- Explicit finite-sum formula for `poissonSteinSol r h (k + 1)` at positive rate `r ≠ 0`. -/
theorem poissonSteinSol_succ_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) (h : ℕ → ℝ) (k : ℕ) :
    poissonSteinSol r h (k + 1) =
      ((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
        ∑ j ∈ Finset.range (k + 1),
          (h j - ∫ m, h m ∂poissonMeasure r) * (r : ℝ) ^ j / (j ! : ℝ) := by
  simp [poissonSteinSol, hr]

/-- Representation of `poissonSteinSol r h (k + 1)` (`r ≠ 0`) via Poisson point masses. -/
theorem poissonSteinSol_succ_eq_sum_poissonMeasure {r : ℝ≥0} (hr : r ≠ 0) (h : ℕ → ℝ) (k : ℕ) :
    poissonSteinSol r h (k + 1) =
      (exp (r : ℝ) * (k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
        ∑ j ∈ Finset.range (k + 1),
          (h j - ∫ m, h m ∂poissonMeasure r) * (poissonMeasure r).real {j} := by
  rw [poissonSteinSol_succ_of_ne_zero hr]
  have hexp : exp (r : ℝ) * exp (-(r : ℝ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ) =
      exp (r : ℝ) * ∑ j ∈ Finset.range (k + 1),
        (h j - ∫ m, h m ∂Po(r)) * Po(r).real {j} := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [poissonMeasure_real_singleton]
    linear_combination -((h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ)) * hexp
  rw [hsum]; ring

/-- The canonical Chen–Stein solution vanishes on constant functions. -/
@[simp] theorem poissonSteinSol_const (r : ℝ≥0) (c : ℝ) (k : ℕ) :
    poissonSteinSol r (fun _ ↦ c) k = 0 := by
  cases k with
  | zero => simp
  | succ k => by_cases hr : r = 0 <;> simp [poissonSteinSol, hr]

/-- Adding a constant to a `poissonMeasure r`-integrable function leaves `poissonSteinSol r`
unchanged. -/
theorem poissonSteinSol_add_const (r : ℝ≥0) {h : ℕ → ℝ} (hh : Integrable h (poissonMeasure r))
    (c : ℝ) (k : ℕ) :
    poissonSteinSol r (fun j ↦ h j + c) k = poissonSteinSol r h k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hr : r = 0
    · subst hr; simp only [poissonSteinSol_succ_zero_rate]; ring
    · rw [poissonSteinSol_succ_of_ne_zero hr, poissonSteinSol_succ_of_ne_zero hr]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_add hh (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]; ring

/-- Scalar homogeneity of `poissonSteinSol r` in the test function. -/
theorem poissonSteinSol_const_mul (r : ℝ≥0) (c : ℝ) (h : ℕ → ℝ) (k : ℕ) :
    poissonSteinSol r (fun j ↦ c * h j) k = c * poissonSteinSol r h k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hr : r = 0
    · subst hr; simp only [poissonSteinSol_succ_zero_rate]; ring
    · rw [poissonSteinSol_succ_of_ne_zero hr, poissonSteinSol_succ_of_ne_zero hr,
        integral_const_mul]
      have hsum : ∑ j ∈ Finset.range (k + 1),
          (c * h j - c * ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ) =
          c * ∑ j ∈ Finset.range (k + 1),
            (h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring

/-- Additivity of `poissonSteinSol r` on `poissonMeasure r`-integrable functions. -/
theorem poissonSteinSol_add (r : ℝ≥0) {h₁ h₂ : ℕ → ℝ}
    (hh₁ : Integrable h₁ (poissonMeasure r)) (hh₂ : Integrable h₂ (poissonMeasure r)) (k : ℕ) :
    poissonSteinSol r (h₁ + h₂) k = poissonSteinSol r h₁ k + poissonSteinSol r h₂ k := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hr : r = 0
    · subst hr; simp only [poissonSteinSol_succ_zero_rate, Pi.add_apply]; ring
    · rw [poissonSteinSol_succ_of_ne_zero hr, poissonSteinSol_succ_of_ne_zero hr,
        poissonSteinSol_succ_of_ne_zero hr, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.add_apply]; rw [integral_add hh₁ hh₂]; ring

/-- The indicator Chen–Stein solution `g_{r, A} := g_{r, 1_A}` for `A : Set ℕ` at rate `r : ℝ≥0`. -/
noncomputable def poissonSteinSetSol (r : ℝ≥0) (A : Set ℕ) : ℕ → ℝ :=
  poissonSteinSol r (A.indicator fun _ ↦ (1 : ℝ))

/-- Definitional equation for the indicator Chen–Stein solution `poissonSteinSetSol`. -/
theorem poissonSteinSetSol_def (r : ℝ≥0) (A : Set ℕ) :
    poissonSteinSetSol r A = poissonSteinSol r (A.indicator fun _ ↦ (1 : ℝ)) := by rfl

/-- Pointwise evaluation of `poissonSteinSetSol r A` at `k : ℕ`. -/
@[simp, grind =] theorem poissonSteinSetSol_apply (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    poissonSteinSetSol r A k = poissonSteinSol r (A.indicator fun _ ↦ (1 : ℝ)) k := by rfl

/-- The indicator Chen–Stein solution for the empty set vanishes identically. -/
@[simp] theorem poissonSteinSetSol_empty (r : ℝ≥0) :
    poissonSteinSetSol r ∅ = 0 := by ext k; simp [poissonSteinSetSol]

/-- The indicator Chen–Stein solution for `Set.univ` vanishes identically. -/
@[simp] theorem poissonSteinSetSol_univ (r : ℝ≥0) :
    poissonSteinSetSol r Set.univ = 0 := by ext k; simp [poissonSteinSetSol]

/-! ### 2. Chen–Stein Difference Equation, Upper-Tail Representation, and Characterization -/

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_meas : Measurable g) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hg
  exact Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa using hB x)

private lemma integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma integrable_natCast_mul_of_bounded {μ : Measure ℕ}
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {g : ℕ → ℝ} (hg : ∃ B, ∀ k, |g k| ≤ B) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ := by
  obtain ⟨B, hB⟩ := hg
  refine Integrable.mono' (hint.const_mul |B|) Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB k).trans (le_abs_self B)) (Nat.cast_nonneg k)

/-- Exact Chen–Stein difference equation: for every `Po(r)`-integrable `h : ℕ → ℝ` and `k : ℕ`,
`poissonSteinOp r (poissonSteinSol r h) k = h k - ∫ m, h m ∂Po(r)`. -/
theorem poissonSteinOp_poissonSteinSol (r : ℝ≥0) {h : ℕ → ℝ}
    (hh : Integrable h (poissonMeasure r)) (k : ℕ) :
    poissonSteinOp r (poissonSteinSol r h) k = h k - ∫ m, h m ∂poissonMeasure r := by
  have hsum_int : HasSum (fun n ↦ exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) * h n)
      (∫ m, h m ∂Po(r)) := by simpa [smul_eq_mul] using hasSum_integral_poissonMeasure hh
  by_cases hr : r = 0
  · subst hr
    have h0 : ∫ m, h m ∂Po(0) = h 0 :=
      hsum_int.unique (hasSum_single
        (f := fun n : ℕ ↦ exp (-(0 : ℝ)) * (0 : ℝ) ^ n / (n ! : ℝ) * h n)
        0 fun n hn ↦ by simp [hn]) |> Eq.trans <| by simp
    rw [h0]
    cases k with
    | zero => simp [poissonSteinOp, poissonSteinSol]
    | succ k =>
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [poissonSteinOp_apply, poissonSteinSol_succ_zero_rate, NNReal.coe_zero, zero_mul,
        zero_sub]
      field_simp
  · have hr_real : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
    cases k with
    | zero =>
      simp only [poissonSteinOp_apply, poissonSteinSol_zero, poissonSteinSol_succ_of_ne_zero hr,
        Nat.cast_zero, zero_mul, sub_zero, zero_add, Nat.factorial_zero, Nat.cast_one, pow_one,
        Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, div_one]
      field_simp
    | succ k =>
      simp only [poissonSteinOp_apply, poissonSteinSol_succ_of_ne_zero hr]
      rw [Finset.sum_range_succ, pow_succ' (r : ℝ) (k + 1), Nat.factorial_succ, Nat.cast_mul]
      have hk_fac : ((k : ℝ) + 1) * (k ! : ℝ) ≠ 0 := by positivity
      have hr_pow : (r : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hr_real
      push_cast; field_simp; ring

/-- Exact Chen–Stein difference equation for set indicators `A : Set ℕ`. -/
theorem poissonSteinOp_poissonSteinSetSol (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    poissonSteinOp r (poissonSteinSetSol r A) k =
      A.indicator (fun _ ↦ (1 : ℝ)) k - (poissonMeasure r).real A := by
  rw [poissonSteinSetSol_def,
    poissonSteinOp_poissonSteinSol r (integrable_indicator_one .of_discrete),
    integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one]

/-- Upper-tail series representation of `poissonSteinSol r h (k + 1)` for `r ≠ 0` and
`Po(r)`-integrable `h`. -/
theorem poissonSteinSol_succ_eq_neg_tsum {r : ℝ≥0} (hr : r ≠ 0) {h : ℕ → ℝ}
    (hh : Integrable h (poissonMeasure r)) (k : ℕ) :
    poissonSteinSol r h (k + 1) =
      -((k ! : ℝ) / (r : ℝ) ^ (k + 1)) *
        ∑' j : ℕ, (h (j + (k + 1)) - ∫ m, h m ∂poissonMeasure r) *
          (r : ℝ) ^ (j + (k + 1)) / ((j + (k + 1))! : ℝ) := by
  have hc_int : Integrable (fun j ↦ h j - ∫ m, h m ∂Po(r)) Po(r) := hh.sub (integrable_const _)
  have hsum_zero : HasSum (fun j ↦ exp (-(r : ℝ)) * (r : ℝ) ^ j / (j ! : ℝ) *
      (h j - ∫ m, h m ∂Po(r))) 0 := by
    have hs := hasSum_integral_poissonMeasure hc_int
    rw [integral_sub hh (integrable_const _)] at hs
    simpa [integral_const, probReal_univ, smul_eq_mul] using hs
  have hsum_unscaled : HasSum (fun j ↦ (h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ)) 0 := by
    convert hsum_zero.mul_left (exp (r : ℝ)) using 1
    · ext j
      have hexp : exp (r : ℝ) * exp (-(r : ℝ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination -((h j - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ j / (j ! : ℝ)) * hexp
    · simp
  have hsplit := hsum_unscaled.summable.sum_add_tsum_nat_add (k + 1)
  rw [hsum_unscaled.tsum_eq] at hsplit
  rw [poissonSteinSol_succ_of_ne_zero hr, show ∑ i ∈ Finset.range (k + 1),
      (h i - ∫ m, h m ∂Po(r)) * (r : ℝ) ^ i / (i ! : ℝ) =
      -∑' i : ℕ, (h (i + (k + 1)) - ∫ m, h m ∂Po(r)) *
        (r : ℝ) ^ (i + (k + 1)) / ((i + (k + 1))! : ℝ) by linarith]
  ring

/-- A measure `μ` on `ℕ` satisfies the Chen–Stein identity at rate `r : ℝ≥0` if `k ↦ (k : ℝ)` is
`μ`-integrable and `∫ k, poissonSteinOp r g k ∂μ = 0` for every bounded `g : ℕ → ℝ`. -/
def SatisfiesPoissonStein (r : ℝ≥0) (μ : Measure ℕ) : Prop :=
  Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
    ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) → ∫ k, poissonSteinOp r g k ∂μ = 0

/-- Definitional equation for the Chen–Stein identity predicate `SatisfiesPoissonStein`. -/
theorem satisfiesPoissonStein_def (r : ℝ≥0) (μ : Measure ℕ) :
    SatisfiesPoissonStein r μ =
      (Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
        ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) → ∫ k, poissonSteinOp r g k ∂μ = 0) := by rfl

/-- Unfolding characterization of `SatisfiesPoissonStein r μ`. -/
@[simp, grind =] theorem satisfiesPoissonStein_iff {r : ℝ≥0} {μ : Measure ℕ} :
    SatisfiesPoissonStein r μ ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
        ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) → ∫ k, poissonSteinOp r g k ∂μ = 0 := by
  rw [satisfiesPoissonStein_def]

/-- Positive witness: `poissonMeasure r` satisfies the Chen–Stein identity at rate `r`. -/
theorem satisfiesPoissonStein_poissonMeasure (r : ℝ≥0) :
    SatisfiesPoissonStein r (poissonMeasure r) := by
  have hk : Integrable (fun k : ℕ ↦ (k : ℝ)) Po(r) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 1
  refine ⟨hk, fun g ⟨B, hB⟩ ↦ ?_⟩
  have hint_g1 : Integrable (fun k ↦ g (k + 1)) Po(r) :=
    integrable_of_bounded .of_discrete ⟨B, fun k ↦ hB (k + 1)⟩
  have hint_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) Po(r) :=
    integrable_natCast_mul_of_bounded hk ⟨B, hB⟩
  rw [show (fun k ↦ poissonSteinOp r g k) = fun k ↦ (r : ℝ) * g (k + 1) - (k : ℝ) * g k by rfl,
    integral_sub (hint_g1.const_mul (r : ℝ)) hint_mul, integral_const_mul]
  have hs1 : HasSum (fun k : ℕ ↦ exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * g (k + 1))
      (∫ k, g (k + 1) ∂Po(r)) := by simpa [smul_eq_mul] using hasSum_integral_poissonMeasure hint_g1
  have hs2 := hasSum_integral_poissonMeasure hint_mul
  rw [← hasSum_nat_add_iff' 1] at hs2
  have hs2' : HasSum
      (fun k : ℕ ↦ (r : ℝ) * (exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) * g (k + 1)))
      (∫ k : ℕ, (k : ℝ) * g k ∂Po(r)) := by
    convert (by simpa [smul_eq_mul] using hs2 : HasSum (fun k : ℕ ↦
      exp (-(r : ℝ)) * (r : ℝ) ^ (k + 1) / ((k + 1)! : ℝ) * (((k + 1 : ℕ) : ℝ) * g (k + 1))) _)
      using 1
    ext k; rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : (k ! : ℝ) ≠ 0 := by positivity
    field_simp
  linarith [hs2'.unique (hs1.mul_left (r : ℝ))]

private lemma upper_tail_coeff_le (k l : ℕ) :
    (k ! : ℝ) / (((l + (k + 1))! : ℝ)) ≤ 1 / (l ! : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
    ((Nat.factorial_mul_factorial_dvd_factorial_add k l).trans
      (Nat.factorial_dvd_factorial (by omega : k + l ≤ l + (k + 1))))

private lemma summable_upper_tail (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    Summable (fun l : ℕ ↦ (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
    (NormedSpace.expSeries_div_hasSum_exp r).summable
  calc (k ! : ℝ) * r ^ l / ((l + (k + 1))! : ℝ)
    _ = ((k ! : ℝ) / ((l + (k + 1))! : ℝ)) * r ^ l := by ring
    _ ≤ (1 / (l ! : ℝ)) * r ^ l :=
        mul_le_mul_of_nonneg_right (upper_tail_coeff_le k l) (by positivity)
    _ = r ^ l / (l ! : ℝ) := by ring

private lemma poissonSteinSetSol_singleton_succ_of_gt {r : ℝ≥0} (hr : r ≠ 0) {k m : ℕ}
    (hmk : m ≤ k) :
    poissonSteinSetSol r {m} (k + 1) =
      (poissonMeasure r).real {m} *
        ∑' l : ℕ, (k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ) := by
  rw [poissonSteinSetSol_def,
    poissonSteinSol_succ_eq_neg_tsum hr (integrable_indicator_one (measurableSet_singleton m)) k,
    integral_indicator_const _ (measurableSet_singleton m), smul_eq_mul, mul_one]
  have hrpow : (r : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr)
  have hkfac : (k ! : ℝ) ≠ 0 := by positivity
  have htsum : ∑' l : ℕ,
      (({m} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (l + (k + 1)) - Po(r).real {m}) *
        (r : ℝ) ^ (l + (k + 1)) / ((l + (k + 1))! : ℝ) =
      ∑' l : ℕ, (-Po(r).real {m} * (r : ℝ) ^ (k + 1) / (k ! : ℝ)) *
        ((k ! : ℝ) * (r : ℝ) ^ l / ((l + (k + 1))! : ℝ)) := by
    refine tsum_congr fun l ↦ ?_
    have hlm : l + (k + 1) ≠ m := by omega
    simp only [Set.mem_singleton_iff, hlm, not_false_eq_true, Set.indicator_of_notMem, zero_sub]
    rw [pow_add]; field_simp
  rw [htsum, tsum_mul_left]; field_simp

private lemma bounded_poissonSteinSetSol_singleton (r : ℝ≥0) (n : ℕ) :
    ∃ B, ∀ k, |poissonSteinSetSol r {n} k| ≤ B := by
  by_cases hr : r = 0
  · subst hr; refine ⟨1, fun k ↦ ?_⟩
    cases k with
    | zero => simp [poissonSteinSetSol]
    | succ k =>
      rw [poissonSteinSetSol_apply, poissonSteinSol_succ_zero_rate, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      have hnum : |-((({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) (k + 1)) -
          (({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) 0))| ≤ 1 := by
        by_cases h1 : k + 1 = n <;> by_cases h0 : 0 = n <;> simp [h1, h0]
      exact div_le_one_of_le₀ (hnum.trans (by exact_mod_cast Nat.succ_pos k)) (by positivity)
  · let Mfin : ℝ := ∑ k ∈ Finset.range (n + 2), |poissonSteinSetSol r {n} k|
    refine ⟨Mfin + exp (r : ℝ), fun k ↦ ?_⟩
    by_cases hkn : k < n + 2
    · linarith [Finset.single_le_sum (f := fun j ↦ |poissonSteinSetSol r {n} j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hkn), exp_pos (r : ℝ)]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have htsum_nn : 0 ≤ ∑' l : ℕ, (k' ! : ℝ) * (r : ℝ) ^ l / ((l + (k' + 1))! : ℝ) :=
        tsum_nonneg fun _ ↦ by positivity
      rw [poissonSteinSetSol_singleton_succ_of_gt hr (by omega : n ≤ k'), abs_mul,
        abs_of_nonneg measureReal_nonneg, abs_of_nonneg htsum_nn]
      have htsum_le : ∑' l : ℕ, (k' ! : ℝ) * (r : ℝ) ^ l / ((l + (k' + 1))! : ℝ) ≤ exp (r : ℝ) := by
        rw [exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq]
        refine (summable_upper_tail (r : ℝ) r.coe_nonneg k').tsum_le_tsum (fun l ↦ ?_)
          (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
        calc (k' ! : ℝ) * (r : ℝ) ^ l / ((l + (k' + 1))! : ℝ)
          _ = ((k' ! : ℝ) / ((l + (k' + 1))! : ℝ)) * (r : ℝ) ^ l := by ring
          _ ≤ (1 / (l ! : ℝ)) * (r : ℝ) ^ l :=
              mul_le_mul_of_nonneg_right (upper_tail_coeff_le k' l) (by positivity)
          _ = (r : ℝ) ^ l / (l ! : ℝ) := by ring
      have hM : 0 ≤ Mfin := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hprob : Po(r).real {n} ≤ 1 := measureReal_le_one
      linarith [mul_le_mul hprob htsum_le htsum_nn zero_le_one]

/-- Chen–Stein characterization of `Po(r)` via `SatisfiesPoissonStein`. -/
theorem eq_poissonMeasure_iff_satisfiesPoissonStein {r : ℝ≥0} {μ : Measure ℕ}
    [IsProbabilityMeasure μ] :
    μ = poissonMeasure r ↔ SatisfiesPoissonStein r μ := by
  refine ⟨fun h ↦ h ▸ satisfiesPoissonStein_poissonMeasure r, fun ⟨_, hstein⟩ ↦ ?_⟩
  apply Measure.ext_of_singleton; intro n
  have hzero := hstein (poissonSteinSetSol r {n}) (bounded_poissonSteinSetSol_singleton r n)
  rw [show (fun k ↦ poissonSteinOp r (poissonSteinSetSol r {n}) k) =
      fun k ↦ ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k - Po(r).real {n} from
      funext (poissonSteinOp_poissonSteinSetSol r {n}),
    integral_sub (integrable_indicator_one (measurableSet_singleton n)) (integrable_const _),
    integral_indicator_const _ (measurableSet_singleton n)] at hzero
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ, one_mul] at hzero
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {n}),
    ← ENNReal.ofReal_toReal (measure_ne_top Po(r) {n})]
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp hzero)

/-- Explicit Chen–Stein characterization of `Po(r)` on probability measures on `ℕ`. -/
theorem eq_poissonMeasure_iff_integral_poissonSteinOp_eq_zero {r : ℝ≥0} {μ : Measure ℕ}
    [IsProbabilityMeasure μ] :
    μ = poissonMeasure r ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
        ∀ g : ℕ → ℝ, (∃ B, ∀ k, |g k| ≤ B) → ∫ k, poissonSteinOp r g k ∂μ = 0 :=
  eq_poissonMeasure_iff_satisfiesPoissonStein.trans satisfiesPoissonStein_iff

/-- Negative witness: for `0 < (p : ℝ)`, `Ber((1 : ℕ), 0, p)` has mean `p` yet fails
`SatisfiesPoissonStein` at rate `unitInterval.toNNReal p`. -/
theorem not_satisfiesPoissonStein_bernoulliMeasure {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ¬ SatisfiesPoissonStein (unitInterval.toNNReal p) Ber((1 : ℕ), 0, p) := by
  rw [← eq_poissonMeasure_iff_satisfiesPoissonStein]; intro heq
  have h0 := congrArg (fun μ : Measure ℕ ↦ μ.real {0}) heq
  rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0)
    (by simp) rfl, TauCeti.Probability.poissonMeasure_real_singleton_zero,
    unitInterval.coe_toNNReal] at h0
  simp only [ENNReal.coe_toReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at h0
  linarith [Real.add_one_lt_exp (by linarith : -(p : ℝ) ≠ 0)]

end ProbabilityTheory
