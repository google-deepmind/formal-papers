module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.Distributions.PanjerRecursion
import PaperLib.Probability.Distributions.SizeBias

/-!
# Chen–Stein Operator, Barbour–Eagleson Magic Factor, and Exact Stein Solution

Poisson distributions are uniquely characterized by vanishing expectation of the first-order
Chen–Stein difference operator `(chenSteinOp r f) k = r * f (k + 1) - k * f k`. This module defines
the operator `ProbabilityTheory.chenSteinOp`, the Barbour–Eagleson magic factor
`ProbabilityTheory.barbourEaglesonFactor`, and the explicit Stein solution
`ProbabilityTheory.chenSteinSol`, and establishes the three-way `List.TFAE` Poisson
characterization together with the exact Chen–Stein equation
`ProbabilityTheory.chenSteinOp_chenSteinSol`.

## Main declarations

- `ProbabilityTheory.chenSteinOp`: Chen–Stein difference operator
  `r * f (k + 1) - (k : ℝ) * f k`, with `chenSteinOp_def` and `chenSteinOp_apply`.
- `ProbabilityTheory.barbourEaglesonFactor`: Barbour–Eagleson magic factor
  `if r = 0 then 1 else (1 - Real.exp (-r)) / r`, with `barbourEaglesonFactor_def`,
  `barbourEaglesonFactor_zero`, `barbourEaglesonFactor_of_ne_zero`, `mul_barbourEaglesonFactor`,
  `barbourEaglesonFactor_pos`, `barbourEaglesonFactor_le_one`,
  `barbourEaglesonFactor_pos_of_nonneg`, `barbourEaglesonFactor_le_one_of_nonneg`,
  `barbourEaglesonFactor_pos_and_le_one`, `barbourEaglesonFactor_le_inv`, and
  `barbourEaglesonFactor_le_min`.
- `ProbabilityTheory.chenSteinSol`: explicit Chen–Stein solution `g_{r, A}` on `ℕ`, with
  `chenSteinSol_def`, `chenSteinSol_zero_right`, `chenSteinSol_zero_left`, and
  `chenSteinSol_of_pos`.
- `ProbabilityTheory.chenStein_poissonMeasure_tfae`,
  `ProbabilityTheory.eq_poissonMeasure_iff_forall_bounded_integral_chenSteinOp`,
  `ProbabilityTheory.eq_poissonMeasure_iff_forall_indicator_integral_chenSteinOp`,
  `ProbabilityTheory.exists_ne_zero_integral_chenSteinOp_binomial`: three-way Chen–Stein
  characterization of `poissonMeasure r` and non-vacuity separation witness.
- `ProbabilityTheory.chenSteinOp_chenSteinSol`: exact Chen–Stein equation for `chenSteinSol`.
-/

@[expose] public section

open MeasureTheory Real Set
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat MeasureTheory unitInterval

namespace ProbabilityTheory

/-! ### Chen–Stein operator, Barbour–Eagleson magic factor, and Stein solution -/

/-- The Chen–Stein first-order difference operator `(chenSteinOp r f) k = r * f (k + 1) - k * f k`
for rate parameter `r : ℝ` and observable `f : ℕ → ℝ`. -/
def chenSteinOp (r : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  r * f (k + 1) - (k : ℝ) * f k

/-- Function-level unfolding formula for `ProbabilityTheory.chenSteinOp`. -/
lemma chenSteinOp_def (r : ℝ) (f : ℕ → ℝ) :
    chenSteinOp r f = fun k : ℕ ↦ r * f (k + 1) - (k : ℝ) * f k :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.chenSteinOp`. -/
@[simp, grind =]
lemma chenSteinOp_apply (r : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    chenSteinOp r f k = r * f (k + 1) - (k : ℝ) * f k :=
  rfl

/-- The Barbour–Eagleson magic factor `κ_BE(r)`, equal to `1` at `r = 0` and
`(1 - Real.exp (-r)) / r` for `r ≠ 0`. -/
noncomputable def barbourEaglesonFactor (r : ℝ) : ℝ :=
  if r = 0 then 1 else (1 - Real.exp (-r)) / r

/-- Unfolding formula for `ProbabilityTheory.barbourEaglesonFactor`. -/
lemma barbourEaglesonFactor_def (r : ℝ) :
    barbourEaglesonFactor r = if r = 0 then 1 else (1 - Real.exp (-r)) / r :=
  rfl

/-- Evaluation of `ProbabilityTheory.barbourEaglesonFactor` at `0`. -/
@[simp, grind =]
lemma barbourEaglesonFactor_zero : barbourEaglesonFactor 0 = 1 :=
  ite_eq_left rfl

/-- Evaluation of `barbourEaglesonFactor r` away from `0`. -/
lemma barbourEaglesonFactor_of_ne_zero {r : ℝ} (hr : r ≠ 0) :
    barbourEaglesonFactor r = (1 - Real.exp (-r)) / r :=
  ite_eq_right hr

/-- Exact cancellation `r * barbourEaglesonFactor r = 1 - Real.exp (-r)` for all `r : ℝ`
(including `r = 0`). -/
@[simp, grind =]
theorem mul_barbourEaglesonFactor (r : ℝ) :
    r * barbourEaglesonFactor r = 1 - Real.exp (-r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · rw [barbourEaglesonFactor_of_ne_zero hr, mul_div_cancel₀ _ hr]

/-- For `0 < r`, the Barbour–Eagleson magic factor is strictly positive. -/
theorem barbourEaglesonFactor_pos {r : ℝ} (hr : 0 < r) : 0 < barbourEaglesonFactor r := by
  rw [barbourEaglesonFactor_of_ne_zero hr.ne']
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))) hr

/-- For `0 < r`, the Barbour–Eagleson magic factor is at most `1`. -/
theorem barbourEaglesonFactor_le_one {r : ℝ} (hr : 0 < r) : barbourEaglesonFactor r ≤ 1 := by
  rw [barbourEaglesonFactor_of_ne_zero hr.ne', div_le_one hr]
  linarith [Real.add_one_le_exp (-r)]

/-- For `0 ≤ r`, the Barbour–Eagleson magic factor is strictly positive. -/
theorem barbourEaglesonFactor_pos_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 < barbourEaglesonFactor r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · exact barbourEaglesonFactor_pos hpos

/-- For `0 ≤ r`, the Barbour–Eagleson magic factor is at most `1`. -/
theorem barbourEaglesonFactor_le_one_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    barbourEaglesonFactor r ≤ 1 := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · exact barbourEaglesonFactor_le_one hpos

/-- For `0 ≤ r`, the Barbour–Eagleson magic factor lies in `(0, 1]`. -/
theorem barbourEaglesonFactor_pos_and_le_one {r : ℝ} (hr : 0 ≤ r) :
    0 < barbourEaglesonFactor r ∧ barbourEaglesonFactor r ≤ 1 :=
  ⟨barbourEaglesonFactor_pos_of_nonneg hr, barbourEaglesonFactor_le_one_of_nonneg hr⟩

/-- For `0 < r`, the Barbour–Eagleson magic factor is bounded above by `r⁻¹`. -/
theorem barbourEaglesonFactor_le_inv {r : ℝ} (hr : 0 < r) : barbourEaglesonFactor r ≤ r⁻¹ := by
  rw [barbourEaglesonFactor_of_ne_zero hr.ne', ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r)]) hr.le

/-- For `0 < r`, `barbourEaglesonFactor r ≤ min 1 r⁻¹`. -/
theorem barbourEaglesonFactor_le_min {r : ℝ} (hr : 0 < r) :
    barbourEaglesonFactor r ≤ min 1 r⁻¹ :=
  le_min (barbourEaglesonFactor_le_one hr) (barbourEaglesonFactor_le_inv hr)

/-- The explicit Chen–Stein solution `g_{r, A}` on `ℕ` for `poissonMeasure r` and subset `A ⊆ ℕ`,
vanishing at `k = 0` (and totalized to `0` at `r = 0`). -/
noncomputable def chenSteinSol (r : ℝ≥0) (A : Set ℕ) (k : ℕ) : ℝ :=
  if k = 0 ∨ r = 0 then 0
  else
    (Real.exp r * ((k - 1).factorial : ℝ) / (r : ℝ) ^ k) *
      ((poissonMeasure r).real (A ∩ Set.Iio k) -
        (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio k))

/-- Unfolding formula for `ProbabilityTheory.chenSteinSol`. -/
lemma chenSteinSol_def (r : ℝ≥0) (A : Set ℕ) (k : ℕ) :
    chenSteinSol r A k =
      if k = 0 ∨ r = 0 then 0
      else
        (Real.exp r * ((k - 1).factorial : ℝ) / (r : ℝ) ^ k) *
          ((poissonMeasure r).real (A ∩ Set.Iio k) -
            (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio k)) :=
  rfl

/-- `ProbabilityTheory.chenSteinSol` vanishes at count `k = 0`. -/
@[simp, grind =]
lemma chenSteinSol_zero_right (r : ℝ≥0) (A : Set ℕ) : chenSteinSol r A 0 = 0 :=
  ite_eq_left (Or.inl rfl)

/-- `ProbabilityTheory.chenSteinSol` is totalized to `0` at rate `r = 0`. -/
@[simp, grind =]
lemma chenSteinSol_zero_left (A : Set ℕ) (k : ℕ) : chenSteinSol 0 A k = 0 :=
  ite_eq_left (Or.inr rfl)

/-- Explicit formula for `chenSteinSol r A k` when `0 < r` and `0 < k`. -/
lemma chenSteinSol_of_pos {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) {k : ℕ} (hk : 0 < k) :
    chenSteinSol r A k =
      (Real.exp r * ((k - 1).factorial : ℝ) / (r : ℝ) ^ k) *
        ((poissonMeasure r).real (A ∩ Set.Iio k) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio k)) :=
  ite_eq_right (by push Not; exact ⟨hk.ne', hr.ne'⟩)

private lemma chenSteinSol_succ {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (m : ℕ) :
    chenSteinSol r A (m + 1) =
      (Real.exp r * (m.factorial : ℝ) / (r : ℝ) ^ (m + 1)) *
        ((poissonMeasure r).real (A ∩ Set.Iio (m + 1)) -
          (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio (m + 1))) := by
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    chenSteinSol_of_pos hr A (Nat.succ_pos m)

/-! ### Three-way Chen–Stein characterization of Poisson distributions -/

/-- Three-way Chen–Stein characterization of `poissonMeasure r` (`r ≥ 0`) among probability measures
`μ` on `ℕ`:
1. `μ = poissonMeasure r`;
2. `k ↦ (k : ℝ)` is `μ`-integrable and `∫ k, chenSteinOp r f k ∂μ = 0` for all bounded `f`;
3. `∫ k, chenSteinOp r (Set.indicator {m} 1) k ∂μ = 0` for every `m : ℕ`. -/
theorem chenStein_poissonMeasure_tfae (μ : Measure ℕ) [IsProbabilityMeasure μ] (r : ℝ≥0) :
    List.TFAE
      [μ = poissonMeasure r,
        Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
          ∀ f : ℕ → ℝ, (∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) → ∫ k, chenSteinOp r f k ∂μ = 0,
        ∀ m : ℕ, ∫ k, chenSteinOp r (Set.indicator {m} 1) k ∂μ = 0] := by
  tfae_have 1 → 2 := by
    rintro rfl
    have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) := by
      simpa only [Real.rpow_one] using
        TauCeti.Probability.integrable_natCast_rpow_poissonMeasure r 1
    refine ⟨h1, fun f ⟨C, hfC⟩ ↦ ?_⟩
    have hint_succ : Integrable (fun k : ℕ ↦ (r : ℝ) * f (k + 1)) (poissonMeasure r) :=
      (integrable_const ((r : ℝ) * |C|)).mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NNReal.coe_nonneg r)]
          exact mul_le_mul_of_nonneg_left ((hfC (k + 1)).trans (le_abs_self C))
            (NNReal.coe_nonneg r))
    have hint_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * f k) (poissonMeasure r) :=
      (h1.mul_const |C|).mono'
        Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
          exact mul_le_mul_of_nonneg_left ((hfC k).trans (le_abs_self C)) (Nat.cast_nonneg k))
    rw [chenSteinOp_def, integral_sub hint_succ hint_mul, sub_eq_zero]
    rcases eq_or_ne r 0 with rfl | hr
    · simp only [NNReal.coe_zero, zero_mul, integral_zero, TauCeti.Probability.poissonMeasure_zero]
      rw [integral_dirac]; simp
    · have hsb := integral_natSizeBias_of_integrable h1 f
      rw [natSizeBias_poissonMeasure_of_ne_zero hr,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable,
        TauCeti.Probability.integral_natCast_poissonMeasure r] at hsb
      have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      have hmul := congrArg ((r : ℝ) * ·) hsb
      simp only [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul] at hmul
      rw [integral_const_mul]
      exact hmul
  tfae_have 2 → 3 := fun ⟨_, h2⟩ m ↦ h2 (Set.indicator {m} 1) ⟨1, fun k ↦ by
    by_cases hk : k = m <;> simp [hk]⟩
  tfae_have 3 → 1 := fun h3 ↦ by
    have hpanj : IsPanjerABZero μ 0 (r : ℝ) := fun m ↦ by
      have hm := h3 (m + 1)
      have hfun : (fun k : ℕ ↦ chenSteinOp (r : ℝ) (Set.indicator {m + 1} 1) k) =
          fun k : ℕ ↦ Set.indicator {m} (fun _ ↦ (r : ℝ)) k -
            Set.indicator {m + 1} (fun _ ↦ ((m + 1 : ℕ) : ℝ)) k := by
        funext k
        simp only [chenSteinOp_apply]
        by_cases hk : k = m
        · subst hk; simp
        · by_cases hk1 : k = m + 1
          · subst hk1; simp
          · simp [hk, hk1]
      rw [hfun, integral_sub ((integrable_const _).indicator (measurableSet_singleton _))
          ((integrable_const _).indicator (measurableSet_singleton _)),
        integral_indicator_const _ (measurableSet_singleton _),
        integral_indicator_const _ (measurableSet_singleton _),
        smul_eq_mul, smul_eq_mul, mul_comm (μ.real {m}), mul_comm (μ.real {m + 1})] at hm
      linarith
    simpa only [Real.toNNReal_coe] using (isPanjerABZero_zero_left_iff.mp hpanj).2
  tfae_finish

/-- Bounded-observable Chen–Stein characterization of `poissonMeasure r`. -/
theorem eq_poissonMeasure_iff_forall_bounded_integral_chenSteinOp
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (r : ℝ≥0) :
    μ = poissonMeasure r ↔
      Integrable (fun k : ℕ ↦ (k : ℝ)) μ ∧
        ∀ f : ℕ → ℝ, (∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) → ∫ k, chenSteinOp r f k ∂μ = 0 :=
  (chenStein_poissonMeasure_tfae μ r).out 1 2

/-- Point-indicator Chen–Stein characterization of `poissonMeasure r`. -/
theorem eq_poissonMeasure_iff_forall_indicator_integral_chenSteinOp
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (r : ℝ≥0) :
    μ = poissonMeasure r ↔ ∀ m : ℕ, ∫ k, chenSteinOp r (Set.indicator {m} 1) k ∂μ = 0 :=
  (chenStein_poissonMeasure_tfae μ r).out 1 3

/-- Non-vacuity separation witness for the Chen–Stein characterization: for every `r : ℝ≥0`, the
fair Bernoulli distribution `binomial 1 (1 / 2)` violates the point-indicator Chen–Stein identity at
some `m : ℕ`. -/
theorem exists_ne_zero_integral_chenSteinOp_binomial (r : ℝ≥0) :
    ∃ m : ℕ,
      ∫ k, chenSteinOp r (Set.indicator {m} 1) k ∂binomial 1 ⟨1 / 2, by norm_num⟩ ≠ 0 := by
  by_contra h
  push Not at h
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have heq : binomial 1 p = poissonMeasure r :=
    (eq_poissonMeasure_iff_forall_indicator_integral_chenSteinOp r).mpr h
  rcases eq_or_ne r 0 with rfl | hr
  · have h1 := congrArg (fun ν : Measure ℕ ↦ ν.real {1}) heq
    rw [binomial_real_singleton, poissonMeasure_real_singleton] at h1
    norm_num [p, Nat.choose] at h1
  · have h2 := congrArg (fun ν : Measure ℕ ↦ ν.real {2}) heq
    simp only [binomial_real_singleton, poissonMeasure_real_singleton] at h2
    have hpos : 0 < Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ) := by
      have hr0 : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
      positivity
    norm_num [Nat.choose] at h2
    linarith

/-! ### Exact Chen–Stein equation -/

private lemma natCast_mul_poisson_singleton_mul_chenSteinSol {r : ℝ≥0} (hr : 0 < r)
    (A : Set ℕ) (k : ℕ) :
    (k : ℝ) * (poissonMeasure r).real {k} * chenSteinSol r A k =
      (poissonMeasure r).real (A ∩ Set.Iio k) -
        (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio k) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [chenSteinSol_succ hr A m, poissonMeasure_real_singleton]
    have hfac : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hr0 : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr.ne'
    have hpow : (r : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hr0
    have hm1f : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hexp : Real.exp (-(r : ℝ)) * Real.exp (r : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      ((m + 1 : ℕ) : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          (Real.exp (r : ℝ) * (m.factorial : ℝ) / (r : ℝ) ^ (m + 1) *
            ((poissonMeasure r).real (A ∩ Set.Iio (m + 1)) -
              (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio (m + 1))))
        = ((Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) *
            (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) / ((m + 1).factorial : ℝ)) *
            ((r : ℝ) ^ (m + 1) / (r : ℝ) ^ (m + 1))) *
            ((poissonMeasure r).real (A ∩ Set.Iio (m + 1)) -
              (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio (m + 1))) := by ring
      _ = (poissonMeasure r).real (A ∩ Set.Iio (m + 1)) -
            (poissonMeasure r).real A * (poissonMeasure r).real (Set.Iio (m + 1)) := by
        rw [hexp, hfac, div_self hm1f, div_self hpow]
        ring

/-- For `0 < r` and any `A ⊆ ℕ`, `chenSteinSol r A` solves the Chen–Stein equation
`chenSteinOp r (chenSteinSol r A) k = Set.indicator A 1 k - (poissonMeasure r).real A` at every
`k : ℕ`. -/
theorem chenSteinOp_chenSteinSol {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ) (k : ℕ) :
    chenSteinOp r (chenSteinSol r A) k = Set.indicator A 1 k - (poissonMeasure r).real A := by
  set po := poissonMeasure r
  have hr_real : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hpk_pos : 0 < po.real {k} := by
    rw [poissonMeasure_real_singleton]
    positivity
  have hrpk : (r : ℝ) * po.real {k} = ((k + 1 : ℕ) : ℝ) * po.real {k + 1} := by
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hkf]
  have hiio : Set.Iio (k + 1) = Set.Iio k ∪ {k} := by
    ext j; simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff]; omega
  have hdisj1 : Disjoint (Set.Iio k) ({k} : Set ℕ) := by simp
  have hdisj2 : Disjoint (A ∩ Set.Iio k) (A ∩ {k}) :=
    hdisj1.mono inter_subset_right inter_subset_right
  have hA_step : po.real (A ∩ Set.Iio (k + 1)) = po.real (A ∩ Set.Iio k) + po.real (A ∩ {k}) := by
    rw [hiio, Set.inter_union_distrib_left,
      measureReal_union hdisj2 MeasurableSet.of_discrete]
  have hI_step : po.real (Set.Iio (k + 1)) = po.real (Set.Iio k) + po.real {k} := by
    rw [hiio, measureReal_union hdisj1 MeasurableSet.of_discrete]
  have hak : po.real (A ∩ {k}) = po.real {k} * Set.indicator A 1 k := by
    by_cases hkA : k ∈ A
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hkA),
        Set.indicator_of_mem hkA, Pi.one_apply, mul_one]
    · rw [Disjoint.inter_eq (Set.disjoint_singleton_right.mpr hkA), measureReal_empty,
        Set.indicator_of_notMem hkA, mul_zero]
  suffices hmul : po.real {k} * chenSteinOp r (chenSteinSol r A) k =
      po.real {k} * (Set.indicator A 1 k - po.real A) from mul_left_cancel₀ hpk_pos.ne' hmul
  calc
    po.real {k} * chenSteinOp r (chenSteinSol r A) k
      = ((r : ℝ) * po.real {k}) * chenSteinSol r A (k + 1) -
          (k : ℝ) * po.real {k} * chenSteinSol r A k := by
        rw [chenSteinOp_apply]; ring
    _ = ((k + 1 : ℕ) : ℝ) * po.real {k + 1} * chenSteinSol r A (k + 1) -
          (k : ℝ) * po.real {k} * chenSteinSol r A k := by rw [hrpk]
    _ = (po.real (A ∩ Set.Iio (k + 1)) - po.real A * po.real (Set.Iio (k + 1))) -
          (po.real (A ∩ Set.Iio k) - po.real A * po.real (Set.Iio k)) := by
        rw [natCast_mul_poisson_singleton_mul_chenSteinSol hr A (k + 1),
          natCast_mul_poisson_singleton_mul_chenSteinSol hr A k]
    _ = po.real {k} * (Set.indicator A 1 k - po.real A) := by
        rw [hA_step, hI_step, hak]; ring

end ProbabilityTheory
