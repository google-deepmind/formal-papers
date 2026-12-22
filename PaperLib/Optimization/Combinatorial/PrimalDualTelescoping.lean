/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Incremental Primal-Dual Telescoping and Competitive Ratio Bounds

Domain-agnostic, reusable optimization infrastructure under standard Lean axioms for incremental
primal-dual telescoping and competitive-ratio analysis over sequences `ℕ → ℝ`:

1. **Telescoping sums and step-bound aggregation**: the finite telescoping identity
   `Optimization.sum_step_diff_eq`, together with step-bound aggregation
   `Optimization.mul_primal_ge_of_step_bounds` (`D N - D 0 ≤ α * P N`) and
   `Optimization.primal_ge_div_of_step_bounds` (`(1 / α) * (D N - D 0) ≤ P N`).
2. **Additive and multiplicative competitive-ratio bounds**: the general additive bound
   `Optimization.primal_add_initDual_div_ge_of_dual_ub` (`OPT ≤ α * P N + D 0`) and divided form
   `Optimization.primal_add_div_initDual_ge_of_dual_ub` without assuming an initial-dual bound,
   and the `(2 * α)`-competitive guarantees `Optimization.competitiveRatio_of_primal_dual_steps`
   and `Optimization.competitiveRatio_div_of_primal_dual_steps` under `D 0 ≤ (1 / 2) * OPT`.
3. **One-step allocation-payment reduction and trajectory rollouts**:
   `Optimization.oneStep_primal_dual_of_allocPayment` (reducing `pStep - Δf ≥ (1 / α) * (ΔD - u)`
   with `u ≥ 0` and `α ≥ 1` to `ΔP ≥ (1 / α) * ΔD`), the denied-step bound
   `Optimization.oneStep_primal_dual_of_denied`, the additive trajectory bound
   `Optimization.competitiveRatio_of_allocPayment_additive`, and the `(2 * α)`-competitive
   trajectory theorems `Optimization.competitiveRatio_of_allocPayment_steps`,
   `Optimization.competitiveRatio_div_of_allocPayment_steps`, and
   `Optimization.competitiveRatio_of_step_allocPayment`.
4. **Positive and sharpness witnesses**: concrete non-degenerate rollout witness
   `Optimization.competitiveRatio_witness_positive` together with counterexamples demonstrating
   necessity of the initial-dual bound `D 0 ≤ (1 / 2) * OPT`
   (`Optimization.not_competitiveRatio_without_initDual_bound`), nonnegativity `0 ≤ u`
   (`Optimization.not_oneStep_primal_dual_of_neg_u`), and `1 ≤ α`
   (`Optimization.not_oneStep_primal_dual_of_lt_one`).

## Main declarations

- `Optimization.sum_step_diff_eq`, `Optimization.mul_primal_ge_of_step_bounds`,
  `Optimization.primal_ge_div_of_step_bounds`.
- `Optimization.primal_add_initDual_div_ge_of_dual_ub`,
  `Optimization.primal_add_div_initDual_ge_of_dual_ub`,
  `Optimization.competitiveRatio_of_primal_dual_steps`,
  `Optimization.competitiveRatio_div_of_primal_dual_steps`.
- `Optimization.oneStep_primal_dual_of_allocPayment`, `Optimization.oneStep_primal_dual_of_denied`,
  `Optimization.competitiveRatio_of_allocPayment_additive`,
  `Optimization.competitiveRatio_of_allocPayment_steps`,
  `Optimization.competitiveRatio_div_of_allocPayment_steps`,
  `Optimization.competitiveRatio_of_step_allocPayment`.
- `Optimization.competitiveRatio_witness_positive`,
  `Optimization.not_competitiveRatio_without_initDual_bound`,
  `Optimization.not_oneStep_primal_dual_of_neg_u`,
  `Optimization.not_oneStep_primal_dual_of_lt_one`.

## References

* Nathaniel Tucker, Mahnoosh Alizadeh, *An Online Scheduling Algorithm for a Community Energy
  Storage System*, arXiv:2110.02396 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Telescoping sums and step-bound aggregation -/

section StepAggregation

/-- Finite telescoping sum identity `∑ n ∈ Finset.range N, (f (n + 1) - f n) = f N - f 0`
in any additive commutative group. -/
theorem sum_step_diff_eq {G : Type*} [AddCommGroup G] (f : ℕ → G) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f (n + 1) - f n) = f N - f 0 :=
  Finset.sum_range_sub f N

/-- Multiplicative primal-dual step-bound aggregation: if `P 0 = 0`, `0 < α`, and
`(1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n` for all `n < N`, then `D N - D 0 ≤ α * P N`. -/
theorem mul_primal_ge_of_step_bounds {P D : ℕ → ℝ} {α : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n) :
    D N - D 0 ≤ α * P N := by
  have hsum : ∑ n ∈ Finset.range N, (1 / α) * (D (n + 1) - D n) ≤
      ∑ n ∈ Finset.range N, (P (n + 1) - P n) :=
    Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_range.mp hn)
  rw [← Finset.mul_sum, sum_step_diff_eq D N, sum_step_diff_eq P N, hP0, sub_zero] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hα.le
  rwa [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at hmul

/-- Divided primal-dual step-bound aggregation: if `P 0 = 0`, `0 < α`, and
`(1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n` for all `n < N`, then
`(1 / α) * (D N - D 0) ≤ P N`. -/
theorem primal_ge_div_of_step_bounds {P D : ℕ → ℝ} {α : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n) :
    (1 / α) * (D N - D 0) ≤ P N := by
  have hmul := mul_primal_ge_of_step_bounds hP0 hα hstep
  have hdiv := mul_le_mul_of_nonneg_left hmul (one_div_pos.mpr hα).le
  rwa [← mul_assoc, one_div_mul_cancel hα.ne', one_mul] at hdiv

/-- Additive primal-dual competitive guarantee without an initial-dual bound: if `P 0 = 0`,
`0 < α`, `(1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n` for all `n < N`, and `OPT ≤ D N`,
then `OPT ≤ α * P N + D 0`. -/
theorem primal_add_initDual_div_ge_of_dual_ub {P D : ℕ → ℝ} {α OPT : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n)
    (hOPT : OPT ≤ D N) :
    OPT ≤ α * P N + D 0 := by
  have hmul := mul_primal_ge_of_step_bounds hP0 hα hstep
  linarith

/-- Divided additive primal-dual competitive guarantee: under the hypotheses of
`Optimization.primal_add_initDual_div_ge_of_dual_ub`, `(1 / α) * OPT ≤ P N + (1 / α) * D 0`. -/
theorem primal_add_div_initDual_ge_of_dual_ub {P D : ℕ → ℝ} {α OPT : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n)
    (hOPT : OPT ≤ D N) :
    (1 / α) * OPT ≤ P N + (1 / α) * D 0 := by
  have hdiv := primal_ge_div_of_step_bounds hP0 hα hstep
  have hOPT' : (1 / α) * (OPT - D 0) ≤ (1 / α) * (D N - D 0) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hOPT (D 0)) (one_div_pos.mpr hα).le
  linarith

/-- `(2 * α)`-competitive ratio from incremental primal-dual step bounds: if `P 0 = 0`, `0 < α`,
`(1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n` for all `n < N`, `OPT ≤ D N`, and
`D 0 ≤ (1 / 2) * OPT`, then `OPT ≤ (2 * α) * P N`. -/
theorem competitiveRatio_of_primal_dual_steps {P D : ℕ → ℝ} {α OPT : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n)
    (hOPT : OPT ≤ D N) (hD0 : D 0 ≤ (1 / 2) * OPT) :
    OPT ≤ (2 * α) * P N := by
  have hadd := primal_add_initDual_div_ge_of_dual_ub hP0 hα hstep hOPT
  linarith

/-- Divided `(2 * α)`-competitive ratio from incremental primal-dual step bounds: under the
hypotheses of `Optimization.competitiveRatio_of_primal_dual_steps`,
`(1 / (2 * α)) * OPT ≤ P N`. -/
theorem competitiveRatio_div_of_primal_dual_steps {P D : ℕ → ℝ} {α OPT : ℝ} {N : ℕ}
    (hP0 : P 0 = 0) (hα : 0 < α)
    (hstep : ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n)
    (hOPT : OPT ≤ D N) (hD0 : D 0 ≤ (1 / 2) * OPT) :
    (1 / (2 * α)) * OPT ≤ P N := by
  have hcr := competitiveRatio_of_primal_dual_steps hP0 hα hstep hOPT hD0
  have h2α : 0 < 2 * α := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hcr (one_div_pos.mpr h2α).le
  rwa [← mul_assoc, one_div_mul_cancel h2α.ne', one_mul] at hdiv

end StepAggregation

/-! ### One-step allocation-payment reduction and trajectory rollouts -/

section AllocPayment

/-- One-step primal-dual increment inequality for an accepted step: if `0 ≤ u`, `1 ≤ α`,
`v = u + pStep`, `ΔP = v - Δf`, and `(1 / α) * (ΔD - u) ≤ pStep - Δf`, then
`(1 / α) * ΔD ≤ ΔP`. -/
theorem oneStep_primal_dual_of_allocPayment {pStep Δf ΔD u v ΔP α : ℝ}
    (hu : 0 ≤ u) (hα : 1 ≤ α) (hv : v = u + pStep) (hΔP : ΔP = v - Δf)
    (halloc : (1 / α) * (ΔD - u) ≤ pStep - Δf) :
    (1 / α) * ΔD ≤ ΔP := by
  have hα_pos : 0 < α := by linarith
  have hinv_le : 1 / α ≤ 1 := (div_le_one hα_pos).mpr hα
  have hu_scaled : 0 ≤ (1 - 1 / α) * u := mul_nonneg (sub_nonneg.mpr hinv_le) hu
  have hexp1 : (1 / α) * (ΔD - u) = (1 / α) * ΔD - (1 / α) * u := by ring
  have hexp2 : (1 - 1 / α) * u = u - (1 / α) * u := by ring
  linarith

/-- One-step primal-dual increment bound for a denied step (`ΔP = 0` and `ΔD = 0`). -/
theorem oneStep_primal_dual_of_denied {ΔP ΔD α : ℝ} (hΔP : ΔP = 0) (hΔD : ΔD = 0) :
    (1 / α) * ΔD ≤ ΔP := by
  rw [hΔP, hΔD, mul_zero]

private lemma step_bounds_of_allocPayment_steps {P D v pStep Δf u : ℕ → ℝ} {α : ℝ} {N : ℕ}
    (hα : 1 ≤ α)
    (hstep : ∀ n < N,
      (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
      (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n)) :
    ∀ n < N, (1 / α) * (D (n + 1) - D n) ≤ P (n + 1) - P n := by
  intro n hn
  rcases hstep n hn with ⟨hP, hD⟩ | ⟨hu, hv, hΔP, halloc⟩
  · exact oneStep_primal_dual_of_denied hP hD
  · exact oneStep_primal_dual_of_allocPayment hu hα hv hΔP halloc

/-- Additive primal-dual guarantee for online allocation-payment trajectories with accepted or
denied steps, without assuming an initial-dual bound: `OPT ≤ α * P N + D 0`. -/
theorem competitiveRatio_of_allocPayment_additive {P D v pStep Δf u : ℕ → ℝ} {α OPT : ℝ}
    {N : ℕ} (hP0 : P 0 = 0) (hα : 1 ≤ α) (hOPT : OPT ≤ D N)
    (hstep : ∀ n < N,
      (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
      (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n)) :
    OPT ≤ α * P N + D 0 :=
  primal_add_initDual_div_ge_of_dual_ub hP0 (by linarith)
    (step_bounds_of_allocPayment_steps hα hstep) hOPT

/-- `(2 * α)`-competitive ratio for online allocation-payment trajectories where each step
`n < N` is either denied (`P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0`) or accepted with
nonnegative utility `0 ≤ u n` and allocation-payment inequality
`(1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n`. -/
theorem competitiveRatio_of_allocPayment_steps {P D v pStep Δf u : ℕ → ℝ} {α OPT : ℝ}
    {N : ℕ} (hP0 : P 0 = 0) (hα : 1 ≤ α) (hOPT : OPT ≤ D N) (hD0 : D 0 ≤ (1 / 2) * OPT)
    (hstep : ∀ n < N,
      (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
      (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n)) :
    OPT ≤ (2 * α) * P N :=
  competitiveRatio_of_primal_dual_steps hP0 (by linarith)
    (step_bounds_of_allocPayment_steps hα hstep) hOPT hD0

/-- Divided `(2 * α)`-competitive ratio `(1 / (2 * α)) * OPT ≤ P N` for online
allocation-payment trajectories with accepted or denied steps. -/
theorem competitiveRatio_div_of_allocPayment_steps {P D v pStep Δf u : ℕ → ℝ} {α OPT : ℝ}
    {N : ℕ} (hP0 : P 0 = 0) (hα : 1 ≤ α) (hOPT : OPT ≤ D N) (hD0 : D 0 ≤ (1 / 2) * OPT)
    (hstep : ∀ n < N,
      (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
      (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n)) :
    (1 / (2 * α)) * OPT ≤ P N :=
  competitiveRatio_div_of_primal_dual_steps hP0 (by linarith)
    (step_bounds_of_allocPayment_steps hα hstep) hOPT hD0

/-- `(2 * α)`-competitive ratio for trajectories in which every step `n < N` satisfies the
accepted allocation-payment condition. -/
theorem competitiveRatio_of_step_allocPayment {P D v pStep Δf u : ℕ → ℝ} {α OPT : ℝ}
    {N : ℕ} (hP0 : P 0 = 0) (hα : 1 ≤ α) (hOPT : OPT ≤ D N) (hD0 : D 0 ≤ (1 / 2) * OPT)
    (hstep : ∀ n < N, 0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
      (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n) :
    OPT ≤ (2 * α) * P N :=
  competitiveRatio_of_allocPayment_steps hP0 hα hOPT hD0 fun n hn ↦ Or.inr (hstep n hn)

end AllocPayment

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- Non-degenerate positive witness for `Optimization.competitiveRatio_of_allocPayment_steps`
over `N = 3` steps (`2` accepted steps and `1` denied step) with `α = 2`, `OPT = 4`, and
`P 3 = 3 > 0`. -/
theorem competitiveRatio_witness_positive :
    ∃ (P D v pStep Δf u : ℕ → ℝ) (α OPT : ℝ) (N : ℕ),
      0 < N ∧ 0 < OPT ∧ 0 < P N ∧ 1 ≤ α ∧ P 0 = 0 ∧ OPT ≤ D N ∧ D 0 ≤ (1 / 2) * OPT ∧
      (∀ n < N,
        (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
        (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
          (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n)) ∧
      OPT ≤ (2 * α) * P N := by
  let P : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 3 / 2 else 3
  let D : ℕ → ℝ := fun n ↦ if n = 0 then 2 else if n = 1 then 3 else 4
  let v : ℕ → ℝ := fun _ ↦ 3 / 2
  let pStep : ℕ → ℝ := fun _ ↦ 1
  let Δf : ℕ → ℝ := fun _ ↦ 0
  let u : ℕ → ℝ := fun _ ↦ 1 / 2
  have hN : (0 : ℕ) < 3 := by decide
  have hOPTpos : (0 : ℝ) < 4 := by norm_num
  have hPN : 0 < P 3 := by norm_num [P]
  have hα : (1 : ℝ) ≤ 2 := by norm_num
  have hP0 : P 0 = 0 := by norm_num [P]
  have hOPT : (4 : ℝ) ≤ D 3 := by norm_num [D]
  have hD0 : D 0 ≤ (1 / 2) * (4 : ℝ) := by norm_num [D]
  have hstep : ∀ n < 3,
      (P (n + 1) - P n = 0 ∧ D (n + 1) - D n = 0) ∨
      (0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / 2 : ℝ) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n) := by
    intro n hn
    rcases n with _ | _ | _ | n
    · exact Or.inr ⟨by norm_num [u], by norm_num [v, u, pStep],
        by norm_num [P, v, Δf], by norm_num [D, u, pStep, Δf]⟩
    · exact Or.inr ⟨by norm_num [u], by norm_num [v, u, pStep],
        by norm_num [P, v, Δf], by norm_num [D, u, pStep, Δf]⟩
    · exact Or.inl ⟨by norm_num [P], by norm_num [D]⟩
    · exfalso; omega
  exact ⟨P, D, v, pStep, Δf, u, 2, 4, 3, hN, hOPTpos, hPN, hα, hP0, hOPT, hD0, hstep,
    competitiveRatio_of_allocPayment_steps hP0 hα hOPT hD0 hstep⟩

/-- Sharpness witness: dropping `D 0 ≤ (1 / 2) * OPT` invalidates the multiplicative
`(2 * α)`-competitive bound `OPT ≤ (2 * α) * P N`, even when every other hypothesis holds
(including `0 < P N`) and the additive bound `OPT ≤ α * P N + D 0` holds with equality. -/
theorem not_competitiveRatio_without_initDual_bound :
    ∃ (P D v pStep Δf u : ℕ → ℝ) (α OPT : ℝ) (N : ℕ),
      0 < N ∧ 0 < OPT ∧ 0 < P N ∧ 1 ≤ α ∧ P 0 = 0 ∧ OPT ≤ D N ∧
      (∀ n < N, 0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
        (1 / α) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n) ∧
      α * P N + D 0 = OPT ∧ ¬ (OPT ≤ (2 * α) * P N) := by
  let P : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  let D : ℕ → ℝ := fun n ↦ if n = 0 then 3 else 4
  let v : ℕ → ℝ := fun _ ↦ 1
  let pStep : ℕ → ℝ := fun _ ↦ 1
  let Δf : ℕ → ℝ := fun _ ↦ 0
  let u : ℕ → ℝ := fun _ ↦ 0
  have hstep : ∀ n < 1, 0 ≤ u n ∧ v n = u n + pStep n ∧ P (n + 1) - P n = v n - Δf n ∧
      (1 / 1 : ℝ) * (D (n + 1) - D n - u n) ≤ pStep n - Δf n := by
    intro n hn
    rcases n with _ | n
    · exact ⟨by norm_num [u], by norm_num [v, u, pStep],
        by norm_num [P, v, Δf], by norm_num [D, u, pStep, Δf]⟩
    · exfalso; omega
  exact ⟨P, D, v, pStep, Δf, u, 1, 4, 1, by decide, by norm_num, by norm_num [P], by norm_num,
    by norm_num [P], by norm_num [D], hstep, by norm_num [P, D], by norm_num [P]⟩

/-- Sign-obstruction witness: dropping `0 ≤ u` invalidates
`Optimization.oneStep_primal_dual_of_allocPayment` even when `1 ≤ α` and all algebraic
allocation-payment assumptions hold. -/
theorem not_oneStep_primal_dual_of_neg_u :
    ∃ pStep Δf ΔD u v ΔP α : ℝ,
      u < 0 ∧ 1 ≤ α ∧ v = u + pStep ∧ ΔP = v - Δf ∧
      (1 / α) * (ΔD - u) ≤ pStep - Δf ∧ ¬ ((1 / α) * ΔD ≤ ΔP) := by
  refine ⟨3, 0, 4, -2, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- Parameter-range sharpness witness: dropping `1 ≤ α` invalidates
`Optimization.oneStep_primal_dual_of_allocPayment` even when `0 < α` and `0 ≤ u`. -/
theorem not_oneStep_primal_dual_of_lt_one :
    ∃ pStep Δf ΔD u v ΔP α : ℝ,
      0 < α ∧ α < 1 ∧ 0 ≤ u ∧ v = u + pStep ∧ ΔP = v - Δf ∧
      (1 / α) * (ΔD - u) ≤ pStep - Δf ∧ ¬ ((1 / α) * ΔD ≤ ΔP) := by
  refine ⟨0, 0, 1, 1, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end Witnesses

end Optimization
