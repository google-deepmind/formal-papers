/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Convex FISTA (Chambolle–Pock Algorithm 5)

Chambolle–Pock's adaptive-momentum Strongly Convex FISTA algorithm (Algorithm 5 and Theorem 4.10)
for minimizing an `L`-smooth, `μ`-strongly convex objective `g : E → ℝ` (`0 < μ ≤ L`, `q = μ / L`)
on an arbitrary real inner product space `E`, without requiring completeness or knowledge of the
constant asymptotic momentum at initialization.

Starting from `r₁ = 1`, `λ₁ = 1 - q`, and `α₀ = 1`, the scalar schedule satisfies for `k ≥ 1`:
`α_k = (-(r_k - q) + √((r_k - q)^2 + 4 r_k)) / 2`, `r_{k+1} = α_k^2`, `λ_{k+1} = (1 - α_k) λ_k`,
and `β_k = α_k α_{k-1} (1 - α_{k-1}) / (α_{k-1}^2 + q α_k)`. The three-sequence update
`(x_k, y_k, z_k)` satisfies `y_k = x_k + β_k (x_k - x_{k-1})` and
`x_{k+1} = y_k - (1 / L) ∇g(y_k)`, contracts the Lyapunov energy
`g(x_k) - g(x*) + (L r_k / 2) ‖z_k - x*‖^2` by `λ_k`, and simultaneously achieves both the
accelerated linear rate `(1 + √q)(1 - √q)^k` and the Nesterov `4 / (k + 1)^2` sublinear rate.

## Main declarations

- **Scalar schedule and bounds**:
  `Optimization.scFistaR`, `Optimization.scFistaR_def`, `Optimization.scFistaR_zero`,
  `Optimization.scFistaR_one`, `Optimization.scFistaR_succ_succ`, `Optimization.scFistaR_succ`,
  `Optimization.scFistaAlpha`, `Optimization.scFistaAlpha_def`, `Optimization.scFistaAlpha_zero`,
  `Optimization.scFistaAlpha_succ`, `Optimization.scFistaLambda`, `Optimization.scFistaLambda_def`,
  `Optimization.scFistaLambda_zero`, `Optimization.scFistaLambda_one`,
  `Optimization.scFistaLambda_succ_succ`, `Optimization.scFistaBeta`,
  `Optimization.scFistaBeta_def`,
  `Optimization.scFistaBeta_zero`, `Optimization.scFistaBeta_one`, `Optimization.scFistaBeta_succ`,
  `Optimization.scFistaR_pos`, `Optimization.scFistaAlpha_pos`,
  `Optimization.scFistaR_ge_q`, `Optimization.scFistaR_le_one`,
  `Optimization.scFistaR_antitone`, `Optimization.scFistaAlpha_mem_Icc`,
  `Optimization.scFistaAlpha_antitone`, `Optimization.scFistaAlpha_sq_eq`,
  `Optimization.scFistaBeta_mem_Icc`, `Optimization.scFistaLambda_nonneg`,
  `Optimization.scFistaLambda_le_scFistaR`, `Optimization.scFistaLambda_le_linear`,
  `Optimization.scFistaLambda_le_sublinear`.
- **Iterates and two-sequence equivalence**:
  `Optimization.scFistaState`, `Optimization.scFistaState_def`,
  `Optimization.scFistaState_zero`, `Optimization.scFistaState_succ`,
  `Optimization.scFistaX`, `Optimization.scFistaX_def`, `Optimization.scFistaX_zero`,
  `Optimization.scFistaX_one`, `Optimization.scFistaX_succ`,
  `Optimization.scFistaZ`, `Optimization.scFistaZ_def`, `Optimization.scFistaZ_zero`,
  `Optimization.scFistaZ_one`, `Optimization.scFistaZ_succ`,
  `Optimization.scFistaY`, `Optimization.scFistaY_def`, `Optimization.scFistaY_zero`,
  `Optimization.scFistaY_one`, `Optimization.scFistaX_succ_eq_affine`,
  `Optimization.scFistaZ_succ_eq_sub_grad`, `Optimization.scFistaY_eq_add_scFistaBeta_sub`.
- **Lyapunov decay and mixed linear/sublinear convergence**:
  `Optimization.scFista_lyapunov_one_le`, `Optimization.scFista_lyapunov_succ_le`,
  `Optimization.scFista_lyapunov_le`, `Optimization.scFista_obj_sub_le`,
  `Optimization.scFista_norm_sub_sq_le`.
- **Non-vacuity and sharpness witnesses**:
  `Optimization.scFista_finTwo_witness`,
  `Optimization.scFista_not_linear_without_strongConvexity`.

## References

* Matthias J. Ehrhardt, Lindon Roberts, *Analyzing Inexact Hypergradients for Bilevel Learning*,
  arXiv:2301.04764 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Chambolle–Pock strongly convex FISTA scalar schedule -/

section Schedule

/-- Auxiliary curvature-weight schedule `r_k` for strongly convex FISTA with parameter `q = μ / L`:
`r_0 = r_1 = 1`, and for `k ≥ 1`, `r_{k+1} = α_k^2`. -/
def scFistaR (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
    let rk := scFistaR q (k + 1)
    ((-(rk - q) + Real.sqrt ((rk - q) ^ 2 + 4 * rk)) / 2) ^ 2

/-- Initial weight `scFistaR q 0 = 1`. -/
@[simp, grind =]
theorem scFistaR_zero (q : ℝ) : scFistaR q 0 = 1 := rfl

/-- First-step weight `scFistaR q 1 = 1`. -/
@[simp, grind =]
theorem scFistaR_one (q : ℝ) : scFistaR q 1 = 1 := rfl

/-- Recurrence step for `scFistaR q (k + 2)`. -/
theorem scFistaR_succ_succ (q : ℝ) (k : ℕ) :
    scFistaR q (k + 2) =
      ((-(scFistaR q (k + 1) - q) +
        Real.sqrt ((scFistaR q (k + 1) - q) ^ 2 + 4 * scFistaR q (k + 1))) / 2) ^ 2 := rfl

/-- Recursive characterization of `Optimization.scFistaR`. -/
theorem scFistaR_def (q : ℝ) (k : ℕ) :
    scFistaR q k = match k with
      | 0 => 1
      | 1 => 1
      | m + 2 =>
        let rm := scFistaR q (m + 1)
        ((-(rm - q) + Real.sqrt ((rm - q) ^ 2 + 4 * rm)) / 2) ^ 2 := by
  rcases k with _ | _ | m <;> rfl

/-- Adaptive step-fraction schedule `α_k` for strongly convex FISTA with parameter `q = μ / L`:
`α_0 = 1`, and for `k ≥ 1`, `α_k = (-(r_k - q) + √((r_k - q)^2 + 4 r_k)) / 2`. -/
def scFistaAlpha (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let rk := scFistaR q (k + 1)
    (-(rk - q) + Real.sqrt ((rk - q) ^ 2 + 4 * rk)) / 2

/-- Initial step fraction `scFistaAlpha q 0 = 1`. -/
@[simp, grind =]
theorem scFistaAlpha_zero (q : ℝ) : scFistaAlpha q 0 = 1 := rfl

/-- Recurrence formula for `scFistaAlpha q (k + 1)`. -/
theorem scFistaAlpha_succ (q : ℝ) (k : ℕ) :
    scFistaAlpha q (k + 1) =
      (-(scFistaR q (k + 1) - q) +
        Real.sqrt ((scFistaR q (k + 1) - q) ^ 2 + 4 * scFistaR q (k + 1))) / 2 := rfl

/-- Recursive characterization of `Optimization.scFistaAlpha`. -/
theorem scFistaAlpha_def (q : ℝ) (k : ℕ) :
    scFistaAlpha q k = Nat.casesOn k 1 fun m ↦
      (-(scFistaR q (m + 1) - q) +
        Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1))) / 2 := by
  cases k <;> rfl

/-- For every `k : ℕ`, `scFistaR q (k + 1) = scFistaAlpha q k ^ 2`. -/
theorem scFistaR_succ (q : ℝ) (k : ℕ) : scFistaR q (k + 1) = scFistaAlpha q k ^ 2 := by
  cases k
  · simp
  · rw [scFistaR_succ_succ, scFistaAlpha_succ]

/-- Lyapunov contraction schedule `λ_k` for strongly convex FISTA: `λ_0 = 1`, `λ_1 = 1 - q`, and
`λ_{k+2} = (1 - α_{k+1}) λ_{k+1}`. -/
def scFistaLambda (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 - q
  | k + 2 => (1 - scFistaAlpha q (k + 1)) * scFistaLambda q (k + 1)

/-- Initial Lyapunov factor `scFistaLambda q 0 = 1`. -/
@[simp, grind =]
theorem scFistaLambda_zero (q : ℝ) : scFistaLambda q 0 = 1 := rfl

/-- First-step Lyapunov factor `scFistaLambda q 1 = 1 - q`. -/
@[simp, grind =]
theorem scFistaLambda_one (q : ℝ) : scFistaLambda q 1 = 1 - q := rfl

/-- Recurrence step for `scFistaLambda q (k + 2)`. -/
@[simp, grind =]
theorem scFistaLambda_succ_succ (q : ℝ) (k : ℕ) :
    scFistaLambda q (k + 2) = (1 - scFistaAlpha q (k + 1)) * scFistaLambda q (k + 1) := rfl

/-- Recursive characterization of `Optimization.scFistaLambda`. -/
theorem scFistaLambda_def (q : ℝ) (k : ℕ) :
    scFistaLambda q k = match k with
      | 0 => 1
      | 1 => 1 - q
      | m + 2 => (1 - scFistaAlpha q (m + 1)) * scFistaLambda q (m + 1) := by
  rcases k with _ | _ | m <;> rfl

/-- Extrapolation momentum schedule `β_k` for two-sequence strongly convex FISTA: `β_0 = 0` and
`β_{k+1} = α_{k+1} α_k (1 - α_k) / (α_k^2 + q α_{k+1})`. -/
def scFistaBeta (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    scFistaAlpha q (k + 1) * scFistaAlpha q k * (1 - scFistaAlpha q k) /
      (scFistaAlpha q k ^ 2 + q * scFistaAlpha q (k + 1))

/-- Initial momentum `scFistaBeta q 0 = 0`. -/
@[simp, grind =]
theorem scFistaBeta_zero (q : ℝ) : scFistaBeta q 0 = 0 := rfl

/-- First-step momentum `scFistaBeta q 1 = 0`. -/
@[simp, grind =]
theorem scFistaBeta_one (q : ℝ) : scFistaBeta q 1 = 0 := by
  simp [scFistaBeta]

/-- Recurrence formula for `scFistaBeta q (k + 1)`. -/
theorem scFistaBeta_succ (q : ℝ) (k : ℕ) :
    scFistaBeta q (k + 1) =
      scFistaAlpha q (k + 1) * scFistaAlpha q k * (1 - scFistaAlpha q k) /
        (scFistaAlpha q k ^ 2 + q * scFistaAlpha q (k + 1)) := rfl

/-- Recursive characterization of `Optimization.scFistaBeta`. -/
theorem scFistaBeta_def (q : ℝ) (k : ℕ) :
    scFistaBeta q k = Nat.casesOn k 0 fun m ↦
      scFistaAlpha q (m + 1) * scFistaAlpha q m * (1 - scFistaAlpha q m) /
        (scFistaAlpha q m ^ 2 + q * scFistaAlpha q (m + 1)) := by
  cases k <;> rfl

private lemma scFistaAlpha_step_mem_Icc {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hrq : q ≤ r) :
    (-(r - q) + Real.sqrt ((r - q) ^ 2 + 4 * r)) / 2 ∈ Set.Icc (Real.sqrt q) 1 := by
  have hr0 : 0 ≤ r := hq0.trans hrq
  have hrad : 0 ≤ (r - q) ^ 2 + 4 * r := by positivity
  refine ⟨?_, ?_⟩
  · have hsqrt_q_le : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq1
    have hsq : (2 * Real.sqrt q + (r - q)) ^ 2 ≤ (r - q) ^ 2 + 4 * r := by
      have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_q_le (sub_nonneg.2 hrq)]
    have hle := Real.le_sqrt_of_sq_le hsq
    linarith
  · have h2rq : 0 ≤ 2 + (r - q) := by linarith
    have hsq : (r - q) ^ 2 + 4 * r ≤ (2 + (r - q)) ^ 2 := by nlinarith
    have hle := (Real.sqrt_le_iff).2 ⟨h2rq, hsq⟩
    linarith

private lemma scFistaR_mem_Icc_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaR q k ∈ Set.Icc q 1 := by
  induction k with
  | zero => exact ⟨hq1, le_rfl⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨hq1, le_rfl⟩
    | succ m =>
      have hα := scFistaAlpha_step_mem_Icc hq0 hq1 ih.1
      rw [scFistaR_succ_succ]
      have hsq_low : q ≤ ((-(scFistaR q (m + 1) - q) +
          Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1))) / 2) ^ 2 := by
        have hp := pow_le_pow_left₀ (Real.sqrt_nonneg q) hα.1 2
        rwa [Real.sq_sqrt hq0] at hp
      have hsq_hi : ((-(scFistaR q (m + 1) - q) +
          Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1))) / 2) ^ 2 ≤ 1 := by
        have hp := pow_le_pow_left₀ ((Real.sqrt_nonneg q).trans hα.1) hα.2 2
        simpa using hp
      exact ⟨hsq_low, hsq_hi⟩

/-- Lower bound `q ≤ scFistaR q k` for all `0 ≤ q ≤ 1` and `k : ℕ`. -/
theorem scFistaR_ge_q {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) : q ≤ scFistaR q k :=
  (scFistaR_mem_Icc_of_le hq0 hq1 k).1

/-- Upper bound `scFistaR q k ≤ 1` for all `0 ≤ q ≤ 1` and `k : ℕ`. -/
theorem scFistaR_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) : scFistaR q k ≤ 1 :=
  (scFistaR_mem_Icc_of_le hq0 hq1 k).2

/-- Sharp interval range `scFistaAlpha q k ∈ Set.Icc (Real.sqrt q) 1` for `0 ≤ q ≤ 1`. -/
theorem scFistaAlpha_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaAlpha q k ∈ Set.Icc (Real.sqrt q) 1 := by
  cases k with
  | zero => exact ⟨Real.sqrt_le_one.2 hq1, le_rfl⟩
  | succ m =>
    rw [scFistaAlpha_succ]
    exact scFistaAlpha_step_mem_Icc hq0 hq1 (scFistaR_ge_q hq0 hq1 (m + 1))

/-- Strict positivity `0 < scFistaR q k` for all `q : ℝ` and `k : ℕ`. -/
theorem scFistaR_pos (q : ℝ) (k : ℕ) : 0 < scFistaR q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [scFistaR_succ_succ]
      have hm : 0 < scFistaR q (m + 1) := ih
      have hlt : (scFistaR q (m + 1) - q) ^ 2 <
          (scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1) := by linarith
      have habs : |scFistaR q (m + 1) - q| <
          Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      have hpos : 0 < -(scFistaR q (m + 1) - q) +
          Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1)) := by
        linarith [le_abs_self (scFistaR q (m + 1) - q)]
      positivity

/-- Strict positivity `0 < scFistaAlpha q k` for all `q : ℝ` and `k : ℕ`. -/
theorem scFistaAlpha_pos (q : ℝ) (k : ℕ) : 0 < scFistaAlpha q k := by
  cases k with
  | zero => simp
  | succ m =>
    rw [scFistaAlpha_succ]
    have hm : 0 < scFistaR q (m + 1) := scFistaR_pos q (m + 1)
    have hlt : (scFistaR q (m + 1) - q) ^ 2 <
        (scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1) := by linarith
    have habs : |scFistaR q (m + 1) - q| <
        Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hpos : 0 < -(scFistaR q (m + 1) - q) +
        Real.sqrt ((scFistaR q (m + 1) - q) ^ 2 + 4 * scFistaR q (m + 1)) := by
      linarith [le_abs_self (scFistaR q (m + 1) - q)]
    positivity

/-- Exact quadratic defining equation `α_k^2 = (1 - α_k) * r_k + q * α_k` for `k ≥ 1`. -/
theorem scFistaAlpha_sq_eq (q : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    scFistaAlpha q k ^ 2 = (1 - scFistaAlpha q k) * scFistaR q k + q * scFistaAlpha q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [scFistaAlpha_succ]
  set r := scFistaR q (m + 1)
  have hr : 0 ≤ r := (scFistaR_pos q (m + 1)).le
  set s := Real.sqrt ((r - q) ^ 2 + 4 * r)
  have hs : s ^ 2 = (r - q) ^ 2 + 4 * r := Real.sq_sqrt (by positivity)
  linarith [show ((-(r - q) + s) / 2) ^ 2 =
    (1 - (-(r - q) + s) / 2) * r + q * ((-(r - q) + s) / 2) + (s ^ 2 - ((r - q) ^ 2 + 4 * r)) / 4
    by ring]

/-- Antitonicity of `scFistaR q` for `0 ≤ q ≤ 1`. -/
theorem scFistaR_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Antitone (scFistaR q) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero => simp
  | succ m =>
    rw [scFistaR_succ, scFistaAlpha_sq_eq q (Nat.succ_pos m)]
    have hα : 0 ≤ scFistaAlpha q (m + 1) := (scFistaAlpha_pos q (m + 1)).le
    have hrq : q ≤ scFistaR q (m + 1) := scFistaR_ge_q hq0 hq1 (m + 1)
    nlinarith

/-- Antitonicity of `scFistaAlpha q` for `0 ≤ q ≤ 1`. -/
theorem scFistaAlpha_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Antitone (scFistaAlpha q) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsq : scFistaAlpha q (k + 1) ^ 2 ≤ scFistaAlpha q k ^ 2 := by
    rw [← scFistaR_succ, ← scFistaR_succ]
    exact scFistaR_antitone hq0 hq1 (Nat.le_succ (k + 1))
  have ha1 := (scFistaAlpha_pos q (k + 1)).le
  have ha0 := (scFistaAlpha_pos q k).le
  nlinarith

/-- Range `scFistaBeta q k ∈ Set.Icc 0 1` for all `0 ≤ q ≤ 1` and `k : ℕ`. -/
theorem scFistaBeta_mem_Icc {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaBeta q k ∈ Set.Icc 0 1 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [scFistaBeta_succ]
    have ha1_pos := scFistaAlpha_pos q (m + 1)
    have ha0_pos := scFistaAlpha_pos q m
    have ha0_le1 := (scFistaAlpha_mem_Icc hq0 hq1 m).2
    have hanti := scFistaAlpha_antitone hq0 hq1 (Nat.le_succ m)
    have hden_pos : 0 < scFistaAlpha q m ^ 2 + q * scFistaAlpha q (m + 1) := by positivity
    have hnum_nn : 0 ≤ scFistaAlpha q (m + 1) * scFistaAlpha q m * (1 - scFistaAlpha q m) :=
      mul_nonneg (mul_nonneg ha1_pos.le ha0_pos.le) (sub_nonneg.2 ha0_le1)
    refine ⟨div_nonneg hnum_nn hden_pos.le, (div_le_one hden_pos).2 ?_⟩
    nlinarith

/-- Nonnegativity `0 ≤ scFistaLambda q k` for all `0 ≤ q ≤ 1` and `k : ℕ`. -/
theorem scFistaLambda_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    0 ≤ scFistaLambda q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using sub_nonneg.2 hq1
    | succ m =>
      rw [scFistaLambda_succ_succ]
      exact mul_nonneg (sub_nonneg.2 (scFistaAlpha_mem_Icc hq0 hq1 (m + 1)).2) ih

/-- Dominance `scFistaLambda q k ≤ scFistaR q k` for all `0 ≤ q ≤ 1` and `k : ℕ`. -/
theorem scFistaLambda_le_scFistaR {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaLambda q k ≤ scFistaR q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, scFistaLambda_one, scFistaR_one]
      linarith
    | succ m =>
      rw [scFistaLambda_succ_succ, scFistaR_succ, scFistaAlpha_sq_eq q (Nat.succ_pos m)]
      have h1α : 0 ≤ 1 - scFistaAlpha q (m + 1) :=
        sub_nonneg.2 (scFistaAlpha_mem_Icc hq0 hq1 (m + 1)).2
      have hα : 0 ≤ scFistaAlpha q (m + 1) := (scFistaAlpha_pos q (m + 1)).le
      nlinarith

/-- Accelerated linear decay bound `scFistaLambda q k ≤ (1 + √q) * (1 - √q) ^ k` for `0 ≤ q ≤ 1`. -/
theorem scFistaLambda_le_linear {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaLambda q k ≤ (1 + Real.sqrt q) * (1 - Real.sqrt q) ^ k := by
  induction k with
  | zero =>
    simp only [scFistaLambda_zero, pow_zero, mul_one]
    linarith [Real.sqrt_nonneg q]
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, scFistaLambda_one, pow_one]
      have hid : (1 + Real.sqrt q) * (1 - Real.sqrt q) = 1 - Real.sqrt q ^ 2 := by ring
      rw [hid, Real.sq_sqrt hq0]
    | succ m =>
      rw [scFistaLambda_succ_succ]
      have h1α_le : 1 - scFistaAlpha q (m + 1) ≤ 1 - Real.sqrt q :=
        sub_le_sub_left (scFistaAlpha_mem_Icc hq0 hq1 (m + 1)).1 1
      have hlam0 : 0 ≤ scFistaLambda q (m + 1) := scFistaLambda_nonneg hq0 hq1 (m + 1)
      calc (1 - scFistaAlpha q (m + 1)) * scFistaLambda q (m + 1)
          ≤ (1 - Real.sqrt q) * ((1 + Real.sqrt q) * (1 - Real.sqrt q) ^ (m + 1)) :=
            mul_le_mul h1α_le ih hlam0 (sub_nonneg.2 (Real.sqrt_le_one.2 hq1))
        _ = (1 + Real.sqrt q) * (1 - Real.sqrt q) ^ (m + 2) := by
            rw [pow_succ']
            ring

/-- Accelerated sublinear decay bound `scFistaLambda q k ≤ 4 / ((k : ℝ) + 1) ^ 2`
for `0 ≤ q ≤ 1`. -/
theorem scFistaLambda_le_sublinear {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    scFistaLambda q k ≤ 4 / ((k : ℝ) + 1) ^ 2 := by
  cases k with
  | zero => norm_num
  | succ m =>
    have hsqrt_le : ∀ n : ℕ, ((n + 1 : ℕ) + 1 : ℝ) * Real.sqrt (scFistaLambda q (n + 1)) ≤ 2 := by
      intro n
      induction n with
      | zero =>
        have hlam1 : scFistaLambda q 1 ≤ 1 := by
          rw [scFistaLambda_one]
          linarith
        have hs1 : Real.sqrt (scFistaLambda q 1) ≤ 1 := Real.sqrt_le_one.2 hlam1
        norm_num
        linarith
      | succ j ihj =>
        set s0 := Real.sqrt (scFistaLambda q (j + 1))
        set s1 := Real.sqrt (scFistaLambda q (j + 2))
        have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
        have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
        have hs0_sq : s0 ^ 2 = scFistaLambda q (j + 1) :=
          Real.sq_sqrt (scFistaLambda_nonneg hq0 hq1 (j + 1))
        have hs1_sq : s1 ^ 2 = scFistaLambda q (j + 2) :=
          Real.sq_sqrt (scFistaLambda_nonneg hq0 hq1 (j + 2))
        have hα_pos : 0 < scFistaAlpha q (j + 1) := scFistaAlpha_pos q (j + 1)
        have hs1_le_α : s1 ≤ scFistaAlpha q (j + 1) := by
          have hle := scFistaLambda_le_scFistaR hq0 hq1 (j + 2)
          rw [scFistaR_succ] at hle
          exact Real.sqrt_le_iff.2 ⟨hα_pos.le, hle⟩
        have hs1_le_s0 : s1 ≤ s0 := by
          refine Real.sqrt_le_sqrt ?_
          rw [scFistaLambda_succ_succ]
          nlinarith [scFistaLambda_nonneg hq0 hq1 (j + 1),
            (scFistaAlpha_mem_Icc hq0 hq1 (j + 1)).2]
        have hdiff_sq : s0 ^ 2 - s1 ^ 2 = scFistaAlpha q (j + 1) * s0 ^ 2 := by
          rw [hs0_sq, hs1_sq, scFistaLambda_succ_succ]
          ring
        have hstep : (2 + s0) * s1 ≤ 2 * s0 := by
          by_cases hsum : s0 + s1 = 0
          · have hs0z : s0 = 0 := by linarith
            have hs1z : s1 = 0 := by linarith
            simp [hs0z, hs1z]
          · have hsum_pos : 0 < s0 + s1 := lt_of_le_of_ne (add_nonneg hs0_nn hs1_nn) (Ne.symm hsum)
            have hmul : s0 * s1 * (s0 + s1) ≤ 2 * (s0 - s1) * (s0 + s1) := by
              have h1 : s0 * s1 * (s0 + s1) ≤ s0 * scFistaAlpha q (j + 1) * (2 * s0) := by
                have hA : s1 * (s0 + s1) ≤ scFistaAlpha q (j + 1) * (2 * s0) :=
                  mul_le_mul hs1_le_α (by linarith) (add_nonneg hs0_nn hs1_nn) hα_pos.le
                nlinarith [mul_le_mul_of_nonneg_left hA hs0_nn]
              have h2 : 2 * (s0 - s1) * (s0 + s1) = 2 * (s0 ^ 2 - s1 ^ 2) := by ring
              rw [h2, hdiff_sq]
              linarith
            have hred : s0 * s1 ≤ 2 * (s0 - s1) := le_of_mul_le_mul_right hmul hsum_pos
            linarith
        have hden_pos : 0 < 2 + s0 := by linarith
        have hbound : (((j + 1 : ℕ) + 1 : ℕ) + 1 : ℝ) * s1 * (2 + s0) ≤ 2 * (2 + s0) := by
          have hj_cast : (((j + 1 : ℕ) + 1 : ℕ) + 1 : ℝ) = ((j + 1 : ℕ) + 1 : ℝ) + 1 := by
            push_cast
            ring
          rw [hj_cast]
          have h1 : (((j + 1 : ℕ) + 1 : ℝ) + 1) * ((2 + s0) * s1) ≤
              (((j + 1 : ℕ) + 1 : ℝ) + 1) * (2 * s0) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          nlinarith
        exact le_of_mul_le_mul_right hbound hden_pos
    have hm := hsqrt_le m
    have hsq := pow_le_pow_left₀ (by positivity) hm 2
    rw [mul_pow, Real.sq_sqrt (scFistaLambda_nonneg hq0 hq1 (m + 1)), Nat.cast_add,
      Nat.cast_one] at hsq
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith

end Schedule

/-! ### Coupled strongly convex FISTA state, iterates, and momentum equivalence -/

section Iterates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Coupled state `(x_k, z_k)` of Chambolle–Pock's strongly convex FISTA iteration initialized at
`(x₀, x₀)`. -/
def scFistaState (grad_g : E → E) (L μ : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let q := μ / L
    let p := scFistaState grad_g L μ x₀ k
    let θ := scFistaAlpha q k * scFistaR q k / (scFistaR q k + q * scFistaAlpha q k)
    let y := p.1 + θ • (p.2 - p.1)
    let xNext := y - (1 / L) • grad_g y
    let zNext := p.1 + (scFistaAlpha q k)⁻¹ • (xNext - p.1)
    (xNext, zNext)

/-- Initial coupled state `scFistaState grad_g L μ x₀ 0 = (x₀, x₀)`. -/
@[simp, grind =]
theorem scFistaState_zero (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaState grad_g L μ x₀ 0 = (x₀, x₀) := rfl

/-- Successor step for `scFistaState grad_g L μ x₀ (k + 1)`. -/
@[simp, grind =]
theorem scFistaState_succ (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaState grad_g L μ x₀ (k + 1) =
      let q := μ / L
      let p := scFistaState grad_g L μ x₀ k
      let θ := scFistaAlpha q k * scFistaR q k / (scFistaR q k + q * scFistaAlpha q k)
      let y := p.1 + θ • (p.2 - p.1)
      let xNext := y - (1 / L) • grad_g y
      let zNext := p.1 + (scFistaAlpha q k)⁻¹ • (xNext - p.1)
      (xNext, zNext) := rfl

/-- Recursive characterization of `Optimization.scFistaState`. -/
theorem scFistaState_def (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaState grad_g L μ x₀ k = Nat.casesOn k (x₀, x₀) fun m ↦
      let q := μ / L
      let p := scFistaState grad_g L μ x₀ m
      let θ := scFistaAlpha q m * scFistaR q m / (scFistaR q m + q * scFistaAlpha q m)
      let y := p.1 + θ • (p.2 - p.1)
      let xNext := y - (1 / L) • grad_g y
      let zNext := p.1 + (scFistaAlpha q m)⁻¹ • (xNext - p.1)
      (xNext, zNext) := by
  cases k <;> rfl

/-- Primal iterate sequence `x_k` of strongly convex FISTA from `x₀`. -/
def scFistaX (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) : E :=
  (scFistaState grad_g L μ x₀ k).1

/-- Defining formula for `Optimization.scFistaX`. -/
theorem scFistaX_def (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaX grad_g L μ x₀ k = (scFistaState grad_g L μ x₀ k).1 := rfl

/-- Initial primal iterate `scFistaX grad_g L μ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem scFistaX_zero (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaX grad_g L μ x₀ 0 = x₀ := rfl

/-- First primal iterate `scFistaX grad_g L μ x₀ 1 = x₀ - (1 / L) • grad_g x₀`. -/
@[grind =]
theorem scFistaX_one (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaX grad_g L μ x₀ 1 = x₀ - (1 / L) • grad_g x₀ := by
  simp [scFistaX_def, scFistaState_succ]

/-- Auxiliary anchor sequence `z_k` of strongly convex FISTA from `x₀`. -/
def scFistaZ (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) : E :=
  (scFistaState grad_g L μ x₀ k).2

/-- Defining formula for `Optimization.scFistaZ`. -/
theorem scFistaZ_def (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaZ grad_g L μ x₀ k = (scFistaState grad_g L μ x₀ k).2 := rfl

/-- Initial anchor iterate `scFistaZ grad_g L μ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem scFistaZ_zero (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaZ grad_g L μ x₀ 0 = x₀ := rfl

/-- First anchor iterate `scFistaZ grad_g L μ x₀ 1 = scFistaX grad_g L μ x₀ 1`. -/
@[grind =]
theorem scFistaZ_one (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaZ grad_g L μ x₀ 1 = scFistaX grad_g L μ x₀ 1 := by
  simp [scFistaZ_def, scFistaX_def, scFistaState_succ, sub_eq_add_neg]

/-- Extrapolated sequence `y_k` of strongly convex FISTA from `x₀`. -/
def scFistaY (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) : E :=
  scFistaX grad_g L μ x₀ k +
    (scFistaAlpha (μ / L) k * scFistaR (μ / L) k /
        (scFistaR (μ / L) k + (μ / L) * scFistaAlpha (μ / L) k)) •
      (scFistaZ grad_g L μ x₀ k - scFistaX grad_g L μ x₀ k)

/-- Defining formula for `Optimization.scFistaY`. -/
theorem scFistaY_def (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaY grad_g L μ x₀ k =
      scFistaX grad_g L μ x₀ k +
        (scFistaAlpha (μ / L) k * scFistaR (μ / L) k /
            (scFistaR (μ / L) k + (μ / L) * scFistaAlpha (μ / L) k)) •
          (scFistaZ grad_g L μ x₀ k - scFistaX grad_g L μ x₀ k) := rfl

/-- Initial extrapolated iterate `scFistaY grad_g L μ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem scFistaY_zero (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaY grad_g L μ x₀ 0 = x₀ := by
  simp [scFistaY_def]

/-- First extrapolated iterate `scFistaY grad_g L μ x₀ 1 = scFistaX grad_g L μ x₀ 1`. -/
@[grind =]
theorem scFistaY_one (grad_g : E → E) (L μ : ℝ) (x₀ : E) :
    scFistaY grad_g L μ x₀ 1 = scFistaX grad_g L μ x₀ 1 := by
  simp [scFistaY_def, scFistaZ_one]

/-- Gradient-descent primal update
`scFistaX ... (k + 1) = scFistaY ... k - (1 / L) • grad_g (scFistaY ... k)`. -/
@[simp, grind =]
theorem scFistaX_succ (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaX grad_g L μ x₀ (k + 1) =
      scFistaY grad_g L μ x₀ k - (1 / L) • grad_g (scFistaY grad_g L μ x₀ k) := rfl

/-- Anchor successor identity `z_{k+1} = x_k + α_k⁻¹ • (x_{k+1} - x_k)`. -/
@[simp, grind =]
theorem scFistaZ_succ (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaZ grad_g L μ x₀ (k + 1) =
      scFistaX grad_g L μ x₀ k +
        (scFistaAlpha (μ / L) k)⁻¹ •
          (scFistaX grad_g L μ x₀ (k + 1) - scFistaX grad_g L μ x₀ k) := rfl

/-- Convex-combination relation `x_{k+1} = (1 - α_k) • x_k + α_k • z_{k+1}`. -/
theorem scFistaX_succ_eq_affine (grad_g : E → E) (L μ : ℝ) (x₀ : E) (k : ℕ) :
    scFistaX grad_g L μ x₀ (k + 1) =
      (1 - scFistaAlpha (μ / L) k) • scFistaX grad_g L μ x₀ k +
        scFistaAlpha (μ / L) k • scFistaZ grad_g L μ x₀ (k + 1) := by
  have hα : scFistaAlpha (μ / L) k ≠ 0 := (scFistaAlpha_pos (μ / L) k).ne'
  rw [scFistaZ_succ, smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul]
  module

/-- Estimate-sequence anchor update `z_{k+1} = p_k - (1 / (L * α_k)) • grad_g y_k` for `k ≥ 1`,
where `p_k` is the affine combination of `z_k` and `y_k` with weights
`(1 - α_k) r_k / r_{k+1}` and `q α_k / r_{k+1}`. -/
theorem scFistaZ_succ_eq_sub_grad (grad_g : E → E) {L μ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let q := μ / L
    let α := scFistaAlpha q k
    let r := scFistaR q k
    let rNext := scFistaR q (k + 1)
    let p := ((1 - α) * r / rNext) • scFistaZ grad_g L μ x₀ k +
      (q * α / rNext) • scFistaY grad_g L μ x₀ k
    scFistaZ grad_g L μ x₀ (k + 1) =
      p - (1 / (L * α)) • grad_g (scFistaY grad_g L μ x₀ k) := by
  dsimp only
  have hq0 : 0 ≤ μ / L := div_nonneg hμ hL.le
  set q := μ / L
  set α := scFistaAlpha q k
  set r := scFistaR q k
  set rNext := scFistaR q (k + 1)
  have hα_pos : 0 < α := scFistaAlpha_pos q k
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hr_pos : 0 < r := scFistaR_pos q k
  have hrNext_pos : 0 < rNext := scFistaR_pos q (k + 1)
  have hden_pos : 0 < r + q * α := by positivity
  have hrNext_eq : rNext = α ^ 2 := scFistaR_succ q k
  have hsq : α ^ 2 = (1 - α) * r + q * α := scFistaAlpha_sq_eq q hk
  rw [scFistaZ_succ, scFistaX_succ, scFistaY_def]
  set x := scFistaX grad_g L μ x₀ k
  set z := scFistaZ grad_g L μ x₀ k
  set g := grad_g (x + (α * r / (r + q * α)) • (z - x))
  have hc_x : 1 + α⁻¹ * ((1 - α * r / (r + q * α)) - 1) =
      q * α / rNext * (1 - α * r / (r + q * α)) := by
    rw [hrNext_eq]
    field_simp [hα_ne, hden_pos.ne']
    nlinarith
  have hc_z : α⁻¹ * (α * r / (r + q * α)) =
      (1 - α) * r / rNext + (q * α / rNext) * (α * r / (r + q * α)) := by
    rw [hrNext_eq]
    field_simp [hα_ne, hden_pos.ne']
    nlinarith
  have hc_g : α⁻¹ * (1 / L) = 1 / (L * α) := by
    field_simp [hα_ne, hL.ne']
  rw [show x + α⁻¹ • (x + (α * r / (r + q * α)) • (z - x) - (1 / L) • g - x) =
      (1 + α⁻¹ * ((1 - α * r / (r + q * α)) - 1)) • x +
        (α⁻¹ * (α * r / (r + q * α))) • z - (α⁻¹ * (1 / L)) • g by module,
    show ((1 - α) * r / rNext) • z + (q * α / rNext) • (x + (α * r / (r + q * α)) • (z - x)) -
        (1 / (L * α)) • g =
      (q * α / rNext * (1 - α * r / (r + q * α))) • x +
        ((1 - α) * r / rNext + (q * α / rNext) * (α * r / (r + q * α))) • z -
        (1 / (L * α)) • g by module]
  rw [hc_x, hc_z, hc_g]

/-- **Two-sequence FISTA momentum equivalence**: along the three-sequence Chambolle–Pock
trajectory, the extrapolated point `y_k` satisfies `y_k = x_k + β_k • (x_k - x_{k-1})` for every
`k : ℕ` whenever `0 ≤ μ` and `0 < L`. -/
theorem scFistaY_eq_add_scFistaBeta_sub (grad_g : E → E) {L μ : ℝ}
    (hμ : 0 ≤ μ) (hL : 0 < L) (x₀ : E) (k : ℕ) :
    scFistaY grad_g L μ x₀ k =
      scFistaX grad_g L μ x₀ k +
        scFistaBeta (μ / L) k • (scFistaX grad_g L μ x₀ k - scFistaX grad_g L μ x₀ (k - 1)) := by
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [scFistaY_one]
    | succ m =>
      have hq0 : 0 ≤ μ / L := div_nonneg hμ hL.le
      have ha_ne : scFistaAlpha (μ / L) (m + 1) ≠ 0 :=
        (scFistaAlpha_pos (μ / L) (m + 1)).ne'
      have hden_ne : scFistaAlpha (μ / L) (m + 1) ^ 2 +
          (μ / L) * scFistaAlpha (μ / L) (m + 2) ≠ 0 := by
        have hp := scFistaAlpha_pos (μ / L) (m + 1)
        have hp2 := scFistaAlpha_pos (μ / L) (m + 2)
        positivity
      rw [scFistaY_def, scFistaZ_succ, scFistaBeta_succ, Nat.add_sub_cancel]
      have hz_sub : scFistaX grad_g L μ x₀ (m + 1) +
            (scFistaAlpha (μ / L) (m + 1))⁻¹ •
              (scFistaX grad_g L μ x₀ (m + 2) - scFistaX grad_g L μ x₀ (m + 1)) -
            scFistaX grad_g L μ x₀ (m + 2) =
          ((1 - scFistaAlpha (μ / L) (m + 1)) / scFistaAlpha (μ / L) (m + 1)) •
            (scFistaX grad_g L μ x₀ (m + 2) - scFistaX grad_g L μ x₀ (m + 1)) := by
        rw [show scFistaX grad_g L μ x₀ (m + 1) +
              (scFistaAlpha (μ / L) (m + 1))⁻¹ •
                (scFistaX grad_g L μ x₀ (m + 2) - scFistaX grad_g L μ x₀ (m + 1)) -
              scFistaX grad_g L μ x₀ (m + 2) =
            ((scFistaAlpha (μ / L) (m + 1))⁻¹ - 1) •
              (scFistaX grad_g L μ x₀ (m + 2) - scFistaX grad_g L μ x₀ (m + 1)) by module]
        congr 1
        field_simp [ha_ne]
      rw [hz_sub, smul_smul, scFistaR_succ, show m + 1 + 1 = m + 2 by ring]
      congr 1
      field_simp [ha_ne, hden_ne]

end Iterates

/-! ### Chambolle–Pock Theorem 4.10: Lyapunov decay and mixed convergence rates -/

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_affine_sq_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : E) : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hexp : ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    ring
  have hsub := norm_sub_sq_real u v
  have ha2 : a ^ 2 = a - a * b := by rw [show b = 1 - a by linarith]; ring
  have hb2 : b ^ 2 = b - a * b := by rw [show a = 1 - b by linarith]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]

/-- Base-case Lyapunov inequality at `k = 1` for strongly convex FISTA against any reference
point `xStar : E`:
`g x₁ - g xStar + (L * r₁ / 2) * ‖z₁ - xStar‖^2 ≤ λ₁ * (L / 2) * ‖x₀ - xStar‖^2`. -/
theorem scFista_lyapunov_one_le {g : E → ℝ} {grad_g : E → E} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg_sc : StrongConvexOn univ μ g)
    (hg_smooth : TauCeti.HasLipschitzGrad L g grad_g) (xStar x₀ : E) :
    g (scFistaX grad_g L μ x₀ 1) - g xStar +
        (L * scFistaR (μ / L) 1 / 2) * ‖scFistaZ grad_g L μ x₀ 1 - xStar‖ ^ 2 ≤
      scFistaLambda (μ / L) 1 * (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hL_ne : L ≠ 0 := hL.ne'
  set x₁ := scFistaX grad_g L μ x₀ 1
  have hx₁_def : x₁ = x₀ - (1 / L) • grad_g x₀ := scFistaX_one grad_g L μ x₀
  have hgrad : grad_g x₀ = L • (x₀ - x₁) := by
    rw [hx₁_def, show x₀ - (x₀ - (1 / L) • grad_g x₀) = (1 / L) • grad_g x₀ by abel,
      smul_smul, mul_one_div, div_self hL_ne, one_smul]
  have hupp := hg_smooth.apply_le_add_inner_add_div_norm_sq x₀ x₁
  have hlow := hg_sc.add_inner_add_half_le_of_hasFDerivAt (hg_smooth.hasFDerivAt x₀) xStar
  rw [norm_sub_rev xStar x₀] at hlow
  have hinner : ⟪grad_g x₀, x₁ - x₀⟫ - ⟪grad_g x₀, xStar - x₀⟫ =
      L * ⟪x₀ - x₁, x₁ - xStar⟫ := by
    rw [← inner_sub_right, show (x₁ - x₀) - (xStar - x₀) = x₁ - xStar by abel,
      hgrad, real_inner_smul_left]
  have hthree := norm_add_sq_real (x₀ - x₁) (x₁ - xStar)
  rw [show (x₀ - x₁) + (x₁ - xStar) = x₀ - xStar by abel] at hthree
  rw [norm_sub_rev x₁ x₀] at hupp
  have hL3 : (L / 2) * ‖x₀ - xStar‖ ^ 2 =
      (L / 2) * ‖x₀ - x₁‖ ^ 2 + L * ⟪x₀ - x₁, x₁ - xStar⟫ + (L / 2) * ‖x₁ - xStar‖ ^ 2 := by
    rw [hthree]
    ring
  rw [scFistaZ_one, scFistaR_one, scFistaLambda_one]
  change g x₁ - g xStar + (L * 1 / 2) * ‖x₁ - xStar‖ ^ 2 ≤
    (1 - μ / L) * (L / 2) * ‖x₀ - xStar‖ ^ 2
  have hcoeff1 : (1 - μ / L) * (L / 2) * ‖x₀ - xStar‖ ^ 2 =
      (L / 2) * ‖x₀ - xStar‖ ^ 2 - (μ / 2) * ‖x₀ - xStar‖ ^ 2 := by
    field_simp [hL_ne]
  have hcoeff2 : L * 1 / 2 * ‖x₁ - xStar‖ ^ 2 = (L / 2) * ‖x₁ - xStar‖ ^ 2 := by ring
  linarith

/-- One-step Lyapunov contraction for strongly convex FISTA (`k ≥ 1`):
`Φ_{k+1} ≤ (1 - α_k) * Φ_k`. -/
theorem scFista_lyapunov_succ_le {g : E → ℝ} {grad_g : E → E} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg_sc : StrongConvexOn univ μ g)
    (hg_smooth : TauCeti.HasLipschitzGrad L g grad_g) (xStar x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    g (scFistaX grad_g L μ x₀ (k + 1)) - g xStar +
        (L * scFistaR (μ / L) (k + 1) / 2) * ‖scFistaZ grad_g L μ x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - scFistaAlpha (μ / L) k) *
        (g (scFistaX grad_g L μ x₀ k) - g xStar +
          (L * scFistaR (μ / L) k / 2) * ‖scFistaZ grad_g L μ x₀ k - xStar‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hq0 : 0 ≤ μ / L := div_nonneg hμ.le hL.le
  have hq1 : μ / L ≤ 1 := (div_le_one hL).2 hμL
  set q := μ / L
  set α := scFistaAlpha q k
  set r := scFistaR q k
  set rNext := scFistaR q (k + 1)
  have hα_pos : 0 < α := scFistaAlpha_pos q k
  have hα_le : α ≤ 1 := (scFistaAlpha_mem_Icc hq0 hq1 k).2
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 hα_le
  have hr_pos : 0 < r := scFistaR_pos q k
  have hrNext_pos : 0 < rNext := scFistaR_pos q (k + 1)
  have hrNext_eq : rNext = α ^ 2 := scFistaR_succ q k
  have hsq_eq : α ^ 2 = (1 - α) * r + q * α := scFistaAlpha_sq_eq q hk
  set xk := scFistaX grad_g L μ x₀ k
  set yk := scFistaY grad_g L μ x₀ k
  set zk := scFistaZ grad_g L μ x₀ k
  set xNext := scFistaX grad_g L μ x₀ (k + 1)
  set zNext := scFistaZ grad_g L μ x₀ (k + 1)
  set pk := ((1 - α) * r / rNext) • zk + (q * α / rNext) • yk
  have hz_eq : zNext = pk - (1 / (L * α)) • grad_g yk :=
    scFistaZ_succ_eq_sub_grad grad_g hμ.le hL x₀ hk
  have hx_eq : xNext = (1 - α) • xk + α • zNext :=
    scFistaX_succ_eq_affine grad_g L μ x₀ k
  have hx_step : xNext = yk - (1 / L) • grad_g yk := scFistaX_succ grad_g L μ x₀ k
  have hgrad_step : grad_g yk = (L * α) • (pk - zNext) := by
    rw [hz_eq, show pk - (pk - (1 / (L * α)) • grad_g yk) = (1 / (L * α)) • grad_g yk by abel,
      smul_smul, mul_one_div, div_self (mul_pos hL hα_pos).ne', one_smul]
  have hgrad_x : grad_g yk = L • (yk - xNext) := by
    rw [hx_step, show yk - (yk - (1 / L) • grad_g yk) = (1 / L) • grad_g yk by abel,
      smul_smul, mul_one_div, div_self hL.ne', one_smul]
  have hstep_diff : xNext - yk = α • (zNext - pk) := by
    apply smul_right_injective E hL.ne'
    dsimp only
    rw [show L • (α • (zNext - pk)) = -((L * α) • (pk - zNext)) by module, ← hgrad_step,
      hgrad_x]
    module
  have hsmooth := hg_smooth.apply_le_add_inner_add_div_norm_sq yk xNext
  have hconv_x := hg_sc.add_inner_add_half_le_of_hasFDerivAt (hg_smooth.hasFDerivAt yk) xk
  have hconv_s := hg_sc.add_inner_add_half_le_of_hasFDerivAt (hg_smooth.hasFDerivAt yk) xStar
  have hconv_x0 : g yk + ⟪grad_g yk, xk - yk⟫ ≤ g xk := by
    nlinarith [mul_nonneg hμ.le (sq_nonneg ‖xk - yk‖)]
  have hcomb : g yk + ⟪grad_g yk, (1 - α) • xk + α • xStar - yk⟫ +
      α * (μ / 2) * ‖xStar - yk‖ ^ 2 ≤ (1 - α) * g xk + α * g xStar := by
    have h1 := mul_le_mul_of_nonneg_left hconv_x0 h1α
    have h2 := mul_le_mul_of_nonneg_left hconv_s hα_pos.le
    have hid : (1 - α) * ⟪grad_g yk, xk - yk⟫ + α * ⟪grad_g yk, xStar - yk⟫ =
        ⟪grad_g yk, (1 - α) • xk + α • xStar - yk⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      congr 1
      module
    linarith
  have hdiff_grad : ⟪grad_g yk, xNext - yk⟫ - ⟪grad_g yk, (1 - α) • xk + α • xStar - yk⟫ =
      (L * rNext) * ⟪pk - zNext, zNext - xStar⟫ := by
    rw [← inner_sub_right,
      show (xNext - yk) - ((1 - α) • xk + α • xStar - yk) = α • (zNext - xStar) by
        rw [hx_eq]; module,
      hgrad_step, real_inner_smul_left, real_inner_smul_right, hrNext_eq]
    ring
  have hnorm_step : (L / 2) * ‖xNext - yk‖ ^ 2 = (L * rNext / 2) * ‖pk - zNext‖ ^ 2 := by
    rw [hstep_diff, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow, hrNext_eq,
      norm_sub_rev zNext pk]
    ring
  have hthree := norm_add_sq_real (pk - zNext) (zNext - xStar)
  rw [show (pk - zNext) + (zNext - xStar) = pk - xStar by abel] at hthree
  have hL3 : (L * rNext / 2) * ‖pk - xStar‖ ^ 2 =
      (L * rNext / 2) * ‖pk - zNext‖ ^ 2 + (L * rNext) * ⟪pk - zNext, zNext - xStar⟫ +
        (L * rNext / 2) * ‖zNext - xStar‖ ^ 2 := by
    rw [hthree]
    ring
  have ha_nn : 0 ≤ (1 - α) * r / rNext := div_nonneg (mul_nonneg h1α hr_pos.le) hrNext_pos.le
  have hb_nn : 0 ≤ q * α / rNext := div_nonneg (mul_nonneg hq0 hα_pos.le) hrNext_pos.le
  have hab_sum : (1 - α) * r / rNext + q * α / rNext = 1 := by
    rw [← add_div, ← hsq_eq, ← hrNext_eq, div_self hrNext_pos.ne']
  have hpk_sq : ‖pk - xStar‖ ^ 2 ≤
      ((1 - α) * r / rNext) * ‖zk - xStar‖ ^ 2 + (q * α / rNext) * ‖yk - xStar‖ ^ 2 := by
    have hpk_eq : pk - xStar =
        ((1 - α) * r / rNext) • (zk - xStar) + (q * α / rNext) • (yk - xStar) := by
      calc pk - xStar
          = (((1 - α) * r / rNext) • zk + (q * α / rNext) • yk) -
              ((1 - α) * r / rNext + q * α / rNext) • xStar := by
            rw [hab_sum, one_smul]
        _ = ((1 - α) * r / rNext) • (zk - xStar) + (q * α / rNext) • (yk - xStar) := by module
    rw [hpk_eq]
    exact norm_affine_sq_le _ _ ha_nn hb_nn hab_sum (zk - xStar) (yk - xStar)
  have hpk_scaled : (L * rNext / 2) * ‖pk - xStar‖ ^ 2 ≤
      (1 - α) * ((L * r / 2) * ‖zk - xStar‖ ^ 2) + α * (μ / 2) * ‖xStar - yk‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hpk_sq (by positivity : 0 ≤ L * rNext / 2)
    have h1 : (L * rNext / 2) * (((1 - α) * r / rNext) * ‖zk - xStar‖ ^ 2) =
        (1 - α) * ((L * r / 2) * ‖zk - xStar‖ ^ 2) := by
      field_simp [hrNext_pos.ne']
    have h2 : (L * rNext / 2) * ((q * α / rNext) * ‖yk - xStar‖ ^ 2) =
        α * (μ / 2) * ‖xStar - yk‖ ^ 2 := by
      rw [norm_sub_rev yk xStar]
      dsimp only [q]
      field_simp [hrNext_pos.ne', hL.ne']
    nlinarith
  have hrhs_exp : (1 - α) * (g xk - g xStar + (L * r / 2) * ‖zk - xStar‖ ^ 2) =
      ((1 - α) * g xk + α * g xStar) - g xStar +
        (1 - α) * ((L * r / 2) * ‖zk - xStar‖ ^ 2) := by
    ring
  linarith

/-- **Chambolle–Pock strongly convex FISTA Lyapunov bound:** for `0 < μ ≤ L`, `μ`-strongly convex
and `L`-smooth `g`, any comparison point `xStar : E`, and every `k ≥ 1`,
`g (x_k) - g xStar + (L * r_k / 2) * ‖z_k - xStar‖ ^ 2 ≤ λ_k * (L / 2) * ‖x₀ - xStar‖ ^ 2`. -/
theorem scFista_lyapunov_le {g : E → ℝ} {grad_g : E → E} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg_sc : StrongConvexOn univ μ g)
    (hg_smooth : TauCeti.HasLipschitzGrad L g grad_g) (xStar x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    g (scFistaX grad_g L μ x₀ k) - g xStar +
        (L * scFistaR (μ / L) k / 2) * ‖scFistaZ grad_g L μ x₀ k - xStar‖ ^ 2 ≤
      scFistaLambda (μ / L) k * (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => exact scFista_lyapunov_one_le hμ hμL hg_sc hg_smooth xStar x₀
  | succ m ih =>
    have hL : 0 < L := hμ.trans_le hμL
    have hq0 : 0 ≤ μ / L := div_nonneg hμ.le hL.le
    have hq1 : μ / L ≤ 1 := (div_le_one hL).2 hμL
    have h1α : 0 ≤ 1 - scFistaAlpha (μ / L) (m + 1) :=
      sub_nonneg.2 (scFistaAlpha_mem_Icc hq0 hq1 (m + 1)).2
    have hstep := scFista_lyapunov_succ_le hμ hμL hg_sc hg_smooth xStar x₀ (Nat.succ_pos m)
    have hrec : g (scFistaX grad_g L μ x₀ (m + 2)) - g xStar +
          (L * scFistaR (μ / L) (m + 2) / 2) * ‖scFistaZ grad_g L μ x₀ (m + 2) - xStar‖ ^ 2 ≤
        (1 - scFistaAlpha (μ / L) (m + 1)) *
          (scFistaLambda (μ / L) (m + 1) * (L / 2) * ‖x₀ - xStar‖ ^ 2) :=
      hstep.trans (mul_le_mul_of_nonneg_left ih h1α)
    rwa [show (1 - scFistaAlpha (μ / L) (m + 1)) *
          (scFistaLambda (μ / L) (m + 1) * (L / 2) * ‖x₀ - xStar‖ ^ 2) =
        scFistaLambda (μ / L) (m + 2) * (L / 2) * ‖x₀ - xStar‖ ^ 2 by
      rw [scFistaLambda_succ_succ]; ring] at hrec

/-- **Chambolle–Pock strongly convex FISTA mixed linear/$O(1 / k^2)$ objective convergence:** for
`0 < μ ≤ L`, `μ`-strongly convex and `L`-smooth `g`, minimizer `xStar`, and every `k : ℕ`,
`g (x_k) - g xStar ≤ min ((1 + √(μ / L)) (1 - √(μ / L))^k) (4 / (k + 1)^2) * (L / 2) * Δ`,
where `Δ = ‖x₀ - xStar‖^2`. -/
theorem scFista_obj_sub_le {g : E → ℝ} {grad_g : E → E} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg_sc : StrongConvexOn univ μ g)
    (hg_smooth : TauCeti.HasLipschitzGrad L g grad_g) {xStar : E} (hxStar : IsMinOn g univ xStar)
    (x₀ : E) (k : ℕ) :
    g (scFistaX grad_g L μ x₀ k) - g xStar ≤
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) *
        (L / 2) * ‖x₀ - xStar‖ ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hq0 : 0 ≤ μ / L := div_nonneg hμ.le hL.le
  have hq1 : μ / L ≤ 1 := (div_le_one hL).2 hμL
  have hcoeff_nn : 0 ≤ (L / 2) * ‖x₀ - xStar‖ ^ 2 := by positivity
  have hmin : scFistaLambda (μ / L) k ≤
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) :=
    le_min (scFistaLambda_le_linear hq0 hq1 k) (scFistaLambda_le_sublinear hq0 hq1 k)
  cases k with
  | zero =>
    rw [scFistaX_zero]
    have h0 := hg_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar x₀
    have h1le : (1 : ℝ) ≤
        min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ 0) (4 / ((0 : ℝ) + 1) ^ 2) := by
      simp [Real.sqrt_nonneg]
    have hmul := mul_le_mul_of_nonneg_right h1le hcoeff_nn
    linarith
  | succ m =>
    have hlyap := scFista_lyapunov_le hμ hμL hg_sc hg_smooth xStar x₀ (Nat.succ_pos m)
    have hr_nn : 0 ≤ (L * scFistaR (μ / L) (m + 1) / 2) *
        ‖scFistaZ grad_g L μ x₀ (m + 1) - xStar‖ ^ 2 :=
      mul_nonneg (by have := (scFistaR_pos (μ / L) (m + 1)).le; positivity) (sq_nonneg _)
    have hdrop : g (scFistaX grad_g L μ x₀ (m + 1)) - g xStar ≤
        scFistaLambda (μ / L) (m + 1) * (L / 2) * ‖x₀ - xStar‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hmin hcoeff_nn
    linarith

/-- **Chambolle–Pock strongly convex FISTA mixed linear/$O(1 / k^2)$ distance convergence:** for
`0 < μ ≤ L`, `μ`-strongly convex and `L`-smooth `g`, minimizer `xStar`, and every `k : ℕ`,
`‖x_k - xStar‖^2 ≤ min ((1 + √(μ / L)) (1 - √(μ / L))^k) (4 / (k + 1)^2) * (L / μ) * Δ`,
where `Δ = ‖x₀ - xStar‖^2`. -/
theorem scFista_norm_sub_sq_le {g : E → ℝ} {grad_g : E → E} {L μ : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hg_sc : StrongConvexOn univ μ g)
    (hg_smooth : TauCeti.HasLipschitzGrad L g grad_g) {xStar : E} (hxStar : IsMinOn g univ xStar)
    (x₀ : E) (k : ℕ) :
    ‖scFistaX grad_g L μ x₀ k - xStar‖ ^ 2 ≤
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) *
        (L / μ) * ‖x₀ - xStar‖ ^ 2 := by
  have hqg := hg_sc.half_mul_norm_sub_sq_le_of_isMin hxStar (scFistaX grad_g L μ x₀ k)
  have hobj := scFista_obj_sub_le hμ hμL hg_sc hg_smooth hxStar x₀ k
  have hle : μ / 2 * ‖scFistaX grad_g L μ x₀ k - xStar‖ ^ 2 ≤
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) *
        (L / 2) * ‖x₀ - xStar‖ ^ 2 := hqg.trans hobj
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / μ)
  have hlhs : 2 / μ * (μ / 2 * ‖scFistaX grad_g L μ x₀ k - xStar‖ ^ 2) =
      ‖scFistaX grad_g L μ x₀ k - xStar‖ ^ 2 := by field_simp [hμ.ne']
  have hrhs : 2 / μ * (min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k)
        (4 / ((k : ℝ) + 1) ^ 2) * (L / 2) * ‖x₀ - xStar‖ ^ 2) =
      min ((1 + Real.sqrt (μ / L)) * (1 - Real.sqrt (μ / L)) ^ k) (4 / ((k : ℝ) + 1) ^ 2) *
        (L / μ) * ‖x₀ - xStar‖ ^ 2 := by field_simp [hμ.ne']
  linarith

end Convergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def finTwoQuad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 / 2 + 2 * (x 1) ^ 2

private noncomputable def finTwoQuadGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, 4 * x 1]

private lemma finTwoQuad_strongConvex : StrongConvexOn univ 1 finTwoQuad := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [finTwoQuad, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h0 : (a * x 0 + b * y 0) ^ 2 =
      a * x 0 ^ 2 + b * y 0 ^ 2 - a * b * (x 0 - y 0) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  have h1 : (a * x 1 + b * y 1) ^ 2 =
      a * x 1 ^ 2 + b * y 1 ^ 2 - a * b * (x 1 - y 1) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 1 - y 1))]

private lemma finTwoQuad_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 4 finTwoQuad finTwoQuadGrad := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 / 2)
        ((x 0) • p0) x := by
      have hp := ((p0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
      have hp' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 / 2)
          ((1 / 2 : ℝ) • ((2 • p0 x ^ (2 - 1)) • p0)) x := by
        convert hp using 1
        ext z
        simp [p0]
        ring
      refine hp'.congr_fderiv ?_
      ext v
      simp [p0, smul_eq_mul]
      ring
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 1) ^ 2)
        ((4 * x 1) • p1) x := by
      have hp := (p1.hasFDerivAt (x := x)).pow 2
      have hmul := hp.const_mul (2 : ℝ)
      refine hmul.congr_fderiv ?_
      ext v
      simp [p1, smul_eq_mul]
      ring
    refine (hd0.add hd1).congr_fderiv ?_
    ext v
    simp [finTwoQuadGrad, p0, p1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow]
    simp only [finTwoQuadGrad, EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs, Fin.sum_univ_two]
    change (x 0 - y 0) ^ 2 + (4 * x 1 - 4 * y 1) ^ 2 ≤
      4 ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

/-- **Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: the anisotropic quadratic
`g(x) = x₀^2 / 2 + 2 x₁^2` is `1`-strongly convex and `4`-smooth with unique minimizer `0`,
and strongly convex FISTA from `(1, 1)` exhibits strict objective and distance decay together with
the full Chambolle–Pock mixed linear/sublinear bounds for all `k : ℕ`. -/
theorem scFista_finTwo_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      StrongConvexOn univ 1 g ∧ TauCeti.HasLipschitzGrad 4 g grad_g ∧
        IsMinOn g univ 0 ∧ x₀ ≠ 0 ∧
        g (scFistaX grad_g 4 1 x₀ 2) < g (scFistaX grad_g 4 1 x₀ 1) ∧
        g (scFistaX grad_g 4 1 x₀ 1) < g (scFistaX grad_g 4 1 x₀ 0) ∧
        ‖scFistaX grad_g 4 1 x₀ 2 - 0‖ < ‖scFistaX grad_g 4 1 x₀ 1 - 0‖ ∧
        ‖scFistaX grad_g 4 1 x₀ 1 - 0‖ < ‖scFistaX grad_g 4 1 x₀ 0 - 0‖ ∧
        (∀ k : ℕ,
          g (scFistaX grad_g 4 1 x₀ k) - g 0 ≤
            min ((1 + Real.sqrt (1 / 4)) * (1 - Real.sqrt (1 / 4)) ^ k)
              (4 / ((k : ℝ) + 1) ^ 2) * (4 / 2) * ‖x₀ - 0‖ ^ 2) ∧
        (∀ k : ℕ,
          ‖scFistaX grad_g 4 1 x₀ k - 0‖ ^ 2 ≤
            min ((1 + Real.sqrt (1 / 4)) * (1 - Real.sqrt (1 / 4)) ^ k)
              (4 / ((k : ℝ) + 1) ^ 2) * (4 / 1) * ‖x₀ - 0‖ ^ 2) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmin : IsMinOn finTwoQuad univ 0 := isMinOn_iff.2 fun y _ ↦ by
    simp only [finTwoQuad, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero, add_zero]
    positivity
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x₀] at hc
  have hx1 : scFistaX finTwoQuadGrad 4 1 x₀ 1 = WithLp.toLp 2 ![3 / 4, 0] := by
    rw [scFistaX_one]
    ext i
    fin_cases i
    · simp [x₀, finTwoQuadGrad]; norm_num
    · simp [x₀, finTwoQuadGrad]
  have hx2 : scFistaX finTwoQuadGrad 4 1 x₀ 2 = WithLp.toLp 2 ![9 / 16, 0] := by
    rw [scFistaX_succ, scFistaY_one, hx1]
    ext i
    fin_cases i
    · simp [finTwoQuadGrad]; norm_num
    · simp [finTwoQuadGrad]
  have hg21 : finTwoQuad (scFistaX finTwoQuadGrad 4 1 x₀ 2) <
      finTwoQuad (scFistaX finTwoQuadGrad 4 1 x₀ 1) := by
    rw [hx1, hx2]
    simp [finTwoQuad]
    norm_num
  have hg10 : finTwoQuad (scFistaX finTwoQuadGrad 4 1 x₀ 1) <
      finTwoQuad (scFistaX finTwoQuadGrad 4 1 x₀ 0) := by
    rw [scFistaX_zero, hx1]
    simp [finTwoQuad, x₀]
    norm_num
  have hd21 : ‖scFistaX finTwoQuadGrad 4 1 x₀ 2 - 0‖ <
      ‖scFistaX finTwoQuadGrad 4 1 x₀ 1 - 0‖ := by
    rw [hx1, hx2, sub_zero, sub_zero]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hd10 : ‖scFistaX finTwoQuadGrad 4 1 x₀ 1 - 0‖ <
      ‖scFistaX finTwoQuadGrad 4 1 x₀ 0 - 0‖ := by
    rw [scFistaX_zero, hx1, sub_zero, sub_zero]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, x₀]
    norm_num
  exact ⟨finTwoQuad, finTwoQuadGrad, x₀, finTwoQuad_strongConvex, finTwoQuad_hasLipschitzGrad,
    hmin, hx₀_ne, hg21, hg10, hd21, hd10,
    fun k ↦ scFista_obj_sub_le zero_lt_one (by norm_num) finTwoQuad_strongConvex
      finTwoQuad_hasLipschitzGrad hmin x₀ k,
    fun k ↦ scFista_norm_sub_sq_le zero_lt_one (by norm_num) finTwoQuad_strongConvex
      finTwoQuad_hasLipschitzGrad hmin x₀ k⟩

private noncomputable def hyperbolaObj (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) - 1

private noncomputable def hyperbolaGrad (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

private noncomputable def liftFinTwo (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, x]

private lemma norm_liftFinTwo (x : ℝ) : ‖liftFinTwo x‖ = Real.sqrt (1 + x ^ 2) := by
  have hsq : ‖liftFinTwo x‖ ^ 2 = 1 + x ^ 2 := by
    simp [liftFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma hyperbolaObj_convexOn : ConvexOn ℝ univ hyperbolaObj := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : liftFinTwo (a * x + b * y) = a • liftFinTwo x + b • liftFinTwo y := by
    ext i
    fin_cases i <;> simp [liftFinTwo, hab]
  have htri : ‖liftFinTwo (a * x + b * y)‖ ≤ a * ‖liftFinTwo x‖ + b * ‖liftFinTwo y‖ := by
    rw [hlin]
    calc ‖a • liftFinTwo x + b • liftFinTwo y‖
        ≤ ‖a • liftFinTwo x‖ + ‖b • liftFinTwo y‖ := norm_add_le _ _
      _ = a * ‖liftFinTwo x‖ + b * ‖liftFinTwo y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [norm_liftFinTwo, norm_liftFinTwo, norm_liftFinTwo] at htri
  simp only [hyperbolaObj, smul_eq_mul]
  linarith

private lemma hyperbolaObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 hyperbolaObj hyperbolaGrad := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x :=
      HasDerivAt.congr_deriv (((hasDerivAt_id x).pow 2).const_add (1 : ℝ)) (by simp)
    have hd : HasDerivAt hyperbolaObj (hyperbolaGrad x) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2) - 1)
          (2 * x / (2 * Real.sqrt (1 + x ^ 2))) x := (hd1.sqrt hpos).sub_const (1 : ℝ)
      exact HasDerivAt.congr_deriv hsq (by
        dsimp only [hyperbolaGrad]
        rw [mul_div_mul_left _ _ two_ne_zero])
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [smul_eq_mul]
  · have hproj (t : ℝ) : TauCeti.projClosedBall 0 1 (liftFinTwo t) =
        (1 / Real.sqrt (1 + t ^ 2)) • liftFinTwo t := by
      have hnorm : 1 ≤ ‖liftFinTwo t‖ := by
        rw [norm_liftFinTwo]
        exact Real.one_le_sqrt.2 (by linarith [sq_nonneg t])
      by_cases hlt : 1 < ‖liftFinTwo t‖
      · rw [TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hlt), zero_add, sub_zero,
          norm_liftFinTwo]
      · have heq : ‖liftFinTwo t‖ = 1 := le_antisymm (not_lt.1 hlt) hnorm
        rw [TauCeti.projClosedBall_of_norm_sub_le (by simpa using heq.le)]
        rw [norm_liftFinTwo] at heq
        simp [heq]
    have hcoord : |hyperbolaGrad x - hyperbolaGrad y| ≤
        ‖TauCeti.projClosedBall 0 1 (liftFinTwo x) -
          TauCeti.projClosedBall 0 1 (liftFinTwo y)‖ := by
      rw [hproj x, hproj y]
      have hval : ((1 / Real.sqrt (1 + x ^ 2)) • liftFinTwo x -
            (1 / Real.sqrt (1 + y ^ 2)) • liftFinTwo y) (1 : Fin 2) =
          hyperbolaGrad x - hyperbolaGrad y := by
        simp [liftFinTwo, hyperbolaGrad, div_eq_inv_mul, mul_comm]
      rw [← Real.norm_eq_abs, ← hval]
      exact PiLp.norm_apply_le _ (1 : Fin 2)
    have hlip := TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : EuclideanSpace ℝ (Fin 2))
      zero_le_one (liftFinTwo x) (liftFinTwo y)
    have hdiff : ‖liftFinTwo x - liftFinTwo y‖ = |x - y| := by
      have hsq : ‖liftFinTwo x - liftFinTwo y‖ ^ 2 = |x - y| ^ 2 := by
        simp [liftFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hn := Real.sqrt_sq (norm_nonneg (liftFinTwo x - liftFinTwo y))
      rw [hsq, Real.sqrt_sq (abs_nonneg _)] at hn
      exact hn.symm
    simpa [Real.norm_eq_abs, one_mul, hdiff] using hcoord.trans hlip

private lemma hyperbolaGrad_abs_le_one (x : ℝ) : |hyperbolaGrad x| ≤ 1 := by
  dsimp only [hyperbolaGrad]
  rw [abs_div, div_le_one (abs_pos.2 (Real.sqrt_ne_zero'.2 (by positivity : 0 < 1 + x ^ 2))),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma hyperbola_scFistaX_drift_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (x₀ : ℝ) :
    ∀ k : ℕ, |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k| ≤
        (k : ℝ) + 1 ∧
      |scFistaX hyperbolaGrad 1 μ x₀ k - x₀| ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  intro k
  induction k with
  | zero =>
    have h1 : |scFistaX hyperbolaGrad 1 μ x₀ 1 - scFistaX hyperbolaGrad 1 μ x₀ 0| ≤ 1 := by
      rw [scFistaX_one, scFistaX_zero]
      simpa [sub_sub_cancel_left, abs_neg] using hyperbolaGrad_abs_le_one x₀
    refine ⟨by simpa using h1, by simp⟩
  | succ k ih =>
    have hβ := scFistaBeta_mem_Icc hμ0 hμ1 (k + 1)
    have hy : scFistaY hyperbolaGrad 1 μ x₀ (k + 1) =
        scFistaX hyperbolaGrad 1 μ x₀ (k + 1) +
          scFistaBeta (μ / 1) (k + 1) •
            (scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k) := by
      simpa using scFistaY_eq_add_scFistaBeta_sub hyperbolaGrad hμ0 zero_lt_one x₀ (k + 1)
    have hstep : scFistaX hyperbolaGrad 1 μ x₀ (k + 2) - scFistaX hyperbolaGrad 1 μ x₀ (k + 1) =
        scFistaBeta (μ / 1) (k + 1) *
          (scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k) -
          hyperbolaGrad (scFistaY hyperbolaGrad 1 μ x₀ (k + 1)) := by
      rw [scFistaX_succ, hy]
      simp only [one_div, inv_one, smul_eq_mul]
      ring
    have hβ' : scFistaBeta (μ / 1) (k + 1) ∈ Set.Icc 0 1 := by simpa using hβ
    have hdrift1 : |scFistaX hyperbolaGrad 1 μ x₀ (k + 2) -
        scFistaX hyperbolaGrad 1 μ x₀ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [hstep]
      have htri : |scFistaBeta (μ / 1) (k + 1) *
            (scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k) -
            hyperbolaGrad (scFistaY hyperbolaGrad 1 μ x₀ (k + 1))| ≤
          |scFistaBeta (μ / 1) (k + 1)| *
            |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k| +
            |hyperbolaGrad (scFistaY hyperbolaGrad 1 μ x₀ (k + 1))| := by
        rw [← abs_mul]
        exact abs_sub _ _
      have hm : |scFistaBeta (μ / 1) (k + 1)| *
          |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k| ≤
          1 * ((k : ℝ) + 1) := by
        rw [abs_of_nonneg hβ'.1]
        exact mul_le_mul hβ'.2 ih.1 (abs_nonneg _) zero_le_one
      have hg := hyperbolaGrad_abs_le_one (scFistaY hyperbolaGrad 1 μ x₀ (k + 1))
      push_cast
      linarith
    have hdrift2 : |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - x₀| ≤
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) / 2 := by
      have htri : |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - x₀| ≤
          |scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k| +
            |scFistaX hyperbolaGrad 1 μ x₀ k - x₀| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le (scFistaX hyperbolaGrad 1 μ x₀ (k + 1) - scFistaX hyperbolaGrad 1 μ x₀ k)
            (scFistaX hyperbolaGrad 1 μ x₀ k - x₀)
      push_cast
      linarith [ih.1, ih.2]
    exact ⟨hdrift1, hdrift2⟩

/-- **Smoothness sharpness witness on `ℝ`**: the function `g(x) = √(1 + x^2) - 1` is globally
convex and `1`-smooth with unique global minimizer `0`, fails `μ`-strong convexity for every
`μ > 0`, and refutes any global uniform linear decay rate in either squared distance or objective
suboptimality for `scFistaX` at every `μ ∈ [0, 1]` (in particular at `μ = 0`). -/
theorem scFista_not_linear_without_strongConvexity :
    ∃ (g grad_g : ℝ → ℝ),
      ConvexOn ℝ univ g ∧ TauCeti.HasLipschitzGrad 1 g grad_g ∧
        IsMinOn g univ 0 ∧ (∀ x : ℝ, x ≠ 0 → g 0 < g x) ∧
        (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ g) ∧
        (∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ C > 0, ∀ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∃ (k : ℕ) (x₀ : ℝ), x₀ ≠ 0 ∧
            C * ρ ^ k * ‖x₀ - 0‖ ^ 2 < ‖scFistaX grad_g 1 μ x₀ k - 0‖ ^ 2 ∧
            C * ρ ^ k * (g x₀ - g 0) < g (scFistaX grad_g 1 μ x₀ k) - g 0) := by
  have hg0 : hyperbolaObj 0 = 0 := by simp [hyperbolaObj]
  have hmin : IsMinOn hyperbolaObj univ 0 := isMinOn_iff.2 fun y _ ↦ by
    rw [hg0]
    dsimp only [hyperbolaObj]
    linarith [Real.one_le_sqrt.2 (by linarith [sq_nonneg y] : 1 ≤ 1 + y ^ 2)]
  have huniq : ∀ x : ℝ, x ≠ 0 → hyperbolaObj 0 < hyperbolaObj x := by
    intro x hx
    rw [hg0]
    dsimp only [hyperbolaObj]
    have hlt : 1 < 1 + x ^ 2 := by linarith [sq_pos_of_ne_zero hx]
    linarith [Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < 1 + x ^ 2)]
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ hyperbolaObj := by
    intro μ hμ hsc
    set x := 2 / μ + 2
    have hx_pos : 0 < x := by positivity
    have hqg := hsc.half_mul_norm_sub_sq_le_of_isMin hmin x
    rw [hg0, sub_zero, Real.norm_eq_abs, sq_abs] at hqg
    have hlin : hyperbolaObj x ≤ x := by
      dsimp only [hyperbolaObj]
      have hsq : Real.sqrt (1 + x ^ 2) ≤ 1 + x :=
        Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith
    have hquad : x < μ / 2 * x ^ 2 := by
      have hx2 : 2 / μ < x := by linarith
      have hmul : 1 < μ / 2 * x := by
        have h1 : μ / 2 * (2 / μ) = 1 := by field_simp [hμ.ne']
        nlinarith
      nlinarith
    linarith
  refine ⟨hyperbolaObj, hyperbolaGrad, hyperbolaObj_convexOn, hyperbolaObj_hasLipschitzGrad,
    hmin, huniq, hnot_sc, fun μ hμ C hC ρ hρ ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1 hρ.2
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨k, hk⟩ := hlim (1 / (4 * C)) (by positivity)
  have hpow : C * ρ ^ k < 1 / 4 := by
    have hlt := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ.1 k)] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hC
    have hid : C * (1 / (4 * C)) = 1 / 4 := by field_simp [hC.ne']
    linarith
  let x₀ : ℝ := (k : ℝ) * ((k : ℝ) + 1) + 4
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_ne : x₀ ≠ 0 := hx₀_pos.ne'
  have hdrift := (hyperbola_scFistaX_drift_le hμ.1 hμ.2 x₀ k).2
  have hxk_ge : x₀ / 2 + 2 ≤ scFistaX hyperbolaGrad 1 μ x₀ k := by
    have hsub := (abs_le.1 hdrift).1
    dsimp only [x₀] at hsub ⊢
    linarith
  have hdist : C * ρ ^ k * ‖x₀ - 0‖ ^ 2 < ‖scFistaX hyperbolaGrad 1 μ x₀ k - 0‖ ^ 2 := by
    rw [sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have h1 : (1 / 4 : ℝ) * x₀ ^ 2 ≤ scFistaX hyperbolaGrad 1 μ x₀ k ^ 2 := by nlinarith
    have h2 : C * ρ ^ k * x₀ ^ 2 < (1 / 4 : ℝ) * x₀ ^ 2 :=
      mul_lt_mul_of_pos_right hpow (sq_pos_of_pos hx₀_pos)
    linarith
  have hobj : C * ρ ^ k * (hyperbolaObj x₀ - hyperbolaObj 0) <
      hyperbolaObj (scFistaX hyperbolaGrad 1 μ x₀ k) - hyperbolaObj 0 := by
    rw [hg0, sub_zero, sub_zero]
    have hxk_pos : 0 ≤ scFistaX hyperbolaGrad 1 μ x₀ k := by linarith
    have hlower : x₀ / 2 + 1 ≤ hyperbolaObj (scFistaX hyperbolaGrad 1 μ x₀ k) := by
      dsimp only [hyperbolaObj]
      have hsq : scFistaX hyperbolaGrad 1 μ x₀ k ≤
          Real.sqrt (1 + scFistaX hyperbolaGrad 1 μ x₀ k ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have hupper : hyperbolaObj x₀ ≤ x₀ := by
      dsimp only [hyperbolaObj]
      have hsq : Real.sqrt (1 + x₀ ^ 2) ≤ 1 + x₀ :=
        Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      linarith
    have h1 : C * ρ ^ k * hyperbolaObj x₀ ≤ C * ρ ^ k * x₀ :=
      mul_le_mul_of_nonneg_left hupper (mul_nonneg hC.le (pow_nonneg hρ.1 k))
    have h2 : C * ρ ^ k * x₀ < (1 / 4 : ℝ) * x₀ := mul_lt_mul_of_pos_right hpow hx₀_pos
    linarith
  exact ⟨k, x₀, hx₀_ne, hdist, hobj⟩

end Witnesses

end Optimization

end
