module

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Gegenbauer-Stabilized Explicit Runge–Kutta Methods (RKG2)

Algebraic, stability, and order-of-accuracy theory for the second-order explicit
Runge–Kutta–Gegenbauer (RKG2) family (O'Sullivan 2019; Skaras–Saxton–Meyer–Aslam 2021) using
shifted ultraspherical polynomials $C_s^{(3/2)}(1 + w_1 z)$ of index `3 / 2`.

## Main declarations

* `NumericalAnalysis.rkg2W1`, `NumericalAnalysis.rkg2B`, `NumericalAnalysis.rkg2A`,
  `NumericalAnalysis.rkg2Mu`, `NumericalAnalysis.rkg2MuTilde`, `NumericalAnalysis.rkg2Nu`,
  `NumericalAnalysis.rkg2GammaTilde`, `NumericalAnalysis.rkg2Node`:
  RKG2 parameters, boundary conventions (`b₀ = b₁ = b₂ = 1 / 15`), and stage abscissas.
* `NumericalAnalysis.rkg2StabilityLimit`, `NumericalAnalysis.rkg2StabilityPoly`,
  `NumericalAnalysis.rkg2StagePoly`:
  RKG2 stability interval bound `ℓ_s = (s + 4)(s - 1) / 3` and stability polynomials
  `R_j(z) = a_j + b_j C_j^{(3/2)}(1 + w_1 z)`.
* `NumericalAnalysis.rkg2StabilityPoly_zero`,
  `NumericalAnalysis.hasDerivAt_rkg2StabilityPoly_zero`,
  `NumericalAnalysis.hasDerivAt_deriv_rkg2StabilityPoly_zero`,
  `NumericalAnalysis.abs_rkg2StabilityPoly_le_one`:
  second-order polynomial consistency `R_s(0) = R_s'(0) = R_s''(0) = 1` and stability
  contraction `|R_s(z)| ≤ 1` for `z ∈ [-ℓ_s, 0]` (`s ≥ 2`).
* `NumericalAnalysis.rkg2Stages`, `NumericalAnalysis.rkg2Step`,
  `NumericalAnalysis.rkg2Stages_linear_eq`, `NumericalAnalysis.rkg2Tableau`,
  `NumericalAnalysis.rkg2Tableau_isExplicit`, `NumericalAnalysis.rkg2Tableau_isNodeConsistent`,
  `NumericalAnalysis.rkg2Tableau_isOrderTwo`, `NumericalAnalysis.rkg2Tableau_isOrder_two`,
  `NumericalAnalysis.rkg2Tableau_explicitStepNonauto_eq_rkg2Step`:
  three-term RKG2 stage recursion, equivalence with the stability polynomial on linear ODEs,
  canonical explicit `ButcherTableau s` realization, and proof of classical order 2 (`IsOrder 2`).
* `NumericalAnalysis.rkg2StabilityLimit_two`,
  `NumericalAnalysis.rkg2_stiff_step_contraction_witness`:
  concrete `s = 2` and `s = 4` stiffness stability witnesses.

## References

* Zheng Tan, Weizhen Wang, Andrea L. Bertozzi, Ernest K. Ryu, *STORK: Faster Diffusion And Flow
  Matching Sampling By Resolving Both Stiffness And Structure-Dependence*, arXiv:2505.24210
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

open Polynomial

/-! ### RKG2 Parameters and Stability Polynomials -/

/-- Step-scaling parameter `w₁(s) = 6 / ((s + 4)(s - 1))` of the `s`-stage RKG2 method. -/
noncomputable def rkg2W1 (s : ℕ) : ℝ :=
  6 / (((s : ℝ) + 4) * ((s : ℝ) - 1))

/-- Definitional unfolding of `NumericalAnalysis.rkg2W1`. -/
lemma rkg2W1_def (s : ℕ) : rkg2W1 s = 6 / (((s : ℝ) + 4) * ((s : ℝ) - 1)) := by rfl

/-- Positivity of `rkg2W1 s` for every `s ≥ 2`. -/
theorem rkg2W1_pos {s : ℕ} (hs : 2 ≤ s) : 0 < rkg2W1 s := by
  rw [rkg2W1_def]
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hs4 : (0 : ℝ) < (s : ℝ) + 4 := by positivity
  positivity

/-- Gegenbauer polynomial scale factor `b_j` of the RKG2 method, using the standard
boundary convention `b₀ = b₁ = b₂ = 1 / 15` and `4(j - 1)(j + 4) / (3j(j + 1)(j + 2)(j + 3))`
for `j ≥ 2`. -/
noncomputable def rkg2B (j : ℕ) : ℝ :=
  if j < 2 then 1 / 15
  else 4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
    (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3))

/-- Definitional unfolding of `NumericalAnalysis.rkg2B`. -/
lemma rkg2B_def (j : ℕ) :
    rkg2B j = if j < 2 then 1 / 15
      else 4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
        (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by rfl

/-- Boundary value `b₀ = 1 / 15` of `NumericalAnalysis.rkg2B`. -/
@[simp, grind =]
theorem rkg2B_zero : rkg2B 0 = 1 / 15 := by simp [rkg2B_def]

/-- Boundary value `b₁ = 1 / 15` of `NumericalAnalysis.rkg2B`. -/
@[simp, grind =]
theorem rkg2B_one : rkg2B 1 = 1 / 15 := by simp [rkg2B_def]

/-- Stage-2 value `b₂ = 1 / 15` of `NumericalAnalysis.rkg2B`. -/
@[simp, grind =]
theorem rkg2B_two : rkg2B 2 = 1 / 15 := by
  rw [rkg2B_def]
  norm_num

/-- Formula for `rkg2B j` when `2 ≤ j`. -/
theorem rkg2B_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    rkg2B j = 4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
      (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
  rw [rkg2B_def, ite_eq_right (by omega)]

/-- Strict positivity of `rkg2B j` for all `j : ℕ`. -/
theorem rkg2B_pos (j : ℕ) : 0 < rkg2B j := by
  rw [rkg2B_def]
  split_ifs with hj
  · norm_num
  · have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hj
    have hnum : 0 < 4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) := by nlinarith
    have hden : 0 < 3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) := by positivity
    exact div_pos hnum hden

/-- Nonvanishing of `rkg2B j` for all `j : ℕ`. -/
theorem rkg2B_ne_zero (j : ℕ) : rkg2B j ≠ 0 := ne_of_gt (rkg2B_pos j)

/-- Constant offset `a_j = 1 - ((j + 1)(j + 2) / 2) * b_j` of the RKG2 polynomial. -/
noncomputable def rkg2A (j : ℕ) : ℝ :=
  1 - (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2) * rkg2B j

/-- Definitional unfolding of `NumericalAnalysis.rkg2A`. -/
lemma rkg2A_def (j : ℕ) :
    rkg2A j = 1 - (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2) * rkg2B j := by rfl

/-- Boundary value `a₀ = 14 / 15` of `NumericalAnalysis.rkg2A`. -/
@[simp, grind =]
theorem rkg2A_zero : rkg2A 0 = 14 / 15 := by rw [rkg2A_def, rkg2B_zero]; norm_num

/-- Boundary value `a₁ = 4 / 5` of `NumericalAnalysis.rkg2A`. -/
@[simp, grind =]
theorem rkg2A_one : rkg2A 1 = 4 / 5 := by rw [rkg2A_def, rkg2B_one]; norm_num

/-- Stage-2 value `a₂ = 3 / 5` of `NumericalAnalysis.rkg2A`. -/
@[simp, grind =]
theorem rkg2A_two : rkg2A 2 = 3 / 5 := by rw [rkg2A_def, rkg2B_two]; norm_num

/-- Three-term primary recurrence coefficient `μ_j`, equal to `1 / 5` at `j = 1` and
`((2j + 1) / j) * (b_j / b_{j - 1})` for `j ≥ 2`. -/
noncomputable def rkg2Mu (j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1 / 5
  else (2 * (j : ℝ) + 1) / (j : ℝ) * (rkg2B j / rkg2B (j - 1))

/-- Definitional unfolding of `NumericalAnalysis.rkg2Mu`. -/
lemma rkg2Mu_def (j : ℕ) :
    rkg2Mu j = if j = 0 then 0 else if j = 1 then 1 / 5
      else (2 * (j : ℝ) + 1) / (j : ℝ) * (rkg2B j / rkg2B (j - 1)) := by rfl

/-- Stage-0 primary coefficient `μ₀ = 0`. -/
@[simp, grind =]
theorem rkg2Mu_zero : rkg2Mu 0 = 0 := by simp [rkg2Mu_def]

/-- Stage-1 primary coefficient `μ₁ = 1 / 5`. -/
@[simp, grind =]
theorem rkg2Mu_one : rkg2Mu 1 = 1 / 5 := by simp [rkg2Mu_def]

/-- Formula for `rkg2Mu j` when `2 ≤ j`. -/
theorem rkg2Mu_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    rkg2Mu j = (2 * (j : ℝ) + 1) / (j : ℝ) * (rkg2B j / rkg2B (j - 1)) := by
  rw [rkg2Mu_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Scaled forcing coefficient `μ̃_j = μ_j * w₁(s)` of the `s`-stage RKG2 method. -/
noncomputable def rkg2MuTilde (s j : ℕ) : ℝ :=
  rkg2Mu j * rkg2W1 s

/-- Definitional unfolding of `NumericalAnalysis.rkg2MuTilde`. -/
lemma rkg2MuTilde_def (s j : ℕ) : rkg2MuTilde s j = rkg2Mu j * rkg2W1 s := by rfl

/-- Stage-0 scaled forcing coefficient `μ̃₀(s) = 0`. -/
@[simp, grind =]
theorem rkg2MuTilde_zero (s : ℕ) : rkg2MuTilde s 0 = 0 := by simp [rkg2MuTilde_def]

/-- Stage-1 scaled forcing coefficient `μ̃₁(s) = (1 / 5) * w₁(s)`. -/
@[simp, grind =]
theorem rkg2MuTilde_one (s : ℕ) : rkg2MuTilde s 1 = 1 / 5 * rkg2W1 s := by
  simp [rkg2MuTilde_def]

/-- Three-term secondary recurrence coefficient `ν_j = -((j + 1) / j) * (b_j / b_{j - 2})`
for `j ≥ 2` (and `0` for `j < 2`). -/
noncomputable def rkg2Nu (j : ℕ) : ℝ :=
  if j < 2 then 0 else -(((j : ℝ) + 1) / (j : ℝ)) * (rkg2B j / rkg2B (j - 2))

/-- Definitional unfolding of `NumericalAnalysis.rkg2Nu`. -/
lemma rkg2Nu_def (j : ℕ) :
    rkg2Nu j = if j < 2 then 0
      else -(((j : ℝ) + 1) / (j : ℝ)) * (rkg2B j / rkg2B (j - 2)) := by rfl

/-- Formula for `rkg2Nu j` when `2 ≤ j`. -/
theorem rkg2Nu_of_two_le {j : ℕ} (hj : 2 ≤ j) :
    rkg2Nu j = -(((j : ℝ) + 1) / (j : ℝ)) * (rkg2B j / rkg2B (j - 2)) := by
  rw [rkg2Nu_def, ite_eq_right (by omega)]

/-- Base-stage forcing coefficient `γ̃_j = -μ̃_j * a_{j - 1}` of the `s`-stage RKG2 method. -/
noncomputable def rkg2GammaTilde (s j : ℕ) : ℝ :=
  -(rkg2MuTilde s j) * rkg2A (j - 1)

/-- Definitional unfolding of `NumericalAnalysis.rkg2GammaTilde`. -/
lemma rkg2GammaTilde_def (s j : ℕ) :
    rkg2GammaTilde s j = -(rkg2MuTilde s j) * rkg2A (j - 1) := by rfl

/-- Stage abscissa `c_j` of the `s`-stage RKG2 method: `c₀ = 0`, `c₁ = μ̃₁(s)`, and
`c_j = (j - 1)(j + 4) / ((s - 1)(s + 4))` for `j ≥ 2`. -/
noncomputable def rkg2Node (s j : ℕ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then rkg2MuTilde s 1
  else (((j : ℝ) - 1) * ((j : ℝ) + 4)) / (((s : ℝ) - 1) * ((s : ℝ) + 4))

/-- Definitional unfolding of `NumericalAnalysis.rkg2Node`. -/
lemma rkg2Node_def (s j : ℕ) :
    rkg2Node s j = if j = 0 then 0 else if j = 1 then rkg2MuTilde s 1
      else (((j : ℝ) - 1) * ((j : ℝ) + 4)) / (((s : ℝ) - 1) * ((s : ℝ) + 4)) := by rfl

/-- Stage-0 abscissa `c₀(s) = 0`. -/
@[simp, grind =]
theorem rkg2Node_zero (s : ℕ) : rkg2Node s 0 = 0 := by simp [rkg2Node_def]

/-- Stage-1 abscissa `c₁(s) = μ̃₁(s)`. -/
@[simp, grind =]
theorem rkg2Node_one (s : ℕ) : rkg2Node s 1 = rkg2MuTilde s 1 := by simp [rkg2Node_def]

/-- Closed form of `rkg2Node s j` for `2 ≤ j`. -/
theorem rkg2Node_of_two_le (s : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    rkg2Node s j = (((j : ℝ) - 1) * ((j : ℝ) + 4)) / (((s : ℝ) - 1) * ((s : ℝ) + 4)) := by
  rw [rkg2Node_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Final stage abscissa normalization: `c_s = 1` for every `s ≥ 2`. -/
@[simp, grind =]
theorem rkg2Node_self {s : ℕ} (hs : 2 ≤ s) : rkg2Node s s = 1 := by
  rw [rkg2Node_of_two_le s hs]
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hs4 : ((s : ℝ) + 4) ≠ 0 := by positivity
  exact div_self (mul_ne_zero hs1 hs4)

/-- Negative real stability-interval length `ℓ_s = (s + 4)(s - 1) / 3 = 2 / w₁(s)`. -/
noncomputable def rkg2StabilityLimit (s : ℕ) : ℝ :=
  ((s : ℝ) + 4) * ((s : ℝ) - 1) / 3

/-- Definitional unfolding of `NumericalAnalysis.rkg2StabilityLimit`. -/
lemma rkg2StabilityLimit_def (s : ℕ) :
    rkg2StabilityLimit s = ((s : ℝ) + 4) * ((s : ℝ) - 1) / 3 := by rfl

/-- Relation `ℓ_s = 2 / w₁(s)` for every `s ≥ 2`. -/
theorem rkg2StabilityLimit_eq_two_div_w1 {s : ℕ} (hs : 2 ≤ s) :
    rkg2StabilityLimit s = 2 / rkg2W1 s := by
  rw [rkg2StabilityLimit_def, rkg2W1_def]
  have hs1 : ((s : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hs4 : ((s : ℝ) + 4) ≠ 0 := by positivity
  field_simp [hs1, hs4]
  ring

/-- Positivity of the RKG2 stability limit `ℓ_s` for every `s ≥ 2`. -/
theorem rkg2StabilityLimit_pos {s : ℕ} (hs : 2 ≤ s) : 0 < rkg2StabilityLimit s := by
  rw [rkg2StabilityLimit_eq_two_div_w1 hs]
  exact div_pos two_pos (rkg2W1_pos hs)

/-- Stage-`j` polynomial `R_j(z) = a_j + b_j * C_j^{(3/2)}(1 + w₁(s) * z)` of the `s`-stage RKG2
family. -/
noncomputable def rkg2StagePoly (s j : ℕ) (z : ℝ) : ℝ :=
  rkg2A j + rkg2B j * (gegenbauerPoly ℝ (3 / 2) j).eval (1 + rkg2W1 s * z)

/-- Definitional unfolding of `NumericalAnalysis.rkg2StagePoly`. -/
lemma rkg2StagePoly_def (s j : ℕ) (z : ℝ) :
    rkg2StagePoly s j z =
      rkg2A j + rkg2B j * (gegenbauerPoly ℝ (3 / 2) j).eval (1 + rkg2W1 s * z) := by rfl

/-- Stability polynomial `R_s(z) = a_s + b_s * C_s^{(3/2)}(1 + w₁(s) * z)` of the `s`-stage RKG2
method. -/
noncomputable def rkg2StabilityPoly (s : ℕ) (z : ℝ) : ℝ :=
  rkg2StagePoly s s z

/-- Definitional unfolding of `NumericalAnalysis.rkg2StabilityPoly`. -/
lemma rkg2StabilityPoly_def (s : ℕ) (z : ℝ) :
    rkg2StabilityPoly s z = rkg2StagePoly s s z := by rfl

/-! ### Polynomial Consistency and Stability Interval -/

private lemma ringChoose_add_nat_real (j m : ℕ) :
    ((Nat.factorial m : ℕ) : ℝ) * Ring.choose ((j : ℝ) + m) j =
      (Nat.descFactorial (j + m) m : ℝ) := by
  have hcast : ((j : ℝ) + m) = ((j + m : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, Ring.choose_natCast, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.choose_symm (Nat.le_add_left m j), Nat.add_sub_cancel_right, mul_comm]

private lemma ringChoose_add_two_real (j : ℕ) :
    Ring.choose ((j : ℝ) + 2) j = ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
  have h := ringChoose_add_nat_real j 2
  have hdesc : Nat.descFactorial (j + 2) 2 = (j + 2) * (j + 1) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    ring
  rw [hdesc] at h
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  linarith

private lemma ringChoose_add_four_real (j : ℕ) :
    Ring.choose ((j : ℝ) + 4) j =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) / 24 := by
  have h := ringChoose_add_nat_real j 4
  have hdesc : Nat.descFactorial (j + 4) 4 = (j + 4) * (j + 3) * (j + 2) * (j + 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show j + 4 - 3 = j + 1 by omega, show j + 4 - 2 = j + 2 by omega,
      show j + 4 - 1 = j + 3 by omega, show j + 4 - 0 = j + 4 by omega]
    ring
  rw [hdesc] at h
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at h
  simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  linarith

private lemma ringChoose_add_six_real (j : ℕ) :
    Ring.choose ((j : ℝ) + 6) j =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4) *
        ((j : ℝ) + 5) * ((j : ℝ) + 6) / 720 := by
  have h := ringChoose_add_nat_real j 6
  have hdesc : Nat.descFactorial (j + 6) 6 =
      (j + 6) * (j + 5) * (j + 4) * (j + 3) * (j + 2) * (j + 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show j + 6 - 5 = j + 1 by omega, show j + 6 - 4 = j + 2 by omega,
      show j + 6 - 3 = j + 3 by omega, show j + 6 - 2 = j + 4 by omega,
      show j + 6 - 1 = j + 5 by omega, show j + 6 - 0 = j + 6 by omega]
    ring
  rw [hdesc] at h
  have hfac : Nat.factorial 6 = 720 := by decide
  rw [hfac] at h
  simp only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  linarith

private lemma eval_one_gegenbauer_three_halves (j : ℕ) :
    (gegenbauerPoly ℝ (3 / 2) j).eval 1 = ((j : ℝ) + 1) * ((j : ℝ) + 2) / 2 := by
  rw [eval_one_gegenbauerPoly, show (j : ℝ) + 2 * (3 / 2 : ℝ) - 1 = (j : ℝ) + 2 by ring]
  exact ringChoose_add_two_real j

private lemma eval_one_deriv_gegenbauer_three_halves {j : ℕ} (hj : 1 ≤ j) :
    (Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j)).eval 1 =
      (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) / 8 := by
  cases j with
  | zero => omega
  | succ k =>
    rw [derivative_gegenbauerPoly, eval_mul, eval_C, eval_one_gegenbauerPoly,
      show (k : ℝ) + 2 * (3 / 2 + 1 : ℝ) - 1 = (k : ℝ) + 4 by ring, ringChoose_add_four_real]
    push_cast
    ring

private lemma eval_one_deriv2_gegenbauer_three_halves {j : ℕ} (hj : 2 ≤ j) :
    (Polynomial.derivative^[2] (gegenbauerPoly ℝ (3 / 2) j)).eval 1 =
      ((j : ℝ) - 1) * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) *
        ((j : ℝ) + 3) * ((j : ℝ) + 4) / 48 := by
  have h := congrArg (Polynomial.eval (1 : ℝ))
    (iterate_derivative_gegenbauerPoly (3 / 2 : ℝ) hj)
  rw [eval_mul, eval_C, eval_one_gegenbauerPoly] at h
  have hpoch : (ascPochhammer ℝ 2).eval (3 / 2 : ℝ) = 15 / 4 := by
    simp [ascPochhammer_succ_eval]
    norm_num
  have hch : Ring.choose (↑(j - 2) + 2 * (3 / 2 + ↑(2 : ℕ) : ℝ) - 1) (j - 2) =
      Ring.choose ((↑(j - 2) : ℝ) + 6) (j - 2) := by push_cast; ring_nf
  rw [hpoch, hch, ringChoose_add_six_real] at h
  have hcast : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by
    rw [Nat.cast_sub hj]
    ring
  rw [hcast] at h
  rw [h]
  ring

/-- Normalization at zero: `R_j(0) = 1` for all `s, j : ℕ`. -/
@[simp, grind =]
theorem rkg2StagePoly_zero (s j : ℕ) : rkg2StagePoly s j 0 = 1 := by
  rw [rkg2StagePoly_def, mul_zero, add_zero, rkg2A_def, eval_one_gegenbauer_three_halves]
  ring

/-- Consistency at the origin: `R_s(0) = 1` for all `s : ℕ`. -/
@[simp, grind =]
theorem rkg2StabilityPoly_zero (s : ℕ) : rkg2StabilityPoly s 0 = 1 :=
  rkg2StagePoly_zero s s

private lemma hasDerivAt_rkg2StagePoly (s j : ℕ) (z : ℝ) :
    HasDerivAt (rkg2StagePoly s j)
      (rkg2B j * rkg2W1 s *
        (Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j)).eval (1 + rkg2W1 s * z)) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 + rkg2W1 s * w) (rkg2W1 s) z := by
    have hmul : HasDerivAt (fun w : ℝ ↦ rkg2W1 s * w) (rkg2W1 s) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (rkg2W1 s)
    simpa only [zero_add] using (hasDerivAt_const z (1 : ℝ)).fun_add hmul
  have hcomp := ((gegenbauerPoly ℝ (3 / 2) j).hasDerivAt (1 + rkg2W1 s * z)).comp z hlin
  have hmul := hcomp.const_mul (rkg2B j)
  have hadd := (hasDerivAt_const z (rkg2A j)).fun_add hmul
  have hfun : (fun w ↦ rkg2A j + rkg2B j *
      ((fun x ↦ (gegenbauerPoly ℝ (3 / 2) j).eval x) ∘
        fun y ↦ 1 + rkg2W1 s * y) w) = rkg2StagePoly s j := by
    ext w; exact (rkg2StagePoly_def s j w).symm
  rw [hfun] at hadd
  convert hadd using 1
  ring

private lemma hasDerivAt_deriv_rkg2StagePoly (s j : ℕ) (z : ℝ) :
    HasDerivAt (deriv (rkg2StagePoly s j))
      (rkg2B j * (rkg2W1 s) ^ 2 *
        (Polynomial.derivative^[2] (gegenbauerPoly ℝ (3 / 2) j)).eval (1 + rkg2W1 s * z)) z := by
  have hderiv_eq : deriv (rkg2StagePoly s j) = fun w ↦ rkg2B j * rkg2W1 s *
      (Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j)).eval (1 + rkg2W1 s * w) := by
    ext w; exact (hasDerivAt_rkg2StagePoly s j w).deriv
  rw [hderiv_eq]
  have hlin : HasDerivAt (fun w : ℝ ↦ 1 + rkg2W1 s * w) (rkg2W1 s) z := by
    have hmul : HasDerivAt (fun w : ℝ ↦ rkg2W1 s * w) (rkg2W1 s) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (rkg2W1 s)
    simpa only [zero_add] using (hasDerivAt_const z (1 : ℝ)).fun_add hmul
  have hcomp :=
    ((Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j)).hasDerivAt (1 + rkg2W1 s * z)).comp z
      hlin
  have hmul := hcomp.const_mul (rkg2B j * rkg2W1 s)
  refine hmul.congr_deriv ?_
  change rkg2B j * rkg2W1 s *
      ((Polynomial.derivative (Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j))).eval
        (1 + rkg2W1 s * z) * rkg2W1 s) =
    rkg2B j * (rkg2W1 s) ^ 2 *
      (Polynomial.derivative (Polynomial.derivative (gegenbauerPoly ℝ (3 / 2) j))).eval
        (1 + rkg2W1 s * z)
  ring

/-- Stage-`j` slope at the origin: `R_j'(0) = rkg2Node s j` for every `s ≥ 2` and `j : ℕ`. -/
theorem hasDerivAt_rkg2StagePoly_zero {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    HasDerivAt (rkg2StagePoly s j) (rkg2Node s j) 0 := by
  have h := hasDerivAt_rkg2StagePoly s j 0
  rw [mul_zero, add_zero] at h
  rcases eq_or_ne j 0 with rfl | hj0
  · convert h using 1
    simp [rkg2Node_zero, gegenbauerPoly_zero]
  · rcases eq_or_ne j 1 with rfl | hj1
    · convert h using 1
      simp only [rkg2Node_one, rkg2MuTilde_one, rkg2B_one, gegenbauerPoly_one, derivative_C_mul,
        derivative_X, mul_one, eval_C]
      ring
    · have hj2 : 2 ≤ j := by omega
      convert h using 1
      rw [rkg2Node_of_two_le s hj2, rkg2B_of_two_le hj2, rkg2W1_def,
        eval_one_deriv_gegenbauer_three_halves (by omega)]
      have hj0r : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
      have hj1r : (j : ℝ) + 1 ≠ 0 := by positivity
      have hj2r : (j : ℝ) + 2 ≠ 0 := by positivity
      have hj3r : (j : ℝ) + 3 ≠ 0 := by positivity
      have hs1 : (s : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
      have hs4 : (s : ℝ) + 4 ≠ 0 := by positivity
      field_simp [hj0r, hj1r, hj2r, hj3r, hs1, hs4]
      ring

/-- First-order consistency of `R_s` at the origin: `R_s'(0) = 1` for every `s ≥ 2`. -/
theorem hasDerivAt_rkg2StabilityPoly_zero {s : ℕ} (hs : 2 ≤ s) :
    HasDerivAt (rkg2StabilityPoly s) 1 0 := by
  have hfun : rkg2StabilityPoly s = rkg2StagePoly s s := funext (rkg2StabilityPoly_def s)
  rw [hfun]
  simpa [rkg2Node_self hs] using hasDerivAt_rkg2StagePoly_zero hs s

/-- Stage-`j` second derivative at the origin: `R_j''(0) = c_j^2` for `s ≥ 2` and `j ≥ 2`
(and `0` for `j < 2`). -/
theorem hasDerivAt_deriv_rkg2StagePoly_zero {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    HasDerivAt (deriv (rkg2StagePoly s j))
      (if j < 2 then 0 else (rkg2Node s j) ^ 2) 0 := by
  have h := hasDerivAt_deriv_rkg2StagePoly s j 0
  rw [mul_zero, add_zero] at h
  split_ifs with hj
  · have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simpa using h
    · convert h using 1
      simp [gegenbauerPoly_one, Function.iterate_succ]
  · have hj2 : 2 ≤ j := by omega
    convert h using 1
    rw [rkg2Node_of_two_le s hj2, rkg2B_of_two_le hj2, rkg2W1_def,
      eval_one_deriv2_gegenbauer_three_halves hj2]
    have hj0r : (j : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
      linarith
    have hj1r : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2r : (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3r : (j : ℝ) + 3 ≠ 0 := by positivity
    have hs1 : (s : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hs4 : (s : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hj0r, hj1r, hj2r, hj3r, hs1, hs4]
    ring

/-- Second-order consistency of `R_s` at the origin: `R_s''(0) = 1` for every `s ≥ 2`. -/
theorem hasDerivAt_deriv_rkg2StabilityPoly_zero {s : ℕ} (hs : 2 ≤ s) :
    HasDerivAt (deriv (rkg2StabilityPoly s)) 1 0 := by
  have hfun : rkg2StabilityPoly s = rkg2StagePoly s s := funext (rkg2StabilityPoly_def s)
  have h := hasDerivAt_deriv_rkg2StagePoly_zero hs s
  rw [ite_eq_right (by omega), rkg2Node_self hs, one_pow] at h
  rwa [hfun]

private lemma rkg2_half_mul_b_lt_two_thirds {s : ℕ} (hs : 2 ≤ s) :
    (((s : ℝ) + 1) * ((s : ℝ) + 2) / 2) * rkg2B s < 2 / 3 := by
  rw [rkg2B_of_two_le hs]
  have hs0 : (0 : ℝ) < (s : ℝ) := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hs2 : (s : ℝ) + 2 ≠ 0 := by positivity
  have hs3 : (0 : ℝ) < (s : ℝ) + 3 := by positivity
  have heq : (((s : ℝ) + 1) * ((s : ℝ) + 2) / 2) *
      (4 * ((s : ℝ) - 1) * ((s : ℝ) + 4) /
        (3 * (s : ℝ) * ((s : ℝ) + 1) * ((s : ℝ) + 2) * ((s : ℝ) + 3))) =
      2 * (((s : ℝ) - 1) * ((s : ℝ) + 4)) / (3 * ((s : ℝ) * ((s : ℝ) + 3))) := by
    field_simp [hs0.ne', hs1, hs2, hs3.ne']
    ring
  rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Lower stability bound on the quadratic stability interval: `-1 / 3 < R_s(z)` for every `s ≥ 2`
and `z ∈ [-ℓ_s, 0]`. -/
theorem neg_one_third_lt_rkg2StabilityPoly {s : ℕ} (hs : 2 ≤ s) {z : ℝ}
    (hz : z ∈ Set.Icc (-rkg2StabilityLimit s) 0) :
    -(1 / 3 : ℝ) < rkg2StabilityPoly s z := by
  rw [rkg2StabilityPoly_def, rkg2StagePoly_def]
  set x := 1 + rkg2W1 s * z
  have hw1 : 0 < rkg2W1 s := rkg2W1_pos hs
  have hlim : rkg2W1 s * rkg2StabilityLimit s = 2 := by
    rw [rkg2StabilityLimit_eq_two_div_w1 hs]
    exact mul_div_cancel₀ _ hw1.ne'
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hmul : rkg2W1 s * (-rkg2StabilityLimit s) ≤ rkg2W1 s * z :=
        mul_le_mul_of_nonneg_left hz.1 hw1.le
      linarith
    · have hmul : rkg2W1 s * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw1.le hz.2
      linarith
  have hC : |(gegenbauerPoly ℝ (3 / 2) s).eval x| ≤
      (gegenbauerPoly ℝ (3 / 2) s).eval 1 :=
    abs_gegenbauerPoly_eval_le_eval_one (by norm_num : (0 : ℝ) < 3 / 2) s hx_mem
  have hC_ge : -((gegenbauerPoly ℝ (3 / 2) s).eval 1) ≤ (gegenbauerPoly ℝ (3 / 2) s).eval x :=
    (abs_le.mp hC).1
  have hb_pos : 0 < rkg2B s := rkg2B_pos s
  rw [eval_one_gegenbauer_three_halves] at hC_ge
  have hrkg_ge :
      1 - 2 * ((((s : ℝ) + 1) * ((s : ℝ) + 2) / 2) * rkg2B s) ≤
        rkg2A s + rkg2B s * (gegenbauerPoly ℝ (3 / 2) s).eval x := by
    rw [rkg2A_def]
    nlinarith [mul_le_mul_of_nonneg_left hC_ge hb_pos.le]
  linarith [rkg2_half_mul_b_lt_two_thirds hs]

/-- Upper stability bound on the quadratic stability interval: `R_s(z) ≤ 1` for every `s ≥ 2` and
`z ∈ [-ℓ_s, 0]`. -/
theorem rkg2StabilityPoly_le_one {s : ℕ} (hs : 2 ≤ s) {z : ℝ}
    (hz : z ∈ Set.Icc (-rkg2StabilityLimit s) 0) :
    rkg2StabilityPoly s z ≤ 1 := by
  rw [rkg2StabilityPoly_def, rkg2StagePoly_def]
  set x := 1 + rkg2W1 s * z
  have hw1 : 0 < rkg2W1 s := rkg2W1_pos hs
  have hlim : rkg2W1 s * rkg2StabilityLimit s = 2 := by
    rw [rkg2StabilityLimit_eq_two_div_w1 hs]
    exact mul_div_cancel₀ _ hw1.ne'
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have hmul : rkg2W1 s * (-rkg2StabilityLimit s) ≤ rkg2W1 s * z :=
        mul_le_mul_of_nonneg_left hz.1 hw1.le
      linarith
    · have hmul : rkg2W1 s * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw1.le hz.2
      linarith
  have hC : |(gegenbauerPoly ℝ (3 / 2) s).eval x| ≤
      (gegenbauerPoly ℝ (3 / 2) s).eval 1 :=
    abs_gegenbauerPoly_eval_le_eval_one (by norm_num : (0 : ℝ) < 3 / 2) s hx_mem
  have hC_le : (gegenbauerPoly ℝ (3 / 2) s).eval x ≤ (gegenbauerPoly ℝ (3 / 2) s).eval 1 :=
    (abs_le.mp hC).2
  have hb_pos : 0 < rkg2B s := rkg2B_pos s
  rw [eval_one_gegenbauer_three_halves] at hC_le
  rw [rkg2A_def]
  nlinarith [mul_le_mul_of_nonneg_left hC_le hb_pos.le]

/-- **RKG2 Quadratic Stability Domain Theorem**: for every `s ≥ 2` and `z ∈ [-ℓ_s, 0]` where
`ℓ_s = (s + 4)(s - 1) / 3`, the RKG2 stability polynomial satisfies `|R_s(z)| ≤ 1`. -/
theorem abs_rkg2StabilityPoly_le_one {s : ℕ} (hs : 2 ≤ s) {z : ℝ}
    (hz : z ∈ Set.Icc (-rkg2StabilityLimit s) 0) :
    |rkg2StabilityPoly s z| ≤ 1 := by
  refine abs_le.mpr ⟨?_, rkg2StabilityPoly_le_one hs hz⟩
  linarith [neg_one_third_lt_rkg2StabilityPoly hs hz]

/-! ### Three-Term Recurrence and Linear ODE Solution -/

/-- Three-term recurrence for the RKG2 stage polynomials: for every `s, j : ℕ` and `z : ℝ`,
`R_{j + 2}(z) = μ_{j + 2} R_{j + 1}(z) + ν_{j + 2} R_j(z) + (1 - μ_{j + 2} - ν_{j + 2}) +
μ̃_{j + 2} z R_{j + 1}(z) + γ̃_{j + 2} z`. -/
theorem rkg2StagePoly_recurrence (s j : ℕ) (z : ℝ) :
    rkg2StagePoly s (j + 2) z =
      rkg2Mu (j + 2) * rkg2StagePoly s (j + 1) z + rkg2Nu (j + 2) * rkg2StagePoly s j z +
        (1 - rkg2Mu (j + 2) - rkg2Nu (j + 2)) +
        rkg2MuTilde s (j + 2) * z * rkg2StagePoly s (j + 1) z +
        rkg2GammaTilde s (j + 2) * z := by
  set x := 1 + rkg2W1 s * z
  have hj2 : 2 ≤ j + 2 := by omega
  have hj2r : ((j + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1 : rkg2B (j + 1) ≠ 0 := rkg2B_ne_zero (j + 1)
  have hb0 : rkg2B j ≠ 0 := rkg2B_ne_zero j
  have hCrec := eval_gegenbauerPoly_recurrence ℝ (3 / 2 : ℝ) j x
  rw [show (2 : ℝ) * ((j : ℝ) + 1 + 3 / 2) = 2 * ((j + 2 : ℕ) : ℝ) + 1 by push_cast; ring,
    show (j : ℝ) + 2 = ((j + 2 : ℕ) : ℝ) by push_cast; ring,
    show (j : ℝ) + 2 * (3 / 2 : ℝ) = ((j + 2 : ℕ) : ℝ) + 1 by push_cast; ring] at hCrec
  rw [rkg2StagePoly_def, rkg2StagePoly_def, rkg2StagePoly_def,
    rkg2Mu_of_two_le hj2, rkg2Nu_of_two_le hj2, rkg2MuTilde_def, rkg2Mu_of_two_le hj2,
    rkg2GammaTilde_def, rkg2MuTilde_def, rkg2Mu_of_two_le hj2]
  simp only [show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega]
  rw [rkg2A_def, rkg2A_def, rkg2A_def]
  have hlin : (gegenbauerPoly ℝ (3 / 2) (j + 2)).eval x =
      ((2 * ((j + 2 : ℕ) : ℝ) + 1) * x * (gegenbauerPoly ℝ (3 / 2) (j + 1)).eval x -
        (((j + 2 : ℕ) : ℝ) + 1) * (gegenbauerPoly ℝ (3 / 2) j).eval x) /
        ((j + 2 : ℕ) : ℝ) := by
    rw [eq_div_iff hj2r]; linarith
  rw [hlin]
  have hx_def : x = 1 + rkg2W1 s * z := rfl
  rw [hx_def]
  field_simp [hj2r, hb1, hb0]
  push_cast
  ring

/-- Three-term RKG2 stage recursion `Y₀, Y₁, ..., Y_j` advancing from `(t₀, y₀)` with step `h`
along `f : ℝ → E → E`:
* `Y₀ = y₀`,
* `Y₁ = Y₀ + (h * μ̃₁) • f t₀ Y₀`,
* `Y_{j+2} = μ_{j+2} Y_{j+1} + ν_{j+2} Y_j + (1 - μ_{j+2} - ν_{j+2}) Y₀ +
  (h * μ̃_{j+2}) • f (t₀ + h * c_{j+1}) Y_{j+1} + (h * γ̃_{j+2}) • f t₀ Y₀`. -/
noncomputable def rkg2Stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | 1 => y₀ + (h * rkg2MuTilde s 1) • f t₀ y₀
  | j + 2 =>
      let Y1 := rkg2Stages s f t₀ h y₀ (j + 1)
      let Y0 := rkg2Stages s f t₀ h y₀ j
      rkg2Mu (j + 2) • Y1 + rkg2Nu (j + 2) • Y0 +
        (1 - rkg2Mu (j + 2) - rkg2Nu (j + 2)) • y₀ +
        (h * rkg2MuTilde s (j + 2)) • f (t₀ + h * rkg2Node s (j + 1)) Y1 +
        (h * rkg2GammaTilde s (j + 2)) • f t₀ y₀

/-- Stage 0 of `NumericalAnalysis.rkg2Stages` equals `y₀`. -/
@[simp, grind =]
lemma rkg2Stages_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    rkg2Stages s f t₀ h y₀ 0 = y₀ := by rfl

/-- Stage 1 of `NumericalAnalysis.rkg2Stages`. -/
@[simp, grind =]
lemma rkg2Stages_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    rkg2Stages s f t₀ h y₀ 1 = y₀ + (h * rkg2MuTilde s 1) • f t₀ y₀ := by rfl

/-- Recursive step `j + 2` of `NumericalAnalysis.rkg2Stages`. -/
lemma rkg2Stages_add_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (j : ℕ) :
    rkg2Stages s f t₀ h y₀ (j + 2) =
      rkg2Mu (j + 2) • rkg2Stages s f t₀ h y₀ (j + 1) +
        rkg2Nu (j + 2) • rkg2Stages s f t₀ h y₀ j +
        (1 - rkg2Mu (j + 2) - rkg2Nu (j + 2)) • y₀ +
        (h * rkg2MuTilde s (j + 2)) •
          f (t₀ + h * rkg2Node s (j + 1)) (rkg2Stages s f t₀ h y₀ (j + 1)) +
        (h * rkg2GammaTilde s (j + 2)) • f t₀ y₀ := by rfl

/-- One-step update `Y_s` of the `s`-stage RKG2 method. -/
noncomputable def rkg2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  rkg2Stages s f t₀ h y₀ s

/-- Definitional unfolding of `NumericalAnalysis.rkg2Step`. -/
lemma rkg2Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    rkg2Step s f t₀ h y₀ = rkg2Stages s f t₀ h y₀ s := by rfl

/-- Closed-form linear ODE solution for `rkg2Stages`: for `f t y = λ • y`,
`rkg2Stages s f t₀ h y₀ j = rkg2StagePoly s j (h * λ) • y₀` for all `j : ℕ`. -/
theorem rkg2Stages_linear_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (t₀ h lam : ℝ) (y₀ : E) (j : ℕ) :
    rkg2Stages s (fun _ y ↦ lam • y) t₀ h y₀ j = rkg2StagePoly s j (h * lam) • y₀ := by
  induction j using Nat.twoStepInduction with
  | zero =>
    rw [rkg2Stages_zero, rkg2StagePoly_def, rkg2A_zero, rkg2B_zero, gegenbauerPoly_zero, eval_one]
    norm_num
  | one =>
    rw [rkg2Stages_one, rkg2StagePoly_def, rkg2A_one, rkg2B_one, gegenbauerPoly_one]
    simp only [eval_mul, eval_C, eval_X, smul_smul, rkg2MuTilde_one]
    conv_lhs => arg 1; rw [← one_smul ℝ y₀]
    rw [← add_smul]
    congr 1
    ring
  | more k ih0 ih1 =>
    rw [rkg2Stages_add_two, ih0, ih1, rkg2StagePoly_recurrence s k (h * lam)]
    simp only [smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul]
    congr 1
    ring

/-- Closed-form linear ODE step for `rkg2Step`: `rkg2Step s (fun _ y ↦ lam • y) t₀ h y₀ =
rkg2StabilityPoly s (h * lam) • y₀`. -/
theorem rkg2Step_linear_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (t₀ h lam : ℝ) (y₀ : E) :
    rkg2Step s (fun _ y ↦ lam • y) t₀ h y₀ = rkg2StabilityPoly s (h * lam) • y₀ :=
  rkg2Stages_linear_eq s t₀ h lam y₀ s

/-! ### Explicit Butcher Tableau Realization and Order Two -/

/-- Recursive expansion of the three-term RKG2 stage weights `α_{j, k}` (`k < j`) so that
`Y_j = y₀ + h • ∑_{k < j} α_{j, k} • f(t₀ + h c_k, Y_k)`. -/
noncomputable def rkg2MatrixRaw (s : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 0 then rkg2MuTilde s 1 else 0
  | j + 2, k =>
      if k < j + 2 then
        if k = j + 1 then rkg2MuTilde s (j + 2)
        else rkg2Mu (j + 2) * rkg2MatrixRaw s (j + 1) k +
          rkg2Nu (j + 2) * rkg2MatrixRaw s j k +
          (if k = 0 then rkg2GammaTilde s (j + 2) else 0)
      else 0

private lemma rkg2MatrixRaw_eq_zero_of_le (s j k : ℕ) (hjk : j ≤ k) :
    rkg2MatrixRaw s j k = 0 := by
  cases j with
  | zero => simp [rkg2MatrixRaw]
  | succ m =>
    cases m with
    | zero =>
      have hk : k ≠ 0 := by omega
      simp [rkg2MatrixRaw, hk]
    | succ m' =>
      have hk : ¬(k < m' + 2) := by omega
      simp [rkg2MatrixRaw, hk]

private lemma sum_rkg2MatrixRaw_eq_node {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    (∑ k ∈ Finset.range j, rkg2MatrixRaw s j k) = rkg2Node s j := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rkg2MatrixRaw]
  | more m ih0 ih1 =>
    have hsplit : ∑ k ∈ Finset.range (m + 2), rkg2MatrixRaw s (m + 2) k =
        (∑ k ∈ Finset.range (m + 1), rkg2MatrixRaw s (m + 2) k) +
          rkg2MatrixRaw s (m + 2) (m + 1) := Finset.sum_range_succ _ (m + 1)
    have hlast : rkg2MatrixRaw s (m + 2) (m + 1) = rkg2MuTilde s (m + 2) := by
      simp [rkg2MatrixRaw]
    have hprev : ∀ k ∈ Finset.range (m + 1),
        rkg2MatrixRaw s (m + 2) k =
          rkg2Mu (m + 2) * rkg2MatrixRaw s (m + 1) k +
          rkg2Nu (m + 2) * rkg2MatrixRaw s m k +
          (if k = 0 then rkg2GammaTilde s (m + 2) else 0) := fun k hk ↦ by
      have hk1 : k < m + 1 := Finset.mem_range.mp hk
      have hk2 : k < m + 2 := by omega
      have hkne : k ≠ m + 1 := by omega
      simp [rkg2MatrixRaw, hk2, hkne]
    have hzero : rkg2MatrixRaw s m m = 0 := rkg2MatrixRaw_eq_zero_of_le s m m le_rfl
    have hsum_m : (∑ k ∈ Finset.range (m + 1), rkg2MatrixRaw s m k) =
        ∑ k ∈ Finset.range m, rkg2MatrixRaw s m k := by
      rw [Finset.sum_range_succ, hzero, add_zero]
    have hsum_0 : (∑ k ∈ Finset.range (m + 1),
        (if k = 0 then rkg2GammaTilde s (m + 2) else 0)) = rkg2GammaTilde s (m + 2) := by
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_range]
    rw [hsplit, hlast, Finset.sum_congr rfl hprev, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_m, hsum_0, ih1, ih0]
    have hrec_deriv :
        deriv (rkg2StagePoly s (m + 2)) 0 =
          rkg2Mu (m + 2) * deriv (rkg2StagePoly s (m + 1)) 0 +
          rkg2Nu (m + 2) * deriv (rkg2StagePoly s m) 0 +
          rkg2MuTilde s (m + 2) + rkg2GammaTilde s (m + 2) := by
      let F : ℝ → ℝ := fun z ↦
        rkg2Mu (m + 2) * rkg2StagePoly s (m + 1) z + rkg2Nu (m + 2) * rkg2StagePoly s m z +
          (1 - rkg2Mu (m + 2) - rkg2Nu (m + 2)) +
          rkg2MuTilde s (m + 2) * z * rkg2StagePoly s (m + 1) z +
          rkg2GammaTilde s (m + 2) * z
      have hFeq : rkg2StagePoly s (m + 2) = F := funext (rkg2StagePoly_recurrence s m)
      have h1 := hasDerivAt_rkg2StagePoly_zero hs (m + 1)
      have h0 := hasDerivAt_rkg2StagePoly_zero hs m
      have hp : HasDerivAt (fun z ↦ rkg2MuTilde s (m + 2) * z * rkg2StagePoly s (m + 1) z)
          (rkg2MuTilde s (m + 2) * rkg2StagePoly s (m + 1) 0 +
            rkg2MuTilde s (m + 2) * 0 * rkg2Node s (m + 1)) 0 :=
        (((hasDerivAt_id' 0).const_mul (rkg2MuTilde s (m + 2))).fun_mul h1).congr_deriv
          (by rw [rkg2StagePoly_zero]; ring)
      rw [rkg2StagePoly_zero, mul_one, mul_zero, zero_mul, add_zero] at hp
      have hg : HasDerivAt (fun z ↦ rkg2GammaTilde s (m + 2) * z) (rkg2GammaTilde s (m + 2)) 0 := by
        simpa only [mul_one] using (hasDerivAt_id' 0).const_mul (rkg2GammaTilde s (m + 2))
      have hF : HasDerivAt F
          (rkg2Mu (m + 2) * rkg2Node s (m + 1) + rkg2Nu (m + 2) * rkg2Node s m +
            rkg2MuTilde s (m + 2) + rkg2GammaTilde s (m + 2)) 0 := by
        have hcomb := (((h1.const_mul (rkg2Mu (m + 2))).fun_add
          (h0.const_mul (rkg2Nu (m + 2)))).add_const (1 - rkg2Mu (m + 2) - rkg2Nu (m + 2))).fun_add
            hp |>.fun_add hg
        exact hcomb.congr_deriv (by ring)
      rw [hFeq, hF.deriv, h1.deriv, h0.deriv]
    rw [(hasDerivAt_rkg2StagePoly_zero hs (m + 2)).deriv] at hrec_deriv
    rw [(hasDerivAt_rkg2StagePoly_zero hs (m + 1)).deriv,
      (hasDerivAt_rkg2StagePoly_zero hs m).deriv] at hrec_deriv
    linarith

private lemma sum_rkg2MatrixRaw_mul_node_eq {s : ℕ} (hs : 2 ≤ s) (j : ℕ) :
    (∑ k ∈ Finset.range j, rkg2MatrixRaw s j k * rkg2Node s k) =
      if j < 2 then 0 else (rkg2Node s j) ^ 2 / 2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp [rkg2MatrixRaw]
  | more m ih0 ih1 =>
    rw [ite_eq_right (by omega)]
    have hsplit : ∑ k ∈ Finset.range (m + 2), rkg2MatrixRaw s (m + 2) k * rkg2Node s k =
        (∑ k ∈ Finset.range (m + 1), rkg2MatrixRaw s (m + 2) k * rkg2Node s k) +
          rkg2MatrixRaw s (m + 2) (m + 1) * rkg2Node s (m + 1) :=
      Finset.sum_range_succ _ (m + 1)
    have hlast : rkg2MatrixRaw s (m + 2) (m + 1) = rkg2MuTilde s (m + 2) := by
      simp [rkg2MatrixRaw]
    have hprev : ∀ k ∈ Finset.range (m + 1),
        rkg2MatrixRaw s (m + 2) k * rkg2Node s k =
          rkg2Mu (m + 2) * (rkg2MatrixRaw s (m + 1) k * rkg2Node s k) +
          rkg2Nu (m + 2) * (rkg2MatrixRaw s m k * rkg2Node s k) +
          (if k = 0 then rkg2GammaTilde s (m + 2) * rkg2Node s 0 else 0) := fun k hk ↦ by
      have hk1 : k < m + 1 := Finset.mem_range.mp hk
      have hk2 : k < m + 2 := by omega
      have hkne : k ≠ m + 1 := by omega
      simp only [rkg2MatrixRaw, hk2, hkne, ↓reduceIte]
      split_ifs with hk0
      · subst hk0; ring
      · ring
    have hzero : rkg2MatrixRaw s m m = 0 := rkg2MatrixRaw_eq_zero_of_le s m m le_rfl
    have hsum_m : (∑ k ∈ Finset.range (m + 1), rkg2MatrixRaw s m k * rkg2Node s k) =
        ∑ k ∈ Finset.range m, rkg2MatrixRaw s m k * rkg2Node s k := by
      rw [Finset.sum_range_succ, hzero, zero_mul, add_zero]
    have hsum_0 : (∑ k ∈ Finset.range (m + 1),
        (if k = 0 then rkg2GammaTilde s (m + 2) * rkg2Node s 0 else 0)) = 0 := by
      simp
    rw [hsplit, hlast, Finset.sum_congr rfl hprev, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_m, hsum_0, add_zero, ih1, ih0]
    have hrec_deriv2 :
        deriv (deriv (rkg2StagePoly s (m + 2))) 0 =
          rkg2Mu (m + 2) * deriv (deriv (rkg2StagePoly s (m + 1))) 0 +
          rkg2Nu (m + 2) * deriv (deriv (rkg2StagePoly s m)) 0 +
          2 * rkg2MuTilde s (m + 2) * rkg2Node s (m + 1) := by
      let F1 : ℝ → ℝ := fun z ↦
        rkg2Mu (m + 2) * deriv (rkg2StagePoly s (m + 1)) z +
          rkg2Nu (m + 2) * deriv (rkg2StagePoly s m) z +
          rkg2MuTilde s (m + 2) * rkg2StagePoly s (m + 1) z +
          rkg2MuTilde s (m + 2) * z * deriv (rkg2StagePoly s (m + 1)) z +
          rkg2GammaTilde s (m + 2)
      have hderiv_eq : deriv (rkg2StagePoly s (m + 2)) = F1 := by
        ext z
        have h1 := hasDerivAt_rkg2StagePoly s (m + 1) z
        have h0 := hasDerivAt_rkg2StagePoly s m z
        have hp : HasDerivAt (fun w ↦ rkg2MuTilde s (m + 2) * w * rkg2StagePoly s (m + 1) w)
            (rkg2MuTilde s (m + 2) * rkg2StagePoly s (m + 1) z +
              rkg2MuTilde s (m + 2) * z * deriv (rkg2StagePoly s (m + 1)) z) z := by
          simpa [h1.deriv] using
            (((hasDerivAt_id' z).const_mul (rkg2MuTilde s (m + 2))).fun_mul h1).congr_deriv
              (by ring)
        have hg : HasDerivAt (fun w ↦ rkg2GammaTilde s (m + 2) * w)
            (rkg2GammaTilde s (m + 2)) z := by
          simpa only [mul_one] using (hasDerivAt_id' z).const_mul (rkg2GammaTilde s (m + 2))
        have hF : HasDerivAt (rkg2StagePoly s (m + 2)) (F1 z) z := by
          have hFeq : rkg2StagePoly s (m + 2) = fun w ↦
              rkg2Mu (m + 2) * rkg2StagePoly s (m + 1) w + rkg2Nu (m + 2) * rkg2StagePoly s m w +
                (1 - rkg2Mu (m + 2) - rkg2Nu (m + 2)) +
                rkg2MuTilde s (m + 2) * w * rkg2StagePoly s (m + 1) w +
                rkg2GammaTilde s (m + 2) * w := funext (rkg2StagePoly_recurrence s m)
          rw [hFeq]
          have hcomb := (((h1.const_mul (rkg2Mu (m + 2))).fun_add
            (h0.const_mul (rkg2Nu (m + 2)))).add_const
              (1 - rkg2Mu (m + 2) - rkg2Nu (m + 2))).fun_add hp |>.fun_add hg
          exact hcomb.congr_deriv (by simp only [F1, h1.deriv, h0.deriv]; ring)
        exact hF.deriv
      have hd2_1 := hasDerivAt_deriv_rkg2StagePoly_zero hs (m + 1)
      have hd2_0 := hasDerivAt_deriv_rkg2StagePoly_zero hs m
      have hd1_1 := hasDerivAt_rkg2StagePoly_zero hs (m + 1)
      have hprod : HasDerivAt
          (fun z ↦ rkg2MuTilde s (m + 2) * z * deriv (rkg2StagePoly s (m + 1)) z)
          (rkg2MuTilde s (m + 2) * deriv (rkg2StagePoly s (m + 1)) 0) 0 := by
        have hp := ((hasDerivAt_id' 0).const_mul (rkg2MuTilde s (m + 2))).fun_mul hd2_1
        simpa using hp
      have hF1 : HasDerivAt F1
          (rkg2Mu (m + 2) * (if m + 1 < 2 then 0 else (rkg2Node s (m + 1)) ^ 2) +
            rkg2Nu (m + 2) * (if m < 2 then 0 else (rkg2Node s m) ^ 2) +
            2 * rkg2MuTilde s (m + 2) * rkg2Node s (m + 1)) 0 := by
        have hcomb := ((((hd2_1.const_mul (rkg2Mu (m + 2))).fun_add
          (hd2_0.const_mul (rkg2Nu (m + 2)))).fun_add
            (hd1_1.const_mul (rkg2MuTilde s (m + 2)))).fun_add hprod).add_const
              (rkg2GammaTilde s (m + 2))
        exact hcomb.congr_deriv (by rw [hd1_1.deriv]; ring)
      rw [hderiv_eq, hF1.deriv, hd2_1.deriv, hd2_0.deriv]
    have hd2_2 := (hasDerivAt_deriv_rkg2StagePoly_zero hs (m + 2)).deriv
    rw [ite_eq_right (by omega)] at hd2_2
    have hd2_1 := (hasDerivAt_deriv_rkg2StagePoly_zero hs (m + 1)).deriv
    have hd2_0 := (hasDerivAt_deriv_rkg2StagePoly_zero hs m).deriv
    rw [hd2_2, hd2_1, hd2_0] at hrec_deriv2
    have hnode : (rkg2Node s (m + 2)) ^ 2 =
        rkg2Mu (m + 2) * (if m + 1 < 2 then 0 else (rkg2Node s (m + 1)) ^ 2) +
        rkg2Nu (m + 2) * (if m < 2 then 0 else (rkg2Node s m) ^ 2) +
        2 * rkg2MuTilde s (m + 2) * rkg2Node s (m + 1) := hrec_deriv2
    split_ifs at hnode ⊢ <;> linarith

/-- Explicit `s`-stage Butcher tableau `(A, b, c)` realizing the `s`-stage RKG2 method. -/
noncomputable def rkg2Tableau (s : ℕ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ rkg2MatrixRaw s i.val j.val
  weights := fun i ↦ rkg2MatrixRaw s s i.val
  nodes := fun i ↦ rkg2Node s i.val

/-- Definitional unfolding of `NumericalAnalysis.rkg2Tableau`. -/
lemma rkg2Tableau_def (s : ℕ) :
    rkg2Tableau s =
      ⟨Matrix.of fun i j ↦ rkg2MatrixRaw s i.val j.val,
        fun i ↦ rkg2MatrixRaw s s i.val, fun i ↦ rkg2Node s i.val⟩ := by rfl

@[simp, grind =]
lemma rkg2Tableau_matrix_apply (s : ℕ) (i j : Fin s) :
    (rkg2Tableau s).matrix i j = rkg2MatrixRaw s i.val j.val := by rfl

@[simp, grind =]
lemma rkg2Tableau_weights_apply (s : ℕ) (i : Fin s) :
    (rkg2Tableau s).weights i = rkg2MatrixRaw s s i.val := by rfl

@[simp, grind =]
lemma rkg2Tableau_nodes_apply (s : ℕ) (i : Fin s) :
    (rkg2Tableau s).nodes i = rkg2Node s i.val := by rfl

/-- The RKG2 Butcher tableau is strictly lower-triangular (`IsExplicit`). -/
theorem rkg2Tableau_isExplicit (s : ℕ) : (rkg2Tableau s).IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  rw [rkg2Tableau_matrix_apply]
  exact rkg2MatrixRaw_eq_zero_of_le s i.val j.val (Fin.le_def.mp hij)

/-- The RKG2 Butcher tableau is node-consistent (`IsNodeConsistent`) for every `s ≥ 2`. -/
theorem rkg2Tableau_isNodeConsistent {s : ℕ} (hs : 2 ≤ s) :
    (rkg2Tableau s).IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [rkg2Tableau_nodes_apply]
  have hsum : (∑ j : Fin s, (rkg2Tableau s).matrix i j) =
      ∑ k ∈ Finset.range i.val, rkg2MatrixRaw s i.val k := by
    simp_rw [rkg2Tableau_matrix_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ rkg2MatrixRaw s i.val k) s]
    symm
    refine Finset.sum_subset (Finset.range_mono i.isLt.le) fun k hk hki ↦ ?_
    rw [Finset.mem_range] at hk hki
    exact rkg2MatrixRaw_eq_zero_of_le s i.val k (Nat.le_of_not_lt hki)
  rw [hsum]
  exact (sum_rkg2MatrixRaw_eq_node hs i.val).symm

/-- Order-1 condition for `rkg2Tableau s` (`s ≥ 2`). -/
theorem rkg2Tableau_isOrderOne {s : ℕ} (hs : 2 ≤ s) : (rkg2Tableau s).IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff]
  have hsum : (∑ i : Fin s, (rkg2Tableau s).weights i) =
      ∑ k ∈ Finset.range s, rkg2MatrixRaw s s k := by
    simp_rw [rkg2Tableau_weights_apply]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ rkg2MatrixRaw s s k) s
  rw [hsum, sum_rkg2MatrixRaw_eq_node hs s, rkg2Node_self hs]

/-- Classical order-2 Butcher conditions `(rkg2Tableau s).IsOrderTwo` for every `s ≥ 2`. -/
theorem rkg2Tableau_isOrderTwo {s : ℕ} (hs : 2 ≤ s) : (rkg2Tableau s).IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff]
  refine ⟨rkg2Tableau_isOrderOne hs, ?_⟩
  have hsum : (∑ i : Fin s, (rkg2Tableau s).weights i * (rkg2Tableau s).nodes i) =
      ∑ k ∈ Finset.range s, rkg2MatrixRaw s s k * rkg2Node s k := by
    simp_rw [rkg2Tableau_weights_apply, rkg2Tableau_nodes_apply]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ rkg2MatrixRaw s s k * rkg2Node s k) s
  rw [hsum, sum_rkg2MatrixRaw_mul_node_eq hs s, ite_eq_right (by omega), rkg2Node_self hs]
  norm_num

/-- Full Butcher-tree order-2 theorem `(rkg2Tableau s).IsOrder 2` for every `s ≥ 2`. -/
theorem rkg2Tableau_isOrder_two {s : ℕ} (hs : 2 ≤ s) : (rkg2Tableau s).IsOrder 2 :=
  (ButcherTableau.isOrder_two_iff_isOrderTwo (rkg2Tableau_isNodeConsistent hs)).mpr
    (rkg2Tableau_isOrderTwo hs)

private lemma rkg2Stages_eq_sum_matrixRaw {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (j : ℕ) :
    rkg2Stages s f t₀ h y₀ j =
      y₀ + h • ∑ k ∈ Finset.range j,
        rkg2MatrixRaw s j k •
          f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [rkg2Stages_one, Finset.sum_range_one, rkg2MatrixRaw, ↓reduceIte, rkg2Node_zero,
      mul_zero, add_zero, rkg2Stages_zero, smul_smul]
  | more m ih0 ih1 =>
    rw [rkg2Stages_add_two]
    set S1 : E := ∑ k ∈ Finset.range (m + 1),
      rkg2MatrixRaw s (m + 1) k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)
    set S0 : E := ∑ k ∈ Finset.range m,
      rkg2MatrixRaw s m k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)
    nth_rw 1 [ih1]
    rw [ih0]
    have hsplit : (∑ k ∈ Finset.range (m + 2),
        rkg2MatrixRaw s (m + 2) k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) =
        (∑ k ∈ Finset.range (m + 1),
          rkg2MatrixRaw s (m + 2) k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) +
        rkg2MuTilde s (m + 2) •
          f (t₀ + h * rkg2Node s (m + 1)) (rkg2Stages s f t₀ h y₀ (m + 1)) := by
      rw [Finset.sum_range_succ]
      simp [rkg2MatrixRaw]
    have hprev : ∀ k ∈ Finset.range (m + 1),
        rkg2MatrixRaw s (m + 2) k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k) =
          (rkg2Mu (m + 2) * rkg2MatrixRaw s (m + 1) k) •
            f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k) +
          (rkg2Nu (m + 2) * rkg2MatrixRaw s m k) •
            f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k) +
          (if k = 0 then rkg2GammaTilde s (m + 2) else 0) •
            f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k) := fun k hk ↦ by
      have hk1 : k < m + 1 := Finset.mem_range.mp hk
      have hk2 : k < m + 2 := by omega
      have hkne : k ≠ m + 1 := by omega
      simp only [rkg2MatrixRaw, hk2, hkne, ↓reduceIte, add_smul]
    have hS0_pad : (∑ k ∈ Finset.range (m + 1),
        (rkg2Nu (m + 2) * rkg2MatrixRaw s m k) •
          f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) = rkg2Nu (m + 2) • S0 := by
      rw [Finset.sum_range_succ, rkg2MatrixRaw_eq_zero_of_le s m m le_rfl, mul_zero, zero_smul,
        add_zero]
      simp_rw [← smul_smul, ← Finset.smul_sum]
      rfl
    have hS1_eq : (∑ k ∈ Finset.range (m + 1),
        (rkg2Mu (m + 2) * rkg2MatrixRaw s (m + 1) k) •
          f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) = rkg2Mu (m + 2) • S1 := by
      simp_rw [← smul_smul, ← Finset.smul_sum]
      rfl
    have hg_eq : (∑ k ∈ Finset.range (m + 1),
        (if k = 0 then rkg2GammaTilde s (m + 2) else 0) •
          f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) =
        rkg2GammaTilde s (m + 2) • f t₀ y₀ := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))
    rw [hsplit, Finset.sum_congr rfl hprev, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hS1_eq, hS0_pad, hg_eq]
    simp only [smul_add, smul_smul, sub_smul, one_smul, mul_comm h]
    abel

/-- Exact correspondence between `(rkg2Tableau s).explicitStagesNonauto` and `rkg2Stages` for
every `s : ℕ` and stage `i : Fin s`. -/
theorem rkg2Tableau_explicitStagesNonauto_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (i : Fin s) :
    (rkg2Tableau s).explicitStagesNonauto f t₀ h y₀ i = rkg2Stages s f t₀ h y₀ i.val := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.val = k →
      (rkg2Tableau s).explicitStagesNonauto f t₀ h y₀ m = rkg2Stages s f t₀ h y₀ m.val from
    hrec i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [ButcherTableau.explicitStagesNonauto_apply, rkg2Stages_eq_sum_matrixRaw]
    congr 2
    rw [Finset.sum_fin_eq_sum_range]
    symm
    calc ∑ r ∈ Finset.range m.val, rkg2MatrixRaw s m.val r •
          f (t₀ + h * rkg2Node s r) (rkg2Stages s f t₀ h y₀ r)
        = ∑ r ∈ Finset.range s, if r < m.val then
            rkg2MatrixRaw s m.val r •
              f (t₀ + h * rkg2Node s r) (rkg2Stages s f t₀ h y₀ r) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      _ = ∑ r ∈ Finset.range s, if hr : r < s then
            (if r < m.val then (rkg2Tableau s).matrix m ⟨r, hr⟩ •
              f (t₀ + h * (rkg2Tableau s).nodes ⟨r, hr⟩)
                ((rkg2Tableau s).explicitStagesNonauto f t₀ h y₀ ⟨r, hr⟩) else 0) else 0 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' : r < s := Finset.mem_range.mp hr
          simp only [hr', ↓reduceDIte]
          split_ifs with hrm
          · have hih := ih r (hm ▸ hrm) ⟨r, hr'⟩ rfl
            simp only [rkg2Tableau_matrix_apply, rkg2Tableau_nodes_apply]
            rw [hih]
          · rfl

/-- Exact equivalence between the non-autonomous explicit Butcher step of `rkg2Tableau s` and the
three-term `rkg2Step` recursion for every `s : ℕ`. -/
theorem rkg2Tableau_explicitStepNonauto_eq_rkg2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    (rkg2Tableau s).explicitStepNonauto f t₀ h y₀ = rkg2Step s f t₀ h y₀ := by
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, rkg2Step_def, rkg2Stages_eq_sum_matrixRaw]
  congr 2
  simp_rw [rkg2Tableau_weights_apply, rkg2Tableau_nodes_apply,
    rkg2Tableau_explicitStagesNonauto_eq]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ rkg2MatrixRaw s s k • f (t₀ + h * rkg2Node s k) (rkg2Stages s f t₀ h y₀ k)) s

/-- Autonomous specialization: `(rkg2Tableau s).explicitStep f h y₀ =
rkg2Step s (fun _ ↦ f) 0 h y₀`. -/
theorem rkg2Tableau_explicitStep_eq_rkg2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (f : E → E) (h : ℝ) (y₀ : E) :
    (rkg2Tableau s).explicitStep f h y₀ = rkg2Step s (fun _ ↦ f) 0 h y₀ := by
  rw [← ButcherTableau.explicitStepNonauto_const (rkg2Tableau s) f 0 h y₀,
    rkg2Tableau_explicitStepNonauto_eq_rkg2Step]

/-! ### Base-Case and Stiffness Witnesses -/

/-- Base-case witness: the two-stage RKG2 stability limit is `2`, with boundary value `R₂(-2) = 1`
and interior contraction `R₂(-1) = 1 / 2`. -/
theorem rkg2StabilityLimit_two :
    rkg2StabilityLimit 2 = 2 ∧
      rkg2StabilityPoly 2 (-2) = 1 ∧
      rkg2StabilityPoly 2 (-1) = 1 / 2 := by
  refine ⟨by rw [rkg2StabilityLimit_def]; norm_num, ?_, ?_⟩
  · rw [rkg2StabilityPoly_def, rkg2StagePoly_def, rkg2A_two, rkg2B_two, rkg2W1_def]
    have hev : (gegenbauerPoly ℝ (3 / 2) 2).eval
        (1 + 6 / ((((2 : ℕ) : ℝ) + 4) * (((2 : ℕ) : ℝ) - 1)) * (-2)) = 6 := by
      rw [gegenbauerPoly_add_two]
      simp only [gegenbauerPoly_zero, eval_sub, eval_mul, eval_C, eval_X, mul_one,
        Nat.cast_ofNat, Nat.cast_zero]
      norm_num
    rw [hev]
    norm_num
  · rw [rkg2StabilityPoly_def, rkg2StagePoly_def, rkg2A_two, rkg2B_two, rkg2W1_def]
    have hev : (gegenbauerPoly ℝ (3 / 2) 2).eval
        (1 + 6 / ((((2 : ℕ) : ℝ) + 4) * (((2 : ℕ) : ℝ) - 1)) * (-1)) = -3 / 2 := by
      rw [gegenbauerPoly_add_two]
      simp only [gegenbauerPoly_zero, eval_sub, eval_mul, eval_C, eval_X, mul_one,
        Nat.cast_ofNat, Nat.cast_zero]
      norm_num
    rw [hev]
    norm_num

/-- Concrete stiffness witness at `s = 4`: for the stiff step `h * λ = -2` (outside Euler's
stability region since `|1 + (-2)| = 1` and `|1 + (-2)| < 1` fails), 4-stage RKG2 has
`ℓ₄ = 8`, `-2 ∈ [-8, 0]`, and `|R₄(-2)| ≤ 1`. -/
theorem rkg2_stiff_step_contraction_witness :
    rkg2StabilityLimit 4 = 8 ∧
      ((-2 : ℝ) ∈ Set.Icc (-rkg2StabilityLimit 4) 0) ∧
      |rkg2StabilityPoly 4 (-2)| ≤ 1 ∧
      ¬ ‖(1 : ℂ) + (-2 : ℂ)‖ < 1 := by
  refine ⟨by rw [rkg2StabilityLimit_def]; norm_num, ?_, ?_, ?_⟩
  · rw [rkg2StabilityLimit_def]; norm_num
  · exact abs_rkg2StabilityPoly_le_one (by decide : 2 ≤ 4)
      (by rw [rkg2StabilityLimit_def]; norm_num)
  · norm_num

end NumericalAnalysis
