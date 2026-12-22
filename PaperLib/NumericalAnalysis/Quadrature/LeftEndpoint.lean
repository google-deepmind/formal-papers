/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.Quadrature.RightEndpoint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Composite Left-Endpoint Rectangular Quadrature

Reusable numerical integration infrastructure for the composite left-endpoint rectangular
quadrature rule on compact real intervals $[a, b]$ ($a \le b$ or $a < b$), with canonical
specializations to $[0, T]$ and $[0, 1]$ and bridges to right-endpoint and trapezoidal rules:

1. **Uniform grids and left-endpoint nodes**: `Quadrature.leftEndpointStep` and
   `Quadrature.leftEndpointNode`, with positivity, monotonicity, interval membership, and bridges
   to right-endpoint, $[0, T]$, and trapezoidal grids.
2. **Composite sums, prefix-grid `Finset.range` formulas, trapezoidal bridges, and residuals**:
   `Quadrature.compositeLeftEndpointSum`, `Quadrature.leftEndpointQuadrature`,
   `Quadrature.compositeLeftEndpointResidual`, and `Quadrature.leftEndpointQuadratureResidual`.
3. **Peano kernel and interior mean-value residual**: `Quadrature.single_panel_leftEndpoint_peano`,
   `Quadrature.compositeLeftEndpointResidual_eq_sum_integral`, and interior-point mean-value
   representations `Quadrature.exists_compositeLeftEndpointResidual_eq` and
   `Quadrature.exists_leftEndpointQuadratureResidual_eq`.
4. **$C^1$, Lipschitz, and $C^2$ Euler–Maclaurin bounds**: $O(J^{-1})$ bounds with sharp constant
   $1/2$ and the $C^2$ Euler–Maclaurin $O(J^{-2})$ bound with sharp constant $1/12$.
5. **Sharpness witnesses**: exact evaluations on $f(t) = t$ (saturating $1/2$, strictly positive
   for $a < b$) and on $f(t) = t^2$ over $[0, 1]$ (saturating $1/12$).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Quadrature.leftEndpointStep`, `Quadrature.leftEndpointNode`: uniform panel step size and
  left-endpoint nodes on $[a, b]$.
- `Quadrature.compositeLeftEndpointSum`, `Quadrature.leftEndpointQuadrature`: $J$-panel composite
  left-endpoint quadrature sums on $[a, b]$ and $[0, T]$.
- `Quadrature.compositeLeftEndpointResidual`, `Quadrature.leftEndpointQuadratureResidual`:
  quadrature residuals on $[a, b]$ and $[0, T]$.

## Main results

- `Quadrature.rightEndpointNode_sub_leftEndpointNode`,
  `Quadrature.leftEndpointNode_eq_trapezoidalNode`,
  `Quadrature.compositeLeftEndpointSum_add_natCast_mul`,
  `Quadrature.compositeLeftEndpointSum_unit_eq_range`,
  `Quadrature.compositeRightEndpointSum_sub_compositeLeftEndpointSum`,
  `Quadrature.compositeTrapezoidal_eq_avg_left_right`,
  `Quadrature.compositeTrapezoidal_sub_compositeLeftEndpointSum`: grid bridges, prefix-grid
  `Finset.range` representations, and right-endpoint / trapezoidal algebraic identities.
- `Quadrature.integral_eq_compositeLeftEndpointSum_add_residual`,
  `Quadrature.integral_eq_leftEndpointQuadrature_add_residual`,
  `Quadrature.single_panel_leftEndpoint_peano`,
  `Quadrature.compositeLeftEndpointResidual_eq_sum_integral`,
  `Quadrature.exists_compositeLeftEndpointResidual_eq`,
  `Quadrature.exists_leftEndpointQuadratureResidual_eq`: Peano kernel and interior mean-value
  residual representations.
- `Quadrature.abs_compositeLeftEndpointResidual_le_of_hasDerivAt`,
  `Quadrature.abs_leftEndpointQuadratureResidual_le_of_hasDerivAt`,
  `Quadrature.abs_compositeLeftEndpointResidual_le_of_contDiffOn_one`,
  `Quadrature.abs_leftEndpointQuadratureResidual_le_of_contDiffOn_one`,
  `Quadrature.abs_compositeLeftEndpointResidual_le_of_lipschitz`,
  `Quadrature.abs_compositeLeftEndpointResidual_le_of_lipschitzOnWith`,
  `Quadrature.abs_leftEndpointQuadratureResidual_le_of_lipschitzOnWith`,
  `Quadrature.abs_compositeLeftEndpointResidual_sub_endpoint_le`,
  `Quadrature.abs_leftEndpointQuadratureResidual_sub_endpoint_le`: $C^1$, Lipschitz, and $C^2$
  Euler–Maclaurin residual bounds.
- `Quadrature.compositeLeftEndpointResidual_id`, `Quadrature.leftEndpointQuadratureResidual_id`,
  `Quadrature.compositeLeftEndpointResidual_id_pos`,
  `Quadrature.abs_compositeLeftEndpointResidual_id`,
  `Quadrature.compositeLeftEndpointResidual_sq_unit_sub_endpoint`: linear and quadratic sharpness
  witnesses.

## References

- P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press,
  Orlando, FL, 1984, Chapters 2 and 4.
- K. E. Atkinson, *An Introduction to Numerical Analysis*, 2nd ed., John Wiley & Sons, New York,
  1989, Chapter 5.
- J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics **12**, Springer-Verlag, New York, 2002, Chapter 3.
* Maurizio Ceseri, Roberto Natalini, Mario Pezzella, *An Integro-differential Model of Cadmium
  Yellow Photodegradation*, arXiv:2411.06997 (2024) (source licensed under CC BY 4.0).

## Tags

numerical integration, composite left-endpoint rule, rectangular quadrature, Peano kernel,
Euler-Maclaurin
-/

public section

noncomputable section

namespace Quadrature

open scoped BigOperators
open MeasureTheory Set

/-! ### Uniform Partition, Step Sizes, and Left-Endpoint Nodes -/

/-- The uniform panel width $(b - a) / J$ for a $J$-panel partition of $[a, b]$, vanishing at
$J = 0$. -/
@[expose] def leftEndpointStep (a b : ℝ) (J : ℕ) : ℝ := (b - a) / (J : ℝ)

theorem leftEndpointStep_def (a b : ℝ) (J : ℕ) : leftEndpointStep a b J = (b - a) / (J : ℝ) := rfl

@[simp, grind =] theorem leftEndpointStep_zero_steps (a b : ℝ) : leftEndpointStep a b 0 = 0 := by
  simp [leftEndpointStep_def]

@[simp, grind =] theorem leftEndpointStep_self (a : ℝ) (J : ℕ) : leftEndpointStep a a J = 0 := by
  simp [leftEndpointStep_def]

@[simp, grind =] theorem leftEndpointStep_one (a b : ℝ) : leftEndpointStep a b 1 = b - a := by
  simp [leftEndpointStep_def]

@[simp, grind =] theorem leftEndpointStep_zero_left (T : ℝ) (J : ℕ) :
    leftEndpointStep 0 T J = uniformTimeStep T J := by
  simp [leftEndpointStep_def, uniformTimeStep_def]

/-- `Quadrature.leftEndpointStep` agrees with `Quadrature.rightEndpointStep`. -/
theorem leftEndpointStep_eq_rightEndpointStep (a b : ℝ) (J : ℕ) :
    leftEndpointStep a b J = rightEndpointStep a b J := by
  rw [leftEndpointStep_def, rightEndpointStep_def]

/-- `Quadrature.leftEndpointStep` agrees with `intervalIntegral.trapezoidalStep`. -/
theorem leftEndpointStep_eq_trapezoidalStep (a b : ℝ) (J : ℕ) :
    leftEndpointStep a b J = intervalIntegral.trapezoidalStep a b J := by
  rw [leftEndpointStep_def, intervalIntegral.trapezoidalStep_def]

/-- Nonnegativity of `Quadrature.leftEndpointStep` for $a \le b$. -/
theorem leftEndpointStep_nonneg {a b : ℝ} {J : ℕ} (hab : a ≤ b) : 0 ≤ leftEndpointStep a b J :=
  div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg J)

/-- Strict positivity of `Quadrature.leftEndpointStep` for $a < b$ and $J > 0$. -/
theorem leftEndpointStep_pos {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J) :
    0 < leftEndpointStep a b J := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hJ)

/-- Multiplying `Quadrature.leftEndpointStep a b J` by $J > 0$ recovers $b - a$. -/
theorem natCast_mul_leftEndpointStep {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    (J : ℝ) * leftEndpointStep a b J = b - a := by
  rw [leftEndpointStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hJ.ne')]

/-- Algebraic equivalence between $M (b - a) h / 2$ and $M (b - a)^2 / (2 J)$. -/
theorem mul_leftEndpointStep_div_two_eq (M a b : ℝ) (J : ℕ) :
    M * (b - a) * leftEndpointStep a b J / 2 = M * (b - a) ^ 2 / (2 * (J : ℝ)) := by
  rw [leftEndpointStep_def]; ring

/-- The $j$-th left-endpoint quadrature node $a + j (b - a) / J$ for $j \in \mathrm{Fin}\,J$ on
$[a, b]$. -/
@[expose] def leftEndpointNode (a b : ℝ) (J : ℕ) (j : Fin J) : ℝ :=
  a + (j.val : ℝ) * leftEndpointStep a b J

theorem leftEndpointNode_def (a b : ℝ) (J : ℕ) (j : Fin J) :
    leftEndpointNode a b J j = a + (j.val : ℝ) * leftEndpointStep a b J := rfl

@[simp, grind =] theorem leftEndpointNode_self (a : ℝ) (J : ℕ) (j : Fin J) :
    leftEndpointNode a a J j = a := by simp [leftEndpointNode_def]

/-- The initial left-endpoint node $j = 0$ equals $a$ whenever $J > 0$. -/
@[simp, grind =] theorem leftEndpointNode_first {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    leftEndpointNode a b J ⟨0, hJ⟩ = a := by simp [leftEndpointNode_def]

/-- For $a < b$, every left-endpoint node lies in $[a, b)$. -/
theorem leftEndpointNode_mem_Ico {a b : ℝ} {J : ℕ} (hab : a < b) (j : Fin J) :
    leftEndpointNode a b J j ∈ Ico a b := by
  have hJ : 0 < J := Nat.zero_lt_of_lt j.isLt
  have hmul := mul_lt_mul_of_pos_right (show (j.val : ℝ) < (J : ℝ) by exact_mod_cast j.isLt)
    (leftEndpointStep_pos hab hJ)
  rw [natCast_mul_leftEndpointStep hJ] at hmul; rw [leftEndpointNode_def]
  exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.val, leftEndpointStep_pos hab hJ], by linarith⟩

/-- For $a \le b$, every left-endpoint node lies in $[a, b]$. -/
theorem leftEndpointNode_mem_Icc {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    leftEndpointNode a b J j ∈ Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact Ico_subset_Icc_self (leftEndpointNode_mem_Ico hlt j)

/-- Monotonicity of `Quadrature.leftEndpointNode` for $a \le b$. -/
theorem leftEndpointNode_mono {a b : ℝ} {J : ℕ} (hab : a ≤ b) :
    Monotone (leftEndpointNode a b J) := fun i j hij ↦ by
  rw [leftEndpointNode_def, leftEndpointNode_def]
  have hle : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
  gcongr; exact leftEndpointStep_nonneg hab

/-- Strict monotonicity of `Quadrature.leftEndpointNode` for $a < b$. -/
theorem leftEndpointNode_strictMono {a b : ℝ} {J : ℕ} (hab : a < b) :
    StrictMono (leftEndpointNode a b J) := fun i j hij ↦ by
  rw [leftEndpointNode_def, leftEndpointNode_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
    (leftEndpointStep_pos hab (Nat.zero_lt_of_lt j.isLt))]

/-- Each panel's right-endpoint and left-endpoint nodes differ by `Quadrature.leftEndpointStep`. -/
theorem rightEndpointNode_sub_leftEndpointNode (a b : ℝ) (J : ℕ) (j : Fin J) :
    rightEndpointNode a b J j - leftEndpointNode a b J j = leftEndpointStep a b J := by
  rw [rightEndpointNode_def, leftEndpointNode_def, ← leftEndpointStep_eq_rightEndpointStep]
  push_cast; ring

/-- Each left-endpoint node precedes the corresponding right-endpoint node when $a \le b$. -/
theorem leftEndpointNode_le_rightEndpointNode {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    leftEndpointNode a b J j ≤ rightEndpointNode a b J j := by
  linarith [rightEndpointNode_sub_leftEndpointNode a b J j, leftEndpointStep_nonneg (J := J) hab]

/-- Bridge from `Quadrature.leftEndpointNode` to `intervalIntegral.trapezoidalNode`. -/
theorem leftEndpointNode_eq_trapezoidalNode (a b : ℝ) (J : ℕ) (j : Fin J) :
    leftEndpointNode a b J j = intervalIntegral.trapezoidalNode a b J j.val := by
  rw [leftEndpointNode_def, intervalIntegral.trapezoidalNode_def,
    leftEndpointStep_eq_trapezoidalStep]

/-- Specialization of `Quadrature.leftEndpointNode` on $[0, T]$ to `Quadrature.uniformGridPoint`.
-/
theorem leftEndpointNode_zero_left (T : ℝ) (J : ℕ) (j : Fin J) :
    leftEndpointNode 0 T J j = uniformGridPoint T J j.val := by
  rw [leftEndpointNode_def, uniformGridPoint_def, leftEndpointStep_zero_left, zero_add]

/-! ### Composite Left-Endpoint Sums, Range Formulas, and Trapezoidal Bridges -/

/-- The $J$-panel composite left-endpoint rectangular quadrature sum of $f$ over $[a, b]$:
$\frac{b - a}{J} \sum_{j = 0}^{J - 1} f(a + j (b - a) / J)$, vanishing at $J = 0$. -/
@[expose] def compositeLeftEndpointSum (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) : ℝ :=
  leftEndpointStep a b J * ∑ j : Fin J, f (leftEndpointNode a b J j)

theorem compositeLeftEndpointSum_def (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum f a b J =
      leftEndpointStep a b J * ∑ j : Fin J, f (leftEndpointNode a b J j) := rfl

@[simp, grind =] theorem compositeLeftEndpointSum_zero_steps (f : ℝ → ℝ) (a b : ℝ) :
    compositeLeftEndpointSum f a b 0 = 0 := by simp [compositeLeftEndpointSum_def]

@[simp, grind =] theorem compositeLeftEndpointSum_self (f : ℝ → ℝ) (a : ℝ) (J : ℕ) :
    compositeLeftEndpointSum f a a J = 0 := by simp [compositeLeftEndpointSum_def]

@[simp, grind =] theorem compositeLeftEndpointSum_one (f : ℝ → ℝ) (a b : ℝ) :
    compositeLeftEndpointSum f a b 1 = (b - a) * f a := by
  simp [compositeLeftEndpointSum_def, leftEndpointNode_def]

@[simp, grind =] theorem compositeLeftEndpointSum_zero (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum 0 a b J = 0 := by simp [compositeLeftEndpointSum_def]

@[simp, grind =] theorem compositeLeftEndpointSum_fun_zero (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum (fun _ ↦ 0) a b J = 0 := by simp [compositeLeftEndpointSum_def]

@[simp] theorem compositeLeftEndpointSum_neg (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum (fun t ↦ -f t) a b J = -compositeLeftEndpointSum f a b J := by
  simp [compositeLeftEndpointSum_def]

/-- The $J$-panel composite left-endpoint sum integrates constants exactly for $J > 0$. -/
theorem compositeLeftEndpointSum_const (c a b : ℝ) {J : ℕ} (hJ : 0 < J) :
    compositeLeftEndpointSum (fun _ ↦ c) a b J = (b - a) * c := by
  rw [compositeLeftEndpointSum_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, mul_comm (leftEndpointStep a b J), natCast_mul_leftEndpointStep hJ]

@[simp] theorem compositeLeftEndpointSum_add (f g : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum (fun t ↦ f t + g t) a b J =
      compositeLeftEndpointSum f a b J + compositeLeftEndpointSum g a b J := by
  simp only [compositeLeftEndpointSum_def, Finset.sum_add_distrib, mul_add]

@[simp] theorem compositeLeftEndpointSum_sub (f g : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum (fun t ↦ f t - g t) a b J =
      compositeLeftEndpointSum f a b J - compositeLeftEndpointSum g a b J := by
  simp only [compositeLeftEndpointSum_def, Finset.sum_sub_distrib, mul_sub]

@[simp] theorem compositeLeftEndpointSum_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointSum (fun t ↦ c * f t) a b J = c * compositeLeftEndpointSum f a b J := by
  rw [compositeLeftEndpointSum_def, compositeLeftEndpointSum_def, ← Finset.mul_sum]; ring

/-- Two functions agreeing on $[a, b]$ ($a \le b$) have equal composite left-endpoint sums. -/
theorem compositeLeftEndpointSum_congr {f g : ℝ → ℝ} {a b : ℝ} {J : ℕ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, f t = g t) :
    compositeLeftEndpointSum f a b J = compositeLeftEndpointSum g a b J := by
  rw [compositeLeftEndpointSum_def, compositeLeftEndpointSum_def]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ hfg _ (leftEndpointNode_mem_Icc hab j))

/-- Monotonicity of `Quadrature.compositeLeftEndpointSum` for $a \le b$. -/
theorem compositeLeftEndpointSum_mono {f g : ℝ → ℝ} {a b : ℝ} {J : ℕ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, f t ≤ g t) :
    compositeLeftEndpointSum f a b J ≤ compositeLeftEndpointSum g a b J :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ hfg _ (leftEndpointNode_mem_Icc hab j))
    (leftEndpointStep_nonneg hab)

/-- Nonnegativity of `Quadrature.compositeLeftEndpointSum` when $a \le b$ and $f \ge 0$ on
$[a, b]$. -/
theorem compositeLeftEndpointSum_nonneg {f : ℝ → ℝ} {a b : ℝ} {J : ℕ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ compositeLeftEndpointSum f a b J := by
  simpa only [compositeLeftEndpointSum_fun_zero] using
    compositeLeftEndpointSum_mono (f := fun _ ↦ 0) hab hf

/-- Uniform magnitude bound for `Quadrature.compositeLeftEndpointSum` on $[a, b]$ ($a \le b$). -/
theorem abs_compositeLeftEndpointSum_le {f : ℝ → ℝ} {a b M : ℝ} {J : ℕ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, |f t| ≤ M) : |compositeLeftEndpointSum f a b J| ≤ (b - a) * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf a (left_mem_Icc.mpr hab))
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simpa using mul_nonneg (sub_nonneg.mpr hab) hM
  · have hh : 0 ≤ leftEndpointStep a b J := leftEndpointStep_nonneg hab
    rw [compositeLeftEndpointSum_def, abs_mul, abs_of_nonneg hh]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hf _ (leftEndpointNode_mem_Icc hab j))) hh).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_comm (leftEndpointStep a b J), natCast_mul_leftEndpointStep hJ]

/-- Uniform perturbation stability of `Quadrature.compositeLeftEndpointSum` on $[a, b]$
($a \le b$). -/
theorem abs_compositeLeftEndpointSum_sub_le {f g : ℝ → ℝ} {a b ε : ℝ} {J : ℕ} (hab : a ≤ b)
    (hfg : ∀ t ∈ Icc a b, |f t - g t| ≤ ε) :
    |compositeLeftEndpointSum f a b J - compositeLeftEndpointSum g a b J| ≤ (b - a) * ε := by
  rw [← compositeLeftEndpointSum_sub]; exact abs_compositeLeftEndpointSum_le hab hfg

/-- **Prefix-grid `Finset.range` representation**: for every $j \in \mathbb{N}$ (including $j = 0$)
and all $a, h \in \mathbb{R}$,
$Q_j^{\mathrm{L}}(f; a, a + j h) = h \sum_{r = 0}^{j - 1} f(a + r h)$. -/
theorem compositeLeftEndpointSum_add_natCast_mul (f : ℝ → ℝ) (a h : ℝ) (j : ℕ) :
    compositeLeftEndpointSum f a (a + (j : ℝ) * h) j =
      h * ∑ r ∈ Finset.range j, f (a + (r : ℝ) * h) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hstep : leftEndpointStep a (a + (j : ℝ) * h) j = h := by
      rw [leftEndpointStep_def, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hj.ne')]
    rw [compositeLeftEndpointSum_def, hstep, ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [leftEndpointNode_def, hstep])

/-- **Unit-interval `Finset.range` representation** for $J > 0$:
$Q_J^{\mathrm{L}}(f; 0, 1) = \frac{1}{J} \sum_{r = 0}^{J - 1} f(r / J)$. -/
theorem compositeLeftEndpointSum_unit_eq_range (f : ℝ → ℝ) {J : ℕ} (hJ : 0 < J) :
    compositeLeftEndpointSum f 0 1 J =
      (1 / (J : ℝ)) * ∑ r ∈ Finset.range J, f ((r : ℝ) / (J : ℝ)) := by
  conv_lhs => rw [show (1 : ℝ) = 0 + (J : ℝ) * (1 / (J : ℝ)) by
    rw [zero_add, mul_one_div_cancel (Nat.cast_ne_zero.mpr hJ.ne')]]
  rw [compositeLeftEndpointSum_add_natCast_mul]
  exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by rw [zero_add, mul_one_div])

private lemma rightEndpointNode_eq_trapezoidalNode_succ (a b : ℝ) (J : ℕ) (j : Fin J) :
    rightEndpointNode a b J j = intervalIntegral.trapezoidalNode a b J (j.val + 1) := by
  rw [rightEndpointNode_def, intervalIntegral.trapezoidalNode_def,
    ← leftEndpointStep_eq_rightEndpointStep, leftEndpointStep_eq_trapezoidalStep]

/-- **Right-minus-left telescoping identity**: for $J > 0$,
$Q_J^{\mathrm{R}}(f; a, b) - Q_J^{\mathrm{L}}(f; a, b) = h (f(b) - f(a))$. -/
theorem compositeRightEndpointSum_sub_compositeLeftEndpointSum (f : ℝ → ℝ) (a b : ℝ)
    {J : ℕ} (hJ : 0 < J) :
    compositeRightEndpointSum a b J f - compositeLeftEndpointSum f a b J =
      leftEndpointStep a b J * (f b - f a) := by
  simp_rw [compositeRightEndpointSum_def, compositeLeftEndpointSum_def,
    ← leftEndpointStep_eq_rightEndpointStep, rightEndpointNode_eq_trapezoidalNode_succ,
    leftEndpointNode_eq_trapezoidalNode]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (intervalIntegral.trapezoidalNode a b J (k + 1))),
    Fin.sum_univ_eq_sum_range (fun k ↦ f (intervalIntegral.trapezoidalNode a b J k)),
    ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun k ↦ f (intervalIntegral.trapezoidalNode a b J k)) J,
    intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hJ.ne']

/-- **Composite trapezoidal rule as the average of left- and right-endpoint sums** for all
$J \in \mathbb{N}$. -/
theorem compositeTrapezoidal_eq_avg_left_right (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    intervalIntegral.compositeTrapezoidal f a b J =
      (compositeLeftEndpointSum f a b J + compositeRightEndpointSum a b J f) / 2 := by
  simp_rw [intervalIntegral.compositeTrapezoidal_def, compositeLeftEndpointSum_def,
    compositeRightEndpointSum_def, ← leftEndpointStep_eq_rightEndpointStep,
    leftEndpointNode_eq_trapezoidalNode, rightEndpointNode_eq_trapezoidalNode_succ]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ f (intervalIntegral.trapezoidalNode a b J k)),
    Fin.sum_univ_eq_sum_range (fun k ↦ f (intervalIntegral.trapezoidalNode a b J (k + 1))),
    ← mul_add, ← div_mul_eq_mul_div, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.trapezoidalRule_def, intervalIntegral.trapezoidalNode_succ_sub,
    leftEndpointStep_eq_trapezoidalStep]

/-- **Difference between composite trapezoidal and composite left-endpoint sums**: for $J > 0$,
$T_J(f; a, b) - Q_J^{\mathrm{L}}(f; a, b) = \frac{h}{2}(f(b) - f(a))$. -/
theorem compositeTrapezoidal_sub_compositeLeftEndpointSum (f : ℝ → ℝ) (a b : ℝ)
    {J : ℕ} (hJ : 0 < J) :
    intervalIntegral.compositeTrapezoidal f a b J - compositeLeftEndpointSum f a b J =
      leftEndpointStep a b J * (f b - f a) / 2 := by
  linarith [compositeTrapezoidal_eq_avg_left_right f a b J,
    compositeRightEndpointSum_sub_compositeLeftEndpointSum f a b hJ]

/-! ### Specializations to $[0, T]$ and Quadrature Residuals -/

/-- The $J$-panel composite left-endpoint quadrature sum of $f$ over $[0, T]$. -/
@[expose] def leftEndpointQuadrature (f : ℝ → ℝ) (T : ℝ) (J : ℕ) : ℝ :=
  compositeLeftEndpointSum f 0 T J

theorem leftEndpointQuadrature_def (f : ℝ → ℝ) (T : ℝ) (J : ℕ) :
    leftEndpointQuadrature f T J = compositeLeftEndpointSum f 0 T J := rfl

/-- Uniform-grid sum formula for `Quadrature.leftEndpointQuadrature` on $[0, T]$. -/
theorem leftEndpointQuadrature_eq_sum (f : ℝ → ℝ) (T : ℝ) (J : ℕ) :
    leftEndpointQuadrature f T J =
      uniformTimeStep T J * ∑ j : Fin J, f (uniformGridPoint T J j.val) := by
  rw [leftEndpointQuadrature_def, compositeLeftEndpointSum_def, leftEndpointStep_zero_left]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [leftEndpointNode_zero_left])

@[simp, grind =] theorem leftEndpointQuadrature_zero_steps (f : ℝ → ℝ) (T : ℝ) :
    leftEndpointQuadrature f T 0 = 0 := by simp [leftEndpointQuadrature_def]

@[simp, grind =] theorem leftEndpointQuadrature_zero_endpoint (f : ℝ → ℝ) (J : ℕ) :
    leftEndpointQuadrature f 0 J = 0 := by simp [leftEndpointQuadrature_def]

@[simp, grind =] theorem leftEndpointQuadrature_one (f : ℝ → ℝ) (T : ℝ) :
    leftEndpointQuadrature f T 1 = T * f 0 := by simp [leftEndpointQuadrature_def]

@[simp, grind =] theorem leftEndpointQuadrature_zero (T : ℝ) (J : ℕ) :
    leftEndpointQuadrature 0 T J = 0 := by simp [leftEndpointQuadrature_def]

/-- Exactness of `Quadrature.leftEndpointQuadrature` on constant functions for $J > 0$. -/
theorem leftEndpointQuadrature_const (c T : ℝ) {J : ℕ} (hJ : 0 < J) :
    leftEndpointQuadrature (fun _ ↦ c) T J = T * c := by
  simpa [leftEndpointQuadrature_def] using compositeLeftEndpointSum_const c 0 T hJ

/-- Congruence of `Quadrature.leftEndpointQuadrature` on $[0, T]$ ($T \ge 0$). -/
theorem leftEndpointQuadrature_congr {f g : ℝ → ℝ} {T : ℝ} {J : ℕ} (hT : 0 ≤ T)
    (hfg : ∀ t ∈ Icc 0 T, f t = g t) :
    leftEndpointQuadrature f T J = leftEndpointQuadrature g T J :=
  compositeLeftEndpointSum_congr hT hfg

/-- Monotonicity of `Quadrature.leftEndpointQuadrature` for $T \ge 0$. -/
theorem leftEndpointQuadrature_mono {f g : ℝ → ℝ} {T : ℝ} {J : ℕ} (hT : 0 ≤ T)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t) :
    leftEndpointQuadrature f T J ≤ leftEndpointQuadrature g T J :=
  compositeLeftEndpointSum_mono hT hfg

/-- Nonnegativity of `Quadrature.leftEndpointQuadrature` for $T \ge 0$ and $f \ge 0$ on $[0, T]$.
-/
theorem leftEndpointQuadrature_nonneg {f : ℝ → ℝ} {T : ℝ} {J : ℕ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, 0 ≤ f t) : 0 ≤ leftEndpointQuadrature f T J :=
  compositeLeftEndpointSum_nonneg hT hf

/-- Uniform perturbation stability of `Quadrature.leftEndpointQuadrature` on $[0, T]$ ($T \ge 0$).
-/
theorem abs_leftEndpointQuadrature_sub_le {f g : ℝ → ℝ} {T ε : ℝ} {J : ℕ} (hT : 0 ≤ T)
    (hfg : ∀ t ∈ Icc 0 T, |f t - g t| ≤ ε) :
    |leftEndpointQuadrature f T J - leftEndpointQuadrature g T J| ≤ T * ε := by
  simpa [leftEndpointQuadrature_def] using abs_compositeLeftEndpointSum_sub_le hT hfg

/-- The quadrature residual $\int_{[a, b]} f(t)\,\mathrm{d}t - Q_J^{\mathrm{L}}(f; a, b)$ of the
$J$-panel composite left-endpoint rule on $[a, b]$. -/
@[expose] def compositeLeftEndpointResidual (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) : ℝ :=
  (∫ t in Icc a b, f t) - compositeLeftEndpointSum f a b J

theorem compositeLeftEndpointResidual_def (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointResidual f a b J =
      (∫ t in Icc a b, f t) - compositeLeftEndpointSum f a b J := rfl

/-- The quadrature residual $\int_{[0, T]} f(t)\,\mathrm{d}t - Q_J^{\mathrm{L}}(f; 0, T)$ on
$[0, T]$. -/
@[expose] def leftEndpointQuadratureResidual (f : ℝ → ℝ) (T : ℝ) (J : ℕ) : ℝ :=
  compositeLeftEndpointResidual f 0 T J

theorem leftEndpointQuadratureResidual_def (f : ℝ → ℝ) (T : ℝ) (J : ℕ) :
    leftEndpointQuadratureResidual f T J = compositeLeftEndpointResidual f 0 T J := rfl

/-- Characterization of `Quadrature.leftEndpointQuadratureResidual` in terms of
`Quadrature.leftEndpointQuadrature`. -/
theorem leftEndpointQuadratureResidual_eq (f : ℝ → ℝ) (T : ℝ) (J : ℕ) :
    leftEndpointQuadratureResidual f T J =
      (∫ t in Icc 0 T, f t) - leftEndpointQuadrature f T J := rfl

/-- Decomposition of $\int_{[a, b]} f(t)\,\mathrm{d}t$ into the composite left-endpoint sum plus
its residual. -/
theorem integral_eq_compositeLeftEndpointSum_add_residual (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    (∫ t in Icc a b, f t) =
      compositeLeftEndpointSum f a b J + compositeLeftEndpointResidual f a b J := by
  rw [compositeLeftEndpointResidual_def]; ring

/-- Decomposition of $\int_{[0, T]} f(t)\,\mathrm{d}t$ into left-endpoint quadrature plus its
residual. -/
theorem integral_eq_leftEndpointQuadrature_add_residual (f : ℝ → ℝ) (T : ℝ) (J : ℕ) :
    (∫ t in Icc 0 T, f t) =
      leftEndpointQuadrature f T J + leftEndpointQuadratureResidual f T J :=
  integral_eq_compositeLeftEndpointSum_add_residual f 0 T J

/-- Rewrite `Quadrature.compositeLeftEndpointResidual` using `intervalIntegral` for $a \le b$. -/
theorem compositeLeftEndpointResidual_eq_intervalIntegral_sub {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (J : ℕ) :
    compositeLeftEndpointResidual f a b J =
      (∫ t in a..b, f t) - compositeLeftEndpointSum f a b J := by
  rw [compositeLeftEndpointResidual_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Rewrite `Quadrature.leftEndpointQuadratureResidual` using `intervalIntegral` for $T \ge 0$. -/
theorem leftEndpointQuadratureResidual_eq_intervalIntegral_sub {T : ℝ} (hT : 0 ≤ T)
    (f : ℝ → ℝ) (J : ℕ) :
    leftEndpointQuadratureResidual f T J =
      (∫ t in (0 : ℝ)..T, f t) - leftEndpointQuadrature f T J :=
  compositeLeftEndpointResidual_eq_intervalIntegral_sub hT f J

@[simp, grind =] theorem compositeLeftEndpointResidual_self (f : ℝ → ℝ) (a : ℝ) (J : ℕ) :
    compositeLeftEndpointResidual f a a J = 0 := by
  rw [compositeLeftEndpointResidual_eq_intervalIntegral_sub le_rfl]; simp

@[simp, grind =] theorem compositeLeftEndpointResidual_zero (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointResidual 0 a b J = 0 := by simp [compositeLeftEndpointResidual_def]

@[simp] theorem compositeLeftEndpointResidual_neg (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointResidual (fun t ↦ -f t) a b J =
      -compositeLeftEndpointResidual f a b J := by
  rw [compositeLeftEndpointResidual_def, compositeLeftEndpointResidual_def,
    MeasureTheory.integral_neg, compositeLeftEndpointSum_neg]; ring

/-- The composite left-endpoint residual vanishes on constants whenever $a \le b$ and $J > 0$. -/
theorem compositeLeftEndpointResidual_const {a b : ℝ} (hab : a ≤ b) {J : ℕ} (hJ : 0 < J)
    (c : ℝ) : compositeLeftEndpointResidual (fun _ ↦ c) a b J = 0 := by
  rw [compositeLeftEndpointResidual_eq_intervalIntegral_sub hab, intervalIntegral.integral_const,
    smul_eq_mul, compositeLeftEndpointSum_const c a b hJ, sub_self]

/-- Additivity of `Quadrature.compositeLeftEndpointResidual` for integrable functions on $[a, b]$.
-/
theorem compositeLeftEndpointResidual_add {f g : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume) :
    compositeLeftEndpointResidual (fun t ↦ f t + g t) a b J =
      compositeLeftEndpointResidual f a b J + compositeLeftEndpointResidual g a b J := by
  rw [compositeLeftEndpointResidual_def, compositeLeftEndpointResidual_def,
    compositeLeftEndpointResidual_def, MeasureTheory.integral_add hf hg,
    compositeLeftEndpointSum_add]; ring

/-- Linearity under subtraction of `Quadrature.compositeLeftEndpointResidual` for integrable
functions on $[a, b]$. -/
theorem compositeLeftEndpointResidual_sub {f g : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    (hf : IntegrableOn f (Icc a b) volume) (hg : IntegrableOn g (Icc a b) volume) :
    compositeLeftEndpointResidual (fun t ↦ f t - g t) a b J =
      compositeLeftEndpointResidual f a b J - compositeLeftEndpointResidual g a b J := by
  rw [compositeLeftEndpointResidual_def, compositeLeftEndpointResidual_def,
    compositeLeftEndpointResidual_def, MeasureTheory.integral_sub hf hg,
    compositeLeftEndpointSum_sub]; ring

@[simp] theorem compositeLeftEndpointResidual_const_mul (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) (J : ℕ) :
    compositeLeftEndpointResidual (fun t ↦ c * f t) a b J =
      c * compositeLeftEndpointResidual f a b J := by
  rw [compositeLeftEndpointResidual_def, compositeLeftEndpointResidual_def,
    MeasureTheory.integral_const_mul, compositeLeftEndpointSum_const_mul]; ring

@[simp, grind =] theorem leftEndpointQuadratureResidual_zero_endpoint (f : ℝ → ℝ) (J : ℕ) :
    leftEndpointQuadratureResidual f 0 J = 0 := compositeLeftEndpointResidual_self f 0 J

@[simp, grind =] theorem leftEndpointQuadratureResidual_zero (T : ℝ) (J : ℕ) :
    leftEndpointQuadratureResidual 0 T J = 0 := compositeLeftEndpointResidual_zero 0 T J

/-- The $[0, T]$ left-endpoint residual vanishes on constants whenever $T \ge 0$ and $J > 0$. -/
theorem leftEndpointQuadratureResidual_const {T : ℝ} (hT : 0 ≤ T) {J : ℕ} (hJ : 0 < J)
    (c : ℝ) : leftEndpointQuadratureResidual (fun _ ↦ c) T J = 0 :=
  compositeLeftEndpointResidual_const hT hJ c

/-- Exact difference between the composite left-endpoint and right-endpoint residuals ($J > 0$). -/
theorem compositeLeftEndpointResidual_sub_compositeRightEndpointResidual (f : ℝ → ℝ) (a b : ℝ)
    {J : ℕ} (hJ : 0 < J) :
    compositeLeftEndpointResidual f a b J - compositeRightEndpointResidual a b J f =
      leftEndpointStep a b J * (f b - f a) := by
  rw [compositeLeftEndpointResidual_def, compositeRightEndpointResidual_def,
    sub_sub_sub_cancel_left]
  exact compositeRightEndpointSum_sub_compositeLeftEndpointSum f a b hJ

/-! ### Panel Decomposition Helpers -/

private lemma leftPanel_Icc_subset {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    Icc (leftEndpointNode a b J j) (rightEndpointNode a b J j) ⊆ Icc a b :=
  Icc_subset_Icc (leftEndpointNode_mem_Icc hab j).1 (rightEndpointNode_mem_Icc hab j).2

private lemma leftPanel_Ioo_subset {a b : ℝ} {J : ℕ} (hab : a ≤ b) (j : Fin J) :
    Ioo (leftEndpointNode a b J j) (rightEndpointNode a b J j) ⊆ Ioo a b :=
  Ioo_subset_Ioo (leftEndpointNode_mem_Icc hab j).1 (rightEndpointNode_mem_Icc hab j).2

private lemma compositeLeftEndpointResidual_eq_sum_panel {f : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b)) :
    compositeLeftEndpointResidual f a b J =
      ∑ j : Fin J,
        ((∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j), f t) -
          leftEndpointStep a b J * f (leftEndpointNode a b J j)) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := intervalIntegral.trapezoidalNode a b J) (n := J) fun k hk ↦ (hcont.mono (by
      rw [← leftEndpointNode_eq_trapezoidalNode a b J ⟨k, hk⟩,
        ← rightEndpointNode_eq_trapezoidalNode_succ a b J ⟨k, hk⟩,
        uIcc_of_le (leftEndpointNode_le_rightEndpointNode hab ⟨k, hk⟩)]
      exact leftPanel_Icc_subset hab ⟨k, hk⟩)).intervalIntegrable
  rw [intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hJ.ne']
    at hsum
  rw [compositeLeftEndpointResidual_eq_intervalIntegral_sub hab, ← hsum,
    compositeLeftEndpointSum_def, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [leftEndpointNode_eq_trapezoidalNode, rightEndpointNode_eq_trapezoidalNode_succ]

private lemma abs_compositeLeftEndpointResidual_le_of_panel {f : ℝ → ℝ} {a b C : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hpanel : ∀ j : Fin J,
      |(∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j), f t) -
        (rightEndpointNode a b J j - leftEndpointNode a b J j) *
          f (leftEndpointNode a b J j)| ≤ C * leftEndpointStep a b J ^ 2 / 2) :
    |compositeLeftEndpointResidual f a b J| ≤ C * (b - a) ^ 2 / (2 * (J : ℝ)) := by
  rw [compositeLeftEndpointResidual_eq_sum_panel hab hJ hcont]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ C * leftEndpointStep a b J ^ 2 / 2) fun j _ ↦ ?_)).trans_eq ?_
  · have hp := hpanel j; rwa [rightEndpointNode_sub_leftEndpointNode] at hp
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_leftEndpointStep_div_two_eq, ← natCast_mul_leftEndpointStep (a := a) (b := b) hJ]; ring

private lemma integral_right_sub_panel {u v : ℝ} : ∫ t in u..v, (v - t) = (v - u) ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s) v (a := u) (b := v)
  rw [sub_self, integral_id] at h; linarith

private lemma sum_leftPanel_weight_eq {a b : ℝ} {J : ℕ} (hJ : 0 < J) :
    ∑ j : Fin J,
      ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
        (rightEndpointNode a b J j - t) = (b - a) * leftEndpointStep a b J / 2 := by
  simp_rw [integral_right_sub_panel, rightEndpointNode_sub_leftEndpointNode]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← natCast_mul_leftEndpointStep (a := a) (b := b) hJ]; ring

/-! ### Peano Kernel Representation and Weighted Mean-Value Residual -/

/-- **Single-panel first-order Peano identity**: for $u \le v$ and $f$ continuous on $[u, v]$ and
differentiable on $(u, v)$ with interval-integrable derivative $f'$,
$\int_u^v f(t)\,\mathrm{d}t - (v - u) f(u) = \int_u^v (v - t) f'(t)\,\mathrm{d}t$. -/
theorem single_panel_leftEndpoint_peano {f f' : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v)) (hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (f' t) t)
    (hint' : IntervalIntegrable f' volume u v) :
    (∫ t in u..v, f t) - (v - u) * f u = ∫ t in u..v, (v - t) * f' t := by
  have hint_f : IntervalIntegrable f volume u v := hcont.intervalIntegrable_of_Icc huv
  have hint_ker : IntervalIntegrable (fun t ↦ (v - t) * f' t) volume u v :=
    hint'.continuousOn_mul ((continuous_const.sub continuous_id).continuousOn)
  have hF_cont : ContinuousOn (fun s ↦ (s - v) * f s) (Icc u v) :=
    ((continuous_id.sub continuous_const).continuousOn).mul hcont
  have hF_deriv : ∀ t ∈ Ioo u v,
      HasDerivAt (fun s ↦ (s - v) * f s) (f t - (v - t) * f' t) t := fun t ht ↦ by
    convert ((hasDerivAt_id' t).sub_const v).mul (hderiv t ht) using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hF_cont hF_deriv
    (hint_f.sub hint_ker)
  rw [intervalIntegral.integral_sub hint_f hint_ker, sub_self, zero_mul, zero_sub] at hftc
  linarith

/-- **Composite first-order Peano identity**: for $a \le b$, $J > 0$, and $f$ continuous on
$[a, b]$ and differentiable on $(a, b)$ with interval-integrable derivative $f'$, the composite
left-endpoint residual equals the sum of $(v_j - t)$-weighted derivative integrals over the $J$
panels. -/
theorem compositeLeftEndpointResidual_eq_sum_integral {f f' : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hint' : IntervalIntegrable f' volume a b) :
    compositeLeftEndpointResidual f a b J =
      ∑ j : Fin J,
        ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
          (rightEndpointNode a b J j - t) * f' t := by
  rw [compositeLeftEndpointResidual_eq_sum_panel hab hJ hcont]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle := leftEndpointNode_le_rightEndpointNode hab j
  have hsub_cc := leftPanel_Icc_subset hab j
  have hp := single_panel_leftEndpoint_peano hle (hcont.mono hsub_cc)
    (fun t ht ↦ hderiv t (leftPanel_Ioo_subset hab j ht))
    (hint'.mono_set (by rw [uIcc_of_le hle, uIcc_of_le hab]; exact hsub_cc))
  rwa [rightEndpointNode_sub_leftEndpointNode] at hp

private lemma integral_mul_right_sub_pos {u v : ℝ} {w : ℝ → ℝ} (huv : u < v)
    (hw_cont : ContinuousOn w (Icc u v)) (hw_nonneg : ∀ t ∈ Icc u v, 0 ≤ w t)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc u v) (hw_pos : 0 < w x₀) :
    0 < ∫ t in u..v, (v - t) * w t := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousOn_iff.mp hw_cont x₀ hx₀ (w x₀ / 2) (half_pos hw_pos)
  set d : ℝ := min (δ / 2) ((v - u) / 4)
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by linarith)
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hd_le_q : d ≤ (v - u) / 4 := min_le_right _ _
  obtain ⟨c, hc_mem, hc_dist⟩ : ∃ c ∈ Ioo u v, |c - x₀| < δ := by
    by_cases hmid : x₀ ≤ (u + v) / 2
    · exact ⟨x₀ + d, ⟨by linarith [hx₀.1], by linarith⟩, by simpa [abs_of_pos hd_pos] using hd_lt_δ⟩
    · refine ⟨x₀ - d, ⟨by linarith, by linarith [hx₀.2]⟩, ?_⟩
      rw [show x₀ - d - x₀ = -d by ring, abs_neg, abs_of_pos hd_pos]; exact hd_lt_δ
  have hdist : |w c - w x₀| < w x₀ / 2 := by
    simpa [Real.dist_eq] using
      hδ c (Ioo_subset_Icc_self hc_mem) (by simpa [Real.dist_eq] using hc_dist)
  have hwc_pos : 0 < w c := by linarith [(abs_lt.mp hdist).1]
  refine intervalIntegral.integral_pos huv
    (((continuous_const.sub continuous_id).continuousOn).mul hw_cont)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2) (hw_nonneg t (Ioc_subset_Icc_self ht)))
    ⟨c, Ioo_subset_Icc_self hc_mem, mul_pos (sub_pos.mpr hc_mem.2) hwc_pos⟩

private lemma exists_leftPanel_mem {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ j : Fin J, x ∈ Icc (leftEndpointNode a b J j) (rightEndpointNode a b J j) := by
  have hh : 0 < leftEndpointStep a b J := leftEndpointStep_pos hab hJ
  by_cases hxb : x = b
  · refine ⟨⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩, ?_⟩
    rw [hxb, rightEndpointNode_last hJ]
    exact ⟨(leftEndpointNode_mem_Icc hab.le ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩).2, le_rfl⟩
  · set q : ℝ := (x - a) / leftEndpointStep a b J
    have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hh.le
    have hq_lt : q < (J : ℝ) := by
      rw [div_lt_iff₀ hh, natCast_mul_leftEndpointStep hJ]; linarith [lt_of_le_of_ne hx.2 hxb]
    refine ⟨⟨⌊q⌋₊, Nat.cast_lt (α := ℝ).mp (lt_of_le_of_lt (Nat.floor_le hq_nonneg) hq_lt)⟩, ?_, ?_⟩
    · rw [leftEndpointNode_def]
      have hle := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nonneg) hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at hle; linarith
    · rw [rightEndpointNode_def, ← leftEndpointStep_eq_rightEndpointStep]
      have hle := mul_le_mul_of_nonneg_right
        (show q ≤ ((⌊q⌋₊ + 1 : ℕ) : ℝ) by exact_mod_cast (Nat.lt_floor_add_one q).le) hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at hle; linarith

private lemma sum_leftPanel_sub_pos {f' : ℝ → ℝ} {a b c s : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J)
    (hcont' : ContinuousOn f' (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ s * (f' t - c))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) (hpos : 0 < s * (f' x₀ - c)) :
    0 < s * ((∑ j : Fin J,
      ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
        (rightEndpointNode a b J j - t) * f' t) -
      (b - a) * leftEndpointStep a b J / 2 * c) := by
  have heq : s * ((∑ j : Fin J,
      ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
        (rightEndpointNode a b J j - t) * f' t) -
      (b - a) * leftEndpointStep a b J / 2 * c) =
      ∑ j : Fin J,
        ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
          (rightEndpointNode a b J j - t) * (s * (f' t - c)) := by
    rw [← sum_leftPanel_weight_eq hJ, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hint1 : IntervalIntegrable (fun t ↦ (rightEndpointNode a b J j - t) * f' t) volume
        (leftEndpointNode a b J j) (rightEndpointNode a b J j) :=
      (((continuous_const.sub continuous_id).continuousOn).mul
        (hcont'.mono (leftPanel_Icc_subset hab.le j))).intervalIntegrable_of_Icc
        (leftEndpointNode_le_rightEndpointNode hab.le j)
    have hint2 : IntervalIntegrable (fun t ↦ (rightEndpointNode a b J j - t) * c) volume
        (leftEndpointNode a b J j) (rightEndpointNode a b J j) :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [heq]
  obtain ⟨j₀, hj₀⟩ := exists_leftPanel_mem hab hJ hx₀
  have hw_cont : ContinuousOn (fun t ↦ s * (f' t - c)) (Icc a b) :=
    continuousOn_const.mul (hcont'.sub continuousOn_const)
  refine Finset.sum_pos' (fun j _ ↦ intervalIntegral.integral_nonneg
    (leftEndpointNode_le_rightEndpointNode hab.le j) fun t ht ↦
      mul_nonneg (sub_nonneg.mpr ht.2) (hnonneg t (leftPanel_Icc_subset hab.le j ht)))
    ⟨j₀, Finset.mem_univ j₀, integral_mul_right_sub_pos
      (by linarith [rightEndpointNode_sub_leftEndpointNode a b J j₀, leftEndpointStep_pos hab hJ])
      (hw_cont.mono (leftPanel_Icc_subset hab.le j₀))
      (fun t ht ↦ hnonneg t (leftPanel_Icc_subset hab.le j₀ ht)) hj₀ hpos⟩

/-- **Weighted mean-value residual representation on $[a, b]$**: for $a < b$, $J > 0$, and $f$
continuous on $[a, b]$ and differentiable on $(a, b)$ with derivative $f'$ continuous on $[a, b]$,
there exists $\eta \in (a, b)$ such that
$\int_{[a, b]} f(t)\,\mathrm{d}t - Q_J^{\mathrm{L}}(f; a, b) = \frac{(b - a) h}{2} f'(\eta)$. -/
theorem exists_compositeLeftEndpointResidual_eq {f f' : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    (hab : a < b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc a b)) :
    ∃ η ∈ Ioo a b,
      compositeLeftEndpointResidual f a b J = (b - a) * leftEndpointStep a b J / 2 * f' η := by
  -- Step 1: Rewrite the residual as a weighted Peano integral and extract extrema of `f'`.
  let W : ℝ := (b - a) * leftEndpointStep a b J / 2
  let I : ℝ := ∑ j : Fin J,
    ∫ t in (leftEndpointNode a b J j)..(rightEndpointNode a b J j),
      (rightEndpointNode a b J j - t) * f' t
  have hW_pos : 0 < W := mul_pos (sub_pos.mpr hab) (leftEndpointStep_pos hab hJ) |> half_pos
  have hres : compositeLeftEndpointResidual f a b J = I :=
    compositeLeftEndpointResidual_eq_sum_integral hab.le hJ hcont hderiv
      (hcont'.intervalIntegrable_of_Icc hab.le)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont'
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont'
  -- Step 2: Handle constant `f'`; otherwise place `I / W` strictly between `f' xmin` and `f' xmax`.
  rcases eq_or_lt_of_le (hxmin hxmax_mem) with hconst | hlt
  · have hmid : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hval : ∀ t ∈ Icc a b, f' t = f' ((a + b) / 2) := fun t ht ↦
      le_antisymm ((hxmax ht).trans (hconst.symm.trans_le (hxmin hmid)))
        ((hxmax hmid).trans (hconst.symm.trans_le (hxmin ht)))
    rw [hres]
    dsimp only [I, W]
    rw [← sum_leftPanel_weight_eq hJ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (leftEndpointNode_le_rightEndpointNode hab.le j)] at ht
    rw [hval t (leftPanel_Icc_subset hab.le j ht)]
  · have hmin_lt_A : f' xmin < I / W := by
      rw [lt_div_iff₀ hW_pos]; dsimp only [I, W]
      linarith [sum_leftPanel_sub_pos (s := 1) (c := f' xmin) hab hJ hcont'
        (fun t ht ↦ by linarith [show f' xmin ≤ f' t from hxmin ht]) hxmax_mem (by linarith)]
    have hA_lt_max : I / W < f' xmax := by
      rw [div_lt_iff₀ hW_pos]; dsimp only [I, W]
      linarith [sum_leftPanel_sub_pos (s := -1) (c := f' xmax) hab hJ hcont'
        (fun t ht ↦ by linarith [show f' t ≤ f' xmax from hxmax ht]) hxmin_mem (by linarith)]
    -- Step 3: Apply the intermediate value theorem to `f'` between `xmin` and `xmax`.
    obtain ⟨η, hη_mem, hη_eq⟩ : ∃ η ∈ Ioo a b, f' η = I / W := by
      rcases lt_trichotomy xmin xmax with hord | heq | hord
      · obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Ioo hord.le
          (hcont'.mono (Icc_subset_Icc hxmin_mem.1 hxmax_mem.2)) ⟨hmin_lt_A, hA_lt_max⟩
        exact ⟨η, Ioo_subset_Ioo hxmin_mem.1 hxmax_mem.2 hη_mem, hη_eq⟩
      · exact absurd (heq ▸ hlt) (lt_irrefl _)
      · obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Ioo' hord.le
          (hcont'.mono (Icc_subset_Icc hxmax_mem.1 hxmin_mem.2)) ⟨hmin_lt_A, hA_lt_max⟩
        exact ⟨η, Ioo_subset_Ioo hxmax_mem.1 hxmin_mem.2 hη_mem, hη_eq⟩
    exact ⟨η, hη_mem, by rw [hres, hη_eq, mul_div_cancel₀ _ hW_pos.ne']⟩

/-- **Weighted mean-value residual representation on $[0, T]$** ($T > 0$, $J > 0$). -/
theorem exists_leftEndpointQuadratureResidual_eq {f f' : ℝ → ℝ} {T : ℝ} {J : ℕ}
    (hT : 0 < T) (hJ : 0 < J) (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hcont' : ContinuousOn f' (Icc 0 T)) :
    ∃ η ∈ Ioo 0 T,
      leftEndpointQuadratureResidual f T J = T * uniformTimeStep T J / 2 * f' η := by
  simpa [leftEndpointQuadratureResidual_def] using
    exists_compositeLeftEndpointResidual_eq hT hJ hcont hderiv hcont'

/-! ### $C^1$, Lipschitz, and $C^2$ Euler–Maclaurin Error Bounds -/

private lemma abs_single_panel_leftEndpoint_le_of_sub_le {f : ℝ → ℝ} {u v L : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v)) (hlip : ∀ t ∈ Icc u v, |f t - f u| ≤ L * (t - u)) :
    |(∫ t in u..v, f t) - (v - u) * f u| ≤ L * (v - u) ^ 2 / 2 := by
  have hint_f : IntervalIntegrable f volume u v := hcont.intervalIntegrable_of_Icc huv
  rw [show (∫ t in u..v, f t) - (v - u) * f u = ∫ t in u..v, (f t - f u) by
    rw [intervalIntegral.integral_sub hint_f intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]]
  have hlin : ∫ t in u..v, (t - u) = (v - u) ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s) u (a := u) (b := v)
    rw [sub_self, integral_id] at h; linarith
  exact ((intervalIntegral.abs_integral_le_integral_abs huv).trans
    (intervalIntegral.integral_mono_on huv (hint_f.sub intervalIntegrable_const).abs
      ((by fun_prop : Continuous (fun t : ℝ ↦ L * (t - u))).intervalIntegrable u v) hlip)).trans_eq
    (by rw [intervalIntegral.integral_const_mul, hlin]; ring)

/-- Single-panel $C^1$ left-endpoint error bound on $[u, v]$ ($u \le v$) via `HasDerivAt`. -/
theorem abs_single_panel_leftEndpoint_le_of_hasDerivAt {f f' : ℝ → ℝ} {u v M : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn f (Icc u v))
    (hderiv : ∀ t ∈ Ioo u v, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo u v, |f' η| ≤ M) :
    |(∫ t in u..v, f t) - (v - u) * f u| ≤ M * (v - u) ^ 2 / 2 := by
  refine abs_single_panel_leftEndpoint_le_of_sub_le huv hcont fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.1 with rfl | hut
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hut
      (hcont.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ hderiv s (Ioo_subset_Ioo_right ht.2 hs))
    rw [show f t - f u = f' c * (t - u) by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hut.ne')],
      abs_mul, abs_of_pos (sub_pos.mpr hut)]
    exact mul_le_mul_of_nonneg_right (hbound c (Ioo_subset_Ioo_right ht.2 hc)) (sub_nonneg.mpr ht.1)

private lemma continuousOn_of_lipschitz_Icc {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    ContinuousOn f (Icc a b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self]; exact continuousOn_singleton f a
  · have h0 := hlip b (right_mem_Icc.mpr hab) a (left_mem_Icc.mpr hab)
    rw [abs_of_pos (sub_pos.mpr hlt)] at h0
    have hL_nonneg : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h0) (sub_pos.mpr hlt)
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    rcases eq_or_lt_of_le hL_nonneg with rfl | hL_pos
    · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
      have hyx := hlip y hy x hx; rw [zero_mul] at hyx; rw [Real.dist_eq]
      exact lt_of_le_of_lt hyx hε
    · refine ⟨ε / L, div_pos hε hL_pos, fun y hy hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      exact lt_of_le_of_lt (hlip y hy x hx)
        (by simpa only [mul_div_cancel₀ _ hL_pos.ne'] using mul_lt_mul_of_pos_left hdist hL_pos)

/-- **Composite pointwise-Lipschitz left-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$). -/
theorem abs_compositeLeftEndpointResidual_le_of_lipschitz {f : ℝ → ℝ} {a b L : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J)
    (hlip : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f x - f y| ≤ L * |x - y|) :
    |compositeLeftEndpointResidual f a b J| ≤ L * (b - a) ^ 2 / (2 * (J : ℝ)) := by
  by_cases hEq : a = b
  · subst hEq; simp
  · have hcont := continuousOn_of_lipschitz_Icc hab hlip
    refine abs_compositeLeftEndpointResidual_le_of_panel hab hJ hcont fun j ↦ ?_
    have hle := leftEndpointNode_le_rightEndpointNode hab j
    have hsub := leftPanel_Icc_subset hab j
    exact (abs_single_panel_leftEndpoint_le_of_sub_le hle (hcont.mono hsub) fun t ht ↦ by
      have h1 := hlip t (hsub ht) (leftEndpointNode a b J j) (hsub ⟨le_rfl, hle⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at h1).trans_eq
      (by rw [rightEndpointNode_sub_leftEndpointNode])

/-- **Composite $C^1$ left-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$) via
`HasDerivAt` (without requiring continuity of $f'$). -/
theorem abs_compositeLeftEndpointResidual_le_of_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo a b, |f' η| ≤ M) :
    |compositeLeftEndpointResidual f a b J| ≤ M * (b - a) ^ 2 / (2 * (J : ℝ)) := by
  by_cases hEq : a = b
  · subst hEq; simp
  · exact abs_compositeLeftEndpointResidual_le_of_panel hab hJ hcont fun j ↦
      (abs_single_panel_leftEndpoint_le_of_hasDerivAt (leftEndpointNode_le_rightEndpointNode hab j)
        (hcont.mono (leftPanel_Icc_subset hab j))
        (fun t ht ↦ hderiv t (leftPanel_Ioo_subset hab j ht))
        (fun η hη ↦ hbound η (leftPanel_Ioo_subset hab j hη))).trans_eq
        (by rw [rightEndpointNode_sub_leftEndpointNode])

/-- Step-size form of the composite $C^1$ left-endpoint error bound on $[a, b]$ ($a \le b$,
$J > 0$) via `HasDerivAt`. -/
theorem abs_compositeLeftEndpointResidual_le_step_of_hasDerivAt {f f' : ℝ → ℝ} {a b M : ℝ}
    {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo a b, |f' η| ≤ M) :
    |compositeLeftEndpointResidual f a b J| ≤ M * (b - a) * leftEndpointStep a b J / 2 := by
  rw [mul_leftEndpointStep_div_two_eq]
  exact abs_compositeLeftEndpointResidual_le_of_hasDerivAt hab hJ hcont hderiv hbound

/-- **Composite $C^1$ left-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$) via
`ContDiffOn ℝ 1`. -/
theorem abs_compositeLeftEndpointResidual_le_of_contDiffOn_one {f : ℝ → ℝ} {a b M : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hf : ContDiffOn ℝ 1 f (Icc a b))
    (hbound : ∀ η ∈ Ioo a b, |deriv f η| ≤ M) :
    |compositeLeftEndpointResidual f a b J| ≤ M * (b - a) ^ 2 / (2 * (J : ℝ)) :=
  abs_compositeLeftEndpointResidual_le_of_hasDerivAt hab hJ hf.continuousOn
    (fun _ hx ↦ ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt)
    hbound

/-- **Composite $C^1$ left-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$) via
`HasDerivAt`. -/
theorem abs_leftEndpointQuadratureResidual_le_of_hasDerivAt {f f' : ℝ → ℝ} {T M : ℝ} {J : ℕ}
    (hT : 0 ≤ T) (hJ : 0 < J) (hcont : ContinuousOn f (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t) (hbound : ∀ η ∈ Ioo 0 T, |f' η| ≤ M) :
    |leftEndpointQuadratureResidual f T J| ≤ M * T ^ 2 / (2 * (J : ℝ)) := by
  simpa [leftEndpointQuadratureResidual_def] using
    abs_compositeLeftEndpointResidual_le_of_hasDerivAt hT hJ hcont hderiv hbound

/-- **Composite $C^1$ left-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$) via
`ContDiffOn ℝ 1`. -/
theorem abs_leftEndpointQuadratureResidual_le_of_contDiffOn_one {f : ℝ → ℝ} {T M : ℝ} {J : ℕ}
    (hT : 0 ≤ T) (hJ : 0 < J) (hf : ContDiffOn ℝ 1 f (Icc 0 T))
    (hbound : ∀ η ∈ Ioo 0 T, |deriv f η| ≤ M) :
    |leftEndpointQuadratureResidual f T J| ≤ M * T ^ 2 / (2 * (J : ℝ)) := by
  simpa [leftEndpointQuadratureResidual_def] using
    abs_compositeLeftEndpointResidual_le_of_contDiffOn_one hT hJ hf hbound

/-- **Lipschitz left-endpoint error bound on $[a, b]$** ($a \le b$, $J > 0$) via
`LipschitzOnWith`. -/
theorem abs_compositeLeftEndpointResidual_le_of_lipschitzOnWith {f : ℝ → ℝ} {a b : ℝ} {J : ℕ}
    {K : NNReal} (hab : a ≤ b) (hJ : 0 < J) (hlip : LipschitzOnWith K f (Icc a b)) :
    |compositeLeftEndpointResidual f a b J| ≤ (K : ℝ) * (b - a) ^ 2 / (2 * (J : ℝ)) :=
  abs_compositeLeftEndpointResidual_le_of_lipschitz hab hJ fun x hx y hy ↦ by
    simpa [Real.dist_eq] using hlip.dist_le_mul x hx y hy

/-- Step-size form of the Lipschitz left-endpoint error bound on $[a, b]$ ($a \le b$, $J > 0$)
via `LipschitzOnWith`. -/
theorem abs_compositeLeftEndpointResidual_le_step_of_lipschitzOnWith {f : ℝ → ℝ} {a b : ℝ}
    {J : ℕ} {K : NNReal} (hab : a ≤ b) (hJ : 0 < J) (hlip : LipschitzOnWith K f (Icc a b)) :
    |compositeLeftEndpointResidual f a b J| ≤ (K : ℝ) * (b - a) * leftEndpointStep a b J / 2 := by
  rw [mul_leftEndpointStep_div_two_eq]
  exact abs_compositeLeftEndpointResidual_le_of_lipschitzOnWith hab hJ hlip

/-- **Lipschitz left-endpoint error bound on $[0, T]$** ($0 \le T$, $J > 0$) via
`LipschitzOnWith`. -/
theorem abs_leftEndpointQuadratureResidual_le_of_lipschitzOnWith {f : ℝ → ℝ} {T : ℝ} {J : ℕ}
    {K : NNReal} (hT : 0 ≤ T) (hJ : 0 < J) (hlip : LipschitzOnWith K f (Icc 0 T)) :
    |leftEndpointQuadratureResidual f T J| ≤ (K : ℝ) * T ^ 2 / (2 * (J : ℝ)) := by
  simpa [leftEndpointQuadratureResidual_def] using
    abs_compositeLeftEndpointResidual_le_of_lipschitzOnWith hT hJ hlip

/-- **Exact Euler–Maclaurin endpoint-correction identity** ($a \le b$, $J > 0$). -/
theorem compositeLeftEndpointResidual_sub_endpoint_eq (f : ℝ → ℝ) {a b : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) :
    compositeLeftEndpointResidual f a b J - leftEndpointStep a b J * (f b - f a) / 2 =
      (∫ t in a..b, f t) - intervalIntegral.compositeTrapezoidal f a b J := by
  rw [compositeLeftEndpointResidual_eq_intervalIntegral_sub hab,
    ← compositeTrapezoidal_sub_compositeLeftEndpointSum f a b hJ]; ring

/-- **First-order $C^2$ Euler–Maclaurin error bound on $[a, b]$** ($a \le b$, $J > 0$):
$|R_J^{\mathrm{L}}(f; a, b) - \frac{h}{2}(f(b) - f(a))| \le M (b - a)^3 / (12 J^2)$. -/
theorem abs_compositeLeftEndpointResidual_sub_endpoint_le {f f' f'' : ℝ → ℝ} {a b M : ℝ} {J : ℕ}
    (hab : a ≤ b) (hJ : 0 < J) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t) (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ t ∈ Icc a b, |f'' t| ≤ M) :
    |compositeLeftEndpointResidual f a b J - leftEndpointStep a b J * (f b - f a) / 2| ≤
      M * (b - a) ^ 3 / (12 * (J : ℝ) ^ 2) := by
  rw [compositeLeftEndpointResidual_sub_endpoint_eq f hab hJ]
  exact intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab hJ hf hf' hf'' hM

/-- **First-order $C^2$ Euler–Maclaurin error bound on $[0, T]$** ($0 \le T$, $J > 0$). -/
theorem abs_leftEndpointQuadratureResidual_sub_endpoint_le {f f' f'' : ℝ → ℝ} {T M : ℝ} {J : ℕ}
    (hT : 0 ≤ T) (hJ : 0 < J) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 T, HasDerivAt f' (f'' t) t) (hf'' : IntervalIntegrable f'' volume 0 T)
    (hM : ∀ t ∈ Icc 0 T, |f'' t| ≤ M) :
    |leftEndpointQuadratureResidual f T J - uniformTimeStep T J * (f T - f 0) / 2| ≤
      M * T ^ 3 / (12 * (J : ℝ) ^ 2) := by
  simpa [leftEndpointQuadratureResidual_def] using
    abs_compositeLeftEndpointResidual_sub_endpoint_le hT hJ hf hf' hf'' hM

/-! ### Exactness and Sharpness Witnesses -/

/-- **Linear sharpness witness on $[a, b]$** ($a \le b$, $J > 0$): for $f(t) = t$, the residual
equals $\frac{(b - a) h}{2}$, saturating the constant $1/2$. -/
theorem compositeLeftEndpointResidual_id {a b : ℝ} {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) :
    compositeLeftEndpointResidual id a b J = (b - a) * leftEndpointStep a b J / 2 := by
  rw [compositeLeftEndpointResidual_eq_sum_integral (f' := fun _ ↦ 1) hab hJ
    continuous_id.continuousOn (fun t _ ↦ hasDerivAt_id t) intervalIntegrable_const]
  simp_rw [mul_one]; exact sum_leftPanel_weight_eq hJ

/-- Divided form of the linear sharpness witness on $[a, b]$ ($a \le b$, $J > 0$). -/
theorem compositeLeftEndpointResidual_id_eq_div {a b : ℝ} {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) :
    compositeLeftEndpointResidual id a b J = (b - a) ^ 2 / (2 * (J : ℝ)) := by
  rw [compositeLeftEndpointResidual_id hab hJ]
  simpa only [one_mul] using mul_leftEndpointStep_div_two_eq 1 a b J

/-- **Linear sharpness witness on $[0, T]$** ($0 \le T$, $J > 0$). -/
theorem leftEndpointQuadratureResidual_id {T : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) :
    leftEndpointQuadratureResidual id T J = T * uniformTimeStep T J / 2 := by
  simpa [leftEndpointQuadratureResidual_def] using compositeLeftEndpointResidual_id hT hJ

/-- For $a < b$ and $J > 0$, the left-endpoint residual on $f(t) = t$ is strictly positive. -/
theorem compositeLeftEndpointResidual_id_pos {a b : ℝ} {J : ℕ} (hab : a < b) (hJ : 0 < J) :
    0 < compositeLeftEndpointResidual id a b J := by
  rw [compositeLeftEndpointResidual_id hab.le hJ]
  exact half_pos (mul_pos (sub_pos.mpr hab) (leftEndpointStep_pos hab hJ))

/-- For $T > 0$ and $J > 0$, the $[0, T]$ left-endpoint residual on $f(t) = t$ is strictly
positive. -/
theorem leftEndpointQuadratureResidual_id_pos {T : ℝ} {J : ℕ} (hT : 0 < T) (hJ : 0 < J) :
    0 < leftEndpointQuadratureResidual id T J :=
  compositeLeftEndpointResidual_id_pos hT hJ

/-- Exact saturation of the $1/2$ error constant on $[a, b]$ ($a \le b$, $J > 0$) by $f(t) = t$. -/
theorem abs_compositeLeftEndpointResidual_id {a b : ℝ} {J : ℕ} (hab : a ≤ b) (hJ : 0 < J) :
    |compositeLeftEndpointResidual id a b J| = (b - a) ^ 2 / (2 * (J : ℝ)) := by
  rw [compositeLeftEndpointResidual_id_eq_div hab hJ,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]

/-- Exact saturation of the $1/2$ error constant on $[0, T]$ ($0 \le T$, $J > 0$) by $f(t) = t$. -/
theorem abs_leftEndpointQuadratureResidual_id {T : ℝ} {J : ℕ} (hT : 0 ≤ T) (hJ : 0 < J) :
    |leftEndpointQuadratureResidual id T J| = T ^ 2 / (2 * (J : ℝ)) := by
  simpa [leftEndpointQuadratureResidual_def] using abs_compositeLeftEndpointResidual_id hT hJ

/-- **Quadratic sharpness witness for the $C^2$ Euler–Maclaurin bound on $[0, 1]$** ($J > 0$). -/
theorem compositeLeftEndpointResidual_sq_unit_sub_endpoint {J : ℕ} (hJ : 0 < J) :
    compositeLeftEndpointResidual (fun t ↦ t ^ 2) 0 1 J -
        leftEndpointStep 0 1 J * ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = -(1 / (6 * (J : ℝ) ^ 2)) := by
  rw [compositeLeftEndpointResidual_sub_endpoint_eq (fun t ↦ t ^ 2) zero_le_one hJ,
    intervalIntegral.integral_sub_compositeTrapezoidal_sq_unit hJ.ne']

/-- Exact magnitude saturation of the $1/12$ Euler–Maclaurin constant on $[0, 1]$ ($J > 0$) by
$f(t) = t^2$. -/
theorem abs_compositeLeftEndpointResidual_sq_unit_sub_endpoint {J : ℕ} (hJ : 0 < J) :
    |compositeLeftEndpointResidual (fun t ↦ t ^ 2) 0 1 J -
        leftEndpointStep 0 1 J * ((1 : ℝ) ^ 2 - 0 ^ 2) / 2| = 1 / (6 * (J : ℝ) ^ 2) := by
  rw [compositeLeftEndpointResidual_sq_unit_sub_endpoint hJ, abs_neg,
    abs_of_nonneg (by positivity)]

end Quadrature
end
