module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bicubic Bézier Surface Patches and Cubic de Casteljau Subdivision

This module develops univariate cubic Bernstein polynomials, tensor-product bicubic Bézier
surface patches valued in an arbitrary real vector space (or normed vector space for analytic
smoothness), standard $2\mathrm{D}$ cubic de Casteljau midpoint subdivision, and algebraic
characterizations of $C^0$, $C^1$, and $C^2$ stitching across shared patch edges.

## Main declarations

* `BicubicBezier.cubicBernstein`, `BicubicBezier.cubicBernsteinDeriv`,
  `BicubicBezier.cubicBernsteinDeriv2`: cubic Bernstein basis on $\mathbb{R}$ and its first and
  second derivatives, bridged to `bernsteinPolynomial` and Mathlib's `bernstein`.
* `BicubicBezier.bicubicPatchEval`, `BicubicBezier.bicubicPatchDu`,
  `BicubicBezier.bicubicPatchDv`, `BicubicBezier.bicubicPatchDuu`,
  `BicubicBezier.bicubicPatchDvv`, `BicubicBezier.bicubicPatchDuv`: tensor-product bicubic
  Bézier surface evaluation and partial derivatives.
* `BicubicBezier.deCasteljauLeftWeights`, `BicubicBezier.deCasteljauRightWeights`,
  `BicubicBezier.deCasteljauSubpatch`: $2\mathrm{D}$ cubic de Casteljau midpoint subdivision into
  four subpatches, with exact quadrant polynomial reproduction theorems.
* `BicubicBezier.AdjacentC0`, `BicubicBezier.AdjacentC1`, `BicubicBezier.AdjacentSameDirC0`,
  `BicubicBezier.AdjacentSameDirC1`, `BicubicBezier.AdjacentSameDirC2`: algebraic edge
  continuity conditions and derivative characterizations.

## References

* Saied Zarrinmehr, Ergun Akleman, Jianer Chen, *A Modified de Casteljau Subdivision that
  Supports Smooth Stitching with Hierarchically Organized Bicubic Bezier Patches*,
  arXiv:2402.04319 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace BicubicBezier

open scoped unitInterval

/-! ### 1. Univariate Cubic Bernstein Basis -/

/-- The `i`-th univariate cubic Bernstein basis polynomial
`B^3_i(t) = choose(3, i) * t^i * (1 - t)^(3 - i)` on `ℝ`. -/
noncomputable def cubicBernstein (i : Fin 4) (t : ℝ) : ℝ :=
  (Nat.choose 3 i.val : ℝ) * t ^ i.val * (1 - t) ^ (3 - i.val)

theorem cubicBernstein_def (i : Fin 4) :
    cubicBernstein i = fun t ↦
      (Nat.choose 3 i.val : ℝ) * t ^ i.val * (1 - t) ^ (3 - i.val) := by
  rfl

theorem cubicBernstein_apply (i : Fin 4) (t : ℝ) :
    cubicBernstein i t =
      (Nat.choose 3 i.val : ℝ) * t ^ i.val * (1 - t) ^ (3 - i.val) := by
  rfl

@[simp]
theorem cubicBernstein_zero_idx (t : ℝ) :
    cubicBernstein 0 t = (1 - t) ^ 3 := by
  simp [cubicBernstein]

@[simp]
theorem cubicBernstein_one_idx (t : ℝ) :
    cubicBernstein 1 t = 3 * t * (1 - t) ^ 2 := by
  simp [cubicBernstein]

@[simp]
theorem cubicBernstein_two_idx (t : ℝ) :
    cubicBernstein 2 t = 3 * t ^ 2 * (1 - t) := by
  simp [cubicBernstein]

@[simp]
theorem cubicBernstein_three_idx (t : ℝ) :
    cubicBernstein 3 t = t ^ 3 := by
  simp [cubicBernstein]

/-- Agreement of `cubicBernstein` with `bernsteinPolynomial ℝ 3`. -/
theorem cubicBernstein_eq_bernsteinPolynomial (i : Fin 4) (t : ℝ) :
    cubicBernstein i t = (bernsteinPolynomial ℝ 3 i.val).eval t := by
  simp [cubicBernstein, bernsteinPolynomial]

/-- Agreement of `cubicBernstein` with Mathlib's `bernstein` on `[0, 1]`. -/
theorem cubicBernstein_eq_bernstein (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cubicBernstein i t = bernstein 3 i.val ⟨t, ht⟩ := by
  rw [cubicBernstein_apply, bernstein_apply]

@[simp]
theorem cubicBernstein_at_zero (i : Fin 4) :
    cubicBernstein i 0 = if i = 0 then 1 else 0 := by
  fin_cases i <;> norm_num

@[simp]
theorem cubicBernstein_at_one (i : Fin 4) :
    cubicBernstein i 1 = if i = 3 then 1 else 0 := by
  fin_cases i <;> norm_num

/-- Symmetry `B^3_i(1 - t) = B^3_{3 - i}(t)` of the cubic Bernstein basis. -/
theorem cubicBernstein_symm (i : Fin 4) (t : ℝ) :
    cubicBernstein i (1 - t) = cubicBernstein ⟨3 - i.val, by omega⟩ t := by
  fin_cases i <;> dsimp <;> norm_num <;> ring

/-- Nonnegativity of `cubicBernstein` on `[0, 1]`. -/
theorem cubicBernstein_nonneg (i : Fin 4) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ cubicBernstein i t := by
  rw [cubicBernstein_apply]
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

/-- Partition of unity `∑ i : Fin 4, B^3_i(t) = 1` for all `t : ℝ`. -/
theorem sum_cubicBernstein (t : ℝ) : ∑ i : Fin 4, cubicBernstein i t = 1 := by
  rw [Fin.sum_univ_four]
  simp only [cubicBernstein_zero_idx, cubicBernstein_one_idx,
    cubicBernstein_two_idx, cubicBernstein_three_idx]
  ring

/-- Linear coordinate reproduction `∑ i : Fin 4, (i / 3) * B^3_i(t) = t`. -/
theorem sum_cubicBernstein_linear (t : ℝ) :
    ∑ i : Fin 4, ((i.val : ℝ) / 3) * cubicBernstein i t = t := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, cubicBernstein_zero_idx,
    cubicBernstein_one_idx, cubicBernstein_two_idx, cubicBernstein_three_idx]
  norm_num
  ring

/-- Linear independence of the four cubic Bernstein polynomials on `ℝ`: if `∑ c_i B^3_i = 0`,
then every `c_i = 0`. -/
theorem cubicBernstein_linearIndependent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : Fin 4 → E} (hc : ∀ t : ℝ, ∑ i : Fin 4, cubicBernstein i t • c i = 0) :
    ∀ i : Fin 4, c i = 0 := by
  have h0 := hc 0
  have h1 := hc 1
  simp only [Fin.sum_univ_four, cubicBernstein_at_zero, cubicBernstein_at_one] at h0 h1
  norm_num at h0 h1
  have hhalf := hc (1 / 2)
  have hthird := hc (1 / 3)
  simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
    cubicBernstein_two_idx, cubicBernstein_three_idx, h0, h1, smul_zero, zero_add,
    add_zero] at hhalf hthird
  norm_num at hhalf hthird
  have hc12 : c 1 + c 2 = 0 := by
    have h8 : (8 / 3 : ℝ) • ((3 / 8 : ℝ) • c 1 + (3 / 8 : ℝ) • c 2) = 0 := by
      rw [hhalf, smul_zero]
    rw [smul_add, smul_smul, smul_smul] at h8
    norm_num at h8
    exact h8
  have hc2_eq : c 2 = -c 1 := eq_neg_of_add_eq_zero_right hc12
  have hc1 : c 1 = 0 := by
    rw [hc2_eq, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_eq_zero] at hthird
    rcases hthird with hne | hc1z
    · norm_num at hne
    · exact hc1z
  have hc2 : c 2 = 0 := by rw [hc2_eq, hc1, neg_zero]
  intro i
  fin_cases i <;> assumption

/-- First derivative of the `i`-th cubic Bernstein basis polynomial. -/
noncomputable def cubicBernsteinDeriv (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 0 => -3 * (1 - t) ^ 2
  | 1 => 3 * (1 - t) ^ 2 - 6 * t * (1 - t)
  | 2 => 6 * t * (1 - t) - 3 * t ^ 2
  | 3 => 3 * t ^ 2

theorem cubicBernsteinDeriv_def (i : Fin 4) :
    cubicBernsteinDeriv i = fun t ↦
      match i with
      | 0 => -3 * (1 - t) ^ 2
      | 1 => 3 * (1 - t) ^ 2 - 6 * t * (1 - t)
      | 2 => 6 * t * (1 - t) - 3 * t ^ 2
      | 3 => 3 * t ^ 2 := by
  rfl

@[simp]
theorem cubicBernsteinDeriv_zero_idx (t : ℝ) :
    cubicBernsteinDeriv 0 t = -3 * (1 - t) ^ 2 := by
  rfl

@[simp]
theorem cubicBernsteinDeriv_one_idx (t : ℝ) :
    cubicBernsteinDeriv 1 t = 3 * (1 - t) ^ 2 - 6 * t * (1 - t) := by
  rfl

@[simp]
theorem cubicBernsteinDeriv_two_idx (t : ℝ) :
    cubicBernsteinDeriv 2 t = 6 * t * (1 - t) - 3 * t ^ 2 := by
  rfl

@[simp]
theorem cubicBernsteinDeriv_three_idx (t : ℝ) :
    cubicBernsteinDeriv 3 t = 3 * t ^ 2 := by
  rfl

@[simp]
theorem cubicBernsteinDeriv_at_zero (i : Fin 4) :
    cubicBernsteinDeriv i 0 =
      if i = 0 then -3 else if i = 1 then 3 else 0 := by
  fin_cases i <;> norm_num

@[simp]
theorem cubicBernsteinDeriv_at_one (i : Fin 4) :
    cubicBernsteinDeriv i 1 =
      if i = 2 then -3 else if i = 3 then 3 else 0 := by
  fin_cases i <;> norm_num

/-- `HasDerivAt` for `cubicBernstein i`. -/
theorem hasDerivAt_cubicBernstein (i : Fin 4) (t : ℝ) :
    HasDerivAt (cubicBernstein i) (cubicBernsteinDeriv i t) t := by
  fin_cases i
  · have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 3
    convert h using 1
    · ext x; simp
    · simp
  · have h := ((hasDerivAt_id t).const_mul 3).mul
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2)
    convert h using 1
    · ext x; simp
    · simp; ring
  · have h := (((hasDerivAt_id t).pow 2).const_mul 3).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    convert h using 1
    · ext x; simp
    · simp; ring
  · have h := (hasDerivAt_id t).pow 3
    convert h using 1
    · ext x; simp
    · simp

/-- `deriv` of `cubicBernstein i`. -/
@[simp]
theorem deriv_cubicBernstein (i : Fin 4) (t : ℝ) :
    deriv (cubicBernstein i) t = cubicBernsteinDeriv i t :=
  (hasDerivAt_cubicBernstein i t).deriv

/-- Smoothness (`ContDiff ℝ k`) of `cubicBernstein i`. -/
theorem contDiff_cubicBernstein (k : WithTop ℕ∞) (i : Fin 4) :
    ContDiff ℝ k (cubicBernstein i) := by
  fin_cases i
  · change ContDiff ℝ k (cubicBernstein 0)
    have h : cubicBernstein 0 = fun x : ℝ ↦ (1 - x) ^ 3 := by ext x; simp
    rw [h]
    exact (contDiff_const (𝕜 := ℝ) |>.sub contDiff_id).pow 3
  · change ContDiff ℝ k (cubicBernstein 1)
    have h : cubicBernstein 1 = fun x : ℝ ↦ 3 * x * (1 - x) ^ 2 := by ext x; simp
    rw [h]
    exact (contDiff_const.mul contDiff_id).mul
      ((contDiff_const (𝕜 := ℝ) |>.sub contDiff_id).pow 2)
  · change ContDiff ℝ k (cubicBernstein 2)
    have h : cubicBernstein 2 = fun x : ℝ ↦ 3 * x ^ 2 * (1 - x) := by ext x; simp
    rw [h]
    exact (contDiff_const.mul (contDiff_id.pow 2)).mul
      (contDiff_const (𝕜 := ℝ) |>.sub contDiff_id)
  · change ContDiff ℝ k (cubicBernstein 3)
    have h : cubicBernstein 3 = fun x : ℝ ↦ x ^ 3 := by ext x; simp
    rw [h]
    exact contDiff_id.pow 3

/-- Second derivative of the `i`-th cubic Bernstein basis polynomial. -/
noncomputable def cubicBernsteinDeriv2 (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 0 => 6 * (1 - t)
  | 1 => -12 * (1 - t) + 6 * t
  | 2 => 6 * (1 - t) - 12 * t
  | 3 => 6 * t

theorem cubicBernsteinDeriv2_def (i : Fin 4) :
    cubicBernsteinDeriv2 i = fun t ↦
      match i with
      | 0 => 6 * (1 - t)
      | 1 => -12 * (1 - t) + 6 * t
      | 2 => 6 * (1 - t) - 12 * t
      | 3 => 6 * t := by
  rfl

@[simp]
theorem cubicBernsteinDeriv2_zero_idx (t : ℝ) :
    cubicBernsteinDeriv2 0 t = 6 * (1 - t) := by
  rfl

@[simp]
theorem cubicBernsteinDeriv2_one_idx (t : ℝ) :
    cubicBernsteinDeriv2 1 t = -12 * (1 - t) + 6 * t := by
  rfl

@[simp]
theorem cubicBernsteinDeriv2_two_idx (t : ℝ) :
    cubicBernsteinDeriv2 2 t = 6 * (1 - t) - 12 * t := by
  rfl

@[simp]
theorem cubicBernsteinDeriv2_three_idx (t : ℝ) :
    cubicBernsteinDeriv2 3 t = 6 * t := by
  rfl

@[simp]
theorem cubicBernsteinDeriv2_at_zero (i : Fin 4) :
    cubicBernsteinDeriv2 i 0 =
      if i = 0 then 6 else if i = 1 then -12 else if i = 2 then 6 else 0 := by
  fin_cases i <;> norm_num

@[simp]
theorem cubicBernsteinDeriv2_at_one (i : Fin 4) :
    cubicBernsteinDeriv2 i 1 =
      if i = 1 then 6 else if i = 2 then -12 else if i = 3 then 6 else 0 := by
  fin_cases i <;> norm_num

/-- `HasDerivAt` for `cubicBernsteinDeriv i`. -/
theorem hasDerivAt_cubicBernsteinDeriv (i : Fin 4) (t : ℝ) :
    HasDerivAt (cubicBernsteinDeriv i) (cubicBernsteinDeriv2 i t) t := by
  fin_cases i
  · have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).const_mul (-3)
    convert h using 1
    · ext x; simp
    · simp; ring
  · have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).pow 2).const_mul 3
    have h2 := ((hasDerivAt_id t).const_mul 6).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    convert h1.sub h2 using 1
    · ext x; simp
    · simp; ring
  · have h1 := ((hasDerivAt_id t).const_mul 6).mul
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    have h2 := ((hasDerivAt_id t).pow 2).const_mul 3
    convert h1.sub h2 using 1
    · ext x; simp
    · simp; ring
  · have h := ((hasDerivAt_id t).pow 2).const_mul 3
    convert h using 1
    · ext x; simp
    · simp; ring

/-- `deriv` of `cubicBernsteinDeriv i`. -/
@[simp]
theorem deriv_cubicBernsteinDeriv (i : Fin 4) (t : ℝ) :
    deriv (cubicBernsteinDeriv i) t = cubicBernsteinDeriv2 i t :=
  (hasDerivAt_cubicBernsteinDeriv i t).deriv

/-! ### 2. Tensor-Product Bicubic Bézier Surface Patches -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation of a $4 \times 4$ bicubic Bézier surface patch with control grid
`P : Fin 4 → Fin 4 → E` at parameter `(u, v) : ℝ × ℝ`. -/
noncomputable def bicubicPatchEval (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernstein j v) • P i j

theorem bicubicPatchEval_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchEval P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernstein j v) • P i j := by
  rfl

theorem bicubicPatchEval_apply (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval P u v =
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernstein j v) • P i j := by
  rfl

/-- Symmetry of `bicubicPatchEval` under swapping grid indices and parameters. -/
theorem bicubicPatchEval_transpose (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (fun i j ↦ P j i) v u = bicubicPatchEval P u v := by
  simp only [bicubicPatchEval_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Additivity of `bicubicPatchEval` in the control grid. -/
theorem bicubicPatchEval_add (P Q : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (fun i j ↦ P i j + Q i j) u v =
      bicubicPatchEval P u v + bicubicPatchEval Q u v := by
  simp only [bicubicPatchEval_apply, smul_add, Finset.sum_add_distrib]

/-- Negation of control grid in `bicubicPatchEval`. -/
theorem bicubicPatchEval_neg (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (fun i j ↦ -P i j) u v = -bicubicPatchEval P u v := by
  simp only [bicubicPatchEval_apply, smul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `bicubicPatchEval` in the control grid. -/
theorem bicubicPatchEval_smul (c : ℝ) (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (fun i j ↦ c • P i j) u v = c • bicubicPatchEval P u v := by
  simp only [bicubicPatchEval_apply, Finset.smul_sum, smul_comm c]

/-- Constant control grid yields constant surface evaluation. -/
theorem bicubicPatchEval_const (x : E) (u v : ℝ) :
    bicubicPatchEval (fun _ _ ↦ x) u v = x := by
  simp only [bicubicPatchEval_apply, ← Finset.sum_smul, ← Finset.mul_sum,
    sum_cubicBernstein, mul_one, one_smul]

/-- Evaluation along the boundary edge `u = 0`. -/
@[simp]
theorem bicubicPatchEval_u_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval P 0 v = ∑ j : Fin 4, cubicBernstein j v • P 0 j := by
  simp only [bicubicPatchEval_apply, Fin.sum_univ_four, cubicBernstein_at_zero]
  simp

/-- Evaluation along the boundary edge `u = 1`. -/
@[simp]
theorem bicubicPatchEval_u_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchEval P 1 v = ∑ j : Fin 4, cubicBernstein j v • P 3 j := by
  simp only [bicubicPatchEval_apply, Fin.sum_univ_four, cubicBernstein_at_one]
  simp

/-- Evaluation along the boundary edge `v = 0`. -/
@[simp]
theorem bicubicPatchEval_v_zero (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval P u 0 = ∑ i : Fin 4, cubicBernstein i u • P i 0 := by
  rw [← bicubicPatchEval_transpose, bicubicPatchEval_u_zero]

/-- Evaluation along the boundary edge `v = 1`. -/
@[simp]
theorem bicubicPatchEval_v_one (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchEval P u 1 = ∑ i : Fin 4, cubicBernstein i u • P i 3 := by
  rw [← bicubicPatchEval_transpose, bicubicPatchEval_u_one]

theorem bicubicPatchEval_zero_zero (P : Fin 4 → Fin 4 → E) :
    bicubicPatchEval P 0 0 = P 0 0 := by
  simp

theorem bicubicPatchEval_one_zero (P : Fin 4 → Fin 4 → E) :
    bicubicPatchEval P 1 0 = P 3 0 := by
  simp

theorem bicubicPatchEval_zero_one (P : Fin 4 → Fin 4 → E) :
    bicubicPatchEval P 0 1 = P 0 3 := by
  simp

theorem bicubicPatchEval_one_one (P : Fin 4 → Fin 4 → E) :
    bicubicPatchEval P 1 1 = P 3 3 := by
  simp

/-- First partial derivative `∂_u` of a bicubic Bézier patch. -/
noncomputable def bicubicPatchDu (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernsteinDeriv i u * cubicBernstein j v) • P i j

/-- First partial derivative `∂_v` of a bicubic Bézier patch. -/
noncomputable def bicubicPatchDv (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernsteinDeriv j v) • P i j

/-- Second partial derivative `∂_u^2` of a bicubic Bézier patch. -/
noncomputable def bicubicPatchDuu (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernsteinDeriv2 i u * cubicBernstein j v) • P i j

/-- Second partial derivative `∂_v^2` of a bicubic Bézier patch. -/
noncomputable def bicubicPatchDvv (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernsteinDeriv2 j v) • P i j

/-- Mixed second partial derivative `∂_u ∂_v` of a bicubic Bézier patch. -/
noncomputable def bicubicPatchDuv (P : Fin 4 → Fin 4 → E) (u v : ℝ) : E :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (cubicBernsteinDeriv i u * cubicBernsteinDeriv j v) • P i j

theorem bicubicPatchDu_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDu P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernsteinDeriv i u * cubicBernstein j v) • P i j := by
  rfl

theorem bicubicPatchDv_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDv P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernsteinDeriv j v) • P i j := by
  rfl

theorem bicubicPatchDuu_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDuu P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernsteinDeriv2 i u * cubicBernstein j v) • P i j := by
  rfl

theorem bicubicPatchDvv_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDvv P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4, (cubicBernstein i u * cubicBernsteinDeriv2 j v) • P i j := by
  rfl

theorem bicubicPatchDuv_def (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDuv P = fun u v ↦
      ∑ i : Fin 4, ∑ j : Fin 4,
        (cubicBernsteinDeriv i u * cubicBernsteinDeriv j v) • P i j := by
  rfl

theorem bicubicPatchDu_transpose (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchDu (fun i j ↦ P j i) v u = bicubicPatchDv P u v := by
  simp only [bicubicPatchDu, bicubicPatchDv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

theorem bicubicPatchDuu_transpose (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchDuu (fun i j ↦ P j i) v u = bicubicPatchDvv P u v := by
  simp only [bicubicPatchDuu, bicubicPatchDvv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

theorem bicubicPatchDu_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu P 0 v = (3 : ℝ) • ∑ j : Fin 4, cubicBernstein j v • (P 1 j - P 0 j) := by
  simp only [bicubicPatchDu, Fin.sum_univ_four, cubicBernsteinDeriv_at_zero]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, neg_mul, zero_mul, zero_smul, add_zero]
  module

theorem bicubicPatchDu_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDu P 1 v = (3 : ℝ) • ∑ j : Fin 4, cubicBernstein j v • (P 3 j - P 2 j) := by
  simp only [bicubicPatchDu, Fin.sum_univ_four, cubicBernsteinDeriv_at_one]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_smul, neg_mul, zero_add]
  module

theorem bicubicPatchDv_zero (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchDv P u 0 = (3 : ℝ) • ∑ i : Fin 4, cubicBernstein i u • (P i 1 - P i 0) := by
  rw [← bicubicPatchDu_transpose, bicubicPatchDu_zero]

theorem bicubicPatchDv_one (P : Fin 4 → Fin 4 → E) (u : ℝ) :
    bicubicPatchDv P u 1 = (3 : ℝ) • ∑ i : Fin 4, cubicBernstein i u • (P i 3 - P i 2) := by
  rw [← bicubicPatchDu_transpose, bicubicPatchDu_one]

theorem bicubicPatchDuu_zero (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu P 0 v =
      (6 : ℝ) • ∑ j : Fin 4, cubicBernstein j v • (P 0 j - (2 : ℝ) • P 1 j + P 2 j) := by
  simp only [bicubicPatchDuu, Fin.sum_univ_four, cubicBernsteinDeriv2_at_zero]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_mul, zero_smul, add_zero]
  module

theorem bicubicPatchDuu_one (P : Fin 4 → Fin 4 → E) (v : ℝ) :
    bicubicPatchDuu P 1 v =
      (6 : ℝ) • ∑ j : Fin 4, cubicBernstein j v • (P 3 j - (2 : ℝ) • P 2 j + P 1 j) := by
  simp only [bicubicPatchDuu, Fin.sum_univ_four, cubicBernsteinDeriv2_at_one]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, zero_smul, zero_add]
  module

theorem bicubicPatchDuv_zero_zero (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDuv P 0 0 = (9 : ℝ) • (P 1 1 - P 1 0 - P 0 1 + P 0 0) := by
  simp only [bicubicPatchDuv, Fin.sum_univ_four, cubicBernsteinDeriv_at_zero]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, neg_mul, mul_neg, mul_zero, zero_mul,
    zero_smul, add_zero]
  module

theorem bicubicPatchDuv_one_zero (P : Fin 4 → Fin 4 → E) :
    bicubicPatchDuv P 1 0 = (9 : ℝ) • (P 3 1 - P 3 0 - P 2 1 + P 2 0) := by
  simp only [bicubicPatchDuv, Fin.sum_univ_four, cubicBernsteinDeriv_at_one,
    cubicBernsteinDeriv_at_zero]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, zero_smul, neg_mul,
    mul_neg, add_zero]
  module

end VectorSpace

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `bicubicPatchEval P` is `C^∞` jointly in `(u, v) : ℝ × ℝ`. -/
theorem contDiff_bicubicPatchEval (k : WithTop ℕ∞) (P : Fin 4 → Fin 4 → E) :
    ContDiff ℝ k (Function.uncurry (bicubicPatchEval P)) := by
  have hEq : Function.uncurry (bicubicPatchEval P) = fun p : ℝ × ℝ ↦
      ∑ i : Fin 4, ∑ j : Fin 4,
        (cubicBernstein i p.1 * cubicBernstein j p.2) • P i j := by
    ext ⟨u, v⟩; exact bicubicPatchEval_apply P u v
  rw [hEq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (((contDiff_cubicBernstein k i).comp contDiff_fst).mul
      ((contDiff_cubicBernstein k j).comp contDiff_snd)).smul contDiff_const

/-- `HasDerivAt` of `u ↦ bicubicPatchEval P u v`. -/
theorem hasDerivAt_bicubicPatchEval_u (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasDerivAt (fun t ↦ bicubicPatchEval P t v) (bicubicPatchDu P u v) u := by
  simp only [bicubicPatchEval_def, bicubicPatchDu]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((hasDerivAt_cubicBernstein i u).mul_const (cubicBernstein j v)).smul_const (P i j)

/-- `HasDerivAt` of `v ↦ bicubicPatchEval P u v`. -/
theorem hasDerivAt_bicubicPatchEval_v (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasDerivAt (fun t ↦ bicubicPatchEval P u t) (bicubicPatchDv P u v) v := by
  have h := hasDerivAt_bicubicPatchEval_u (fun i j ↦ P j i) v u
  simpa only [bicubicPatchEval_transpose, bicubicPatchDu_transpose] using h

@[simp]
theorem deriv_bicubicPatchEval_u (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    deriv (fun t ↦ bicubicPatchEval P t v) u = bicubicPatchDu P u v :=
  (hasDerivAt_bicubicPatchEval_u P u v).deriv

@[simp]
theorem deriv_bicubicPatchEval_v (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    deriv (fun t ↦ bicubicPatchEval P u t) v = bicubicPatchDv P u v :=
  (hasDerivAt_bicubicPatchEval_v P u v).deriv

/-- `HasDerivAt` of `u ↦ bicubicPatchDu P u v`. -/
theorem hasDerivAt_bicubicPatchDu (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasDerivAt (fun t ↦ bicubicPatchDu P t v) (bicubicPatchDuu P u v) u := by
  simp only [bicubicPatchDu_def, bicubicPatchDuu]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((hasDerivAt_cubicBernsteinDeriv i u).mul_const (cubicBernstein j v)).smul_const (P i j)

/-- `HasDerivAt` of `v ↦ bicubicPatchDu P u v`. -/
theorem hasDerivAt_bicubicPatchDu_v (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasDerivAt (fun t ↦ bicubicPatchDu P u t) (bicubicPatchDuv P u v) v := by
  simp only [bicubicPatchDu_def, bicubicPatchDuv]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact ((hasDerivAt_cubicBernstein j v).const_mul (cubicBernsteinDeriv i u)).smul_const (P i j)

/-- `HasDerivAt` of `v ↦ bicubicPatchDv P u v`. -/
theorem hasDerivAt_bicubicPatchDv (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasDerivAt (fun t ↦ bicubicPatchDv P u t) (bicubicPatchDvv P u v) v := by
  have h := hasDerivAt_bicubicPatchDu (fun i j ↦ P j i) v u
  simpa only [bicubicPatchDu_transpose, bicubicPatchDuu_transpose] using h

@[simp]
theorem deriv_bicubicPatchDu (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    deriv (fun t ↦ bicubicPatchDu P t v) u = bicubicPatchDuu P u v :=
  (hasDerivAt_bicubicPatchDu P u v).deriv

@[simp]
theorem deriv_bicubicPatchDu_v (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    deriv (fun t ↦ bicubicPatchDu P u t) v = bicubicPatchDuv P u v :=
  (hasDerivAt_bicubicPatchDu_v P u v).deriv

@[simp]
theorem deriv_bicubicPatchDv (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    deriv (fun t ↦ bicubicPatchDv P u t) v = bicubicPatchDvv P u v :=
  (hasDerivAt_bicubicPatchDv P u v).deriv

/-- Total Fréchet derivative of `Function.uncurry (bicubicPatchEval P)` at `(u, v)`. -/
theorem hasFDerivAt_bicubicPatchEval (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    HasFDerivAt (Function.uncurry (bicubicPatchEval P))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (bicubicPatchDu P u v) +
       (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (bicubicPatchDv P u v)) (u, v) := by
  have hEq : Function.uncurry (bicubicPatchEval P) = fun p : ℝ × ℝ ↦
      ∑ i : Fin 4, ∑ j : Fin 4,
        (cubicBernstein i p.1 * cubicBernstein j p.2) • P i j := by
    ext ⟨x, y⟩; exact bicubicPatchEval_apply P x y
  rw [hEq]
  have hsum : HasFDerivAt (fun p : ℝ × ℝ ↦ ∑ i : Fin 4, ∑ j : Fin 4,
      (cubicBernstein i p.1 * cubicBernstein j p.2) • P i j)
      (∑ i : Fin 4, ∑ j : Fin 4,
        ((cubicBernsteinDeriv i u * cubicBernstein j v) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (cubicBernstein i u * cubicBernsteinDeriv j v) •
            ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (P i j)) (u, v) := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hi : HasFDerivAt (fun p : ℝ × ℝ ↦ cubicBernstein i p.1)
        (cubicBernsteinDeriv i u • ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) := by
      have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (u, v) :=
        hasFDerivAt_fst
      exact (hasDerivAt_cubicBernstein i u).comp_hasFDerivAt (u, v) hfst
    have hj : HasFDerivAt (fun p : ℝ × ℝ ↦ cubicBernstein j p.2)
        (cubicBernsteinDeriv j v • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
      have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
        hasFDerivAt_snd
      exact (hasDerivAt_cubicBernstein j v).comp_hasFDerivAt (u, v) hsnd
    have hmul := hi.mul hj
    convert hmul.smul_const (P i j) using 1
    refine ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    module
  convert hsum using 1
  refine ContinuousLinearMap.ext fun ⟨du, dv⟩ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    sum_apply, smul_apply, smul_eq_mul, bicubicPatchDu, bicubicPatchDv]
  simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_ <;>
    (congr 1; ring)

end NormedSpace

/-! ### 3. Standard Cubic de Casteljau Midpoint Subdivision -/

/-- Univariate $1\mathrm{D}$ cubic de Casteljau weights for the left sub-interval `[0, 1/2]`:
rows `[1, 0, 0, 0]`, `[1/2, 1/2, 0, 0]`, `[1/4, 1/2, 1/4, 0]`, `[1/8, 3/8, 3/8, 1/8]`. -/
noncomputable def deCasteljauLeftWeights (m i : Fin 4) : ℝ :=
  match m, i with
  | 0, 0 => 1
  | 1, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 2, 0 => 1 / 4
  | 2, 1 => 1 / 2
  | 2, 2 => 1 / 4
  | 3, 0 => 1 / 8
  | 3, 1 => 3 / 8
  | 3, 2 => 3 / 8
  | 3, 3 => 1 / 8
  | _, _ => 0

/-- Univariate $1\mathrm{D}$ cubic de Casteljau weights for the right sub-interval `[1/2, 1]`,
obtained by reversing index order `i ↦ 3 - i`. -/
noncomputable def deCasteljauRightWeights (m i : Fin 4) : ℝ :=
  deCasteljauLeftWeights ⟨3 - m.val, by omega⟩ ⟨3 - i.val, by omega⟩

theorem deCasteljauLeftWeights_sum (m : Fin 4) :
    ∑ i : Fin 4, deCasteljauLeftWeights m i = 1 := by
  fin_cases m <;> norm_num [Fin.sum_univ_four, deCasteljauLeftWeights]

theorem deCasteljauRightWeights_sum (m : Fin 4) :
    ∑ i : Fin 4, deCasteljauRightWeights m i = 1 := by
  fin_cases m <;> norm_num [Fin.sum_univ_four, deCasteljauRightWeights, deCasteljauLeftWeights]

/-- Univariate cubic Bernstein subdivision identity on `[0, 1/2]`. -/
theorem sum_deCasteljauLeftWeights_mul_cubicBernstein (i : Fin 4) (u : ℝ) :
    ∑ m : Fin 4, deCasteljauLeftWeights m i * cubicBernstein m u = cubicBernstein i (u / 2) := by
  fin_cases i
  · change ∑ m : Fin 4, deCasteljauLeftWeights m 0 * cubicBernstein m u = cubicBernstein 0 (u / 2)
    simp only [Fin.sum_univ_four, deCasteljauLeftWeights, cubicBernstein_zero_idx,
      cubicBernstein_one_idx, cubicBernstein_two_idx, cubicBernstein_three_idx]
    ring
  · change ∑ m : Fin 4, deCasteljauLeftWeights m 1 * cubicBernstein m u = cubicBernstein 1 (u / 2)
    simp only [Fin.sum_univ_four, deCasteljauLeftWeights, cubicBernstein_zero_idx,
      cubicBernstein_one_idx, cubicBernstein_two_idx, cubicBernstein_three_idx]
    ring
  · change ∑ m : Fin 4, deCasteljauLeftWeights m 2 * cubicBernstein m u = cubicBernstein 2 (u / 2)
    simp only [Fin.sum_univ_four, deCasteljauLeftWeights, cubicBernstein_zero_idx,
      cubicBernstein_one_idx, cubicBernstein_two_idx, cubicBernstein_three_idx]
    ring
  · change ∑ m : Fin 4, deCasteljauLeftWeights m 3 * cubicBernstein m u = cubicBernstein 3 (u / 2)
    simp only [Fin.sum_univ_four, deCasteljauLeftWeights, cubicBernstein_zero_idx,
      cubicBernstein_one_idx, cubicBernstein_two_idx, cubicBernstein_three_idx]
    ring

/-- Univariate cubic Bernstein subdivision identity on `[1/2, 1]`. -/
theorem sum_deCasteljauRightWeights_mul_cubicBernstein (i : Fin 4) (u : ℝ) :
    ∑ m : Fin 4, deCasteljauRightWeights m i * cubicBernstein m u =
      cubicBernstein i ((u + 1) / 2) := by
  fin_cases i
  · change ∑ m : Fin 4, deCasteljauRightWeights m 0 * cubicBernstein m u =
      cubicBernstein 0 ((u + 1) / 2)
    simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num [deCasteljauRightWeights, deCasteljauLeftWeights]
    ring
  · change ∑ m : Fin 4, deCasteljauRightWeights m 1 * cubicBernstein m u =
      cubicBernstein 1 ((u + 1) / 2)
    simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num [deCasteljauRightWeights, deCasteljauLeftWeights]
    ring
  · change ∑ m : Fin 4, deCasteljauRightWeights m 2 * cubicBernstein m u =
      cubicBernstein 2 ((u + 1) / 2)
    simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num [deCasteljauRightWeights, deCasteljauLeftWeights]
    ring
  · change ∑ m : Fin 4, deCasteljauRightWeights m 3 * cubicBernstein m u =
      cubicBernstein 3 ((u + 1) / 2)
    simp only [Fin.sum_univ_four, cubicBernstein_zero_idx, cubicBernstein_one_idx,
      cubicBernstein_two_idx, cubicBernstein_three_idx]
    norm_num [deCasteljauRightWeights, deCasteljauLeftWeights]
    ring

section Subdivision

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- $2\mathrm{D}$ standard cubic de Casteljau midpoint subdivision producing the quadrant `(qu, qv)`
subpatch (`qu = 0` left, `qu = 1` right; `qv = 0` bottom, `qv = 1` top). -/
noncomputable def deCasteljauSubpatch (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    Fin 4 → Fin 4 → E :=
  let wu := if qu = 0 then deCasteljauLeftWeights else deCasteljauRightWeights
  let wv := if qv = 0 then deCasteljauLeftWeights else deCasteljauRightWeights
  fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4, (wu m i * wv n j) • P i j

theorem deCasteljauSubpatch_def (P : Fin 4 → Fin 4 → E) (qu qv : Fin 2) :
    deCasteljauSubpatch P qu qv =
      let wu := if qu = 0 then deCasteljauLeftWeights else deCasteljauRightWeights
      let wv := if qv = 0 then deCasteljauLeftWeights else deCasteljauRightWeights
      fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4, (wu m i * wv n j) • P i j := by
  rfl

private lemma bicubicPatchEval_tensor_weights (P : Fin 4 → Fin 4 → E)
    (wu wv : Fin 4 → Fin 4 → ℝ) (u v : ℝ) :
    bicubicPatchEval
      (fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4, (wu m i * wv n j) • P i j) u v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((∑ m : Fin 4, wu m i * cubicBernstein m u) *
          (∑ n : Fin 4, wv n j * cubicBernstein n v)) • P i j := by
  simp only [bicubicPatchEval_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  calc
    ∑ x : Fin 4, ∑ m : Fin 4, ∑ x_1 : Fin 4, ∑ x_2 : Fin 4,
        (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2
      = ∑ x : Fin 4, ∑ x_1 : Fin 4, ∑ m : Fin 4, ∑ x_2 : Fin 4,
          (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x_1 : Fin 4, ∑ x : Fin 4, ∑ m : Fin 4, ∑ x_2 : Fin 4,
          (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2 :=
        Finset.sum_comm
    _ = ∑ x_1 : Fin 4, ∑ x_2 : Fin 4, ∑ x : Fin 4, ∑ m : Fin 4,
          (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2 := by
        refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
        calc
          ∑ x : Fin 4, ∑ m : Fin 4, ∑ x_2 : Fin 4,
              (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2
            = ∑ x : Fin 4, ∑ x_2 : Fin 4, ∑ m : Fin 4,
                (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2 :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ x_2 : Fin 4, ∑ x : Fin 4, ∑ m : Fin 4,
                (cubicBernstein m u * cubicBernstein x v * (wu m x_1 * wv x x_2)) • P x_1 x_2 :=
              Finset.sum_comm
    _ = ∑ i : Fin 4, ∑ j : Fin 4,
          ((∑ m : Fin 4, wu m i * cubicBernstein m u) *
            (∑ n : Fin 4, wv n j * cubicBernstein n v)) • P i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        ring

/-- Bottom-left subpatch (`[0, 1/2] × [0, 1/2]`) reproduces `bicubicPatchEval P (u / 2) (v / 2)`. -/
theorem bicubicPatchEval_deCasteljauSubpatch_bl (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (deCasteljauSubpatch P 0 0) u v =
      bicubicPatchEval P (u / 2) (v / 2) := by
  simp only [deCasteljauSubpatch, ↓reduceIte]
  rw [bicubicPatchEval_tensor_weights]
  simp only [sum_deCasteljauLeftWeights_mul_cubicBernstein]
  rfl

/-- Bottom-right subpatch (`[1/2, 1] × [0, 1/2]`) reproduces `P ((u + 1) / 2, v / 2)`. -/
theorem bicubicPatchEval_deCasteljauSubpatch_br (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (deCasteljauSubpatch P 1 0) u v =
      bicubicPatchEval P ((u + 1) / 2) (v / 2) := by
  simp only [deCasteljauSubpatch, Fin.reduceEq, ↓reduceIte]
  rw [bicubicPatchEval_tensor_weights]
  simp only [sum_deCasteljauRightWeights_mul_cubicBernstein,
    sum_deCasteljauLeftWeights_mul_cubicBernstein]
  rfl

/-- Top-left subpatch (`[0, 1/2] × [1/2, 1]`) reproduces `P (u / 2, (v + 1) / 2)`. -/
theorem bicubicPatchEval_deCasteljauSubpatch_tl (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (deCasteljauSubpatch P 0 1) u v =
      bicubicPatchEval P (u / 2) ((v + 1) / 2) := by
  simp only [deCasteljauSubpatch, Fin.reduceEq, ↓reduceIte]
  rw [bicubicPatchEval_tensor_weights]
  simp only [sum_deCasteljauLeftWeights_mul_cubicBernstein,
    sum_deCasteljauRightWeights_mul_cubicBernstein]
  rfl

/-- Top-right subpatch (`[1/2, 1] × [1/2, 1]`) reproduces `P ((u + 1) / 2, (v + 1) / 2)`. -/
theorem bicubicPatchEval_deCasteljauSubpatch_tr (P : Fin 4 → Fin 4 → E) (u v : ℝ) :
    bicubicPatchEval (deCasteljauSubpatch P 1 1) u v =
      bicubicPatchEval P ((u + 1) / 2) ((v + 1) / 2) := by
  simp only [deCasteljauSubpatch, Fin.reduceEq, ↓reduceIte]
  rw [bicubicPatchEval_tensor_weights]
  simp only [sum_deCasteljauRightWeights_mul_cubicBernstein]
  rfl

/-! ### 4. Edge Continuity Conditions (`C^0`, `C^1`, `C^2`) -/

/-- `C^0` boundary stitching along the `v = 0` edge of two opposite-oriented patches `P` and `Q`. -/
def AdjacentC0 (P Q : Fin 4 → Fin 4 → E) : Prop :=
  ∀ i : Fin 4, P i 0 = Q i 0

/-- `C^1` boundary stitching along the `v = 0` edge of two opposite-oriented patches `P` and `Q`:
`P_{i,0} = Q_{i,0}` and `P_{i,1} - P_{i,0} = Q_{i,0} - Q_{i,1}`. -/
def AdjacentC1 (P Q : Fin 4 → Fin 4 → E) : Prop :=
  AdjacentC0 P Q ∧ ∀ i : Fin 4, P i 1 - P i 0 = Q i 0 - Q i 1

theorem adjacentC0_iff_eval (P Q : Fin 4 → Fin 4 → E) :
    AdjacentC0 P Q ↔ ∀ u : ℝ, bicubicPatchEval P u 0 = bicubicPatchEval Q u 0 := by
  constructor
  · intro h u
    simp only [bicubicPatchEval_v_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h i]
  · intro h i
    have h0 : ∀ u : ℝ, ∑ k : Fin 4, cubicBernstein k u • (P k 0 - Q k 0) = 0 := by
      intro u
      have hu := h u
      simp only [bicubicPatchEval_v_zero] at hu
      simp only [smul_sub, Finset.sum_sub_distrib, hu, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent h0 i)

theorem adjacentC1_iff_eval_and_dv (P Q : Fin 4 → Fin 4 → E) :
    AdjacentC1 P Q ↔
      (∀ u : ℝ, bicubicPatchEval P u 0 = bicubicPatchEval Q u 0) ∧
      (∀ u : ℝ, bicubicPatchDv P u 0 = -bicubicPatchDv Q u 0) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(adjacentC0_iff_eval P Q).mp h0, fun u ↦ ?_⟩
    simp only [bicubicPatchDv_zero, ← Finset.sum_neg_distrib, ← smul_neg]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h1 i, neg_sub]
  · rintro ⟨he, hdv⟩
    refine ⟨(adjacentC0_iff_eval P Q).mpr he, fun i ↦ ?_⟩
    have hlin : ∀ u : ℝ,
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1)) = 0 := by
      intro u
      have hu := hdv u
      simp only [bicubicPatchDv_zero] at hu
      have hdiv : ∑ k : Fin 4, cubicBernstein k u • (P k 1 - P k 0) =
          -(∑ k : Fin 4, cubicBernstein k u • (Q k 1 - Q k 0)) := by
        have hs := congrArg ((1 / 3 : ℝ) • ·) hu
        have hmul : (1 / 3 : ℝ) * 3 = 1 := by norm_num
        rw [smul_neg, smul_smul, smul_smul, hmul, one_smul, one_smul] at hs
        exact hs
      calc
        ∑ k : Fin 4, cubicBernstein k u • ((P k 1 - P k 0) - (Q k 0 - Q k 1))
          = (∑ k : Fin 4, cubicBernstein k u • (P k 1 - P k 0)) +
            (∑ k : Fin 4, cubicBernstein k u • (Q k 1 - Q k 0)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              module
        _ = 0 := by rw [hdiv, neg_add_cancel]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin i)

/-- `C^0` stitching between `u = 1` of `P` and `u = 0` of `Q` (same `u` orientation). -/
def AdjacentSameDirC0 (P Q : Fin 4 → Fin 4 → E) : Prop :=
  ∀ j : Fin 4, P 3 j = Q 0 j

/-- `C^1` stitching between `u = 1` of `P` and `u = 0` of `Q`. -/
def AdjacentSameDirC1 (P Q : Fin 4 → Fin 4 → E) : Prop :=
  AdjacentSameDirC0 P Q ∧ ∀ j : Fin 4, P 3 j - P 2 j = Q 1 j - Q 0 j

/-- `C^2` stitching between `u = 1` of `P` and `u = 0` of `Q`. -/
def AdjacentSameDirC2 (P Q : Fin 4 → Fin 4 → E) : Prop :=
  AdjacentSameDirC1 P Q ∧
    ∀ j : Fin 4, P 3 j - (2 : ℝ) • P 2 j + P 1 j = Q 2 j - (2 : ℝ) • Q 1 j + Q 0 j

theorem adjacentSameDirC0_iff_eval (P Q : Fin 4 → Fin 4 → E) :
    AdjacentSameDirC0 P Q ↔ ∀ v : ℝ, bicubicPatchEval P 1 v = bicubicPatchEval Q 0 v := by
  constructor
  · intro h v
    simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]
  · intro h j
    have h0 : ∀ v : ℝ, ∑ k : Fin 4, cubicBernstein k v • (P 3 k - Q 0 k) = 0 := by
      intro v
      have hv := h v
      simp only [bicubicPatchEval_u_one, bicubicPatchEval_u_zero] at hv
      simp only [smul_sub, Finset.sum_sub_distrib, hv, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent h0 j)

theorem adjacentSameDirC1_iff_eval_and_du (P Q : Fin 4 → Fin 4 → E) :
    AdjacentSameDirC1 P Q ↔
      (∀ v : ℝ, bicubicPatchEval P 1 v = bicubicPatchEval Q 0 v) ∧
      (∀ v : ℝ, bicubicPatchDu P 1 v = bicubicPatchDu Q 0 v) := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨(adjacentSameDirC0_iff_eval P Q).mp h0, fun v ↦ ?_⟩
    simp only [bicubicPatchDu_one, bicubicPatchDu_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h1 j]
  · rintro ⟨he, hdu⟩
    refine ⟨(adjacentSameDirC0_iff_eval P Q).mpr he, fun j ↦ ?_⟩
    have hlin : ∀ v : ℝ,
        ∑ k : Fin 4, cubicBernstein k v • ((P 3 k - P 2 k) - (Q 1 k - Q 0 k)) = 0 := by
      intro v
      have hv := hdu v
      simp only [bicubicPatchDu_one, bicubicPatchDu_zero] at hv
      have hdiv : ∑ k : Fin 4, cubicBernstein k v • (P 3 k - P 2 k) =
          ∑ k : Fin 4, cubicBernstein k v • (Q 1 k - Q 0 k) := by
        have hs := congrArg ((1 / 3 : ℝ) • ·) hv
        have hmul : (1 / 3 : ℝ) * 3 = 1 := by norm_num
        rw [smul_smul, smul_smul, hmul, one_smul, one_smul] at hs
        exact hs
      simp only [smul_sub, Finset.sum_sub_distrib]
      have hsplit : ∑ k : Fin 4, cubicBernstein k v • (P 3 k - P 2 k) -
          ∑ k : Fin 4, cubicBernstein k v • (Q 1 k - Q 0 k) = 0 := by
        rw [hdiv, sub_self]
      simpa only [smul_sub, Finset.sum_sub_distrib] using hsplit
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)

theorem adjacentSameDirC2_iff_eval_du_duu (P Q : Fin 4 → Fin 4 → E) :
    AdjacentSameDirC2 P Q ↔
      (∀ v : ℝ, bicubicPatchEval P 1 v = bicubicPatchEval Q 0 v) ∧
      (∀ v : ℝ, bicubicPatchDu P 1 v = bicubicPatchDu Q 0 v) ∧
      (∀ v : ℝ, bicubicPatchDuu P 1 v = bicubicPatchDuu Q 0 v) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hc1 := (adjacentSameDirC1_iff_eval_and_du P Q).mp h1
    refine ⟨hc1.1, hc1.2, fun v ↦ ?_⟩
    simp only [bicubicPatchDuu_one, bicubicPatchDuu_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : P 3 j - (2 : ℝ) • P 2 j + P 1 j = Q 0 j - (2 : ℝ) • Q 1 j + Q 2 j := by
      rw [h2 j]
      module
    rw [hj]
  · rintro ⟨he, hdu, hduu⟩
    refine ⟨(adjacentSameDirC1_iff_eval_and_du P Q).mpr ⟨he, hdu⟩, fun j ↦ ?_⟩
    have hlin : ∀ v : ℝ,
        ∑ k : Fin 4, cubicBernstein k v •
          ((P 3 k - (2 : ℝ) • P 2 k + P 1 k) - (Q 2 k - (2 : ℝ) • Q 1 k + Q 0 k)) = 0 := by
      intro v
      have hv := hduu v
      simp only [bicubicPatchDuu_one, bicubicPatchDuu_zero] at hv
      have hdiv : ∑ k : Fin 4, cubicBernstein k v • (P 3 k - (2 : ℝ) • P 2 k + P 1 k) =
          ∑ k : Fin 4, cubicBernstein k v • (Q 0 k - (2 : ℝ) • Q 1 k + Q 2 k) := by
        have hs := congrArg ((1 / 6 : ℝ) • ·) hv
        have hmul : (1 / 6 : ℝ) * 6 = 1 := by norm_num
        rw [smul_smul, smul_smul, hmul, one_smul, one_smul] at hs
        exact hs
      calc
        ∑ k : Fin 4, cubicBernstein k v •
            ((P 3 k - (2 : ℝ) • P 2 k + P 1 k) - (Q 2 k - (2 : ℝ) • Q 1 k + Q 0 k))
          = (∑ k : Fin 4, cubicBernstein k v • (P 3 k - (2 : ℝ) • P 2 k + P 1 k)) -
            (∑ k : Fin 4, cubicBernstein k v • (Q 0 k - (2 : ℝ) • Q 1 k + Q 2 k)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              module
        _ = 0 := by rw [hdiv, sub_self]
    exact sub_eq_zero.mp (cubicBernstein_linearIndependent hlin j)

/-- Standard de Casteljau left and right subpatches satisfy `AdjacentSameDirC2`. -/
theorem deCasteljauSubpatch_adjacentSameDirC2 (P : Fin 4 → Fin 4 → E) (qv : Fin 2) :
    AdjacentSameDirC2 (deCasteljauSubpatch P 0 qv) (deCasteljauSubpatch P 1 qv) := by
  refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, fun j ↦ ?_⟩ <;>
  · simp only [deCasteljauSubpatch, ↓reduceIte, Fin.reduceEq, Fin.sum_univ_four,
      deCasteljauLeftWeights, deCasteljauRightWeights]
    dsimp
    module

/-- Sharpness witness: two `AdjacentC0` bicubic patches need not satisfy `AdjacentC1`. -/
theorem exists_non_adjacentC1_bicubic_patches :
    ∃ P Q : Fin 4 → Fin 4 → ℝ, AdjacentC0 P Q ∧ ¬ AdjacentC1 P Q := by
  refine ⟨fun _ _ ↦ 0, fun _ j ↦ if j = 0 then 0 else 1, fun _ ↦ rfl, ?_⟩
  rintro ⟨_, h1⟩
  have h := h1 0
  norm_num at h

end Subdivision

end BicubicBezier
