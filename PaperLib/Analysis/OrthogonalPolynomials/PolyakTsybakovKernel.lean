module

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Polyak–Tsybakov Legendre Smoothing Kernels

Develops the Legendre reproducing-derivative smoothing kernels of Polyak and Tsybakov (1990) and
Bach and Perchet (2016, Appendix A) on `[-1, 1]`, expressing the derivative-at-origin functional
`Q ↦ Q'(0)` in the classical Legendre basis `PaperLib.Polynomial.legendre` and the
probability-orthonormal basis `Polynomial.probLegendreFun (-1) 1` on
`TauCeti.Probability.uniformMeasure (-1) 1`.

## Main declarations

* **Degree-`l` and smoothness-`β` kernels**: `Polynomial.polyakTsybakovKernelPoly`,
  `Polynomial.polyakTsybakovKernelPoly_def`, `Polynomial.polyakTsybakovKernelOfOrder`,
  `Polynomial.polyakTsybakovKernelOfOrder_def`, `Polynomial.polyakTsybakovKernel`,
  `Polynomial.polyakTsybakovKernel_def`, `Polynomial.polyakTsybakovKernelOfOrder_eq_sum`,
  `Polynomial.nat_ceil_sub_one_eq_iff`, `Polynomial.cast_nat_ceil_sub_one_lt`,
  `Polynomial.polyakTsybakovKernelOfOrder_eq_sum_probLegendreFun`,
  `Polynomial.polyakTsybakovKernel_eq_sum_probLegendreFun`,
  `Polynomial.polyakTsybakovKernelPoly_zero`, `Polynomial.polyakTsybakovKernelOfOrder_zero`,
  `Polynomial.polyakTsybakovKernel_of_le_one`, `Polynomial.polyakTsybakovKernelPoly_comp_neg`,
  `Polynomial.polyakTsybakovKernelOfOrder_neg`, `Polynomial.polyakTsybakovKernel_neg`,
  `Polynomial.polyakTsybakovKernelOfOrder_apply_zero`, `Polynomial.polyakTsybakovKernel_apply_zero`,
  `Polynomial.continuous_polyakTsybakovKernelOfOrder`, `Polynomial.continuous_polyakTsybakovKernel`.
* **Origin derivatives, parity stabilization & low-order closed forms**:
  `Polynomial.eval_zero_derivative_map_legendre_two_mul`,
  `Polynomial.polyakTsybakovKernelPoly_two_mul_add_two`,
  `Polynomial.polyakTsybakovKernelOfOrder_two_mul_add_two`,
  `Polynomial.aeval_zero_legendre_two_mul`,
  `Polynomial.eval_zero_derivative_map_legendre_two_mul_add_one`,
  `Polynomial.polyakTsybakovKernelOfOrder_one`, `Polynomial.polyakTsybakovKernelOfOrder_two`,
  `Polynomial.polyakTsybakovKernel_eq_of_mem_Ioc_one_three`,
  `Polynomial.polyakTsybakovKernel_eq_of_mem_Icc_two_three`,
  `Polynomial.polyakTsybakovKernelOfOrder_three`,
  `Polynomial.polyakTsybakovKernel_eq_of_mem_Ioc_three_five`,
  `Polynomial.polyakTsybakovKernelOfOrder_five`,
  `Polynomial.polyakTsybakovKernel_eq_of_mem_Ioc_five_seven`.
* **Reproducing-derivative & moment-annihilation identities**:
  `Polynomial.integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure`,
  `Polynomial.intervalIntegral_eval_mul_polyakTsybakovKernelOfOrder`,
  `Polynomial.integral_eval_mul_polyakTsybakovKernelOfOrder_of_degree_le`,
  `Polynomial.integral_polyakTsybakovKernelOfOrder_uniformMeasure`,
  `Polynomial.integral_polyakTsybakovKernel_uniformMeasure`,
  `Polynomial.integral_mul_polyakTsybakovKernelOfOrder_uniformMeasure`,
  `Polynomial.integral_mul_polyakTsybakovKernel_uniformMeasure`,
  `Polynomial.integral_pow_mul_polyakTsybakovKernelOfOrder_eq_ite`,
  `Polynomial.integral_pow_mul_polyakTsybakovKernelOfOrder_eq_zero`,
  `Polynomial.integral_pow_mul_polyakTsybakovKernel_eq_ite`,
  `Polynomial.integral_pow_mul_polyakTsybakovKernel_eq_zero`,
  `Polynomial.integrable_abs_rpow_mul_abs_polyakTsybakovKernel_uniformMeasure`.
* **Energy `κ`, moment `κ_β`, Parseval, Bach–Perchet bounds & sharpness**:
  `Polynomial.polyakTsybakovKappaSq`, `Polynomial.polyakTsybakovKappaSq_def`,
  `Polynomial.polyakTsybakovKappaBeta`, `Polynomial.polyakTsybakovKappaBeta_def`,
  `Polynomial.polyakTsybakovKappaSq_zero`, `Polynomial.polyakTsybakovKappaBeta_zero`,
  `Polynomial.polyakTsybakovKappaSq_nonneg`, `Polynomial.polyakTsybakovKappaBeta_nonneg`,
  `Polynomial.integral_sq_eq_polyakTsybakovKappaSq_div_two`,
  `Polynomial.integral_abs_rpow_mul_abs_eq_polyakTsybakovKappaBeta_div_two`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_eq_sum_odd`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc_two_three`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Ioc_three_five`,
  `Polynomial.centralBinom_div_four_pow_sq_le`,
  `Polynomial.four_mul_add_three_mul_eval_zero_derivative_legendre_sq_le`,
  `Polynomial.polyakTsybakovKappaBeta_sq_le`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernel_le_three_mul_cube`,
  `Polynomial.sqrt_polyakTsybakovKappaSq_polyakTsybakovKernel_le`,
  `Polynomial.polyakTsybakovKappaSq_polyakTsybakovKernel_le_four_mul`,
  `Polynomial.polyakTsybakovKappaBeta_polyakTsybakovKernel_le`,
  `Polynomial.lt_polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc`.

## References

* Vasilii Novitskii, Alexander Gasnikov, *Improved Exploiting Higher Order Smoothness in
  Derivative-free Optimization and Continuous Bandit*, arXiv:2101.03821 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open PaperLib.Polynomial

open Finset MeasureTheory TauCeti.Probability
open scoped Nat

namespace Polynomial

/-! ### 1. Degree-`l` and Smoothness-`β` Polyak–Tsybakov Kernels -/

section KernelDefs

/-- Degree-`l` Polyak–Tsybakov Legendre kernel polynomial in `ℝ[X]`:
`K_l(X) = ∑ m ∈ range (l + 1), (2m + 1) * P_m'(0) * P_m(X)`,
where `P_m = (legendre m).map (algebraMap ℚ ℝ)`. -/
@[expose]
noncomputable def polyakTsybakovKernelPoly (l : ℕ) : ℝ[X] :=
  ∑ m ∈ Finset.range (l + 1),
    C ((2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) *
      (legendre m).map (algebraMap ℚ ℝ)

/-- Definitional expansion of `Polynomial.polyakTsybakovKernelPoly`. -/
theorem polyakTsybakovKernelPoly_def (l : ℕ) :
    polyakTsybakovKernelPoly l =
      ∑ m ∈ Finset.range (l + 1),
        C ((2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) *
          (legendre m).map (algebraMap ℚ ℝ) := rfl

/-- Degree-`l` Polyak–Tsybakov Legendre smoothing kernel on `ℝ`, given by evaluating
`polyakTsybakovKernelPoly l` at `r`. -/
@[expose]
noncomputable def polyakTsybakovKernelOfOrder (l : ℕ) (r : ℝ) : ℝ :=
  (polyakTsybakovKernelPoly l).eval r

/-- Definitional formula for `Polynomial.polyakTsybakovKernelOfOrder`. -/
theorem polyakTsybakovKernelOfOrder_def (l : ℕ) (r : ℝ) :
    polyakTsybakovKernelOfOrder l r = (polyakTsybakovKernelPoly l).eval r := rfl

/-- Smoothness-`β` Polyak–Tsybakov Legendre smoothing kernel `K_{⌈β⌉₊ - 1}(r)` on `ℝ`. -/
@[expose]
noncomputable def polyakTsybakovKernel (β : ℝ) (r : ℝ) : ℝ :=
  polyakTsybakovKernelOfOrder (⌈β⌉₊ - 1) r

/-- Definitional formula for `Polynomial.polyakTsybakovKernel`. -/
theorem polyakTsybakovKernel_def (β : ℝ) (r : ℝ) :
    polyakTsybakovKernel β r = polyakTsybakovKernelOfOrder (⌈β⌉₊ - 1) r := rfl

/-- Pointwise Legendre-sum formula for `polyakTsybakovKernelOfOrder l r`. -/
theorem polyakTsybakovKernelOfOrder_eq_sum (l : ℕ) (r : ℝ) :
    polyakTsybakovKernelOfOrder l r =
      ∑ m ∈ Finset.range (l + 1),
        (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 *
          ((legendre m).map (algebraMap ℚ ℝ)).eval r := by
  rw [polyakTsybakovKernelOfOrder_def, polyakTsybakovKernelPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [eval_mul, eval_C]

/-- For `0 < β`, `⌈β⌉₊ - 1` is the unique natural number `l` satisfying `l < β ≤ l + 1`. -/
theorem nat_ceil_sub_one_eq_iff {β : ℝ} (hβ : 0 < β) (l : ℕ) :
    ⌈β⌉₊ - 1 = l ↔ (l : ℝ) < β ∧ β ≤ (l : ℝ) + 1 := by
  have hpos : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  have heq : ⌈β⌉₊ - 1 = l ↔ l < ⌈β⌉₊ ∧ ⌈β⌉₊ ≤ l + 1 := by omega
  rw [heq, Nat.lt_ceil, Nat.ceil_le, Nat.cast_add, Nat.cast_one]

/-- For `0 < β`, the integer smoothness order `⌈β⌉₊ - 1` is strictly less than `β`. -/
theorem cast_nat_ceil_sub_one_lt {β : ℝ} (hβ : 0 < β) :
    ((⌈β⌉₊ - 1 : ℕ) : ℝ) < β :=
  ((nat_ceil_sub_one_eq_iff hβ (⌈β⌉₊ - 1)).mp rfl).1

private lemma probLegendreFun_neg_one_one_eq (m : ℕ) :
    probLegendreFun (-1) 1 m =
      fun x ↦ Real.sqrt (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).eval x := by
  ext x
  rw [probLegendreFun_symm_eq, div_one, eval_map, aeval_def]

private lemma deriv_probLegendreFun_neg_one_one_zero (m : ℕ) :
    deriv (probLegendreFun (-1) 1 m) 0 =
      Real.sqrt (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 := by
  rw [probLegendreFun_neg_one_one_eq]
  exact (((legendre m).map (algebraMap ℚ ℝ)).hasDerivAt 0).const_mul
    (Real.sqrt (2 * (m : ℝ) + 1)) |>.deriv

/-- Expansion of `polyakTsybakovKernelOfOrder l` in the probability-orthonormal Legendre basis
`probLegendreFun (-1) 1` on `[-1, 1]`. -/
theorem polyakTsybakovKernelOfOrder_eq_sum_probLegendreFun (l : ℕ) (r : ℝ) :
    polyakTsybakovKernelOfOrder l r =
      ∑ m ∈ Finset.range (l + 1),
        deriv (probLegendreFun (-1) 1 m) 0 * probLegendreFun (-1) 1 m r := by
  rw [polyakTsybakovKernelOfOrder_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [deriv_probLegendreFun_neg_one_one_zero, probLegendreFun_symm_eq, div_one, aeval_def,
    ← eval_map]
  have hpos : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  calc (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 *
        ((legendre m).map (algebraMap ℚ ℝ)).eval r
      = (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
          ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 *
          ((legendre m).map (algebraMap ℚ ℝ)).eval r := by
        rw [Real.mul_self_sqrt hpos]
    _ = _ := by ring

/-- Expansion of `polyakTsybakovKernel β` in the probability-orthonormal Legendre basis
`probLegendreFun (-1) 1` on `[-1, 1]`. -/
theorem polyakTsybakovKernel_eq_sum_probLegendreFun (β r : ℝ) :
    polyakTsybakovKernel β r =
      ∑ m ∈ Finset.range (⌈β⌉₊ - 1 + 1),
        deriv (probLegendreFun (-1) 1 m) 0 * probLegendreFun (-1) 1 m r :=
  polyakTsybakovKernelOfOrder_eq_sum_probLegendreFun (⌈β⌉₊ - 1) r

/-- The order-`0` Polyak–Tsybakov kernel polynomial is `0`. -/
@[simp, grind =]
theorem polyakTsybakovKernelPoly_zero : polyakTsybakovKernelPoly 0 = 0 := by
  simp [polyakTsybakovKernelPoly_def]

/-- The order-`0` Polyak–Tsybakov kernel function vanishes identically. -/
@[simp, grind =]
theorem polyakTsybakovKernelOfOrder_zero (r : ℝ) : polyakTsybakovKernelOfOrder 0 r = 0 := by
  simp [polyakTsybakovKernelOfOrder_def]

/-- Whenever `β ≤ 1`, `⌈β⌉₊ - 1 = 0` and `polyakTsybakovKernel β` vanishes identically. -/
theorem polyakTsybakovKernel_of_le_one {β : ℝ} (hβ : β ≤ 1) (r : ℝ) :
    polyakTsybakovKernel β r = 0 := by
  have hceil : ⌈β⌉₊ ≤ 1 := Nat.ceil_le.mpr (by simpa using hβ)
  have hsub : ⌈β⌉₊ - 1 = 0 := by omega
  rw [polyakTsybakovKernel_def, hsub, polyakTsybakovKernelOfOrder_zero]

private lemma neg_one_pow_mul_eval_zero_derivative_map_legendre (m : ℕ) :
    (-1 : ℝ) ^ m * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 =
      -((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 := by
  have hpar := congrArg (fun p : ℝ[X] ↦ p.derivative.eval 0) (map_legendre_comp_neg (R := ℝ) m)
  rw [derivative_comp, derivative_neg, derivative_X, derivative_C_mul, eval_mul, eval_neg,
    eval_one, eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at hpar
  linarith

/-- Odd polynomial symmetry of `polyakTsybakovKernelPoly l`: `K_l(-X) = -K_l(X)`. -/
theorem polyakTsybakovKernelPoly_comp_neg (l : ℕ) :
    (polyakTsybakovKernelPoly l).comp (-X) = -polyakTsybakovKernelPoly l := by
  rw [polyakTsybakovKernelPoly_def, sum_comp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comp, C_comp, map_legendre_comp_neg, ← mul_assoc, ← C_mul]
  have hsign : (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 *
      (-1 : ℝ) ^ m =
      -((2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) := by
    calc (2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0 * (-1 : ℝ) ^ m
        = (2 * (m : ℝ) + 1) * ((-1 : ℝ) ^ m *
            ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) := by ring
      _ = -((2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) := by
          rw [neg_one_pow_mul_eval_zero_derivative_map_legendre]; ring
  rw [hsign, C_neg, neg_mul]

/-- Odd symmetry of `polyakTsybakovKernelOfOrder l`: `K_l(-r) = -K_l(r)`. -/
@[simp] theorem polyakTsybakovKernelOfOrder_neg (l : ℕ) (r : ℝ) :
    polyakTsybakovKernelOfOrder l (-r) = -polyakTsybakovKernelOfOrder l r := by
  simpa [polyakTsybakovKernelOfOrder_def, eval_comp] using
    congrArg (eval r) (polyakTsybakovKernelPoly_comp_neg l)

/-- Odd symmetry of `polyakTsybakovKernel β`: `K_β(-r) = -K_β(r)`. -/
@[simp] theorem polyakTsybakovKernel_neg (β r : ℝ) :
    polyakTsybakovKernel β (-r) = -polyakTsybakovKernel β r :=
  polyakTsybakovKernelOfOrder_neg (⌈β⌉₊ - 1) r

/-- Every `polyakTsybakovKernelOfOrder l` vanishes at `0`. -/
@[simp] theorem polyakTsybakovKernelOfOrder_apply_zero (l : ℕ) :
    polyakTsybakovKernelOfOrder l 0 = 0 := by
  have h := polyakTsybakovKernelOfOrder_neg l 0; rw [neg_zero] at h; linarith

/-- Every `polyakTsybakovKernel β` vanishes at `0`. -/
@[simp] theorem polyakTsybakovKernel_apply_zero (β : ℝ) : polyakTsybakovKernel β 0 = 0 :=
  polyakTsybakovKernelOfOrder_apply_zero (⌈β⌉₊ - 1)

/-- Continuity of `polyakTsybakovKernelOfOrder l` on `ℝ`. -/
theorem continuous_polyakTsybakovKernelOfOrder (l : ℕ) :
    Continuous (polyakTsybakovKernelOfOrder l) :=
  (polyakTsybakovKernelPoly l).continuous

/-- Continuity of `polyakTsybakovKernel β` on `ℝ`. -/
theorem continuous_polyakTsybakovKernel (β : ℝ) : Continuous (polyakTsybakovKernel β) :=
  continuous_polyakTsybakovKernelOfOrder (⌈β⌉₊ - 1)

end KernelDefs

/-! ### 2. Derivatives at the Origin, Parity Stabilization, and Low-Order Closed Forms -/

section OriginDerivativesAndClosedForms

/-- Even-degree Legendre polynomials have vanishing derivative at `0`: `P_{2j}'(0) = 0`. -/
theorem eval_zero_derivative_map_legendre_two_mul (j : ℕ) :
    ((legendre (2 * j)).map (algebraMap ℚ ℝ)).derivative.eval 0 = 0 := by
  have h := neg_one_pow_mul_eval_zero_derivative_map_legendre (2 * j)
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith

/-- Even-step degree stabilization for `polyakTsybakovKernelPoly`: `K_{2j+2} = K_{2j+1}`. -/
theorem polyakTsybakovKernelPoly_two_mul_add_two (j : ℕ) :
    polyakTsybakovKernelPoly (2 * j + 2) = polyakTsybakovKernelPoly (2 * j + 1) := by
  rw [polyakTsybakovKernelPoly_def, show 2 * j + 2 + 1 = (2 * j + 1 + 1) + 1 by omega,
    Finset.sum_range_succ, ← polyakTsybakovKernelPoly_def,
    show 2 * j + 1 + 1 = 2 * (j + 1) by omega, eval_zero_derivative_map_legendre_two_mul (j + 1),
    mul_zero, C_0, zero_mul, add_zero]

/-- Even-step degree stabilization for `polyakTsybakovKernelOfOrder`: `K_{2j+2} = K_{2j+1}`. -/
theorem polyakTsybakovKernelOfOrder_two_mul_add_two (j : ℕ) :
    polyakTsybakovKernelOfOrder (2 * j + 2) = polyakTsybakovKernelOfOrder (2 * j + 1) := by
  ext r
  rw [polyakTsybakovKernelOfOrder_def, polyakTsybakovKernelPoly_two_mul_add_two,
    ← polyakTsybakovKernelOfOrder_def]

private lemma choose_two_mul_add_two_mul_succ (j : ℕ) :
    (2 * (j + 1)).choose (j + 1) * (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
  have h1 : (2 * j + 2).choose (j + 1) * (j + 1) = (2 * j + 2) * (2 * j + 1).choose j := by
    simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (2 * j + 1) j).symm
  have hsymm : (2 * j + 1).choose j = (2 * j + 1).choose (j + 1) := by
    rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1)]
    congr 1; omega
  have h2 : (2 * j + 1).choose (j + 1) * (j + 1) = (2 * j + 1) * (2 * j).choose j :=
    (Nat.add_one_mul_choose_eq (2 * j) j).symm
  have hprod : (2 * (j + 1)).choose (j + 1) * (j + 1) * (j + 1) =
      2 * (2 * j + 1) * (2 * j).choose j * (j + 1) := by
    calc (2 * (j + 1)).choose (j + 1) * (j + 1) * (j + 1)
        = (2 * j + 2).choose (j + 1) * (j + 1) * (j + 1) := rfl
      _ = (2 * j + 2) * ((2 * j + 1).choose (j + 1) * (j + 1)) := by rw [h1, hsymm]; ring
      _ = 2 * (2 * j + 1) * (2 * j).choose j * (j + 1) := by rw [h2]; ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) hprod

private lemma centralBinom_div_four_pow_succ (j : ℕ) :
    ((2 * (j + 1)).choose (j + 1) : ℝ) / 4 ^ (j + 1) =
      ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) * (((2 * j).choose j : ℝ) / 4 ^ j) := by
  have hnat : ((2 * (j + 1)).choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
      2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
    exact_mod_cast choose_two_mul_add_two_mul_succ j
  have hden1 : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  have hden2 : (2 * (j : ℝ) + 2) * 4 ^ j ≠ 0 := by positivity
  rw [div_mul_div_comm, div_eq_div_iff hden1 hden2, pow_succ]
  linear_combination 2 * (4 : ℝ) ^ j * hnat

/-- Closed-form origin value of even-degree classical Legendre polynomials:
`P_{2j}(0) = (-1)^j * (2j).choose j / 4^j`. -/
theorem aeval_zero_legendre_two_mul (j : ℕ) :
    aeval (0 : ℝ) (legendre (2 * j)) = (-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) / 4 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec := aeval_legendre_mul_add_two (R := ℝ) (2 * j) (0 : ℝ)
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, mul_zero, zero_mul,
      zero_sub, ih] at hrec
    have hden : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
    have hval : aeval (0 : ℝ) (legendre (2 * (j + 1))) =
        -((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) *
          ((-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) / 4 ^ j) := by
      apply mul_left_cancel₀ hden
      calc (2 * (j : ℝ) + 2) * aeval (0 : ℝ) (legendre (2 * (j + 1)))
          = -((2 * (j : ℝ) + 1) * ((-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) / 4 ^ j)) := hrec
        _ = (2 * (j : ℝ) + 2) * (-((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2)) *
              ((-1 : ℝ) ^ j * ((2 * j).choose j : ℝ) / 4 ^ j)) := by
            field_simp [hden]
    rw [hval, pow_succ, mul_div_assoc ((-1 : ℝ) ^ j * (-1)), centralBinom_div_four_pow_succ]
    ring

/-- Closed-form derivative at `0` for odd-degree classical Legendre polynomials:
`P_{2j+1}'(0) = (-1)^j * (2j + 1) * (2j).choose j / 4^j`. -/
theorem eval_zero_derivative_map_legendre_two_mul_add_one (j : ℕ) :
    ((legendre (2 * j + 1)).map (algebraMap ℚ ℝ)).derivative.eval 0 =
      (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) / 4 ^ j := by
  have hbridge : ((legendre (2 * j + 1)).map (algebraMap ℚ ℝ)).derivative.eval 0 =
      aeval (0 : ℝ) (derivative (legendre (2 * j + 1))) := by
    rw [derivative_map, eval_map, aeval_def]
  have hder := congrArg (aeval (0 : ℝ)) (derivative_legendre_succ (2 * j))
  rw [map_add, map_mul, aeval_X, zero_mul, zero_add, map_mul, aeval_C, map_add, map_natCast,
    map_one, Nat.cast_mul, Nat.cast_ofNat] at hder
  rw [hbridge, hder, aeval_zero_legendre_two_mul]
  ring

/-- Explicit closed form for `polyakTsybakovKernelOfOrder 1`: `K_1(r) = 3 * r`. -/
theorem polyakTsybakovKernelOfOrder_one (r : ℝ) : polyakTsybakovKernelOfOrder 1 r = 3 * r := by
  rw [polyakTsybakovKernelOfOrder_eq_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 := eval_zero_derivative_map_legendre_two_mul 0
  have h1 : ((legendre 1).map (algebraMap ℚ ℝ)).derivative.eval 0 = 1 :=
    (eval_zero_derivative_map_legendre_two_mul_add_one 0).trans (by norm_num)
  rw [show 2 * 0 = 0 from rfl] at h0
  rw [h0, h1, legendre_one, Polynomial.map_X, eval_X]; ring

/-- Explicit closed form for `polyakTsybakovKernelOfOrder 2`: `K_2(r) = 3 * r`. -/
theorem polyakTsybakovKernelOfOrder_two (r : ℝ) : polyakTsybakovKernelOfOrder 2 r = 3 * r := by
  simpa [polyakTsybakovKernelOfOrder_one] using
    congrFun (polyakTsybakovKernelOfOrder_two_mul_add_two 0) r

/-- Explicit closed form for `polyakTsybakovKernel β` on `(1, 3]`: `K_β(r) = 3 * r`. -/
theorem polyakTsybakovKernel_eq_of_mem_Ioc_one_three {β : ℝ} (hβ : β ∈ Set.Ioc (1 : ℝ) 3)
    (r : ℝ) : polyakTsybakovKernel β r = 3 * r := by
  have hlt : 1 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ.1)
  have hle : ⌈β⌉₊ ≤ 3 := Nat.ceil_le.mpr (by exact_mod_cast hβ.2)
  have hor : ⌈β⌉₊ - 1 = 1 ∨ ⌈β⌉₊ - 1 = 2 := by omega
  rw [polyakTsybakovKernel_def]
  rcases hor with hl | hl <;> rw [hl]
  · exact polyakTsybakovKernelOfOrder_one r
  · exact polyakTsybakovKernelOfOrder_two r

/-- Explicit closed form for `polyakTsybakovKernel β` on `[2, 3]`: `K_β(r) = 3 * r`. -/
theorem polyakTsybakovKernel_eq_of_mem_Icc_two_three {β : ℝ} (hβ : β ∈ Set.Icc (2 : ℝ) 3)
    (r : ℝ) : polyakTsybakovKernel β r = 3 * r :=
  polyakTsybakovKernel_eq_of_mem_Ioc_one_three ⟨by linarith [hβ.1], hβ.2⟩ r

/-- Explicit closed form for `polyakTsybakovKernelOfOrder 3`:
`K_3(r) = (15 * r / 4) * (5 - 7 * r ^ 2)`. -/
theorem polyakTsybakovKernelOfOrder_three (r : ℝ) :
    polyakTsybakovKernelOfOrder 3 r = (15 * r / 4) * (5 - 7 * r ^ 2) := by
  have hstep : polyakTsybakovKernelOfOrder 3 r = polyakTsybakovKernelOfOrder 2 r +
      (2 * (3 : ℝ) + 1) * ((legendre 3).map (algebraMap ℚ ℝ)).derivative.eval 0 *
        ((legendre 3).map (algebraMap ℚ ℝ)).eval r := by
    simp [polyakTsybakovKernelOfOrder_eq_sum, Finset.sum_range_succ]
  have h3d : ((legendre 3).map (algebraMap ℚ ℝ)).derivative.eval 0 = -3 / 2 :=
    (eval_zero_derivative_map_legendre_two_mul_add_one 1).trans (by norm_num)
  have h3e : ((legendre 3).map (algebraMap ℚ ℝ)).eval r = 5 / 2 * r ^ 3 - 3 / 2 * r := by
    rw [legendre_three]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      map_X, map_div₀, map_ofNat, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  rw [hstep, polyakTsybakovKernelOfOrder_two, h3d, h3e]; ring

/-- Explicit closed form for `polyakTsybakovKernel β` on `(3, 5]`:
`K_β(r) = (15 * r / 4) * (5 - 7 * r ^ 2)`. -/
theorem polyakTsybakovKernel_eq_of_mem_Ioc_three_five {β : ℝ} (hβ : β ∈ Set.Ioc (3 : ℝ) 5)
    (r : ℝ) : polyakTsybakovKernel β r = (15 * r / 4) * (5 - 7 * r ^ 2) := by
  have hlt : 3 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ.1)
  have hle : ⌈β⌉₊ ≤ 5 := Nat.ceil_le.mpr (by exact_mod_cast hβ.2)
  have hor : ⌈β⌉₊ - 1 = 3 ∨ ⌈β⌉₊ - 1 = 4 := by omega
  rw [polyakTsybakovKernel_def]
  rcases hor with hl | hl <;> rw [hl]
  · exact polyakTsybakovKernelOfOrder_three r
  · simpa [polyakTsybakovKernelOfOrder_three] using
      congrFun (polyakTsybakovKernelOfOrder_two_mul_add_two 1) r

private lemma eval_map_legendre_five (r : ℝ) :
    ((legendre 5).map (algebraMap ℚ ℝ)).eval r = (63 * r ^ 5 - 70 * r ^ 3 + 15 * r) / 8 := by
  have h2 : aeval r (legendre 2) = 3 / 2 * r ^ 2 - 1 / 2 := by
    rw [legendre_two]
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_div₀, map_ofNat, map_one]
  have h3 : aeval r (legendre 3) = 5 / 2 * r ^ 3 - 3 / 2 * r := by
    rw [legendre_three]
    simp only [map_sub, map_mul, map_pow, aeval_C, aeval_X, map_div₀, map_ofNat]
  have h4 := aeval_legendre_add_two_div (K := ℝ) 2 r
  have h5 := aeval_legendre_add_two_div (K := ℝ) 3 r
  simp only [Nat.cast_ofNat] at h4 h5
  rw [eval_map, ← aeval_def, h5, h4, h3, h2]; ring

/-- Explicit closed form for `polyakTsybakovKernelOfOrder 5`:
`K_5(r) = (105 * r / 64) * (99 * r ^ 4 - 126 * r ^ 2 + 35)`. -/
theorem polyakTsybakovKernelOfOrder_five (r : ℝ) :
    polyakTsybakovKernelOfOrder 5 r = (105 * r / 64) * (99 * r ^ 4 - 126 * r ^ 2 + 35) := by
  have h43 : polyakTsybakovKernelOfOrder 4 r = polyakTsybakovKernelOfOrder 3 r :=
    congrFun (polyakTsybakovKernelOfOrder_two_mul_add_two 1) r
  have hstep : polyakTsybakovKernelOfOrder 5 r = polyakTsybakovKernelOfOrder 4 r +
      (2 * (5 : ℝ) + 1) * ((legendre 5).map (algebraMap ℚ ℝ)).derivative.eval 0 *
        ((legendre 5).map (algebraMap ℚ ℝ)).eval r := by
    simp [polyakTsybakovKernelOfOrder_eq_sum, Finset.sum_range_succ]
  have h5d : ((legendre 5).map (algebraMap ℚ ℝ)).derivative.eval 0 = 15 / 8 :=
    (eval_zero_derivative_map_legendre_two_mul_add_one 2).trans (by norm_num [Nat.choose])
  rw [hstep, h43, polyakTsybakovKernelOfOrder_three, h5d, eval_map_legendre_five]; ring

/-- Explicit closed form for `polyakTsybakovKernel β` on `(5, 7]`:
`K_β(r) = (105 * r / 64) * (99 * r ^ 4 - 126 * r ^ 2 + 35)`. -/
theorem polyakTsybakovKernel_eq_of_mem_Ioc_five_seven {β : ℝ} (hβ : β ∈ Set.Ioc (5 : ℝ) 7)
    (r : ℝ) : polyakTsybakovKernel β r = (105 * r / 64) * (99 * r ^ 4 - 126 * r ^ 2 + 35) := by
  have hlt : 5 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ.1)
  have hle : ⌈β⌉₊ ≤ 7 := Nat.ceil_le.mpr (by exact_mod_cast hβ.2)
  have hor : ⌈β⌉₊ - 1 = 5 ∨ ⌈β⌉₊ - 1 = 6 := by omega
  rw [polyakTsybakovKernel_def]
  rcases hor with hl | hl <;> rw [hl]
  · exact polyakTsybakovKernelOfOrder_five r
  · simpa [polyakTsybakovKernelOfOrder_five] using
      congrFun (polyakTsybakovKernelOfOrder_two_mul_add_two 2) r

end OriginDerivativesAndClosedForms

/-! ### 3. Reproducing-Derivative Identity and Monomial Moment Annihilation -/

section ReproducingMoments

private lemma integrable_continuous_uniformMeasure_neg_one_one {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (uniformMeasure (-1) 1) :=
  integrable_uniformMeasure (hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

private lemma integral_map_legendre_mul_polyakTsybakovKernelOfOrder {l n : ℕ} (hnl : n ≤ l) :
    ∫ r, ((legendre n).map (algebraMap ℚ ℝ)).eval r * polyakTsybakovKernelOfOrder l r
        ∂uniformMeasure (-1) 1 =
      ((legendre n).map (algebraMap ℚ ℝ)).derivative.eval 0 := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
  have hrew : (fun r : ℝ ↦ ((legendre n).map (algebraMap ℚ ℝ)).eval r *
      polyakTsybakovKernelOfOrder l r) =
      fun r ↦ ∑ m ∈ Finset.range (l + 1),
        ((2 * (m : ℝ) + 1) * ((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) *
          (aeval r (legendre n) * aeval r (legendre m)) := by
    ext r
    rw [polyakTsybakovKernelOfOrder_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [eval_map, aeval_def]
    ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_aeval_legendre_mul]
    rw [Finset.sum_eq_single n]
    · have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      simp only [↓reduceIte]
      field_simp [h2n]
      ring
    · intro m _ hmn
      simp [Ne.symm hmn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnl)) hnot
  · intro m _
    have hcont : ∀ k : ℕ, Continuous (fun r : ℝ ↦ aeval r (legendre k)) := fun k ↦ by
      simpa [eval_map, aeval_def] using ((legendre k).map (algebraMap ℚ ℝ)).continuous
    exact (continuous_const.mul ((hcont n).mul (hcont m))).intervalIntegrable _ _

/-- **Reproducing-derivative property** of `polyakTsybakovKernelOfOrder l` under
`uniformMeasure (-1) 1`: for every real polynomial `Q` of natural degree at most `l`,
`∫ r, Q(r) * K_l(r) ∂uniformMeasure (-1) 1 = Q'(0)`. -/
theorem integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure {l : ℕ} {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ l) :
    ∫ r, Q.eval r * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 =
      Q.derivative.eval 0 := by
  induction hdeg : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    rcases eq_or_ne Q 0 with rfl | hQne
    · simp
    · have hdl : d ≤ l := hdeg ▸ hQ
      let P : ℝ[X] := (legendre d).map (algebraMap ℚ ℝ)
      have hPdeg : P.natDegree = d := natDegree_map_legendre d
      have hPlc_pos : 0 < P.leadingCoeff := by
        rw [leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)), eq_ratCast]
        exact Rat.cast_pos.mpr (leadingCoeff_legendre_pos d)
      have hPlc_ne : P.leadingCoeff ≠ 0 := hPlc_pos.ne'
      let c : ℝ := Q.leadingCoeff / P.leadingCoeff
      let R : ℝ[X] := Q - C c * P
      have hQ_eq : Q = C c * P + R := by simp [R]
      have hR_eval : ∫ r, R.eval r * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 =
          R.derivative.eval 0 := by
        rcases eq_or_ne R 0 with hR0 | hRne
        · simp [hR0]
        · have hR_lt : R.natDegree < d := by
            have hR_le : R.natDegree ≤ d :=
              natDegree_sub_le_iff_left ((natDegree_C_mul_le c P).trans hPdeg.le) |>.mpr hdeg.le
            refine lt_of_le_of_ne hR_le fun hRd ↦ ?_
            have hRc : R.coeff d = 0 := by
              simp only [R, coeff_sub, coeff_C_mul]
              have hQlc : Q.coeff d = Q.leadingCoeff := by rw [leadingCoeff, hdeg]
              have hPlc : P.coeff d = P.leadingCoeff := by rw [leadingCoeff, hPdeg]
              rw [hQlc, hPlc, div_mul_cancel₀ _ hPlc_ne, sub_self]
            exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRd]; exact hRc)
          exact ih R.natDegree hR_lt (hR_lt.le.trans hdl) rfl
      have hP_eval : ∫ r, P.eval r * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 =
          P.derivative.eval 0 :=
        integral_map_legendre_mul_polyakTsybakovKernelOfOrder hdl
      have hInt1 : Integrable (fun r ↦ c * (P.eval r * polyakTsybakovKernelOfOrder l r))
          (uniformMeasure (-1) 1) :=
        integrable_continuous_uniformMeasure_neg_one_one
          (continuous_const.mul (P.continuous.mul (continuous_polyakTsybakovKernelOfOrder l)))
      have hInt2 : Integrable (fun r ↦ R.eval r * polyakTsybakovKernelOfOrder l r)
          (uniformMeasure (-1) 1) :=
        integrable_continuous_uniformMeasure_neg_one_one
          (R.continuous.mul (continuous_polyakTsybakovKernelOfOrder l))
      have hfun : (fun r ↦ Q.eval r * polyakTsybakovKernelOfOrder l r) =
          fun r ↦ c * (P.eval r * polyakTsybakovKernelOfOrder l r) +
            R.eval r * polyakTsybakovKernelOfOrder l r := by
        ext r; rw [hQ_eq, eval_add, eval_mul, eval_C]; ring
      rw [hfun, integral_add hInt1 hInt2, integral_const_mul, hP_eval, hR_eval, hQ_eq,
        derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]

/-- **Interval-integral reproducing-derivative property** of `polyakTsybakovKernelOfOrder l`:
for every real polynomial `Q` with `Q.natDegree ≤ l`,
`(1 / 2) * ∫ r in (-1)..1, Q(r) * K_l(r) = Q'(0)`. -/
theorem intervalIntegral_eval_mul_polyakTsybakovKernelOfOrder {l : ℕ} {Q : ℝ[X]}
    (hQ : Q.natDegree ≤ l) :
    (1 / 2 : ℝ) * ∫ r in (-1 : ℝ)..1, Q.eval r * polyakTsybakovKernelOfOrder l r =
      Q.derivative.eval 0 := by
  have h := integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure hQ
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul,
    show (1 - (-1) : ℝ)⁻¹ = 1 / 2 by norm_num] at h
  exact h

/-- Reproducing-derivative property stated in terms of `Polynomial.degree ≤ l`. -/
theorem integral_eval_mul_polyakTsybakovKernelOfOrder_of_degree_le {l : ℕ} {Q : ℝ[X]}
    (hQ : Q.degree ≤ l) :
    ∫ r, Q.eval r * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 =
      Q.derivative.eval 0 :=
  integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure (natDegree_le_of_degree_le hQ)

/-- Every `polyakTsybakovKernelOfOrder l` has zero mean under `uniformMeasure (-1) 1`. -/
@[simp] theorem integral_polyakTsybakovKernelOfOrder_uniformMeasure (l : ℕ) :
    ∫ r, polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 = 0 := by
  simpa using integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure (l := l) (Q := 1)
    (by simp)

/-- Every `polyakTsybakovKernel β` has zero mean under `uniformMeasure (-1) 1`. -/
@[simp] theorem integral_polyakTsybakovKernel_uniformMeasure (β : ℝ) :
    ∫ r, polyakTsybakovKernel β r ∂uniformMeasure (-1) 1 = 0 :=
  integral_polyakTsybakovKernelOfOrder_uniformMeasure (⌈β⌉₊ - 1)

/-- Unified monomial moment identity for `polyakTsybakovKernelOfOrder l`: for every `j ≤ l`,
`∫ r, r ^ j * K_l(r) ∂uniformMeasure (-1) 1 = if j = 1 then 1 else 0`. -/
theorem integral_pow_mul_polyakTsybakovKernelOfOrder_eq_ite {l j : ℕ} (hjl : j ≤ l) :
    ∫ r, r ^ j * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 =
      if j = 1 then 1 else 0 := by
  have h := integral_eval_mul_polyakTsybakovKernelOfOrder_uniformMeasure (l := l) (Q := X ^ j)
    (by simpa [natDegree_X_pow] using hjl)
  simp only [eval_pow, eval_X] at h
  rw [h]
  rcases j with _ | _ | k <;> simp

/-- First-moment normalization of `polyakTsybakovKernelOfOrder l` for `1 ≤ l`:
`∫ r, r * K_l(r) ∂uniformMeasure (-1) 1 = 1`. -/
theorem integral_mul_polyakTsybakovKernelOfOrder_uniformMeasure {l : ℕ} (hl : 1 ≤ l) :
    ∫ r, r * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 = 1 := by
  simpa using integral_pow_mul_polyakTsybakovKernelOfOrder_eq_ite hl

/-- Higher-moment annihilation of `polyakTsybakovKernelOfOrder l` for `2 ≤ j ≤ l`:
`∫ r, r ^ j * K_l(r) ∂uniformMeasure (-1) 1 = 0`. -/
theorem integral_pow_mul_polyakTsybakovKernelOfOrder_eq_zero {l j : ℕ}
    (hj : 2 ≤ j) (hjl : j ≤ l) :
    ∫ r, r ^ j * polyakTsybakovKernelOfOrder l r ∂uniformMeasure (-1) 1 = 0 := by
  rw [integral_pow_mul_polyakTsybakovKernelOfOrder_eq_ite hjl,
    ite_eq_right_iff.mpr fun h ↦ by omega]

/-- First-moment normalization of `polyakTsybakovKernel β` for `1 < β`:
`∫ r, r * K_β(r) ∂uniformMeasure (-1) 1 = 1`. -/
theorem integral_mul_polyakTsybakovKernel_uniformMeasure {β : ℝ} (hβ : 1 < β) :
    ∫ r, r * polyakTsybakovKernel β r ∂uniformMeasure (-1) 1 = 1 := by
  have hlt : 1 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ)
  exact integral_mul_polyakTsybakovKernelOfOrder_uniformMeasure (by omega)

/-- Unified monomial moment identity for `polyakTsybakovKernel β` when `0 < β` and `(j : ℝ) < β`. -/
theorem integral_pow_mul_polyakTsybakovKernel_eq_ite {β : ℝ} {j : ℕ}
    (hβ : 0 < β) (hjβ : (j : ℝ) < β) :
    ∫ r, r ^ j * polyakTsybakovKernel β r ∂uniformMeasure (-1) 1 = if j = 1 then 1 else 0 := by
  have hlt : j < ⌈β⌉₊ := Nat.lt_ceil.mpr hjβ
  have hpos : 0 < ⌈β⌉₊ := Nat.ceil_pos.mpr hβ
  exact integral_pow_mul_polyakTsybakovKernelOfOrder_eq_ite (l := ⌈β⌉₊ - 1) (by omega)

/-- Higher-moment annihilation for `polyakTsybakovKernel β` whenever `2 ≤ j` and `(j : ℝ) < β`. -/
theorem integral_pow_mul_polyakTsybakovKernel_eq_zero {β : ℝ} {j : ℕ}
    (hj : 2 ≤ j) (hjβ : (j : ℝ) < β) :
    ∫ r, r ^ j * polyakTsybakovKernel β r ∂uniformMeasure (-1) 1 = 0 := by
  have hβ : 0 < β := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ j) hjβ
  rw [integral_pow_mul_polyakTsybakovKernel_eq_ite hβ hjβ, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Integrability of `r ↦ |r| ^ β * |polyakTsybakovKernel β r|` under `uniformMeasure (-1) 1`
for `0 ≤ β`. -/
theorem integrable_abs_rpow_mul_abs_polyakTsybakovKernel_uniformMeasure {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun r ↦ |r| ^ β * |polyakTsybakovKernel β r|) (uniformMeasure (-1) 1) :=
  integrable_continuous_uniformMeasure_neg_one_one
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ).mul (continuous_polyakTsybakovKernel β).abs)

end ReproducingMoments

/-! ### 4. Parseval Energy, Bach–Perchet Smoothness Bounds, and Exponent Sharpness -/

section SmoothnessBounds

/-- Interval `L²([-1, 1])` squared-norm functional `κ(K) = ∫ u in (-1)..1, (K u) ^ 2`. -/
@[expose]
noncomputable def polyakTsybakovKappaSq (K : ℝ → ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, (K u) ^ 2

/-- Definitional formula for `Polynomial.polyakTsybakovKappaSq`. -/
theorem polyakTsybakovKappaSq_def (K : ℝ → ℝ) :
    polyakTsybakovKappaSq K = ∫ u in (-1 : ℝ)..1, (K u) ^ 2 := rfl

/-- Interval `β`-moment functional `κ_β(K) = ∫ u in (-1)..1, |u| ^ β * |K u|`. -/
@[expose]
noncomputable def polyakTsybakovKappaBeta (β : ℝ) (K : ℝ → ℝ) : ℝ :=
  ∫ u in (-1 : ℝ)..1, |u| ^ β * |K u|

/-- Definitional formula for `Polynomial.polyakTsybakovKappaBeta`. -/
theorem polyakTsybakovKappaBeta_def (β : ℝ) (K : ℝ → ℝ) :
    polyakTsybakovKappaBeta β K = ∫ u in (-1 : ℝ)..1, |u| ^ β * |K u| := rfl

/-- The squared-norm functional `polyakTsybakovKappaSq` vanishes on the zero kernel. -/
@[simp, grind =] theorem polyakTsybakovKappaSq_zero : polyakTsybakovKappaSq 0 = 0 := by
  simp [polyakTsybakovKappaSq_def]

/-- The `β`-moment functional `polyakTsybakovKappaBeta` vanishes on the zero kernel. -/
@[simp, grind =]
theorem polyakTsybakovKappaBeta_zero (β : ℝ) : polyakTsybakovKappaBeta β 0 = 0 := by
  simp [polyakTsybakovKappaBeta_def]

/-- Nonnegativity of `polyakTsybakovKappaSq K`. -/
theorem polyakTsybakovKappaSq_nonneg (K : ℝ → ℝ) : 0 ≤ polyakTsybakovKappaSq K :=
  intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ sq_nonneg (K u)

/-- Nonnegativity of `polyakTsybakovKappaBeta β K`. -/
theorem polyakTsybakovKappaBeta_nonneg (β : ℝ) (K : ℝ → ℝ) : 0 ≤ polyakTsybakovKappaBeta β K :=
  intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg u) β) (abs_nonneg (K u))

/-- Bridge between the `uniformMeasure (-1) 1` second moment and `polyakTsybakovKappaSq K`. -/
theorem integral_sq_eq_polyakTsybakovKappaSq_div_two (K : ℝ → ℝ) :
    ∫ r, (K r) ^ 2 ∂uniformMeasure (-1) 1 = polyakTsybakovKappaSq K / 2 := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, polyakTsybakovKappaSq_def]
  ring

/-- Bridge between the `uniformMeasure (-1) 1` absolute `β`-moment and
`polyakTsybakovKappaBeta β K`. -/
theorem integral_abs_rpow_mul_abs_eq_polyakTsybakovKappaBeta_div_two (β : ℝ) (K : ℝ → ℝ) :
    ∫ r, |r| ^ β * |K r| ∂uniformMeasure (-1) 1 = polyakTsybakovKappaBeta β K / 2 := by
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul,
    polyakTsybakovKappaBeta_def]; ring

/-- **Parseval energy identity** for `polyakTsybakovKernelOfOrder l` on `[-1, 1]`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder (l : ℕ) :
    polyakTsybakovKappaSq (polyakTsybakovKernelOfOrder l) =
      2 * ∑ m ∈ Finset.range (l + 1),
        (2 * (m : ℝ) + 1) * (((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) ^ 2 := by
  have hbridge := integral_sq_eq_polyakTsybakovKappaSq_div_two (polyakTsybakovKernelOfOrder l)
  let c : ℕ → ℝ := fun m ↦ deriv (probLegendreFun (-1) 1 m) 0
  have hexp : (fun r : ℝ ↦ (polyakTsybakovKernelOfOrder l r) ^ 2) =
      fun r ↦ ∑ m ∈ Finset.range (l + 1), ∑ n ∈ Finset.range (l + 1),
        (c m * c n) * (probLegendreFun (-1) 1 m r * probLegendreFun (-1) 1 n r) := by
    ext r; rw [polyakTsybakovKernelOfOrder_eq_sum_probLegendreFun, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hint : ∫ r, (polyakTsybakovKernelOfOrder l r) ^ 2 ∂uniformMeasure (-1) 1 =
      ∑ m ∈ Finset.range (l + 1), (c m) ^ 2 := by
    rw [hexp, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
      (integrable_probLegendreFun_mul_uniformMeasure (-1) 1 m n).const_mul (c m * c n)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦
      (integrable_probLegendreFun_mul_uniformMeasure (-1) 1 m n).const_mul (c m * c n)]
    simp_rw [integral_const_mul,
      integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
    rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Ne.symm hnm]) (fun h ↦ absurd hm h)]
    simp [sq]
  have hc_sq : ∀ m, (c m) ^ 2 =
      (2 * (m : ℝ) + 1) * (((legendre m).map (algebraMap ℚ ℝ)).derivative.eval 0) ^ 2 := fun m ↦ by
    dsimp only [c]; rw [deriv_probLegendreFun_neg_one_one_zero, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
  simp_rw [hc_sq] at hint; linarith [hbridge.symm.trans hint]

/-- Odd-index Parseval formula for `polyakTsybakovKernelOfOrder l` over `range ((l + 1) / 2)`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_eq_sum_odd (l : ℕ) :
    polyakTsybakovKappaSq (polyakTsybakovKernelOfOrder l) =
      2 * ∑ j ∈ Finset.range ((l + 1) / 2),
        (4 * (j : ℝ) + 3) *
          (((legendre (2 * j + 1)).map (algebraMap ℚ ℝ)).derivative.eval 0) ^ 2 := by
  rw [polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder]; congr 1
  induction l with
  | zero => simp
  | succ k ih =>
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Finset.sum_range_succ, ih, show (j + j + 1 + 1) / 2 = j + 1 by omega,
        show (j + j + 1) / 2 = j by omega, Finset.sum_range_succ]; congr 1
      rw [show j + j + 1 = 2 * j + 1 by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]; ring
    · rw [Finset.sum_range_succ, ih, show (2 * j + 1 + 1 + 1) / 2 = (2 * j + 1 + 1) / 2 by omega,
        show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
        eval_zero_derivative_map_legendre_two_mul (j + 1)]; ring

/-- Exact squared norm `κ(K_β) = 6` for `β ∈ [2, 3]`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc_two_three
    {β : ℝ} (hβ : β ∈ Set.Icc (2 : ℝ) 3) :
    polyakTsybakovKappaSq (polyakTsybakovKernel β) = 6 := by
  have hfun : polyakTsybakovKernel β = fun r ↦ 3 * r := by
    ext r; exact polyakTsybakovKernel_eq_of_mem_Icc_two_three hβ r
  have heq : (fun u : ℝ ↦ (3 * u) ^ 2) = fun u ↦ 9 * u ^ 2 := by ext u; ring
  rw [hfun, polyakTsybakovKappaSq_def, heq, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Exact squared norm `κ(K_β) = 75 / 2` for `β ∈ (3, 5]`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Ioc_three_five
    {β : ℝ} (hβ : β ∈ Set.Ioc (3 : ℝ) 5) :
    polyakTsybakovKappaSq (polyakTsybakovKernel β) = 75 / 2 := by
  have hlt : 3 < ⌈β⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hβ.1)
  have hle : ⌈β⌉₊ ≤ 5 := Nat.ceil_le.mpr (by exact_mod_cast hβ.2)
  change polyakTsybakovKappaSq (polyakTsybakovKernelOfOrder (⌈β⌉₊ - 1)) = 75 / 2
  rw [polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_eq_sum_odd,
    show (⌈β⌉₊ - 1 + 1) / 2 = 2 by omega]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [show 2 * 0 + 1 = 1 from rfl, show 2 * 1 + 1 = 3 from rfl,
    (eval_zero_derivative_map_legendre_two_mul_add_one 0).trans (by norm_num : _ = (1 : ℝ)),
    (eval_zero_derivative_map_legendre_two_mul_add_one 1).trans (by norm_num : _ = (-3 / 2 : ℝ))]
  norm_num

/-- **Wallis central binomial bound**: `((2j).choose j / 4^j)^2 ≤ 1 / (3j + 1)` for all `j : ℕ`. -/
theorem centralBinom_div_four_pow_sq_le (j : ℕ) :
    (((2 * j).choose j : ℝ) / 4 ^ j) ^ 2 ≤ 1 / (3 * (j : ℝ) + 1) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [centralBinom_div_four_pow_succ, mul_pow]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    rw [Nat.cast_add, Nat.cast_one, show 3 * ((j : ℝ) + 1) + 1 = 3 * (j : ℝ) + 4 by ring]
    have h1 : (0 : ℝ) < 2 * (j : ℝ) + 2 := by positivity
    have h2 : (0 : ℝ) < 3 * (j : ℝ) + 1 := by positivity
    rw [div_pow, mul_one_div, div_div,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos h1) h2) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- Quadratic upper bound on the `(2j + 1)`-st Legendre Parseval summand:
`(4j + 3) * (P_{2j+1}'(0))^2 ≤ 6 j^2 + 9 j + 3`. -/
theorem four_mul_add_three_mul_eval_zero_derivative_legendre_sq_le (j : ℕ) :
    (4 * (j : ℝ) + 3) * (((legendre (2 * j + 1)).map (algebraMap ℚ ℝ)).derivative.eval 0) ^ 2 ≤
      6 * (j : ℝ) ^ 2 + 9 * (j : ℝ) + 3 := by
  have hsq : (((legendre (2 * j + 1)).map (algebraMap ℚ ℝ)).derivative.eval 0) ^ 2 =
      (2 * (j : ℝ) + 1) ^ 2 * (((2 * j).choose j : ℝ) / 4 ^ j) ^ 2 := by
    rw [eval_zero_derivative_map_legendre_two_mul_add_one,
      show (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) / 4 ^ j =
        (-1 : ℝ) ^ j * (2 * (j : ℝ) + 1) * (((2 * j).choose j : ℝ) / 4 ^ j) by ring,
      mul_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsq, ← mul_assoc]
  have h1 : (0 : ℝ) ≤ (4 * (j : ℝ) + 3) * (2 * (j : ℝ) + 1) ^ 2 := by positivity
  have hw := mul_le_mul_of_nonneg_left (centralBinom_div_four_pow_sq_le j) h1
  refine hw.trans ?_
  have hden : (0 : ℝ) < 3 * (j : ℝ) + 1 := by positivity
  rw [mul_one_div, div_le_iff₀ hden]
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

private lemma two_mul_sum_quadratic_range (M : ℕ) :
    2 * ∑ j ∈ Finset.range M, (6 * (j : ℝ) ^ 2 + 9 * (j : ℝ) + 3) =
      (M : ℝ) * (4 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_le_cubic (l : ℕ) :
    polyakTsybakovKappaSq (polyakTsybakovKernelOfOrder l) ≤
      (((l + 1) / 2 : ℕ) : ℝ) *
        (4 * (((l + 1) / 2 : ℕ) : ℝ) ^ 2 + 3 * (((l + 1) / 2 : ℕ) : ℝ) - 1) := by
  rw [polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_eq_sum_odd, ← two_mul_sum_quadratic_range]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ four_mul_add_three_mul_eval_zero_derivative_legendre_sq_le j)
    (by norm_num)

private lemma intervalIntegral_abs_rpow_two_mul {β : ℝ} (hβ : 0 ≤ β) :
    ∫ u in (-1 : ℝ)..1, |u| ^ (2 * β) = 2 / (2 * β + 1) := by
  have hcont : Continuous (fun u : ℝ ↦ |u| ^ (2 * β)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := -1) (b := 0) (c := 1)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
  have hneg : ∫ u in (-1 : ℝ)..0, |u| ^ (2 * β) = ∫ u in (0 : ℝ)..1, |u| ^ (2 * β) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun u : ℝ ↦ |u| ^ (2 * β)) (a := 0)
      (b := 1)
    simpa [abs_neg] using hcomp.symm
  have hpos : ∫ u in (0 : ℝ)..1, |u| ^ (2 * β) = 1 / (2 * β + 1) := by
    have hcongr : ∫ u in (0 : ℝ)..1, |u| ^ (2 * β) = ∫ u in (0 : ℝ)..1, u ^ (2 * β) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [abs_of_nonneg hu.1]
    rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by positivity)]
    ring
  rw [← hsplit, hneg, hpos]
  ring

/-- **Cauchy–Schwarz `β`-moment bound** on `[-1, 1]`: for `0 ≤ β` and continuous `K : ℝ → ℝ`,
`κ_β(K)^2 ≤ (2 / (2β + 1)) * κ(K)`. -/
theorem polyakTsybakovKappaBeta_sq_le {β : ℝ} {K : ℝ → ℝ} (hβ : 0 ≤ β) (hK : Continuous K) :
    (polyakTsybakovKappaBeta β K) ^ 2 ≤ (2 / (2 * β + 1)) * polyakTsybakovKappaSq K := by
  let A : ℝ := 2 / (2 * β + 1)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_ne : A ≠ 0 := hA_pos.ne'
  let t : ℝ := polyakTsybakovKappaBeta β K / A
  have hf1 : IntervalIntegrable (fun u : ℝ ↦ t ^ 2 * |u| ^ (2 * β)) volume (-1) 1 :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)))
      |>.intervalIntegrable _ _
  have hf2 : IntervalIntegrable (fun u : ℝ ↦ 2 * t * (|u| ^ β * |K u|)) volume (-1) 1 :=
    (continuous_const.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr hβ).mul hK.abs))
      |>.intervalIntegrable _ _
  have hf3 : IntervalIntegrable (fun u : ℝ ↦ (K u) ^ 2) volume (-1) 1 :=
    (hK.pow 2).intervalIntegrable _ _
  have hquad_nonneg : 0 ≤ ∫ u in (-1 : ℝ)..1, (t * |u| ^ β - |K u|) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ sq_nonneg _
  have hexp : (fun u : ℝ ↦ (t * |u| ^ β - |K u|) ^ 2) =
      fun u ↦ (t ^ 2 * |u| ^ (2 * β) - 2 * t * (|u| ^ β * |K u|)) + (K u) ^ 2 := by
    ext u
    have hrpow : (|u| ^ β) ^ 2 = |u| ^ (2 * β) := by
      rw [← Real.rpow_natCast (|u| ^ β) 2, ← Real.rpow_mul (abs_nonneg u)]; congr 1; ring
    calc (t * |u| ^ β - |K u|) ^ 2
        = t ^ 2 * (|u| ^ β) ^ 2 - 2 * t * (|u| ^ β * |K u|) + |K u| ^ 2 := by ring
      _ = (t ^ 2 * |u| ^ (2 * β) - 2 * t * (|u| ^ β * |K u|)) + (K u) ^ 2 := by
          rw [hrpow, sq_abs]
  rw [hexp, intervalIntegral.integral_add (hf1.sub hf2) hf3,
    intervalIntegral.integral_sub hf1 hf2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_abs_rpow_two_mul hβ,
    ← polyakTsybakovKappaBeta_def, ← polyakTsybakovKappaSq_def] at hquad_nonneg
  change 0 ≤ t ^ 2 * A - 2 * t * polyakTsybakovKappaBeta β K + polyakTsybakovKappaSq K
    at hquad_nonneg
  have hmul := mul_nonneg hA_pos.le hquad_nonneg
  have hsimp : A * (t ^ 2 * A - 2 * t * polyakTsybakovKappaBeta β K + polyakTsybakovKappaSq K) =
      A * polyakTsybakovKappaSq K - (polyakTsybakovKappaBeta β K) ^ 2 := by
    dsimp [t]; field_simp [hA_ne]; ring
  linarith

private lemma half_ceil_ge_one_and_two_mul_sub_one_lt {β : ℝ} (hβ : 2 ≤ β) :
    1 ≤ (⌈β⌉₊ - 1 + 1) / 2 ∧ 2 * (((⌈β⌉₊ - 1 + 1) / 2 : ℕ) : ℝ) - 1 < β := by
  have hceil_ge : 2 ≤ ⌈β⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith : ((1 : ℕ) : ℝ) < β)
  refine ⟨by omega, ?_⟩
  have hcast : ((2 * ((⌈β⌉₊ - 1 + 1) / 2) - 1 : ℕ) : ℝ) ≤ ((⌈β⌉₊ - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
  linarith [cast_nat_ceil_sub_one_lt (by linarith : 0 < β)]

/-- **Bach–Perchet cubic `L²` energy bound**: `κ(K_β) ≤ 3 * β ^ 3` for all `2 ≤ β`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernel_le_three_mul_cube {β : ℝ} (hβ : 2 ≤ β) :
    polyakTsybakovKappaSq (polyakTsybakovKernel β) ≤ 3 * β ^ 3 := by
  let M : ℕ := (⌈β⌉₊ - 1 + 1) / 2
  have hκ_le := polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_le_cubic (⌈β⌉₊ - 1)
  obtain ⟨hM_ge, h2M_lt⟩ := half_ceil_ge_one_and_two_mul_sub_one_lt hβ
  change polyakTsybakovKappaSq (polyakTsybakovKernel β) ≤
    (M : ℝ) * (4 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) at hκ_le
  change 1 ≤ M at hM_ge; change 2 * (M : ℝ) - 1 < β at h2M_lt
  rcases eq_or_lt_of_le hM_ge with hM1 | hM2
  · rw [← hM1] at hκ_le; norm_num at hκ_le; nlinarith [sq_nonneg (β - 2)]
  · obtain ⟨k, hMk⟩ := Nat.exists_eq_add_of_le' hM2
    have hMkR : (M : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hMk
    have hcube_mono : (2 * (M : ℝ) - 1) ^ 3 ≤ β ^ 3 := pow_le_pow_left₀ (by linarith) h2M_lt.le 3
    have hpoly : (M : ℝ) * (4 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) ≤ 3 * (2 * (M : ℝ) - 1) ^ 3 := by
      rw [hMkR]; nlinarith [sq_nonneg (k : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]
    linarith

/-- **Bach–Perchet `L²` norm bound**: `√(κ(K_β)) ≤ √3 * β ^ (3 / 2)` for all `2 ≤ β`. -/
theorem sqrt_polyakTsybakovKappaSq_polyakTsybakovKernel_le {β : ℝ} (hβ : 2 ≤ β) :
    Real.sqrt (polyakTsybakovKappaSq (polyakTsybakovKernel β)) ≤
      Real.sqrt 3 * β ^ ((3 : ℝ) / 2) := by
  have hβ0 : 0 ≤ β := by linarith
  have hle := Real.sqrt_le_sqrt (polyakTsybakovKappaSq_polyakTsybakovKernel_le_three_mul_cube hβ)
  have hpow : β ^ (3 : ℕ) = (β ^ ((3 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (β ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hβ0,
      show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), hpow,
    Real.sqrt_sq (Real.rpow_nonneg hβ0 _)] at hle

/-- **Refined Bach–Perchet factored `L²` energy bound**:
`κ(K_β) ≤ 4 * (2β + 1) * (β - 1) ^ 2` for all `2 ≤ β`. -/
theorem polyakTsybakovKappaSq_polyakTsybakovKernel_le_four_mul {β : ℝ} (hβ : 2 ≤ β) :
    polyakTsybakovKappaSq (polyakTsybakovKernel β) ≤ 4 * (2 * β + 1) * (β - 1) ^ 2 := by
  let M : ℕ := (⌈β⌉₊ - 1 + 1) / 2
  have hκ_le := polyakTsybakovKappaSq_polyakTsybakovKernelOfOrder_le_cubic (⌈β⌉₊ - 1)
  obtain ⟨hM_ge, h2M_lt⟩ := half_ceil_ge_one_and_two_mul_sub_one_lt hβ
  change polyakTsybakovKappaSq (polyakTsybakovKernel β) ≤
    (M : ℝ) * (4 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) at hκ_le
  change 1 ≤ M at hM_ge; change 2 * (M : ℝ) - 1 < β at h2M_lt
  rcases eq_or_lt_of_le hM_ge with hM1 | hM2
  · rw [← hM1] at hκ_le; norm_num at hκ_le; nlinarith [sq_nonneg (β - 2)]
  · obtain ⟨k, hMk⟩ := Nat.exists_eq_add_of_le' hM2
    have hMkR : (M : ℝ) = (k : ℝ) + 2 := by exact_mod_cast hMk
    have hmono2 : ((2 * (M : ℝ) - 1) - 1) ^ 2 ≤ (β - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hprod_mono : 4 * (2 * (2 * (M : ℝ) - 1) + 1) * ((2 * (M : ℝ) - 1) - 1) ^ 2 ≤
        4 * (2 * β + 1) * (β - 1) ^ 2 :=
      (mul_le_mul_of_nonneg_left hmono2 (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have hpoly : (M : ℝ) * (4 * (M : ℝ) ^ 2 + 3 * (M : ℝ) - 1) ≤
        4 * (2 * (2 * (M : ℝ) - 1) + 1) * ((2 * (M : ℝ) - 1) - 1) ^ 2 := by
      rw [hMkR]; nlinarith [sq_nonneg (k : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]
    linarith

/-- **Bach–Perchet `β`-moment bound**: `κ_β(K_β) ≤ 2 * √2 * (β - 1)` for all `2 ≤ β`. -/
theorem polyakTsybakovKappaBeta_polyakTsybakovKernel_le {β : ℝ} (hβ : 2 ≤ β) :
    polyakTsybakovKappaBeta β (polyakTsybakovKernel β) ≤ 2 * Real.sqrt 2 * (β - 1) := by
  have hcs := polyakTsybakovKappaBeta_sq_le (by linarith : 0 ≤ β)
    (continuous_polyakTsybakovKernel β)
  have hκ := polyakTsybakovKappaSq_polyakTsybakovKernel_le_four_mul hβ
  have hpos : (0 : ℝ) < 2 * β + 1 := by linarith
  have hsq : (polyakTsybakovKappaBeta β (polyakTsybakovKernel β)) ^ 2 ≤
      (2 * Real.sqrt 2 * (β - 1)) ^ 2 := by
    calc (polyakTsybakovKappaBeta β (polyakTsybakovKernel β)) ^ 2
        ≤ (2 / (2 * β + 1)) * (4 * (2 * β + 1) * (β - 1) ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hκ (by positivity))
      _ = 8 * (β - 1) ^ 2 := by field_simp [hpos.ne']; ring
      _ = (2 * Real.sqrt 2 * (β - 1)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (polyakTsybakovKappaBeta_nonneg β _),
    Real.sqrt_sq (mul_nonneg (by positivity) (by linarith) : 0 ≤ 2 * Real.sqrt 2 * (β - 1))]
    at hsqrt

/-- **Necessity of the square root on `κ(K_β)`**: for every `β ∈ [2, 9 / 4]` (in particular at
`β = 9 / 4 > 2`), `√3 * β ^ (3 / 2) < κ(K_β)`, refuting the unsquared bound `κ ≤ √3 * β ^ (3 / 2)`.
-/
theorem lt_polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc
    {β : ℝ} (hβ : β ∈ Set.Icc (2 : ℝ) (9 / 4)) :
    Real.sqrt 3 * β ^ ((3 : ℝ) / 2) < polyakTsybakovKappaSq (polyakTsybakovKernel β) := by
  rcases hβ with ⟨h2, h94⟩
  have hβ0 : 0 ≤ β := by linarith
  rw [polyakTsybakovKappaSq_polyakTsybakovKernel_of_mem_Icc_two_three ⟨h2, by linarith⟩]
  have hsq_lt : (Real.sqrt 3 * β ^ ((3 : ℝ) / 2)) ^ 2 < 6 ^ 2 := by
    have hpow : (β ^ ((3 : ℝ) / 2)) ^ 2 = β ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast (β ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hβ0,
        show (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hcube : β ^ (3 : ℕ) ≤ (9 / 4 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hβ0 h94 3
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hpow]
    linarith [show 3 * (9 / 4 : ℝ) ^ (3 : ℕ) < 6 ^ 2 by norm_num]
  have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hlt

end SmoothnessBounds

end Polynomial
