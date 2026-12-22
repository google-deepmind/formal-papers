module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.Approximation.ModifiedBSpline
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Boundary-Modified Cubic B-Spline Differential Quadrature Weight Matrices

Develops the exact collocation and derivative matrix entries, strict diagonal dominance margins,
mesh-independent $\ell_\infty$ operator-norm bounds, and polynomial differentiation properties of
the Babu–Han–Asharaf (2022) boundary-modified cubic B-spline differential quadrature method (DQM)
for $M \ge 7$:

1. **Diagonal dominance and inverse bounds for $\mathbf{A}_M$**: strict row diagonal dominance
   with margin $\delta = 2$ (`BSpline.modifiedCubicCollocMatrix_row_dom`,
   `BSpline.isStrictlyRowDiagDominant_modifiedCubicCollocMatrix`), strict column diagonal dominance
   with margin $\delta = 7/4$ (`BSpline.modifiedCubicCollocMatrix_col_dom`,
   `BSpline.isStrictlyColDiagDominant_modifiedCubicCollocMatrix`), invertibility
   (`BSpline.isUnit_modifiedCubicCollocMatrix`), and Varah's $\ell_\infty$ inverse norm bounds
   $\|\mathbf{A}_M^{-1}\|_\infty \le 1/2$ and $\|(\mathbf{A}_M^\top)^{-1}\|_\infty \le 4/7$.
2. **Exact norm of $(\mathbf{B}_M)^\top$ and DQM weight matrices**: exact $\ell_\infty$ operator
   norm $\|(\mathbf{B}_M)^\top\|_\infty = 2661/74$
   (`BSpline.linfty_opNorm_transpose_modifiedCubicDerivMatrix`), first- and second-order DQM
   weight matrices `BSpline.modifiedCubicDQM1`
   ($\mathbf{X}_M = (\mathbf{A}_M^{-1}\mathbf{B}_M)^\top$) and `BSpline.modifiedCubicDQM2`
   ($\mathbf{Y}_M = \mathbf{X}_M^2$), and mesh-independent operator
   norm bounds `BSpline.modifiedCubicWeightBound1` ($5322/259$) and
   `BSpline.modifiedCubicWeightBound2` ($(5322/259)^2$), together with mesh-scaled operator bounds
   for $(a / h^2)\,\mathbf{Y}_M + (b / h)\,\mathbf{X}_M$.
3. **Exact nodal differentiation on $\mathcal{P}_3$ and quartic sharpness**: exact nodal first- and
   second-order differentiation of all polynomials of degree $\le 3$ on $[a, a + M h]$
   (`BSpline.modifiedCubicDQM1_mulVec_poly_eq`, `BSpline.modifiedCubicDQM2_mulVec_poly_eq`), and
   the sharp quartic counterexample $P(s) = s^4$ at $M = 7$
   (`BSpline.modifiedCubicDQM1_mulVec_pow4_seven_zero`,
   `BSpline.modifiedCubicDQM1_mulVec_pow4_seven_ne`).

## Main declarations

* `BSpline.modifiedCubicCollocMatrix_row_dom`,
  `BSpline.isStrictlyRowDiagDominant_modifiedCubicCollocMatrix`,
  `BSpline.modifiedCubicCollocMatrix_col_dom`,
  `BSpline.isStrictlyColDiagDominant_modifiedCubicCollocMatrix`,
  `BSpline.isUnit_modifiedCubicCollocMatrix`,
  `BSpline.linfty_opNorm_inv_modifiedCubicCollocMatrix_le`,
  `BSpline.linfty_opNorm_inv_transpose_modifiedCubicCollocMatrix_le`,
  `BSpline.linfty_opNorm_transpose_modifiedCubicDerivMatrix`
* `BSpline.modifiedCubicDQM1`, `BSpline.modifiedCubicDQM1_def`, `BSpline.modifiedCubicDQM1_apply`,
  `BSpline.modifiedCubicDQM2`, `BSpline.modifiedCubicDQM2_def`, `BSpline.modifiedCubicDQM2_apply`,
  `BSpline.modifiedCubicWeightBound1`, `BSpline.modifiedCubicWeightBound1_def`,
  `BSpline.modifiedCubicWeightBound2`, `BSpline.modifiedCubicWeightBound2_def`,
  `BSpline.linfty_opNorm_modifiedCubicDQM1_le`, `BSpline.linfty_opNorm_modifiedCubicDQM2_le`,
  `BSpline.linfty_opNorm_linear_comb_modifiedCubicDQM_le`,
  `BSpline.linfty_opNorm_linear_comb_modifiedCubicDQM_le_of_ne_zero`
* `BSpline.modifiedCubicDQM1_mulVec_poly_eq`, `BSpline.modifiedCubicDQM2_mulVec_poly_eq`,
  `BSpline.modifiedCubicDQM1_mulVec_pow4_seven_zero`,
  `BSpline.modifiedCubicDQM1_mulVec_pow4_seven_ne`

## References

* Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T, *Modified Cubic B-spline Based
  Differential Quadrature Methods for Time-fractional Black-Scholes Equation*, arXiv:2508.06780
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Polynomial
open scoped ContDiff Matrix Matrix.Norms.Operator NNReal Topology

namespace BSpline

/-! ### 1. Exact Matrix Entries, Diagonal Dominance, and DQM Weight Bounds -/

private lemma card_node_nat (k : ℤ) (i : ℕ) :
    cardinalCubic 0 1 k (i : ℝ) =
      if (i : ℤ) = k then 4 else if (i : ℤ) = k - 1 ∨ (i : ℤ) = k + 1 then 1 else 0 := by
  have heq : (i : ℝ) = 0 + ((i : ℤ) : ℝ) * 1 := by simp
  rw [heq]
  by_cases h0 : (i : ℤ) = k
  · simp only [h0, ↓reduceIte]
    exact cardinalCubic_node_self 0 1 k
  by_cases hm : (i : ℤ) = k - 1
  · simp only [hm, true_or, ↓reduceIte]
    have h1 := cardinalCubic_node_sub_one (a := 0) zero_lt_one k
    simpa [hm] using h1
  by_cases hp : (i : ℤ) = k + 1
  · simp only [hp, or_true, ↓reduceIte]
    have h1 := cardinalCubic_node_add_one (a := 0) zero_lt_one k
    simpa [hp] using h1
  · simp only [h0, hm, hp, or_self, ↓reduceIte]
    refine cardinalCubic_node_eq_zero (a := 0) zero_lt_one k (i : ℤ) ?_
    rcases le_or_gt 0 ((i : ℤ) - k) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]; omega
    · rw [abs_of_neg hneg]; omega

private lemma deriv_card_node_nat (k : ℤ) (i : ℕ) :
    deriv (cardinalCubic 0 1 k) (i : ℝ) =
      if (i : ℤ) = k - 1 then 3 else if (i : ℤ) = k + 1 then -3 else 0 := by
  have heq : (i : ℝ) = 0 + ((i : ℤ) : ℝ) * 1 := by simp
  rw [heq]
  by_cases h0 : (i : ℤ) = k
  · simp only [h0, show ¬ (k = k - 1) by omega, show ¬ (k = k + 1) by omega, ↓reduceIte]
    exact deriv_cardinalCubic_node_self 0 1 k
  by_cases hm : (i : ℤ) = k - 1
  · simp only [hm, ↓reduceIte]
    simpa using deriv_cardinalCubic_node_sub_one (a := 0) zero_lt_one k
  by_cases hp : (i : ℤ) = k + 1
  · simp only [hp, ↓reduceIte]
    have h1 := deriv_cardinalCubic_node_add_one (a := 0) zero_lt_one k
    simpa [hp, show ¬ (k + 1 = k - 1) by omega] using h1
  · simp only [hm, hp, ↓reduceIte]
    refine deriv_cardinalCubic_node_eq_zero (a := 0) zero_lt_one k (i : ℤ) ?_
    rcases le_or_gt 0 ((i : ℤ) - k) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]; omega
    · rw [abs_of_neg hneg]; omega

private lemma colloc_row_left {M : ℕ} (j i : Fin (M + 1)) (hj : j.val ≤ 3) :
    modifiedCubicCollocMatrix M j i =
      if j.val = 0 then (if i.val = 0 then 8 else if i.val = 1 then 1 else 0)
      else if j.val = 1 then (if i.val = 1 then 37 / 8 else if i.val = 2 then 1 else 0)
      else if j.val = 2 then (if i.val = 2 then 144 / 37 else if i.val = 3 then 1 else 0)
      else (if i.val = 3 then 15 / 4 else if i.val = 4 then 1 else 0) := by
  rw [modifiedCubicCollocMatrix_apply]
  by_cases hi5 : 5 ≤ i.val
  · have hc : ∀ k : ℤ, k ≤ 3 → cardinalCubic 0 1 k (i.val : ℝ) = 0 := by
      intro k hk; rw [card_node_nat]; split_ifs <;> first | rfl | (exfalso; omega)
    interval_cases h : j.val
    · rw [modifiedCubic_zero 0 1 h, hc 0 (by omega), hc (-1) (by omega)]
      simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega]
    · rw [modifiedCubic_one 0 1 h, hc 1 (by omega), hc (-1) (by omega), hc 0 (by omega)]
      simp [show i.val ≠ 1 by omega, show i.val ≠ 2 by omega]
    · rw [modifiedCubic_two 0 1 h, hc 2 (by omega), hc (-1) (by omega), hc 0 (by omega),
        hc 1 (by omega)]
      simp [show i.val ≠ 2 by omega, show i.val ≠ 3 by omega]
    · rw [modifiedCubic_three 0 1 h, hc 3 (by omega), hc (-1) (by omega), hc 0 (by omega),
        hc 2 (by omega)]
      simp [show i.val ≠ 3 by omega, show i.val ≠ 4 by omega]
  · interval_cases h : j.val
    · rw [modifiedCubic_zero 0 1 h]; simp only [card_node_nat]; interval_cases i.val <;> norm_num
    · rw [modifiedCubic_one 0 1 h]; simp only [card_node_nat]; interval_cases i.val <;> norm_num
    · rw [modifiedCubic_two 0 1 h]; simp only [card_node_nat]; interval_cases i.val <;> norm_num
    · rw [modifiedCubic_three 0 1 h]; simp only [card_node_nat]; interval_cases i.val <;> norm_num

private lemma colloc_entry_formula {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1)) :
    modifiedCubicCollocMatrix M j i =
      if j.val = 0 then (if i.val = 0 then 8 else if i.val = 1 then 1 else 0)
      else if j.val = 1 then (if i.val = 1 then 37 / 8 else if i.val = 2 then 1 else 0)
      else if j.val = 2 then (if i.val = 2 then 144 / 37 else if i.val = 3 then 1 else 0)
      else if j.val = 3 then (if i.val = 3 then 15 / 4 else if i.val = 4 then 1 else 0)
      else if j.val = M - 3 then (if i.val = M - 3 then 15 / 4 else if i.val = M - 4 then 1 else 0)
      else if j.val = M - 2 then (if i.val = M - 2 then 144 / 37 else if i.val =
          M - 3 then 1 else 0)
      else if j.val = M - 1 then (if i.val = M - 1 then 37 / 8 else if i.val = M - 2 then 1 else 0)
      else if j.val = M then (if i.val = M then 8 else if i.val = M - 1 then 1 else 0)
      else (if i.val = j.val then 4 else if i.val + 1 = j.val ∨
          i.val = j.val + 1 then 1 else 0) := by
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    rw [colloc_row_left j i (by omega)]
    simp only [hj0, ↓reduceIte]
  by_cases hj1 : j.val = 1
  · simp only [hj1, ↓reduceIte]
    rw [colloc_row_left j i (by omega)]
    simp only [hj1, ↓reduceIte]
  by_cases hj2 : j.val = 2
  · have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hj2, h20, h21, ↓reduceIte]
    rw [colloc_row_left j i (by omega)]
    simp only [hj2, h20, h21, ↓reduceIte]
  by_cases hj3 : j.val = 3
  · have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hj3, h30, h31, h32, ↓reduceIte]
    rw [colloc_row_left j i (by omega)]
    simp only [hj3, h30, h31, h32, ↓reduceIte]
  have hiM : i.val ≤ M := Nat.le_of_lt_succ i.isLt
  have hjr_val : j.rev.val = M - j.val := by have := Fin.val_rev j; omega
  have hir_val : i.rev.val = M - i.val := by have := Fin.val_rev i; omega
  have hcent : modifiedCubicCollocMatrix M j i = modifiedCubicCollocMatrix M j.rev i.rev :=
    (modifiedCubicCollocMatrix_isCentrosymmetric hM).apply j i
  by_cases hjm3 : j.val = M - 3
  · simp only [hjm3, ↓reduceIte]
    rw [hcent, colloc_row_left j.rev i.rev (by omega)]
    have hjr3 : j.rev.val = 3 := by omega
    have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hjr3, h30, h31, h32, hir_val, ↓reduceIte]
    have hc1 : (M - i.val = 3) ↔ (i.val = M - 3) := by omega
    have hc2 : (M - i.val = 4) ↔ (i.val = M - 4) := by omega
    simp only [hc1, hc2, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
      show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega, ↓reduceIte]
  by_cases hjm2 : j.val = M - 2
  · simp only [hjm2, ↓reduceIte]
    rw [hcent, colloc_row_left j.rev i.rev (by omega)]
    have hjr2 : j.rev.val = 2 := by omega
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hjr2, h20, h21, hir_val, ↓reduceIte]
    have hc1 : (M - i.val = 2) ↔ (i.val = M - 2) := by omega
    have hc2 : (M - i.val = 3) ↔ (i.val = M - 3) := by omega
    simp only [hc1, hc2, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
      show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega, ↓reduceIte]
  by_cases hjm1 : j.val = M - 1
  · simp only [hjm1, ↓reduceIte]
    rw [hcent, colloc_row_left j.rev i.rev (by omega)]
    have hjr1 : j.rev.val = 1 := by omega
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [hjr1, h10, hir_val, ↓reduceIte]
    have hc1 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    have hc2 : (M - i.val = 2) ↔ (i.val = M - 2) := by omega
    simp only [hc1, hc2, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
      show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega, show M - 1 ≠ M - 3 by omega,
      show M - 1 ≠ M - 2 by omega, ↓reduceIte]
  by_cases hjm0 : j.val = M
  · simp only [hjm0, ↓reduceIte]
    rw [hcent, colloc_row_left j.rev i.rev (by omega)]
    have hjr0 : j.rev.val = 0 := by omega
    simp only [hjr0, hir_val, ↓reduceIte]
    have hc1 : (M - i.val = 0) ↔ (i.val = M) := by omega
    have hc2 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    simp only [hc1, hc2, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
      show M ≠ 3 by omega, show M ≠ M - 3 by omega, show M ≠ M - 2 by omega,
      show M ≠ M - 1 by omega, ↓reduceIte]
  · simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, ↓reduceIte]
    rw [modifiedCubicCollocMatrix_apply, modifiedCubic_interior 0 1 (by omega) (by omega),
      card_node_nat]
    have hc1 : ((i.val : ℤ) = (j.val : ℤ)) ↔ (i.val = j.val) := by omega
    have hc2 : ((i.val : ℤ) = (j.val : ℤ) - 1 ∨ (i.val : ℤ) = (j.val : ℤ) + 1) ↔
        (i.val + 1 = j.val ∨ i.val = j.val + 1) := by omega
    simp only [hc1, hc2]

private lemma deriv_row_left {M : ℕ} (j i : Fin (M + 1)) (hj : j.val ≤ 3) :
    modifiedCubicDerivMatrix M j i =
      if j.val = 0 then (if i.val = 0 then -12 else if i.val = 1 then -3 else 0)
      else if j.val = 1 then
        (if i.val = 0 then 27 / 2 else if i.val = 1 then -15 / 8 else if i.val = 2 then -3 else 0)
      else if j.val = 2 then
        (if i.val = 0 then -276 / 37 else if i.val = 1 then 174 / 37
          else if i.val = 2 then 12 / 37 else if i.val = 3 then -3 else 0)
      else
        (if i.val = 0 then 3 else if i.val = 1 then -3 / 2 else if i.val = 2 then 3
          else if i.val = 3 then 3 / 4 else if i.val = 4 then -3 else 0) := by
  rw [modifiedCubicDerivMatrix_apply]
  have hd : ∀ k : ℤ, DifferentiableAt ℝ (cardinalCubic 0 1 k) (i.val : ℝ) :=
    fun k ↦ (contDiff_cardinalCubic 0 1 k).differentiable (by decide) _
  have hd_j : deriv (modifiedCubic M 0 1 j) (i.val : ℝ) =
      if j.val = 0 then
        deriv (cardinalCubic 0 1 0) (i.val : ℝ) + 4 * deriv (cardinalCubic 0 1 (-1)) (i.val : ℝ)
      else if j.val = 1 then
        deriv (cardinalCubic 0 1 1) (i.val : ℝ) -
          (7 / 2 : ℝ) * deriv (cardinalCubic 0 1 (-1)) (i.val : ℝ) +
          (5 / 8 : ℝ) * deriv (cardinalCubic 0 1 0) (i.val : ℝ)
      else if j.val = 2 then
        deriv (cardinalCubic 0 1 2) (i.val : ℝ) +
          (88 / 37 : ℝ) * deriv (cardinalCubic 0 1 (-1)) (i.val : ℝ) -
          (21 / 37 : ℝ) * deriv (cardinalCubic 0 1 0) (i.val : ℝ) -
          (4 / 37 : ℝ) * deriv (cardinalCubic 0 1 1) (i.val : ℝ)
      else
        deriv (cardinalCubic 0 1 3) (i.val : ℝ) - deriv (cardinalCubic 0 1 (-1)) (i.val : ℝ) +
          (1 / 4 : ℝ) * deriv (cardinalCubic 0 1 0) (i.val : ℝ) -
          (1 / 4 : ℝ) * deriv (cardinalCubic 0 1 2) (i.val : ℝ) := by
    interval_cases h : j.val
    · have hf : modifiedCubic M 0 1 j =
          fun s ↦ cardinalCubic 0 1 0 s + 4 * cardinalCubic 0 1 (-1) s :=
        funext (modifiedCubic_zero 0 1 h)
      rw [hf, deriv_fun_add (hd 0) ((hd (-1)).const_mul 4), deriv_const_mul 4 (hd (-1))]
      simp only [↓reduceIte]
    · have hf : modifiedCubic M 0 1 j =
          fun s ↦ cardinalCubic 0 1 1 s - (7 / 2 : ℝ) * cardinalCubic 0 1 (-1) s +
            (5 / 8 : ℝ) * cardinalCubic 0 1 0 s :=
        funext (modifiedCubic_one 0 1 h)
      rw [hf, deriv_fun_add ((hd 1).fun_sub ((hd (-1)).const_mul _)) ((hd 0).const_mul _),
        deriv_fun_sub (hd 1) ((hd (-1)).const_mul _), deriv_const_mul _ (hd (-1)),
        deriv_const_mul _ (hd 0)]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
    · have hf : modifiedCubic M 0 1 j =
          fun s ↦ cardinalCubic 0 1 2 s + (88 / 37 : ℝ) * cardinalCubic 0 1 (-1) s -
            (21 / 37 : ℝ) * cardinalCubic 0 1 0 s - (4 / 37 : ℝ) * cardinalCubic 0 1 1 s :=
        funext (modifiedCubic_two 0 1 h)
      rw [hf, deriv_fun_sub (((hd 2).fun_add ((hd (-1)).const_mul _)).fun_sub
          ((hd 0).const_mul _)) ((hd 1).const_mul _),
        deriv_fun_sub ((hd 2).fun_add ((hd (-1)).const_mul _)) ((hd 0).const_mul _),
        deriv_fun_add (hd 2) ((hd (-1)).const_mul _), deriv_const_mul _ (hd (-1)),
        deriv_const_mul _ (hd 0), deriv_const_mul _ (hd 1)]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
    · have hf : modifiedCubic M 0 1 j =
          fun s ↦ cardinalCubic 0 1 3 s - cardinalCubic 0 1 (-1) s +
            (1 / 4 : ℝ) * cardinalCubic 0 1 0 s - (1 / 4 : ℝ) * cardinalCubic 0 1 2 s :=
        funext (modifiedCubic_three 0 1 h)
      rw [hf, deriv_fun_sub (((hd 3).fun_sub (hd (-1))).fun_add ((hd 0).const_mul _))
          ((hd 2).const_mul _),
        deriv_fun_add ((hd 3).fun_sub (hd (-1))) ((hd 0).const_mul _),
        deriv_fun_sub (hd 3) (hd (-1)),
        deriv_const_mul _ (hd 0), deriv_const_mul _ (hd 2)]
      simp only [Nat.reduceEqDiff, ↓reduceIte]
  rw [hd_j]
  by_cases hi5 : 5 ≤ i.val
  · have hc : ∀ k : ℤ, k ≤ 3 → deriv (cardinalCubic 0 1 k) (i.val : ℝ) = 0 := by
      intro k hk; rw [deriv_card_node_nat]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hc 0 (by omega), hc (-1) (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega)]
    interval_cases h : j.val <;>
      simp [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega,
        show i.val ≠ 3 by omega, show i.val ≠ 4 by omega]
  · simp only [deriv_card_node_nat]
    interval_cases h : j.val <;> interval_cases i.val <;> norm_num

private lemma deriv_entry_formula {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1)) :
    modifiedCubicDerivMatrix M j i =
      if j.val = 0 then (if i.val = 0 then -12 else if i.val = 1 then -3 else 0)
      else if j.val = 1 then
        (if i.val = 0 then 27 / 2 else if i.val = 1 then -15 / 8 else if i.val = 2 then -3 else 0)
      else if j.val = 2 then
        (if i.val = 0 then -276 / 37 else if i.val = 1 then 174 / 37
          else if i.val = 2 then 12 / 37 else if i.val = 3 then -3 else 0)
      else if j.val = 3 then
        (if i.val = 0 then 3 else if i.val = 1 then -3 / 2 else if i.val = 2 then 3
          else if i.val = 3 then 3 / 4 else if i.val = 4 then -3 else 0)
      else if j.val = M - 3 then
        (if i.val = M then -3 else if i.val = M - 1 then 3 / 2 else if i.val = M - 2 then -3
          else if i.val = M - 3 then -3 / 4 else if i.val = M - 4 then 3 else 0)
      else if j.val = M - 2 then
        (if i.val = M then 276 / 37 else if i.val = M - 1 then -174 / 37
          else if i.val = M - 2 then -12 / 37 else if i.val = M - 3 then 3 else 0)
      else if j.val = M - 1 then
        (if i.val = M then -27 / 2 else if i.val = M - 1 then 15 / 8 else if i.val =
            M - 2 then 3 else 0)
      else if j.val = M then (if i.val = M then 12 else if i.val = M - 1 then 3 else 0)
      else (if i.val + 1 = j.val then 3 else if i.val = j.val + 1 then -3 else 0) := by
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]
    rw [deriv_row_left j i (by omega)]
    simp only [hj0, ↓reduceIte]
  by_cases hj1 : j.val = 1
  · simp only [hj1, ↓reduceIte]
    rw [deriv_row_left j i (by omega)]
    simp only [hj1, ↓reduceIte]
  by_cases hj2 : j.val = 2
  · have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hj2, h20, h21, ↓reduceIte]
    rw [deriv_row_left j i (by omega)]
    simp only [hj2, h20, h21, ↓reduceIte]
  by_cases hj3 : j.val = 3
  · have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hj3, h30, h31, h32, ↓reduceIte]
    rw [deriv_row_left j i (by omega)]
    simp only [hj3, h30, h31, h32, ↓reduceIte]
  have hiM : i.val ≤ M := Nat.le_of_lt_succ i.isLt
  have hjr_val : j.rev.val = M - j.val := by have := Fin.val_rev j; omega
  have hir_val : i.rev.val = M - i.val := by have := Fin.val_rev i; omega
  have hneg : modifiedCubicDerivMatrix M j i = -modifiedCubicDerivMatrix M j.rev i.rev := by
    have hskew := congr_fun (congr_fun (modifiedCubicDerivMatrix_skewCentrosymmetric hM) j) i
    rw [PaperLib.Matrix.reversal_mul_mul_reversal, Matrix.submatrix_apply, Matrix.neg_apply]
      at hskew
    exact neg_eq_iff_eq_neg.mp hskew.symm
  by_cases hjm3 : j.val = M - 3
  · simp only [hjm3, ↓reduceIte]
    rw [hneg, deriv_row_left j.rev i.rev (by omega)]
    have hjr3 : j.rev.val = 3 := by omega
    have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hjr3, h30, h31, h32, hir_val, ↓reduceIte]
    have hc0 : (M - i.val = 0) ↔ (i.val = M) := by omega
    have hc1 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    have hc2 : (M - i.val = 2) ↔ (i.val = M - 2) := by omega
    have hc3 : (M - i.val = 3) ↔ (i.val = M - 3) := by omega
    have hc4 : (M - i.val = 4) ↔ (i.val = M - 4) := by omega
    simp only [hc0, hc1, hc2, hc3, hc4, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
      show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega, ↓reduceIte]
    by_cases hi0 : i.val = M
    · simp only [hi0, ↓reduceIte]
    by_cases hi1 : i.val = M - 1
    · simp only [hi1, show M - 1 ≠ M by omega, ↓reduceIte]; norm_num
    by_cases hi2 : i.val = M - 2
    · simp only [hi2, show M - 2 ≠ M by omega, show M - 2 ≠ M - 1 by omega, ↓reduceIte]
    by_cases hi3 : i.val = M - 3
    · simp only [hi3, show M - 3 ≠ M by omega, show M - 3 ≠ M - 1 by omega,
        show M - 3 ≠ M - 2 by omega, ↓reduceIte]; norm_num
    by_cases hi4 : i.val = M - 4
    · simp only [hi4, show M - 4 ≠ M by omega, show M - 4 ≠ M - 1 by omega,
        show M - 4 ≠ M - 2 by omega, show M - 4 ≠ M - 3 by omega, ↓reduceIte]; norm_num
    · simp only [hi0, hi1, hi2, hi3, hi4, ↓reduceIte, neg_zero]
  by_cases hjm2 : j.val = M - 2
  · simp only [hjm2, ↓reduceIte]
    rw [hneg, deriv_row_left j.rev i.rev (by omega)]
    have hjr2 : j.rev.val = 2 := by omega
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hjr2, h20, h21, hir_val, ↓reduceIte]
    have hc0 : (M - i.val = 0) ↔ (i.val = M) := by omega
    have hc1 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    have hc2 : (M - i.val = 2) ↔ (i.val = M - 2) := by omega
    have hc3 : (M - i.val = 3) ↔ (i.val = M - 3) := by omega
    simp only [hc0, hc1, hc2, hc3, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
      show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega, ↓reduceIte]
    by_cases hi0 : i.val = M
    · simp only [hi0, ↓reduceIte]; norm_num
    by_cases hi1 : i.val = M - 1
    · simp only [hi1, show M - 1 ≠ M by omega, ↓reduceIte]; norm_num
    by_cases hi2 : i.val = M - 2
    · simp only [hi2, show M - 2 ≠ M by omega, show M - 2 ≠ M - 1 by omega, ↓reduceIte]; norm_num
    by_cases hi3 : i.val = M - 3
    · simp only [hi3, show M - 3 ≠ M by omega, show M - 3 ≠ M - 1 by omega,
        show M - 3 ≠ M - 2 by omega, ↓reduceIte]; norm_num
    · simp only [hi0, hi1, hi2, hi3, ↓reduceIte, neg_zero]
  by_cases hjm1 : j.val = M - 1
  · simp only [hjm1, ↓reduceIte]
    rw [hneg, deriv_row_left j.rev i.rev (by omega)]
    have hjr1 : j.rev.val = 1 := by omega
    have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [hjr1, h10, hir_val, ↓reduceIte]
    have hc0 : (M - i.val = 0) ↔ (i.val = M) := by omega
    have hc1 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    have hc2 : (M - i.val = 2) ↔ (i.val = M - 2) := by omega
    simp only [hc0, hc1, hc2, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
      show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega, show M - 1 ≠ M - 3 by omega,
      show M - 1 ≠ M - 2 by omega, ↓reduceIte]
    by_cases hi0 : i.val = M
    · simp only [hi0, ↓reduceIte]; norm_num
    by_cases hi1 : i.val = M - 1
    · simp only [hi1, show M - 1 ≠ M by omega, ↓reduceIte]; norm_num
    by_cases hi2 : i.val = M - 2
    · simp only [hi2, show M - 2 ≠ M by omega, show M - 2 ≠ M - 1 by omega, ↓reduceIte]; norm_num
    · simp only [hi0, hi1, hi2, ↓reduceIte, neg_zero]
  by_cases hjm0 : j.val = M
  · simp only [hjm0, ↓reduceIte]
    rw [hneg, deriv_row_left j.rev i.rev (by omega)]
    have hjr0 : j.rev.val = 0 := by omega
    simp only [hjr0, hir_val, ↓reduceIte]
    have hc0 : (M - i.val = 0) ↔ (i.val = M) := by omega
    have hc1 : (M - i.val = 1) ↔ (i.val = M - 1) := by omega
    simp only [hc0, hc1, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
      show M ≠ 3 by omega, show M ≠ M - 3 by omega, show M ≠ M - 2 by omega,
      show M ≠ M - 1 by omega, ↓reduceIte]
    by_cases hi0 : i.val = M
    · simp only [hi0, ↓reduceIte]; norm_num
    by_cases hi1 : i.val = M - 1
    · simp only [hi1, show M - 1 ≠ M by omega, ↓reduceIte]; norm_num
    · simp only [hi0, hi1, ↓reduceIte, neg_zero]
  · simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, ↓reduceIte]
    have hfun : modifiedCubic M 0 1 j = cardinalCubic 0 1 (j.val : ℤ) :=
      funext fun x ↦ modifiedCubic_interior 0 1 (by omega) (by omega) x
    rw [modifiedCubicDerivMatrix_apply, hfun, deriv_card_node_nat]
    have hc1 : ((i.val : ℤ) = (j.val : ℤ) - 1) ↔ (i.val + 1 = j.val) := by omega
    have hc2 : ((i.val : ℤ) = (j.val : ℤ) + 1) ↔ (i.val = j.val + 1) := by omega
    simp only [hc1, hc2]

private lemma sum_fin_indicator_le {M : ℕ} (k : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    (∑ j : Fin (M + 1), if j.val = k then v else 0) ≤ v := by
  have heq : (∑ j : Fin (M + 1), if j.val = k then v else 0) =
      v * ∑ j : Fin (M + 1), if j.val = k then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [heq, Finset.sum_boole]
  have hcard : ((Finset.univ : Finset (Fin (M + 1))).filter fun j ↦ j.val = k).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Fin.ext (hx.trans hy.symm)
  have hcard' : (((Finset.univ : Finset (Fin (M + 1))).filter fun j ↦ j.val = k).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith

private lemma colloc_diag_ge_fifteen_fourths {M : ℕ} (hM : 7 ≤ M) (j : Fin (M + 1)) :
    15 / 4 ≤ |modifiedCubicCollocMatrix M j j| := by
  rw [colloc_entry_formula hM j j]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]; norm_num
  by_cases hj1 : j.val = 1
  · simp only [hj1, ↓reduceIte]; norm_num
  by_cases hj2 : j.val = 2
  · have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hj2, h20, h21, ↓reduceIte]; norm_num
  by_cases hj3 : j.val = 3
  · have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hj3, h30, h31, h32, ↓reduceIte]; norm_num
  by_cases hjm3 : j.val = M - 3
  · simp only [hjm3, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
      show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega, ↓reduceIte]; norm_num
  by_cases hjm2 : j.val = M - 2
  · simp only [hjm2, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
      show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega, ↓reduceIte]
    norm_num
  by_cases hjm1 : j.val = M - 1
  · simp only [hjm1, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
      show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega, show M - 1 ≠ M - 3 by omega,
      show M - 1 ≠ M - 2 by omega, ↓reduceIte]; norm_num
  by_cases hjm0 : j.val = M
  · simp only [hjm0, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
      show M ≠ 3 by omega, show M ≠ M - 3 by omega, show M ≠ M - 2 by omega,
      show M ≠ M - 1 by omega, ↓reduceIte]; norm_num
  · simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, ↓reduceIte]; norm_num

private lemma abs_ite_le_two_ite (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (hp : p → q ∨ r) :
    |(if p then (1 : ℝ) else 0)| ≤ (if q then 1 else 0) + (if r then 1 else 0) := by
  split_ifs <;> simp_all

private lemma colloc_off_diag_le_indicator {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1)) (hij : i ≠ j) :
    |modifiedCubicCollocMatrix M j i| ≤
      (if i.val = j.val - 1 then (1 : ℝ) else 0) + (if i.val = j.val + 1 then 1 else 0) := by
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  rw [colloc_entry_formula hM j i]
  by_cases hj0 : j.val = 0
  · simp only [hj0, show i.val ≠ 0 by omega, ↓reduceIte]
    by_cases hi1 : i.val = 1 <;> simp [hi1]
  by_cases hj1 : j.val = 1
  · have h10 : (1 : ℕ) ≠ 0 := by decide
    simp only [hj1, h10, show i.val ≠ 1 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = 2) (i.val = 1 - 1) (i.val = 1 + 1) fun h ↦ by omega
  by_cases hj2 : j.val = 2
  · have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hj2, h20, h21, show i.val ≠ 2 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = 3) (i.val = 2 - 1) (i.val = 2 + 1) fun h ↦ by omega
  by_cases hj3 : j.val = 3
  · have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hj3, h30, h31, h32, show i.val ≠ 3 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = 4) (i.val = 3 - 1) (i.val = 3 + 1) fun h ↦ by omega
  by_cases hjm3 : j.val = M - 3
  · simp only [hjm3, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
      show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega, show i.val ≠ M - 3 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = M - 4) (i.val = M - 3 - 1) (i.val =
        M - 3 + 1) fun h ↦ by omega
  by_cases hjm2 : j.val = M - 2
  · simp only [hjm2, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
      show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega,
      show i.val ≠ M - 2 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = M - 3) (i.val = M - 2 - 1) (i.val =
        M - 2 + 1) fun h ↦ by omega
  by_cases hjm1 : j.val = M - 1
  · simp only [hjm1, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
      show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega, show M - 1 ≠ M - 3 by omega,
      show M - 1 ≠ M - 2 by omega, show i.val ≠ M - 1 by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = M - 2) (i.val = M - 1 - 1) (i.val =
        M - 1 + 1) fun h ↦ by omega
  by_cases hjm0 : j.val = M
  · simp only [hjm0, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
      show M ≠ 3 by omega, show M ≠ M - 3 by omega, show M ≠ M - 2 by omega,
      show M ≠ M - 1 by omega, show i.val ≠ M by omega, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val = M - 1) (i.val = M - 1) (i.val = M + 1) fun h ↦ by omega
  · simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, hne, ↓reduceIte]
    exact abs_ite_le_two_ite (i.val + 1 = j.val ∨
        i.val = j.val + 1) (i.val = j.val - 1) (i.val = j.val + 1)
      fun h ↦ by omega

private lemma colloc_row_left_off_diag_sum_le_one {M : ℕ} (hM : 7 ≤ M) (j : Fin (M + 1))
    (hjL : j.val ≤ 3) :
    ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| ≤ 1 := by
  have hsum_eq : ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| =
      ∑ i : Fin (M + 1), (if i = j then 0 else |modifiedCubicCollocMatrix M j i|) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1; ext i; simp [eq_comm]
  rw [hsum_eq]
  calc ∑ i : Fin (M + 1), (if i = j then 0 else |modifiedCubicCollocMatrix M j i|)
      ≤ ∑ i : Fin (M + 1), (if i.val = j.val + 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte]
          split_ifs <;> norm_num
        · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          simp only [hij, ↓reduceIte]
          rw [colloc_entry_formula hM j i]
          interval_cases hjv : j.val
          · simp only [hne, ↓reduceIte]
            by_cases hi1 : i.val = 1
            · simp [hi1]
            · simp [hi1]
          · have h10 : (1 : ℕ) ≠ 0 := by decide
            simp only [h10, hne, ↓reduceIte]
            by_cases hi2 : i.val = 2
            · simp [hi2]
            · simp [hi2]
          · have h20 : (2 : ℕ) ≠ 0 := by decide
            have h21 : (2 : ℕ) ≠ 1 := by decide
            simp only [h20, h21, hne, ↓reduceIte]
            by_cases hi3 : i.val = 3
            · simp [hi3]
            · simp [hi3]
          · have h30 : (3 : ℕ) ≠ 0 := by decide
            have h31 : (3 : ℕ) ≠ 1 := by decide
            have h32 : (3 : ℕ) ≠ 2 := by decide
            simp only [h30, h31, h32, hne, ↓reduceIte]
            by_cases hi4 : i.val = 4
            · simp [hi4]
            · simp [hi4]
    _ ≤ 1 := sum_fin_indicator_le (j.val + 1) 1 zero_le_one

/-- Strict row diagonal dominance of $\mathbf{A}_M$ with margin $\delta = 2$ for all $M \ge 7$. -/
theorem modifiedCubicCollocMatrix_row_dom {M : ℕ} (hM : 7 ≤ M) (j : Fin (M + 1)) :
    2 ≤ (modifiedCubicCollocMatrix M).rowDomMargin j := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  simp only [Real.norm_eq_abs]
  by_cases hj_bdry : j.val ≤ 3 ∨ M - 3 ≤ j.val
  · have hdiag := colloc_diag_ge_fifteen_fourths hM j
    have hle1 : ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| ≤ 1 := by
      rcases hj_bdry with hjL | hjR
      · exact colloc_row_left_off_diag_sum_le_one hM j hjL
      · have hjr_val : j.rev.val = M - j.val := by have := Fin.val_rev j; omega
        have hrev_sum : ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| =
            ∑ i ∈ Finset.univ.erase j.rev, |modifiedCubicCollocMatrix M j.rev i| := by
          refine Finset.sum_bij (fun i _ ↦ i.rev)
            (fun i hi ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.rev_injective h), Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Fin.rev_injective h)
            (fun i hi ↦ ⟨i.rev, Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp hi).1 (by rw [← Fin.rev_rev i, h]),
                Finset.mem_univ _⟩, Fin.rev_rev i⟩)
            (fun i _ ↦ ?_)
          exact congrArg abs ((modifiedCubicCollocMatrix_isCentrosymmetric hM).apply j i)
        rw [hrev_sum]
        exact colloc_row_left_off_diag_sum_le_one hM j.rev (by omega)
    linarith
  · have hj_int : 4 ≤ j.val ∧ j.val ≤ M - 4 := by omega
    have hdiag4 : |modifiedCubicCollocMatrix M j j| = 4 := by
      rw [colloc_entry_formula hM j j]
      simp only [show j.val ≠ 0 by omega, show j.val ≠ 1 by omega, show j.val ≠ 2 by omega,
        show j.val ≠ 3 by omega, show j.val ≠ M - 3 by omega, show j.val ≠ M - 2 by omega,
        show j.val ≠ M - 1 by omega, show j.val ≠ M by omega, ↓reduceIte]
      norm_num
    have hle2 : ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| ≤ 2 := by
      have hsum_eq : ∑ i ∈ Finset.univ.erase j, |modifiedCubicCollocMatrix M j i| =
          ∑ i : Fin (M + 1), (if i = j then 0 else |modifiedCubicCollocMatrix M j i|) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1; ext i; simp [eq_comm]
      rw [hsum_eq]
      calc ∑ i : Fin (M + 1), (if i = j then 0 else |modifiedCubicCollocMatrix M j i|)
          ≤ ∑ i : Fin (M + 1),
              ((if i.val = j.val - 1 then (1 : ℝ) else 0) + (if i.val =
                  j.val + 1 then 1 else 0)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hij : i = j
            · simp only [hij, ↓reduceIte]
              split_ifs <;> norm_num
            · simp only [hij, ↓reduceIte]
              exact colloc_off_diag_le_indicator hM j i hij
        _ = (∑ i : Fin (M + 1), if i.val = j.val - 1 then (1 : ℝ) else 0) +
              (∑ i : Fin (M + 1), if i.val = j.val + 1 then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ ≤ 1 + 1 := add_le_add (sum_fin_indicator_le _ 1 zero_le_one)
            (sum_fin_indicator_le _ 1 zero_le_one)
        _ = 2 := by norm_num
    linarith

/-- Strict row diagonal dominance of $\mathbf{A}_M$ for all $M \ge 7$. -/
theorem isStrictlyRowDiagDominant_modifiedCubicCollocMatrix {M : ℕ} (hM : 7 ≤ M) :
    (modifiedCubicCollocMatrix M).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin zero_lt_two
    (modifiedCubicCollocMatrix_row_dom hM)

/-- Strict column diagonal dominance of $\mathbf{A}_M$ with margin $\delta = 7/4$ for all
$M \ge 7$. -/
theorem modifiedCubicCollocMatrix_col_dom {M : ℕ} (hM : 7 ≤ M) (i : Fin (M + 1)) :
    7 / 4 ≤ (modifiedCubicCollocMatrix M)ᵀ.rowDomMargin i := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_transpose, Matrix.offDiagColSum_def]
  simp only [Matrix.transpose_apply, Real.norm_eq_abs]
  have hdiag := colloc_diag_ge_fifteen_fourths hM i
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, |modifiedCubicCollocMatrix M j i| =
      ∑ j : Fin (M + 1), (if j = i then 0 else |modifiedCubicCollocMatrix M j i|) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    congr 1; ext j; simp [eq_comm]
  have hoff : ∑ j ∈ Finset.univ.erase i, |modifiedCubicCollocMatrix M j i| ≤ 2 := by
    rw [hsum_eq]
    calc ∑ j : Fin (M + 1), (if j = i then 0 else |modifiedCubicCollocMatrix M j i|)
        ≤ ∑ j : Fin (M + 1),
            ((if j.val = i.val - 1 then (1 : ℝ) else 0) + (if j.val =
                i.val + 1 then 1 else 0)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [hji, ↓reduceIte]
            have hle := colloc_off_diag_le_indicator hM j i (Ne.symm hji)
            have hne : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
            refine le_trans hle ?_
            have h1 : (i.val = j.val - 1) ↔ (j.val = i.val + 1) := by omega
            have h2 : (i.val = j.val + 1) ↔ (j.val = i.val - 1) := by
              constructor <;> intro h
              · omega
              · have hi0 : i.val ≠ 0 := by
                  intro h0; rw [h0] at h
                  exact hne (h.trans h0.symm)
                omega
            simp only [h1, h2]
            rw [add_comm]
      _ = (∑ j : Fin (M + 1), if j.val = i.val - 1 then (1 : ℝ) else 0) +
            (∑ j : Fin (M + 1), if j.val = i.val + 1 then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ ≤ 1 + 1 := add_le_add (sum_fin_indicator_le _ 1 zero_le_one)
          (sum_fin_indicator_le _ 1 zero_le_one)
      _ = 2 := by norm_num
  linarith

/-- Strict column diagonal dominance of $\mathbf{A}_M$ for all $M \ge 7$. -/
theorem isStrictlyColDiagDominant_modifiedCubicCollocMatrix {M : ℕ} (hM : 7 ≤ M) :
    (modifiedCubicCollocMatrix M).IsStrictlyColDiagDominant :=
  Matrix.isStrictlyColDiagDominant_iff_transpose.mpr
    (Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin (by norm_num)
      (modifiedCubicCollocMatrix_col_dom hM))

/-- Invertibility of the collocation matrix $\mathbf{A}_M$ for all $M \ge 7$. -/
theorem isUnit_modifiedCubicCollocMatrix {M : ℕ} (hM : 7 ≤ M) :
    IsUnit (modifiedCubicCollocMatrix M) :=
  Matrix.isUnit_of_pos_le_rowDomMargin zero_lt_two (modifiedCubicCollocMatrix_row_dom hM)

private lemma linfty_opNorm_inv_le_of_rowDomMargin {M : ℕ}
    (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ i, δ ≤ A.rowDomMargin i) : ‖A⁻¹‖ ≤ δ⁻¹ := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hδ.le) fun y ↦
    Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hδ hA y

/-- $\ell_\infty$ operator-norm bound $\|\mathbf{A}_M^{-1}\|_\infty \le 1/2$ for all $M \ge 7$. -/
theorem linfty_opNorm_inv_modifiedCubicCollocMatrix_le {M : ℕ} (hM : 7 ≤ M) :
    ‖(modifiedCubicCollocMatrix M)⁻¹‖ ≤ 1 / 2 := by
  have h := linfty_opNorm_inv_le_of_rowDomMargin (modifiedCubicCollocMatrix M) zero_lt_two
    (modifiedCubicCollocMatrix_row_dom hM)
  norm_num at h
  exact h

/-- $\ell_\infty$ operator-norm bound $\|(\mathbf{A}_M^\top)^{-1}\|_\infty \le 4/7$ for all
$M \ge 7$. -/
theorem linfty_opNorm_inv_transpose_modifiedCubicCollocMatrix_le {M : ℕ} (hM : 7 ≤ M) :
    ‖((modifiedCubicCollocMatrix M)ᵀ)⁻¹‖ ≤ 4 / 7 := by
  have h := linfty_opNorm_inv_le_of_rowDomMargin (modifiedCubicCollocMatrix M)ᵀ
    (by norm_num : (0 : ℝ) < 7 / 4) (modifiedCubicCollocMatrix_col_dom hM)
  norm_num at h
  exact h

private lemma deriv_col_entry_eq_zero {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1)) (hi0 : i.val = 0) :
    |modifiedCubicDerivMatrix M j i| =
      (if j.val = 0 then (12 : ℝ) else 0) + (if j.val = 1 then 27 / 2 else 0) +
        (if j.val = 2 then 276 / 37 else 0) + (if j.val = 3 then 3 else 0) := by
  rw [deriv_entry_formula hM j i, hi0]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte]; norm_num
  by_cases hj1 : j.val = 1
  · simp only [hj1, ↓reduceIte]; norm_num
  by_cases hj2 : j.val = 2
  · have h20 : (2 : ℕ) ≠ 0 := by decide
    have h21 : (2 : ℕ) ≠ 1 := by decide
    simp only [hj2, h20, h21, ↓reduceIte]; norm_num
  by_cases hj3 : j.val = 3
  · have h30 : (3 : ℕ) ≠ 0 := by decide
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp only [hj3, h30, h31, h32, ↓reduceIte]; norm_num
  · have hrest : (if j.val = M - 3 then (if 0 = M then (-3 : ℝ) else if 0 = M - 1 then 3 / 2
        else if 0 = M - 2 then -3 else if 0 = M - 3 then -3 / 4 else if 0 = M - 4 then 3 else 0)
      else if j.val = M - 2 then (if 0 = M then 276 / 37 else if 0 = M - 1 then -174 / 37
        else if 0 = M - 2 then -12 / 37 else if 0 = M - 3 then 3 else 0)
      else if j.val = M - 1 then (if 0 = M then -27 / 2 else if 0 = M - 1 then 15 / 8
        else if 0 = M - 2 then 3 else 0)
      else if j.val = M then (if 0 = M then 12 else if 0 = M - 1 then 3 else 0)
      else (if 0 + 1 = j.val then 3 else if 0 = j.val + 1 then -3 else 0)) = 0 := by
      simp only [show (0 : ℕ) ≠ M by omega, show (0 : ℕ) ≠ M - 1 by omega,
        show (0 : ℕ) ≠ M - 2 by omega, show (0 : ℕ) ≠ M - 3 by omega,
        show (0 : ℕ) ≠ M - 4 by omega, show (0 + 1 : ℕ) ≠ j.val by omega,
        show (0 : ℕ) ≠ j.val + 1 by omega, ↓reduceIte, ite_self]
    simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hrest, abs_zero, add_zero]

private lemma deriv_col_entry_le_last {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1)) (hiM : i.val = M) :
    |modifiedCubicDerivMatrix M j i| ≤
      (if j.val = M then (12 : ℝ) else 0) + (if j.val = M - 1 then 27 / 2 else 0) +
        (if j.val = M - 2 then 276 / 37 else 0) + (if j.val = M - 3 then 3 else 0) := by
  have hskew := congr_fun (congr_fun (modifiedCubicDerivMatrix_skewCentrosymmetric hM) j) i
  rw [PaperLib.Matrix.reversal_mul_mul_reversal, Matrix.submatrix_apply, Matrix.neg_apply]
    at hskew
  have habs : |modifiedCubicDerivMatrix M j i| = |modifiedCubicDerivMatrix M j.rev i.rev| := by
    rw [show modifiedCubicDerivMatrix M j i = -modifiedCubicDerivMatrix M j.rev i.rev from
      neg_eq_iff_eq_neg.mp hskew.symm, abs_neg]
  have hjr_val : j.rev.val = M - j.val := by have := Fin.val_rev j; omega
  have hir_val : i.rev.val = M - i.val := by have := Fin.val_rev i; omega
  have hj_le : j.val ≤ M := Nat.le_of_lt_succ j.isLt
  rw [habs, deriv_col_entry_eq_zero hM j.rev i.rev (by omega)]
  have hc0 : (j.rev.val = 0) ↔ (j.val = M) := by omega
  have hc1 : (j.rev.val = 1) ↔ (j.val = M - 1) := by omega
  have hc2 : (j.rev.val = 2) ↔ (j.val = M - 2) := by omega
  have hc3 : (j.rev.val = 3) ↔ (j.val = M - 3) := by omega
  simp only [hc0, hc1, hc2, hc3, le_rfl]

private lemma deriv_col_entry_le_inner {M : ℕ} (hM : 7 ≤ M) (j i : Fin (M + 1))
    (hi0 : i.val ≠ 0) (hiM : i.val ≠ M) :
    |modifiedCubicDerivMatrix M j i| ≤
      (if j.val = 0 then (3 : ℝ) else 0) + (if j.val = 1 then 3 else 0) +
        (if j.val = 2 then 174 / 37 else 0) + (if j.val = 3 then 3 else 0) +
        (if j.val = M then 3 else 0) + (if j.val = M - 1 then 3 else 0) +
        (if j.val = M - 2 then 174 / 37 else 0) + (if j.val = M - 3 then 3 else 0) +
        (if j.val = i.val - 1 then 3 else 0) + (if j.val = i.val + 1 then 3 else 0) := by
  have hnn : ∀ (p : Prop) [Decidable p] {c : ℝ}, 0 ≤ c → (0 : ℝ) ≤ if p then c else 0 := by
    intro p _ c hc; split_ifs <;> linarith
  by_cases hj0 : j.val = 0
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      simp only [hj0, hi0, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = 0 then 3 else 0 := by simp [hj0]
    linarith [hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hj1 : j.val = 1
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      have h10 : (1 : ℕ) ≠ 0 := by decide
      simp only [hj1, h10, hi0, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = 1 then 3 else 0 := by simp [hj1]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hj2 : j.val = 2
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 174 / 37 := by
      rw [deriv_entry_formula hM j i]
      have h20 : (2 : ℕ) ≠ 0 := by decide
      have h21 : (2 : ℕ) ≠ 1 := by decide
      simp only [hj2, h20, h21, hi0, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (174 / 37 : ℝ) ≤ if j.val = 2 then 174 / 37 else 0 := by simp [hj2]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hj3 : j.val = 3
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      have h30 : (3 : ℕ) ≠ 0 := by decide
      have h31 : (3 : ℕ) ≠ 1 := by decide
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [hj3, h30, h31, h32, hi0, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = 3 then 3 else 0 := by simp [hj3]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hjm3 : j.val = M - 3
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      simp only [hjm3, show M - 3 ≠ 0 by omega, show M - 3 ≠ 1 by omega,
        show M - 3 ≠ 2 by omega, show M - 3 ≠ 3 by omega, hiM, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = M - 3 then 3 else 0 := by simp [hjm3]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hjm2 : j.val = M - 2
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 174 / 37 := by
      rw [deriv_entry_formula hM j i]
      simp only [hjm2, show M - 2 ≠ 0 by omega, show M - 2 ≠ 1 by omega,
        show M - 2 ≠ 2 by omega, show M - 2 ≠ 3 by omega, show M - 2 ≠ M - 3 by omega,
        hiM, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (174 / 37 : ℝ) ≤ if j.val = M - 2 then 174 / 37 else 0 := by simp [hjm2]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hjm1 : j.val = M - 1
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      simp only [hjm1, show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega,
        show M - 1 ≠ 2 by omega, show M - 1 ≠ 3 by omega, show M - 1 ≠ M - 3 by omega,
        show M - 1 ≠ M - 2 by omega, hiM, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = M - 1 then 3 else 0 := by simp [hjm1]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  by_cases hjm0 : j.val = M
  · have hlhs : |modifiedCubicDerivMatrix M j i| ≤ 3 := by
      rw [deriv_entry_formula hM j i]
      simp only [hjm0, show M ≠ 0 by omega, show M ≠ 1 by omega, show M ≠ 2 by omega,
        show M ≠ 3 by omega, show M ≠ M - 3 by omega, show M ≠ M - 2 by omega,
        show M ≠ M - 1 by omega, hiM, ↓reduceIte]
      split_ifs <;> norm_num
    have hact : (3 : ℝ) ≤ if j.val = M then 3 else 0 := by simp [hjm0]
    linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
      hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
      hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
  · by_cases h1 : i.val + 1 = j.val
    · have hlhs : |modifiedCubicDerivMatrix M j i| = 3 := by
        rw [deriv_entry_formula hM j i]
        simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, h1, ↓reduceIte]
        norm_num
      have hact : (3 : ℝ) ≤ if j.val = i.val + 1 then 3 else 0 := by simp [h1.symm]
      linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3)]
    by_cases h2 : i.val = j.val + 1
    · have hlhs : |modifiedCubicDerivMatrix M j i| = 3 := by
        rw [deriv_entry_formula hM j i]
        simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h2).elim]
        norm_num
      have hact : (3 : ℝ) ≤ if j.val = i.val - 1 then 3 else 0 := by
          simp [show j.val = i.val - 1 by omega]
      linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]
    · have hlhs : |modifiedCubicDerivMatrix M j i| = 0 := by
        rw [deriv_entry_formula hM j i]
        simp only [hj0, hj1, hj2, hj3, hjm3, hjm2, hjm1, hjm0, h1, h2, ↓reduceIte, abs_zero]
      linarith [hnn (j.val = 0) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = M - 2) (by norm_num : (0 : ℝ) ≤ 174 / 37),
        hnn (j.val = M - 3) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = i.val - 1) (by norm_num : (0 : ℝ) ≤ 3),
        hnn (j.val = i.val + 1) (by norm_num : (0 : ℝ) ≤ 3)]

private lemma deriv_col_sum_le {M : ℕ} (hM : 7 ≤ M) (i : Fin (M + 1)) :
    ∑ j : Fin (M + 1), |modifiedCubicDerivMatrix M j i| ≤ 2661 / 74 := by
  by_cases hi0 : i.val = 0
  · calc ∑ j : Fin (M + 1), |modifiedCubicDerivMatrix M j i|
        ≤ ∑ j : Fin (M + 1),
            ((if j.val = 0 then (12 : ℝ) else 0) + (if j.val = 1 then 27 / 2 else 0) +
              (if j.val = 2 then 276 / 37 else 0) + (if j.val = 3 then 3 else 0)) :=
          Finset.sum_le_sum fun j _ ↦ le_of_eq (deriv_col_entry_eq_zero hM j i hi0)
      _ ≤ 12 + 27 / 2 + 276 / 37 + 3 := by
          simp only [Finset.sum_add_distrib]
          linarith [sum_fin_indicator_le (M := M) 0 12 (by norm_num),
            sum_fin_indicator_le (M := M) 1 (27 / 2) (by norm_num),
            sum_fin_indicator_le (M := M) 2 (276 / 37) (by norm_num),
            sum_fin_indicator_le (M := M) 3 3 (by norm_num)]
      _ = 2661 / 74 := by norm_num
  by_cases hiM : i.val = M
  · calc ∑ j : Fin (M + 1), |modifiedCubicDerivMatrix M j i|
        ≤ ∑ j : Fin (M + 1),
            ((if j.val = M then (12 : ℝ) else 0) + (if j.val = M - 1 then 27 / 2 else 0) +
              (if j.val = M - 2 then 276 / 37 else 0) + (if j.val = M - 3 then 3 else 0)) :=
          Finset.sum_le_sum fun j _ ↦ deriv_col_entry_le_last hM j i hiM
      _ ≤ 12 + 27 / 2 + 276 / 37 + 3 := by
          simp only [Finset.sum_add_distrib]
          linarith [sum_fin_indicator_le (M := M) M 12 (by norm_num),
            sum_fin_indicator_le (M := M) (M - 1) (27 / 2) (by norm_num),
            sum_fin_indicator_le (M := M) (M - 2) (276 / 37) (by norm_num),
            sum_fin_indicator_le (M := M) (M - 3) 3 (by norm_num)]
      _ = 2661 / 74 := by norm_num
  · calc ∑ j : Fin (M + 1), |modifiedCubicDerivMatrix M j i|
        ≤ ∑ j : Fin (M + 1),
            ((if j.val = 0 then (3 : ℝ) else 0) + (if j.val = 1 then 3 else 0) +
              (if j.val = 2 then 174 / 37 else 0) + (if j.val = 3 then 3 else 0) +
              (if j.val = M then 3 else 0) + (if j.val = M - 1 then 3 else 0) +
              (if j.val = M - 2 then 174 / 37 else 0) + (if j.val = M - 3 then 3 else 0) +
              (if j.val = i.val - 1 then 3 else 0) + (if j.val = i.val + 1 then 3 else 0)) :=
          Finset.sum_le_sum fun j _ ↦ deriv_col_entry_le_inner hM j i hi0 hiM
      _ ≤ 3 + 3 + 174 / 37 + 3 + 3 + 3 + 174 / 37 + 3 + 3 + 3 := by
          simp only [Finset.sum_add_distrib]
          linarith [sum_fin_indicator_le (M := M) 0 3 (by norm_num),
            sum_fin_indicator_le (M := M) 1 3 (by norm_num),
            sum_fin_indicator_le (M := M) 2 (174 / 37) (by norm_num),
            sum_fin_indicator_le (M := M) 3 3 (by norm_num),
            sum_fin_indicator_le (M := M) M 3 (by norm_num),
            sum_fin_indicator_le (M := M) (M - 1) 3 (by norm_num),
            sum_fin_indicator_le (M := M) (M - 2) (174 / 37) (by norm_num),
            sum_fin_indicator_le (M := M) (M - 3) 3 (by norm_num),
            sum_fin_indicator_le (M := M) (i.val - 1) 3 (by norm_num),
            sum_fin_indicator_le (M := M) (i.val + 1) 3 (by norm_num)]
      _ ≤ 2661 / 74 := by norm_num

/-- Exact $\ell_\infty$ operator norm $\|(\mathbf{B}_M)^\top\|_\infty = 2661 / 74$ for all
$M \ge 7$. -/
theorem linfty_opNorm_transpose_modifiedCubicDerivMatrix {M : ℕ} (hM : 7 ≤ M) :
    ‖(modifiedCubicDerivMatrix M)ᵀ‖ = 2661 / 74 := by
  rw [Matrix.linfty_opNorm_def]
  refine le_antisymm ?_ ?_
  · have hbnd : ((2661 / 74 : ℝ≥0) : ℝ) = 2661 / 74 := by norm_num
    rw [← hbnd, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    simpa [Real.norm_eq_abs, Matrix.transpose_apply] using deriv_col_sum_le hM i
  · let i₀ : Fin (M + 1) := ⟨0, Nat.succ_pos M⟩
    have hsup : ((∑ j : Fin (M + 1), ‖(modifiedCubicDerivMatrix M)ᵀ i₀ j‖₊ : ℝ≥0) : ℝ) ≤
        ((Finset.univ.sup fun i : Fin (M + 1) ↦
          ∑ j : Fin (M + 1), ‖(modifiedCubicDerivMatrix M)ᵀ i j‖₊ : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun i : Fin (M + 1) ↦
        ∑ j : Fin (M + 1), ‖(modifiedCubicDerivMatrix M)ᵀ i j‖₊) (Finset.mem_univ i₀)
    refine le_trans ?_ hsup
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, Matrix.transpose_apply]
    have hsum : ∑ j : Fin (M + 1), |modifiedCubicDerivMatrix M j i₀| =
        ∑ j : Fin (M + 1),
          ((if j.val = 0 then (12 : ℝ) else 0) + (if j.val = 1 then 27 / 2 else 0) +
            (if j.val = 2 then 276 / 37 else 0) + (if j.val = 3 then 3 else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ deriv_col_entry_eq_zero hM j i₀ rfl
    rw [hsum]
    simp only [Finset.sum_add_distrib]
    have hev : ∀ (k : ℕ) (hk : k < M + 1) (v : ℝ),
        (∑ j : Fin (M + 1), if j.val = k then v else 0) = v := by
      intro k hk v
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hj; simp [show j.val ≠ k from Fin.val_ne_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hev 0 (by omega), hev 1 (by omega), hev 2 (by omega), hev 3 (by omega)]
    norm_num

/-- The first-order boundary-modified cubic B-spline DQM weight matrix
$\mathbf{X}_M = (\mathbf{A}_M^{-1} \mathbf{B}_M)^\top$. -/
noncomputable def modifiedCubicDQM1 (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  ((modifiedCubicCollocMatrix M)⁻¹ * modifiedCubicDerivMatrix M)ᵀ

/-- Unapplied definitional equality for `BSpline.modifiedCubicDQM1`. -/
theorem modifiedCubicDQM1_def (M : ℕ) :
    modifiedCubicDQM1 M = ((modifiedCubicCollocMatrix M)⁻¹ * modifiedCubicDerivMatrix M)ᵀ := by
  delta modifiedCubicDQM1
  rfl

/-- Applied definitional equality for `BSpline.modifiedCubicDQM1`. -/
@[simp]
theorem modifiedCubicDQM1_apply (M : ℕ) (i j : Fin (M + 1)) :
    modifiedCubicDQM1 M i j =
      ((modifiedCubicCollocMatrix M)⁻¹ * modifiedCubicDerivMatrix M) j i := by
  delta modifiedCubicDQM1
  rfl

/-- The second-order boundary-modified cubic B-spline DQM weight matrix
$\mathbf{Y}_M = \mathbf{X}_M^2$. -/
noncomputable def modifiedCubicDQM2 (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (modifiedCubicDQM1 M) ^ 2

/-- Unapplied definitional equality for `BSpline.modifiedCubicDQM2`. -/
theorem modifiedCubicDQM2_def (M : ℕ) :
    modifiedCubicDQM2 M = (modifiedCubicDQM1 M) ^ 2 := by
  delta modifiedCubicDQM2
  rfl

/-- Applied definitional equality for `BSpline.modifiedCubicDQM2`. -/
@[simp]
theorem modifiedCubicDQM2_apply (M : ℕ) (i j : Fin (M + 1)) :
    modifiedCubicDQM2 M i j = ((modifiedCubicDQM1 M) ^ 2) i j := by
  delta modifiedCubicDQM2
  rfl

/-- Mesh-independent $\ell_\infty$ operator-norm bound $R_X = 5322 / 259$ for the first-order DQM
weight matrix $\mathbf{X}_M$. -/
noncomputable def modifiedCubicWeightBound1 : ℝ := 5322 / 259

/-- Definitional equality for `BSpline.modifiedCubicWeightBound1`. -/
theorem modifiedCubicWeightBound1_def : modifiedCubicWeightBound1 = 5322 / 259 := by
  delta modifiedCubicWeightBound1
  rfl

/-- Mesh-independent $\ell_\infty$ operator-norm bound $R_Y = (5322 / 259)^2$ for the second-order
DQM weight matrix $\mathbf{Y}_M$. -/
noncomputable def modifiedCubicWeightBound2 : ℝ := (5322 / 259) ^ 2

/-- Definitional equality for `BSpline.modifiedCubicWeightBound2`. -/
theorem modifiedCubicWeightBound2_def : modifiedCubicWeightBound2 = (5322 / 259) ^ 2 := by
  delta modifiedCubicWeightBound2
  rfl

/-- Mesh-independent operator-norm bound $\|\mathbf{X}_M\|_\infty \le 5322 / 259$ for all
$M \ge 7$. -/
theorem linfty_opNorm_modifiedCubicDQM1_le {M : ℕ} (hM : 7 ≤ M) :
    ‖modifiedCubicDQM1 M‖ ≤ modifiedCubicWeightBound1 := by
  rw [modifiedCubicDQM1_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  have hmul := Matrix.linfty_opNorm_mul (modifiedCubicDerivMatrix M)ᵀ
    ((modifiedCubicCollocMatrix M)ᵀ)⁻¹
  have hB := linfty_opNorm_transpose_modifiedCubicDerivMatrix hM
  have hA := linfty_opNorm_inv_transpose_modifiedCubicCollocMatrix_le hM
  rw [modifiedCubicWeightBound1_def]
  calc ‖(modifiedCubicDerivMatrix M)ᵀ * ((modifiedCubicCollocMatrix M)ᵀ)⁻¹‖
      ≤ ‖(modifiedCubicDerivMatrix M)ᵀ‖ * ‖((modifiedCubicCollocMatrix M)ᵀ)⁻¹‖ := hmul
    _ ≤ (2661 / 74) * (4 / 7) := by
        rw [hB]; exact mul_le_mul_of_nonneg_left hA (by norm_num)
    _ = 5322 / 259 := by norm_num

/-- Mesh-independent operator-norm bound $\|\mathbf{Y}_M\|_\infty \le (5322 / 259)^2$ for all
$M \ge 7$. -/
theorem linfty_opNorm_modifiedCubicDQM2_le {M : ℕ} (hM : 7 ≤ M) :
    ‖modifiedCubicDQM2 M‖ ≤ modifiedCubicWeightBound2 := by
  rw [modifiedCubicDQM2_def, sq, modifiedCubicWeightBound2_def, sq]
  have h1 := linfty_opNorm_modifiedCubicDQM1_le hM
  rw [modifiedCubicWeightBound1_def] at h1
  calc ‖modifiedCubicDQM1 M * modifiedCubicDQM1 M‖
      ≤ ‖modifiedCubicDQM1 M‖ * ‖modifiedCubicDQM1 M‖ :=
        Matrix.linfty_opNorm_mul _ _
    _ ≤ (5322 / 259) * (5322 / 259) :=
        mul_self_le_mul_self (norm_nonneg _) h1

/-- Mesh-scaled $\ell_\infty$ operator-norm bound for second-order linear differential operators
$(a / h^2)\,\mathbf{Y}_M + (b / h)\,\mathbf{X}_M$ when $h > 0$. -/
theorem linfty_opNorm_linear_comb_modifiedCubicDQM_le {M : ℕ} (hM : 7 ≤ M) (a b : ℝ) {h : ℝ}
    (hh : 0 < h) :
    ‖(a / h ^ 2) • modifiedCubicDQM2 M + (b / h) • modifiedCubicDQM1 M‖ ≤
      (|a| / h ^ 2) * modifiedCubicWeightBound2 + (|b| / h) * modifiedCubicWeightBound1 := by
  have h1 := linfty_opNorm_modifiedCubicDQM1_le hM
  have h2 := linfty_opNorm_modifiedCubicDQM2_le hM
  calc ‖(a / h ^ 2) • modifiedCubicDQM2 M + (b / h) • modifiedCubicDQM1 M‖
      ≤ ‖(a / h ^ 2) • modifiedCubicDQM2 M‖ + ‖(b / h) • modifiedCubicDQM1 M‖ :=
        norm_add_le _ _
    _ = ‖a / h ^ 2‖ * ‖modifiedCubicDQM2 M‖ + ‖b / h‖ * ‖modifiedCubicDQM1 M‖ := by
        rw [norm_smul, norm_smul]
    _ = (|a| / h ^ 2) * ‖modifiedCubicDQM2 M‖ + (|b| / h) * ‖modifiedCubicDQM1 M‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_sq, abs_of_pos hh]
    _ ≤ (|a| / h ^ 2) * modifiedCubicWeightBound2 + (|b| / h) * modifiedCubicWeightBound1 := by
        gcongr

/-- Mesh-scaled $\ell_\infty$ operator-norm bound for
$(a / h^2)\,\mathbf{Y}_M + (b / h)\,\mathbf{X}_M$ for any nonzero $h \ne 0$. -/
theorem linfty_opNorm_linear_comb_modifiedCubicDQM_le_of_ne_zero {M : ℕ} (hM : 7 ≤ M) (a b : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    ‖(a / h ^ 2) • modifiedCubicDQM2 M + (b / h) • modifiedCubicDQM1 M‖ ≤
      (|a| / h ^ 2) * modifiedCubicWeightBound2 + (|b| / |h|) * modifiedCubicWeightBound1 := by
  have h1 := linfty_opNorm_modifiedCubicDQM1_le hM
  have h2 := linfty_opNorm_modifiedCubicDQM2_le hM
  calc ‖(a / h ^ 2) • modifiedCubicDQM2 M + (b / h) • modifiedCubicDQM1 M‖
      ≤ ‖(a / h ^ 2) • modifiedCubicDQM2 M‖ + ‖(b / h) • modifiedCubicDQM1 M‖ :=
        norm_add_le _ _
    _ = ‖a / h ^ 2‖ * ‖modifiedCubicDQM2 M‖ + ‖b / h‖ * ‖modifiedCubicDQM1 M‖ := by
        rw [norm_smul, norm_smul]
    _ = (|a| / h ^ 2) * ‖modifiedCubicDQM2 M‖ + (|b| / |h|) * ‖modifiedCubicDQM1 M‖ := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_sq]
    _ ≤ (|a| / h ^ 2) * modifiedCubicWeightBound2 +
          (|b| / |h|) * modifiedCubicWeightBound1 := by
        gcongr

/-! ### 2. Exact Nodal Differentiation on $\mathcal{P}_3$ and Quartic Sharpness -/

/-- **Exact nodal first-order differentiation on $\mathcal{P}_3$**: for $M \ge 7$, $h > 0$, and any
polynomial $P \in \mathbb{R}[X]$ with $\deg P \le 3$, applying $h^{-1} \mathbf{X}_M$ to the nodal
values of $P$ reproduces the exact nodal values of $P'$. -/
theorem modifiedCubicDQM1_mulVec_poly_eq {M : ℕ} (hM : 7 ≤ M) {a h : ℝ} (hh : 0 < h)
    (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    (1 / h) • (modifiedCubicDQM1 M *ᵥ fun i : Fin (M + 1) ↦ P.eval (a + (i.val : ℝ) * h)) =
      fun i : Fin (M + 1) ↦ (Polynomial.derivative P).eval (a + (i.val : ℝ) * h) := by
  obtain ⟨d, hd⟩ := exists_modifiedCubic_rep_of_natDegree_le_three hM hh P hP
  let S : Set ℝ := Set.Icc a (a + (M : ℝ) * h)
  have hlt : a < a + (M : ℝ) * h := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    nlinarith
  have hu_eq : (fun i : Fin (M + 1) ↦ P.eval (a + (i.val : ℝ) * h)) =
      (modifiedCubicCollocMatrix M)ᵀ *ᵥ d := by
    ext i
    have hi_mem : a + (i.val : ℝ) * h ∈ S := by
      refine ⟨by nlinarith [show (0 : ℝ) ≤ (i.val : ℝ) by positivity], ?_⟩
      have hiM : (i.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      nlinarith
    rw [← hd _ hi_mem]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, modifiedCubic_node_eq hh]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hderiv_eq : ∀ s ∈ S,
      (Polynomial.derivative P).eval s =
        ∑ j : Fin (M + 1), d j * deriv (modifiedCubic M a h j) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun x ↦ P.eval x) ((Polynomial.derivative P).eval s) S s :=
      (P.hasDerivAt s).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun x ↦ ∑ j : Fin (M + 1), d j * modifiedCubic M a h j x)
        (∑ j : Fin (M + 1), d j * deriv (modifiedCubic M a h j) s) S s := by
      refine HasDerivWithinAt.fun_sum fun j _ ↦ ?_
      exact (((contDiff_modifiedCubic a h j).differentiable (by decide) s).hasDerivAt.const_mul
        (d j)).hasDerivWithinAt
    have h2' : HasDerivWithinAt (fun x ↦ P.eval x)
        (∑ j : Fin (M + 1), d j * deriv (modifiedCubic M a h j) s) S s :=
      h2.congr (fun x hx ↦ (hd x hx).symm) (hd s hs).symm
    exact (uniqueDiffOn_Icc hlt s hs).eq_deriv S h1 h2'
  have hunitT : IsUnit ((modifiedCubicCollocMatrix M)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modifiedCubicCollocMatrix hM)
  have hprod : (modifiedCubicDerivMatrix M)ᵀ * ((modifiedCubicCollocMatrix M)ᵀ)⁻¹ *
      (modifiedCubicCollocMatrix M)ᵀ = (modifiedCubicDerivMatrix M)ᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitT, Matrix.mul_one]
  ext i
  have hi_mem : a + (i.val : ℝ) * h ∈ S := by
    refine ⟨by nlinarith [show (0 : ℝ) ≤ (i.val : ℝ) by positivity], ?_⟩
    have hiM : (i.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    nlinarith
  rw [Pi.smul_apply, smul_eq_mul, hu_eq, modifiedCubicDQM1_def, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, hprod, hderiv_eq _ hi_mem]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hsum_eq : ∑ j : Fin (M + 1), modifiedCubicDerivMatrix M j i * d j =
      h * ∑ j : Fin (M + 1), d j * deriv (modifiedCubic M a h j) (a + (i.val : ℝ) * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← deriv_modifiedCubic_node_eq hh j i]
    ring
  rw [hsum_eq]
  field_simp [hh.ne']

/-- **Exact nodal second-order differentiation on $\mathcal{P}_3$**: for $M \ge 7$, $h > 0$, and any
polynomial $P \in \mathbb{R}[X]$ with $\deg P \le 3$, applying $h^{-2} \mathbf{Y}_M$ to the nodal
values of $P$ reproduces the exact nodal values of $P''$. -/
theorem modifiedCubicDQM2_mulVec_poly_eq {M : ℕ} (hM : 7 ≤ M) {a h : ℝ} (hh : 0 < h)
    (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    (1 / h ^ 2) • (modifiedCubicDQM2 M *ᵥ fun i : Fin (M + 1) ↦ P.eval (a + (i.val : ℝ) * h)) =
      fun i : Fin (M + 1) ↦
        (Polynomial.derivative (Polynomial.derivative P)).eval (a + (i.val : ℝ) * h) := by
  have hdP : (Polynomial.derivative P).natDegree ≤ 3 :=
    (natDegree_derivative_le P).trans (by omega)
  have h1 := modifiedCubicDQM1_mulVec_poly_eq (a := a) hM hh P hP
  have h2 := modifiedCubicDQM1_mulVec_poly_eq (a := a) hM hh (Polynomial.derivative P) hdP
  ext i
  have hstep : (modifiedCubicDQM2 M *ᵥ fun j : Fin (M + 1) ↦ P.eval (a + (j.val : ℝ) * h)) i =
      h * (modifiedCubicDQM1 M *ᵥ
        fun j : Fin (M + 1) ↦ (Polynomial.derivative P).eval (a + (j.val : ℝ) * h)) i := by
    rw [modifiedCubicDQM2_def, sq, ← Matrix.mulVec_mulVec]
    have h1' : modifiedCubicDQM1 M *ᵥ (fun j : Fin (M + 1) ↦ P.eval (a + (j.val : ℝ) * h)) =
        h • (fun j : Fin (M + 1) ↦ (Polynomial.derivative P).eval (a + (j.val : ℝ) * h)) := by
      rw [← h1, smul_smul, mul_one_div_cancel hh.ne', one_smul]
    rw [h1', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [Pi.smul_apply, smul_eq_mul, hstep]
  have h2i := congr_fun h2 i
  rw [Pi.smul_apply, smul_eq_mul] at h2i
  rw [← h2i]
  field_simp [hh.ne']

/-- At $M = 7$, the first-order DQM operator applied to the quartic monomial $s^4$ on
$s_i = i$ ($i = 0, \dots, 7$) evaluates at the left boundary $i = 0$ to $82 / 19 \ne 0$. -/
theorem modifiedCubicDQM1_mulVec_pow4_seven_zero :
    (modifiedCubicDQM1 7 *ᵥ fun i : Fin 8 ↦ (i.val : ℝ) ^ 4) 0 = 82 / 19 := by
  have hM : 7 ≤ 7 := le_rfl
  let d : Fin 8 → ℝ :=
    ![0, 8 / 37, 73 / 18, 1804 / 171, 12785 / 342, 7579 / 72, 7967 / 37, 2401 / 8]
  have hu : (fun i : Fin 8 ↦ (i.val : ℝ) ^ 4) = (modifiedCubicCollocMatrix 7)ᵀ *ᵥ d := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    simp only [Matrix.transpose_apply, colloc_entry_formula hM]
    fin_cases i <;> norm_num [d]
  have hunitT : IsUnit ((modifiedCubicCollocMatrix 7)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_modifiedCubicCollocMatrix hM)
  have hprod : (modifiedCubicDerivMatrix 7)ᵀ * ((modifiedCubicCollocMatrix 7)ᵀ)⁻¹ *
      (modifiedCubicCollocMatrix 7)ᵀ = (modifiedCubicDerivMatrix 7)ᵀ := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitT, Matrix.mul_one]
  rw [hu, modifiedCubicDQM1_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    Matrix.mulVec_mulVec, hprod, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp only [Matrix.transpose_apply, deriv_entry_formula hM]
  norm_num [d]

/-- **Quartic sharpness**: the cubic B-spline DQM operator is not exact on quartic polynomials;
at $M = 7$, $\mathbf{X}_7 (i^4)_{i = 0}^7 \ne (4 i^3)_{i = 0}^7$. -/
theorem modifiedCubicDQM1_mulVec_pow4_seven_ne :
    modifiedCubicDQM1 7 *ᵥ (fun i : Fin 8 ↦ (i.val : ℝ) ^ 4) ≠
      fun i : Fin 8 ↦ 4 * (i.val : ℝ) ^ 3 := by
  intro h
  have h0 := congr_fun h 0
  rw [modifiedCubicDQM1_mulVec_pow4_seven_zero] at h0
  norm_num at h0

end BSpline
