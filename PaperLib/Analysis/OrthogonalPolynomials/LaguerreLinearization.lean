module

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreLaplace

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

/-!
# Sánchez-Ruiz–Watson Generalized Laguerre Product Linearization

This module establishes the Sánchez-Ruiz–Watson product linearization formula for equal-parameter
generalized Laguerre polynomials `Polynomial.genLaguerre` over arbitrary characteristic-zero fields,
together with hypergeometric representations of the linearization coefficients:

1. **Linearization coefficients and hypergeometric bridges**: definition of
   `Polynomial.genLaguerreLinearizationCoeff` and `Polynomial.genLaguerreReg3F2` over arbitrary
   fields, support vanishing outside `|p - q| ≤ j ≤ p + q`, symmetry in `(p, q)`, diagonal constant
   mode `c_{m,m,0}(α) = choose (α + m) m` (and strict positivity on `ℝ` for `-1 < α`), and bridges
   to `Hypergeometric.terminatingGeneralized` (`₃F₂(1)`) and `Complex.regularizedHGFun`
   (`${}_3\tilde{F}_2(1)`).
2. **Product linearization**: expansion of `L_p^{(α)}(X) * L_q^{(α)}(X)` in the basis
   `L_j^{(α)}(X)` over both `Finset.range (p + q + 1)` and `Finset.Icc (max p q - min p q) (p + q)`
   via bivariate rational generating-function matching at negative integers and polynomial
   identity in `ℚ[X]`, plus the degree-`1` benchmark `(L_1^{(0)})^2 = L_0^{(0)} - 2 L_1^{(0)} +
   2 L_2^{(0)}`.

Step-sum, parameter-addition, convolution, Feldheim monomial product, and Gradshteyn–Ryzhik
Laplace–Laguerre integral identities are re-exported from
`PaperLib.Analysis.OrthogonalPolynomials.LaguerreLaplace`.

## Main declarations

* `Polynomial.genLaguerreLinearizationCoeff`, `Polynomial.genLaguerreLinearizationCoeff_def`,
  `Polynomial.genLaguerreLinearizationCoeff_of_gt`,
  `Polynomial.genLaguerreLinearizationCoeff_eq_zero_of_lt_dist`,
  `Polynomial.genLaguerreLinearizationCoeff_symm`,
  `Polynomial.genLaguerreLinearizationCoeff_self_zero`,
  `Polynomial.genLaguerreLinearizationCoeff_self_zero_pos`.
* `Polynomial.genLaguerreReg3F2`, `Polynomial.genLaguerreReg3F2_def`,
  `Polynomial.genLaguerreLinearizationCoeff_eq_mul_genLaguerreReg3F2`,
  `Polynomial.genLaguerreLinearizationCoeff_eq_terminatingGeneralized`,
  `Polynomial.genLaguerreReg3F2_complex_eq_regularizedHGFun`.
* `Polynomial.genLaguerre_mul_eq_sum_range_linearization`,
  `Polynomial.genLaguerre_mul_eq_sum_linearization`, `Polynomial.genLaguerre_one_zero_sq`.

## References

* N. Askour, *Phase deformed magnetic Berezin transforms on $\mathbb{C}^{n}$: A formula
  representing phase deformed magnetic Berezin transforms as functions of the magnetic Laplacian
  on $\mathbb{C}^{n}$*, arXiv:1210.7734 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

/-! ### 1. Linearization Coefficients and Hypergeometric Bridges -/

private lemma negOnePow_smul_eq {R : Type*} [Ring R] (m : ℕ) (x : R) :
    Int.negOnePow m • x = (-1 : R) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma factorial_mul_ring_choose {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    (m ! : K) * Ring.choose (r + m - 1) m = (ascPochhammer K m).eval r := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h

private lemma choose_mul_fact_cast {K : Type*} [Semiring K] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) * (k ! : K) * ((n - k)! : K) = (n ! : K) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk]

private lemma sum_choose_pow {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * a ^ k * b ^ (n - k) = (a + b) ^ n := by
  rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by ring

/-- The Sánchez-Ruiz–Watson linearization coefficient of `genLaguerre K α j` in the product
`genLaguerre K α p * genLaguerre K α q`. -/
noncomputable def genLaguerreLinearizationCoeff {K : Type*} [Field K]
    (α : K) (p q j : ℕ) : K :=
  if j ≤ p + q then
    (-1 : K) ^ (p + q - j) * (j ! : K) * ∑ r ∈ Finset.range ((p + q - j) / 2 + 1),
      if p ≤ j + r ∧ q ≤ j + r then
        (2 : K) ^ (p + q - j - 2 * r) * (ascPochhammer K r).eval (α + j + 1) /
          (((p + q - j - 2 * r)! : K) * (r ! : K) * ((j + r - p)! : K) * ((j + r - q)! : K))
      else 0
  else 0

/-- Definitional expansion of `Polynomial.genLaguerreLinearizationCoeff`. -/
theorem genLaguerreLinearizationCoeff_def {K : Type*} [Field K]
    (α : K) (p q j : ℕ) :
    genLaguerreLinearizationCoeff α p q j = if j ≤ p + q then
      (-1 : K) ^ (p + q - j) * (j ! : K) * ∑ r ∈ Finset.range ((p + q - j) / 2 + 1),
        if p ≤ j + r ∧ q ≤ j + r then
          (2 : K) ^ (p + q - j - 2 * r) * (ascPochhammer K r).eval (α + j + 1) /
            (((p + q - j - 2 * r)! : K) * (r ! : K) * ((j + r - p)! : K) * ((j + r - q)! : K))
        else 0
    else 0 := by rfl

/-- Above `p + q`, `genLaguerreLinearizationCoeff α p q j` vanishes. -/
@[simp, grind =]
theorem genLaguerreLinearizationCoeff_of_gt {K : Type*} [Field K]
    (α : K) {p q j : ℕ} (hj : p + q < j) : genLaguerreLinearizationCoeff α p q j = 0 := by
  rw [genLaguerreLinearizationCoeff_def, ite_eq_right (not_le.mpr hj)]

/-- Below `max p q - min p q`, `genLaguerreLinearizationCoeff α p q j` vanishes. -/
theorem genLaguerreLinearizationCoeff_eq_zero_of_lt_dist {K : Type*} [Field K]
    (α : K) {p q j : ℕ} (hj : j < max p q - min p q) :
    genLaguerreLinearizationCoeff α p q j = 0 := by
  rw [genLaguerreLinearizationCoeff_def]; split_ifs with hle
  · rw [sum_eq_zero fun r hr ↦ ?_, mul_zero]; rw [ite_eq_right]; have := mem_range.mp hr; omega
  · rfl

/-- Symmetry of `genLaguerreLinearizationCoeff` under swapping `p` and `q`. -/
theorem genLaguerreLinearizationCoeff_symm {K : Type*} [Field K] (α : K) (p q j : ℕ) :
    genLaguerreLinearizationCoeff α p q j = genLaguerreLinearizationCoeff α q p j := by
  rw [genLaguerreLinearizationCoeff_def, genLaguerreLinearizationCoeff_def, add_comm p q]
  split_ifs with hle
  · congr 1; refine sum_congr rfl fun r _ ↦ ?_
    by_cases h : p ≤ j + r ∧ q ≤ j + r
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]; ring
    · rw [ite_eq_right h, ite_eq_right (fun hqp ↦ h ⟨hqp.2, hqp.1⟩)]
  · rfl

/-- At `p = q = m` and `j = 0`, `genLaguerreLinearizationCoeff α m m 0 = Ring.choose (α + m) m`. -/
@[simp, grind =]
theorem genLaguerreLinearizationCoeff_self_zero {K : Type*} [Field K] [CharZero K] (α : K) (m : ℕ) :
    genLaguerreLinearizationCoeff α m m 0 = Ring.choose (α + m) m := by
  rw [genLaguerreLinearizationCoeff_def, ite_eq_left (Nat.zero_le _), Nat.sub_zero, ← two_mul,
    Nat.mul_div_right m two_pos, pow_mul, neg_one_sq, one_pow, Nat.factorial_zero, Nat.cast_one,
    mul_one, one_mul, sum_eq_single m
      (fun r hr _ ↦ by rw [ite_eq_right]; have := mem_range.mp hr; omega)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self m)) hnot)]
  simp only [zero_add, le_rfl, and_self, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
    Nat.factorial_zero, Nat.cast_one, mul_one, CharP.cast_eq_zero, add_zero]
  have hmc := factorial_mul_ring_choose (α + 1) m
  rw [show α + 1 + (m : K) - 1 = α + m by ring] at hmc
  rw [← hmc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]

/-- Strict positivity of `genLaguerreLinearizationCoeff α m m 0` for real `-1 < α`. -/
theorem genLaguerreLinearizationCoeff_self_zero_pos {α : ℝ} (hα : -1 < α) (m : ℕ) :
    0 < genLaguerreLinearizationCoeff α m m 0 := by
  rw [genLaguerreLinearizationCoeff_self_zero, show α + (m : ℝ) = (m : ℝ) + (α + 1) - 1 by ring]
  exact ring_choose_add_sub_one_pos (by linarith) m

/-- Regularized unit-argument `${}_3\tilde{F}_2` finite hypergeometric sum for `(p, q, j)`. -/
noncomputable def genLaguerreReg3F2 {K : Type*} [Field K] (α : K) (p q j : ℕ) : K :=
  ∑ r ∈ Finset.range ((p + q - j) / 2 + 1), if p ≤ j + r ∧ q ≤ j + r then
    (ascPochhammer K r).eval (((j : K) - p - q) / 2) *
      (ascPochhammer K r).eval (((j : K) - p - q + 1) / 2) *
      (ascPochhammer K r).eval (α + j + 1) /
      ((r ! : K) * ((j + r - p)! : K) * ((j + r - q)! : K))
  else 0

/-- Definitional expansion of `Polynomial.genLaguerreReg3F2`. -/
theorem genLaguerreReg3F2_def {K : Type*} [Field K] (α : K) (p q j : ℕ) :
    genLaguerreReg3F2 α p q j = ∑ r ∈ Finset.range ((p + q - j) / 2 + 1),
      if p ≤ j + r ∧ q ≤ j + r then
        (ascPochhammer K r).eval (((j : K) - p - q) / 2) *
          (ascPochhammer K r).eval (((j : K) - p - q + 1) / 2) *
          (ascPochhammer K r).eval (α + j + 1) /
          ((r ! : K) * ((j + r - p)! : K) * ((j + r - q)! : K))
      else 0 := by rfl

private lemma ascPochhammer_duplication {K : Type*} [Field K] [CharZero K] (a : K) (r : ℕ) :
    (ascPochhammer K r).eval (a / 2) * (ascPochhammer K r).eval ((a + 1) / 2) *
      (2 : K) ^ (2 * r) = (ascPochhammer K (2 * r)).eval a := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, ascPochhammer_succ_right, eval_mul,
      eval_add, eval_X, eval_natCast, pow_add (2 : K) (2 * r) 2]; push_cast
    have hstep : (a / 2 + (r : K)) * ((a + 1) / 2 + (r : K)) * (2 : K) ^ 2 =
        (a + 2 * (r : K)) * (a + (2 * (r : K) + 1)) := by ring
    linear_combination ((a + 2 * (r : K)) * (a + (2 * (r : K) + 1))) * ih +
      ((ascPochhammer K r).eval (a / 2) * (ascPochhammer K r).eval ((a + 1) / 2) *
        (2 : K) ^ (2 * r)) * hstep

private lemma ascPochhammer_neg_natCast_even {K : Type*} [Field K] [CharZero K]
    {N r : ℕ} (hr : 2 * r ≤ N) :
    (ascPochhammer K (2 * r)).eval (-(N : K)) = (N ! : K) / ((N - 2 * r)! : K) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer K (N : K) (2 * r), pow_mul, neg_one_sq, one_pow,
    one_mul, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have hfac := choose_mul_fact_cast (K := K) hr; push_cast
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (N - 2 * r).factorial_ne_zero)]; linear_combination hfac

private lemma factorial_mul_ascPochhammer_add_one {K : Type*} [CommRing K] (m r : ℕ) :
    (m ! : K) * (ascPochhammer K r).eval ((m : K) + 1) = ((m + r)! : K) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ← mul_assoc, ih,
      show m + (r + 1) = (m + r) + 1 by omega, Nat.factorial_succ]; push_cast; ring

/-- Expresses `genLaguerreLinearizationCoeff` in terms of `genLaguerreReg3F2`. -/
theorem genLaguerreLinearizationCoeff_eq_mul_genLaguerreReg3F2
    {K : Type*} [Field K] [CharZero K] (α : K) (p q j : ℕ) :
    genLaguerreLinearizationCoeff α p q j = if j ≤ p + q then
      (-1 : K) ^ (p + q - j) * (j ! : K) * (2 : K) ^ (p + q - j) /
        ((p + q - j)! : K) * genLaguerreReg3F2 α p q j else 0 := by
  rw [genLaguerreLinearizationCoeff_def, genLaguerreReg3F2_def]; split_ifs with hj
  · rw [mul_sum, mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    by_cases h : p ≤ j + r ∧ q ≤ j + r
    · rw [ite_eq_left h, ite_eq_left h]; set N := p + q - j
      have hr2 : 2 * r ≤ N := by have := mem_range.mp hr; omega
      have hsub : (j : K) - p - q = -(N : K) := by
        dsimp only [N]; rw [Nat.cast_sub hj]; push_cast; ring
      have hNrf : ((N - 2 * r)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (N - 2 * r).factorial_ne_zero
      have h2f : (2 : K) ^ (2 * r) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hdup : (ascPochhammer K r).eval (-(N : K) / 2) *
          (ascPochhammer K r).eval ((-(N : K) + 1) / 2) =
          (N ! : K) / (((N - 2 * r)! : K) * (2 : K) ^ (2 * r)) := by
        have hd := ascPochhammer_duplication (-(N : K)) r
        rw [ascPochhammer_neg_natCast_even hr2, eq_div_iff hNrf] at hd
        rw [eq_div_iff (mul_ne_zero hNrf h2f)]; linear_combination hd
      have h2pow : (2 : K) ^ N = (2 : K) ^ (N - 2 * r) * (2 : K) ^ (2 * r) := by
        rw [← pow_add, Nat.sub_add_cancel hr2]
      have hNf : (N ! : K) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
      have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hpf : ((j + r - p)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + r - p).factorial_ne_zero
      have hqf : ((j + r - q)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + r - q).factorial_ne_zero
      rw [hsub, hdup, h2pow]; field_simp [hNf, hNrf, hrf, hpf, hqf, h2f]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  · rfl

/-- When `p ≤ j`, `q ≤ j`, and `j ≤ p + q`, `genLaguerreLinearizationCoeff` equals the terminating
`${}_3F_2(1)` hypergeometric sum `Hypergeometric.terminatingGeneralized`. -/
theorem genLaguerreLinearizationCoeff_eq_terminatingGeneralized
    {K : Type*} [Field K] [CharZero K] (α : K) {p q j : ℕ}
    (hp : p ≤ j) (hq : q ≤ j) (hj : j ≤ p + q) :
    genLaguerreLinearizationCoeff α p q j =
      (-1 : K) ^ (p + q - j) * (j ! : K) * (2 : K) ^ (p + q - j) /
        (((p + q - j)! : K) * ((j - p)! : K) * ((j - q)! : K)) *
        Hypergeometric.terminatingGeneralized ((p + q - j) / 2)
          ![((j : K) - p - q) / 2, ((j : K) - p - q + 1) / 2, α + j + 1]
          ![(j - p + 1 : K), (j - q + 1 : K)] 1 := by
  rw [genLaguerreLinearizationCoeff_eq_mul_genLaguerreReg3F2, ite_eq_left hj, genLaguerreReg3F2_def,
    Hypergeometric.terminatingGeneralized_def, mul_sum, mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [ite_eq_left ⟨hp.trans (Nat.le_add_right j r), hq.trans (Nat.le_add_right j r)⟩,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_pow, mul_one]
  have hp_poch : ((j - p)! : K) * (ascPochhammer K r).eval ((j : K) - p + 1) =
      ((j + r - p)! : K) := by
    rw [show (j : K) - p + 1 = ((j - p : ℕ) : K) + 1 by rw [Nat.cast_sub hp],
      factorial_mul_ascPochhammer_add_one, show j - p + r = j + r - p by omega]
  have hq_poch : ((j - q)! : K) * (ascPochhammer K r).eval ((j : K) - q + 1) =
      ((j + r - q)! : K) := by
    rw [show (j : K) - q + 1 = ((j - q : ℕ) : K) + 1 by rw [Nat.cast_sub hq],
      factorial_mul_ascPochhammer_add_one, show j - q + r = j + r - q by omega]
  have hNf : ((p + q - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (p + q - j).factorial_ne_zero
  have hpf0 : ((j - p)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j - p).factorial_ne_zero
  have hqf0 : ((j - q)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j - q).factorial_ne_zero
  have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hpf : ((j + r - p)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + r - p).factorial_ne_zero
  have hqf : ((j + r - q)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (j + r - q).factorial_ne_zero
  field_simp [hNf, hpf0, hqf0, hrf, hpf, hqf, right_ne_zero_of_mul (hp_poch ▸ hpf),
    right_ne_zero_of_mul (hq_poch ▸ hqf)]; rw [← hp_poch, ← hq_poch]; ring

/-- Over `ℂ`, when `j ≤ p + q`, `genLaguerreReg3F2 α p q j` coincides with Mathlib's analytic
regularized generalized hypergeometric function `Complex.regularizedHGFun` at unit argument. -/
theorem genLaguerreReg3F2_complex_eq_regularizedHGFun (α : ℂ) {p q j : ℕ} (hj : j ≤ p + q) :
    genLaguerreReg3F2 α p q j = Complex.regularizedHGFun
      {((j : ℂ) - p - q) / 2, ((j : ℂ) - p - q + 1) / 2, α + j + 1}
      {(j : ℂ) - p + 1, (j : ℂ) - q + 1} 1 := by
  set a : Multiset ℂ := {((j : ℂ) - p - q) / 2, ((j : ℂ) - p - q + 1) / 2, α + j + 1}
  set b : Multiset ℂ := {(j : ℂ) - p + 1, (j : ℂ) - q + 1}; set M := (p + q - j) / 2
  have haM : ∃ u ∈ a, u = -(M : ℂ) := by
    rcases Nat.even_or_odd' (p + q - j) with ⟨k, hk | hk⟩
    · refine ⟨((j : ℂ) - p - q) / 2, by simp [a], ?_⟩; have hM : M = k := by dsimp [M]; omega
      have : (p : ℂ) + q - j = 2 * (k : ℂ) := by
        rw [← Nat.cast_add, ← Nat.cast_sub hj, hk]; push_cast; ring
      rw [hM]; linear_combination -this / 2
    · refine ⟨((j : ℂ) - p - q + 1) / 2, by simp [a], ?_⟩; have hM : M = k := by dsimp [M]; omega
      have : (p : ℂ) + q - j = 2 * (k : ℂ) + 1 := by
        rw [← Nat.cast_add, ← Nat.cast_sub hj, hk]; push_cast; ring
      rw [hM]; linear_combination -this / 2
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  dsimp only; simp_rw [one_pow, smul_eq_mul, mul_one]
  rw [tsum_eq_sum (s := range (M + 1)) fun r hr ↦ by
      obtain ⟨u, hua, huM⟩ := haM
      have hlt := Nat.lt_of_not_ge fun hle ↦ hr (mem_range.mpr (Nat.lt_succ_of_le hle))
      exact Complex.regularizedHGFunCoeff_eq_zero_left a b r M (huM ▸ hua) hlt,
    genLaguerreReg3F2_def]
  refine sum_congr rfl fun r _ ↦ ?_; rw [Complex.regularizedHGFunCoeff]
  simp only [a, b, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  by_cases h : p ≤ j + r ∧ q ≤ j + r
  · rw [ite_eq_left h,
      show (j : ℂ) - p + 1 + r = ((j + r - p : ℕ) : ℂ) + 1 by
        rw [Nat.cast_sub h.1]; push_cast; ring,
      show (j : ℂ) - q + 1 + r = ((j + r - q : ℕ) : ℂ) + 1 by
        rw [Nat.cast_sub h.2]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, ← mul_assoc, ← mul_assoc]
  · rw [ite_eq_right h]
    by_cases hp : p ≤ j + r
    · rw [show (j : ℂ) - q + 1 + r = -((q - 1 - (j + r) : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega : j + r ≤ q - 1), Nat.cast_sub (by omega : 1 ≤ q)]
        push_cast; ring, Complex.Gamma_neg_nat_eq_zero, mul_zero, mul_zero, div_zero]
    · rw [show (j : ℂ) - p + 1 + r = -((p - 1 - (j + r) : ℕ) : ℂ) by
        rw [Nat.cast_sub (by omega : j + r ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
        push_cast; ring, Complex.Gamma_neg_nat_eq_zero, zero_mul, mul_zero, div_zero]

/-! ### 2. Bivariate Generating-Function Reduction and Product Linearization -/

private lemma eq_of_bivar_poly_rat {M : ℕ} {f g : ℕ → ℕ → ℚ}
    (hfg : ∀ u v : ℚ, (∑ p ∈ range (M + 1), ∑ q ∈ range (M + 1), f p q * u ^ p * v ^ q) =
      ∑ p ∈ range (M + 1), ∑ q ∈ range (M + 1), g p q * u ^ p * v ^ q)
    {p q : ℕ} (hp : p ≤ M) (hq : q ≤ M) : f p q = g p q := by
  have hp_poly : ∀ v : ℚ,
      (∑ p' ∈ range (M + 1), C (∑ q' ∈ range (M + 1), f p' q' * v ^ q') * X ^ p') =
        ∑ p' ∈ range (M + 1), C (∑ q' ∈ range (M + 1), g p' q' * v ^ q') * X ^ p' := fun v ↦
    Polynomial.funext fun u ↦ by
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
      have h1 : ∀ h : ℕ → ℕ → ℚ, (∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
          h p' q' * v ^ q' * u ^ p') = ∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
          h p' q' * u ^ p' * v ^ q' := fun _ ↦
        sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      rw [h1 f, h1 g, hfg u v]
  have hq_poly : (∑ q' ∈ range (M + 1), C (f p q') * X ^ q') =
      ∑ q' ∈ range (M + 1), C (g p q') * X ^ q' := Polynomial.funext fun v ↦ by
    have hv := congrArg (fun P : ℚ[X] ↦ P.coeff p) (hp_poly v)
    simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hv
    rw [sum_eq_single p (fun p' _ hne ↦ ite_eq_right hne.symm)
        (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hp)) hnot),
      sum_eq_single p (fun p' _ hne ↦ ite_eq_right hne.symm)
        (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hp)) hnot),
      ite_eq_left rfl, ite_eq_left rfl] at hv
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using hv
  have hqp := congrArg (fun P : ℚ[X] ↦ P.coeff q) hq_poly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hqp
  rw [sum_eq_single q (fun q' _ hne ↦ ite_eq_right hne.symm)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hq)) hnot),
    sum_eq_single q (fun q' _ hne ↦ ite_eq_right hne.symm)
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hq)) hnot),
    ite_eq_left rfl, ite_eq_left rfl] at hqp
  exact hqp

private def feldheimNegNatTerm (m l i p' q' : ℕ) : ℚ :=
  if i ≤ p' ∧ l ≤ q' + i then
    (l.choose i : ℚ) * (-1 : ℚ) ^ (p' - i) * ((m + l - i).choose (p' - i) : ℚ) *
      (-1 : ℚ) ^ (q' + i - l) * ((m + i).choose (q' + i - l) : ℚ) else 0

private def watsonNegNatTerm (m l p' q' j r : ℕ) : ℚ :=
  if l ≤ j ∧ p' ≤ j + r ∧ q' ≤ j + r then
    (-1 : ℚ) ^ (p' + q' - j) * (j ! : ℚ) * (2 : ℚ) ^ (p' + q' - j - 2 * r) /
      (((p' + q' - j - 2 * r)! : ℚ) * ((j + r - p')! : ℚ) * ((j + r - q')! : ℚ)) *
      (((j + r - l).choose r : ℚ) * (-1 : ℚ) ^ (j + r - l) * (m.choose (j + r - l) : ℚ)) else 0

private lemma feldheim_neg_nat_gf (m l : ℕ) (u v : ℚ) :
    (∑ p' ∈ range (m + l + 1), ∑ q' ∈ range (m + l + 1),
      (∑ i ∈ range (l + 1), feldheimNegNatTerm m l i p' q') * u ^ p' * v ^ q') =
      ((1 - u) * (1 - v)) ^ m * (u + v - 2 * u * v) ^ l := by
  set M := m + l; simp_rw [sum_mul]
  trans ∑ i ∈ range (l + 1), ∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
      feldheimNegNatTerm m l i p' q' * u ^ p' * v ^ q'
  · rw [← sum_comm (s := range (M + 1)) (t := range (l + 1))]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  have hi : ∀ i ∈ range (l + 1), (∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
      feldheimNegNatTerm m l i p' q' * u ^ p' * v ^ q') =
      (1 - u) ^ m * (1 - v) ^ m *
        ((l.choose i : ℚ) * (u * (1 - v)) ^ i * (v * (1 - u)) ^ (l - i)) := fun i hi ↦ by
    have hil := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hp_sp : ∀ p' ∈ range (M + 1), (∑ q' ∈ range (M + 1),
        feldheimNegNatTerm m l i p' q' * u ^ p' * v ^ q') = if i ≤ p' then
          (l.choose i : ℚ) * (((m + l - i).choose (p' - i) : ℚ) * (-u) ^ (p' - i) *
            1 ^ (m + l - i - (p' - i)) * u ^ i) * ((1 - v) ^ (m + i) * v ^ (l - i))
        else 0 := fun p' _ ↦ by
      dsimp only [feldheimNegNatTerm]
      by_cases hip : i ≤ p'
      · rw [ite_eq_left hip, ← sum_range_add_sum_Ico _ (by dsimp [M]; omega : l - i ≤ M + 1),
          sum_eq_zero fun q' hq' ↦ by
            rw [ite_eq_right (by have := mem_range.mp hq'; omega), zero_mul, zero_mul],
          zero_add, sum_Ico_eq_sum_range, show M + 1 - (l - i) = m + i + 1 by dsimp [M]; omega]
        have hq_eq : ∀ b ∈ range (m + i + 1), (if i ≤ p' ∧ l ≤ l - i + b + i then
            (l.choose i : ℚ) * (-1 : ℚ) ^ (p' - i) * ((m + l - i).choose (p' - i) : ℚ) *
              (-1 : ℚ) ^ (l - i + b + i - l) * ((m + i).choose (l - i + b + i - l) : ℚ)
          else 0) * u ^ p' * v ^ (l - i + b) =
          (l.choose i : ℚ) * (((m + l - i).choose (p' - i) : ℚ) * (-u) ^ (p' - i) *
            1 ^ (m + l - i - (p' - i)) * u ^ i) *
            (((m + i).choose b : ℚ) * (-v) ^ b * 1 ^ (m + i - b) * v ^ (l - i)) := fun b _ ↦ by
          rw [ite_eq_left ⟨hip, by omega⟩, show l - i + b + i - l = b by omega, one_pow, one_pow,
            show (-u) ^ (p' - i) = (-1 : ℚ) ^ (p' - i) * u ^ (p' - i) by
              rw [← neg_one_mul u, mul_pow],
            show (-v) ^ b = (-1 : ℚ) ^ b * v ^ b by rw [← neg_one_mul v, mul_pow],
            show u ^ p' = u ^ (p' - i) * u ^ i by rw [← pow_add, Nat.sub_add_cancel hip],
            pow_add v (l - i) b]; ring
        rw [sum_congr rfl hq_eq, ← mul_sum, ← sum_mul, sum_choose_pow (-v) 1 (m + i),
          show -v + 1 = 1 - v by ring]
      · rw [ite_eq_right hip]
        exact sum_eq_zero fun _ _ ↦ by rw [ite_eq_right (fun h ↦ hip h.1), zero_mul, zero_mul]
    rw [sum_congr rfl hp_sp, ← sum_range_add_sum_Ico _ (by dsimp [M]; omega : i ≤ M + 1),
      sum_eq_zero fun p' hp' ↦ ite_eq_right (not_le.mpr (mem_range.mp hp')), zero_add,
      sum_Ico_eq_sum_range, show M + 1 - i = m + l - i + 1 by dsimp [M]; omega]
    have hp_eq : ∀ a ∈ range (m + l - i + 1), (if i ≤ i + a then
        (l.choose i : ℚ) * (((m + l - i).choose (i + a - i) : ℚ) * (-u) ^ (i + a - i) *
          1 ^ (m + l - i - (i + a - i)) * u ^ i) * ((1 - v) ^ (m + i) * v ^ (l - i)) else 0) =
      (l.choose i : ℚ) * u ^ i * ((1 - v) ^ (m + i) * v ^ (l - i)) *
        (((m + l - i).choose a : ℚ) * (-u) ^ a * 1 ^ (m + l - i - a)) := fun a _ ↦ by
      rw [ite_eq_left (Nat.le_add_right i a), Nat.add_sub_cancel_left]; ring
    rw [sum_congr rfl hp_eq, ← mul_sum, sum_choose_pow (-u) 1 (m + l - i),
      show -u + 1 = 1 - u by ring, show m + l - i = m + (l - i) by omega,
      pow_add (1 - u) m (l - i), pow_add (1 - v) m i, mul_pow u (1 - v) i,
      mul_pow v (1 - u) (l - i)]; ring
  rw [sum_congr rfl hi, ← mul_sum, sum_choose_pow (u * (1 - v)) (v * (1 - u)) l, mul_pow]
  congr 2; ring

private lemma watson_neg_nat_gf (m l : ℕ) (u v : ℚ) :
    (∑ p' ∈ range (m + l + 1), ∑ q' ∈ range (m + l + 1),
      (∑ j ∈ range (p' + q' + 1), ∑ r ∈ range ((p' + q' - j) / 2 + 1),
        watsonNegNatTerm m l p' q' j r) * u ^ p' * v ^ q') =
      ((1 - u) * (1 - v)) ^ m * (u + v - 2 * u * v) ^ l := by
  set M := m + l
  let Box₁ := (range (M + 1) ×ˢ range (M + 1) ×ˢ range (2 * M + 1) ×ˢ range (M + 1)).filter
    fun x : ℕ × ℕ × ℕ × ℕ ↦ x.2.2.1 ≤ x.1 + x.2.1 ∧ 2 * x.2.2.2 ≤ x.1 + x.2.1 - x.2.2.1 ∧
      l ≤ x.2.2.1 ∧ x.1 ≤ x.2.2.1 + x.2.2.2 ∧ x.2.1 ≤ x.2.2.1 + x.2.2.2 ∧ x.2.2.1 + x.2.2.2 ≤ m + l
  let Box₂ := (range (m + 1) ×ˢ range (m + 1) ×ˢ range (M + 1) ×ˢ range (M + 1)).filter
    fun y : ℕ × ℕ × ℕ × ℕ ↦
      y.2.1 ≤ y.1 ∧ y.2.2.1 ≤ l + y.1 - y.2.1 ∧ y.2.2.2 ≤ l + y.1 - y.2.1 - y.2.2.1
  let t₁ : ℕ × ℕ × ℕ × ℕ → ℚ := fun x ↦
    watsonNegNatTerm m l x.1 x.2.1 x.2.2.1 x.2.2.2 * u ^ x.1 * v ^ x.2.1
  let t₂ : ℕ × ℕ × ℕ × ℕ → ℚ := fun y ↦
    (m.choose y.1 : ℚ) * (-1 : ℚ) ^ y.1 * ((y.1.choose y.2.1 : ℚ) * (u * v) ^ y.2.1 *
      (((l + y.1 - y.2.1).choose y.2.2.1 : ℚ) * (-2 * u * v) ^ y.2.2.1 *
        (((l + y.1 - y.2.1 - y.2.2.1).choose y.2.2.2 : ℚ) * u ^ y.2.2.2 *
          v ^ (l + y.1 - y.2.1 - y.2.2.1 - y.2.2.2))))
  change (∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
    (∑ j ∈ range (p' + q' + 1), ∑ r ∈ range ((p' + q' - j) / 2 + 1),
      watsonNegNatTerm m l p' q' j r) * u ^ p' * v ^ q') = _
  simp_rw [sum_mul]
  have hflat₁ : (∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1), ∑ j ∈ range (p' + q' + 1),
      ∑ r ∈ range ((p' + q' - j) / 2 + 1), t₁ (p', q', j, r)) = ∑ x ∈ Box₁, t₁ x := by
    have hex : ∀ p' ∈ range (M + 1), ∀ q' ∈ range (M + 1),
        (∑ j ∈ range (p' + q' + 1), ∑ r ∈ range ((p' + q' - j) / 2 + 1), t₁ (p', q', j, r)) =
          ∑ j ∈ range (2 * M + 1), ∑ r ∈ range (M + 1),
            if j ≤ p' + q' ∧ 2 * r ≤ p' + q' - j then t₁ (p', q', j, r) else 0 :=
      fun p' hp' q' hq' ↦ by
        have hpqM : p' + q' ≤ 2 * M := by
          have := mem_range.mp hp'; have := mem_range.mp hq'; omega
        have hinner : ∀ j ∈ range (p' + q' + 1),
            (∑ r ∈ range ((p' + q' - j) / 2 + 1), t₁ (p', q', j, r)) = ∑ r ∈ range (M + 1),
              if j ≤ p' + q' ∧ 2 * r ≤ p' + q' - j then t₁ (p', q', j, r) else 0 := fun j hj ↦ by
          have hjle := Nat.lt_succ_iff.mp (mem_range.mp hj); rw [← sum_filter]
          refine sum_congr (Finset.ext fun r ↦ ?_) fun _ _ ↦ rfl
          simp only [mem_filter, mem_range]; omega
        rw [sum_congr rfl hinner, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hpqM),
          sum_eq_zero (s := Ico (p' + q' + 1) (2 * M + 1)) fun j hj ↦ sum_eq_zero fun r _ ↦
            ite_eq_right (fun hc ↦ by have := mem_Ico.mp hj; omega), add_zero]
    rw [sum_congr rfl fun p' hp' ↦ sum_congr rfl fun q' hq' ↦ hex p' hp' q' hq']
    simp_rw [← sum_product', ← sum_filter]; symm
    refine sum_subset (fun x hx ↦ ?_) (fun ⟨p', q', j, r⟩ hx hnot ↦ ?_)
    · simp only [Box₁, mem_filter, mem_product, mem_range] at hx ⊢; omega
    · simp only [Box₁, mem_filter] at hx hnot; dsimp only [t₁, watsonNegNatTerm]
      by_cases h1 : l ≤ j ∧ p' ≤ j + r ∧ q' ≤ j + r
      · have hm_lt : m < j + r - l := by
          have : ¬ (j + r ≤ m + l) := fun hc ↦
            hnot ⟨hx.1, hx.2.1, hx.2.2, h1.1, h1.2.1, h1.2.2, hc⟩
          omega
        rw [ite_eq_left h1, Nat.choose_eq_zero_of_lt hm_lt, Nat.cast_zero, mul_zero, mul_zero,
          zero_mul, zero_mul]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hbij : ∑ x ∈ Box₁, t₁ x = ∑ y ∈ Box₂, t₂ y := by
    symm; refine sum_bij (fun ⟨k, r, s, a⟩ _ ↦ (r + s + a, r + (l + k - r - a), l + k - r, r))
      ?_ ?_ ?_ ?_
    · rintro ⟨k, r, s, a⟩ hy; simp only [Box₂, Box₁, mem_filter, mem_product, mem_range, M] at hy ⊢
      omega
    · rintro ⟨k₁, r₁, s₁, a₁⟩ hy₁ ⟨k₂, r₂, s₂, a₂⟩ hy₂ heq
      simp only [Box₂, mem_filter, mem_product, mem_range] at hy₁ hy₂
      simp only [Prod.mk.injEq] at heq; obtain ⟨_, _, _, rfl⟩ := heq
      obtain rfl : k₁ = k₂ := by omega
      obtain rfl : a₁ = a₂ := by omega
      obtain rfl : s₁ = s₂ := by omega
      rfl
    · rintro ⟨p', q', j, r⟩ hx; simp only [Box₁, mem_filter, mem_product, mem_range] at hx
      refine ⟨(j + r - l, r, p' + q' - j - 2 * r, j + r - q'), ?_, ?_⟩
      · simp only [Box₂, mem_filter, mem_product, mem_range, M]; omega
      · simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega, trivial⟩
    · rintro ⟨k, r, s, a⟩ hy; simp only [Box₂, mem_filter, mem_product, mem_range] at hy
      dsimp only [t₁, t₂, watsonNegNatTerm]; set j := l + k - r; set b := j - s - a
      rw [ite_eq_left (by omega : l ≤ j ∧ r + s + a ≤ j + r ∧ r + (j - a) ≤ j + r),
        show (r + s + a) + (r + (j - a)) - j = 2 * r + s by omega,
        show 2 * r + s - 2 * r = s by omega, show j + r - (r + s + a) = b by omega,
        show j + r - (r + (j - a)) = a by omega, show j + r - l = k by omega,
        show (-1 : ℚ) ^ (2 * r + s) = (-1 : ℚ) ^ s by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul],
        show r + (j - a) = r + s + b by omega,
        show (-2 * u * v) ^ s = (-1 : ℚ) ^ s * (2 : ℚ) ^ s * u ^ s * v ^ s by
          rw [show -2 * u * v = (-1 : ℚ) * 2 * u * v by ring, mul_pow, mul_pow, mul_pow],
        pow_add u (r + s) a, pow_add u r s, pow_add v (r + s) b, pow_add v r s]
      have hc1 := choose_mul_fact_cast (K := ℚ) (by omega : s ≤ j)
      have hc2 := choose_mul_fact_cast (K := ℚ) (by omega : a ≤ j - s)
      have hsf : (s ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      have haf : (a ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
      have hbf : (b ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
      field_simp [hsf, haf, hbf]; rw [← hc1, ← hc2]; ring
  have hflat₂ : ∑ y ∈ Box₂, t₂ y = ∑ k ∈ range (m + 1), ∑ r ∈ range (k + 1),
      ∑ s ∈ range (l + k - r + 1), ∑ a ∈ range (l + k - r - s + 1), t₂ (k, r, s, a) := by
    dsimp only [Box₂]; rw [sum_filter]; simp_rw [sum_product]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hkm),
      sum_eq_zero (s := Ico (k + 1) (m + 1)) fun r hr ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦
        ite_eq_right (fun hc ↦ by have := mem_Ico.mp hr; omega), add_zero]
    refine sum_congr rfl fun r hr ↦ ?_; have hrk := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ (by dsimp [M]; omega : l + k - r ≤ M)),
      sum_eq_zero (s := Ico (l + k - r + 1) (M + 1)) fun s hs ↦ sum_eq_zero fun _ _ ↦
        ite_eq_right (fun hc ↦ by have := mem_Ico.mp hs; omega), add_zero]
    refine sum_congr rfl fun s hs ↦ ?_; have hsl := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ (by dsimp [M]; omega : l + k - r - s ≤ M)),
      sum_eq_zero (s := Ico (l + k - r - s + 1) (M + 1)) fun a ha ↦
        ite_eq_right (fun hc ↦ by have := mem_Ico.mp ha; omega), add_zero]
    exact sum_congr rfl fun a ha ↦ ite_eq_left ⟨hrk, hsl, Nat.lt_succ_iff.mp (mem_range.mp ha)⟩
  rw [hflat₁, hbij, hflat₂]; dsimp only [t₂]
  have hk : ∀ k ∈ range (m + 1),
      (∑ r ∈ range (k + 1), ∑ s ∈ range (l + k - r + 1), ∑ a ∈ range (l + k - r - s + 1),
        (m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r *
          (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s *
            (((l + k - r - s).choose a : ℚ) * u ^ a * v ^ (l + k - r - s - a))))) =
      (u + v - 2 * u * v) ^ l * ((m.choose k : ℚ) * (-(u + v - u * v)) ^ k * 1 ^ (m - k)) :=
    fun k _ ↦ by
      have hr : ∀ r ∈ range (k + 1),
          (∑ s ∈ range (l + k - r + 1), ∑ a ∈ range (l + k - r - s + 1),
            (m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r *
              (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s *
                (((l + k - r - s).choose a : ℚ) * u ^ a * v ^ (l + k - r - s - a))))) =
          (m.choose k : ℚ) * (-1 : ℚ) ^ k * (u + v - 2 * u * v) ^ l *
            ((k.choose r : ℚ) * (u * v) ^ r * (u + v - 2 * u * v) ^ (k - r)) := fun r hr ↦ by
        have hrk := Nat.lt_succ_iff.mp (mem_range.mp hr)
        have hs : ∀ s ∈ range (l + k - r + 1),
            (∑ a ∈ range (l + k - r - s + 1),
              (m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r *
                (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s *
                  (((l + k - r - s).choose a : ℚ) * u ^ a * v ^ (l + k - r - s - a))))) =
            (m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r) *
              (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s * (u + v) ^ (l + k - r - s)) :=
          fun s _ ↦ by
            have hterm : ∀ a ∈ range (l + k - r - s + 1),
                (m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r *
                  (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s *
                    (((l + k - r - s).choose a : ℚ) * u ^ a * v ^ (l + k - r - s - a)))) =
                ((m.choose k : ℚ) * (-1 : ℚ) ^ k * ((k.choose r : ℚ) * (u * v) ^ r) *
                  (((l + k - r).choose s : ℚ) * (-2 * u * v) ^ s)) *
                  (((l + k - r - s).choose a : ℚ) * u ^ a * v ^ (l + k - r - s - a)) :=
              fun _ _ ↦ by ring
            rw [sum_congr rfl hterm, ← mul_sum, sum_choose_pow u v, mul_assoc]
        rw [sum_congr rfl hs, ← mul_sum, sum_choose_pow (-2 * u * v) (u + v) (l + k - r),
          show -2 * u * v + (u + v) = u + v - 2 * u * v by ring,
          show l + k - r = l + (k - r) by omega, pow_add (u + v - 2 * u * v) l (k - r)]; ring
      rw [sum_congr rfl hr, ← mul_sum, sum_choose_pow (u * v) (u + v - 2 * u * v) k,
        show u * v + (u + v - 2 * u * v) = u + v - u * v by ring, one_pow,
        show (-(u + v - u * v)) ^ k = (-1 : ℚ) ^ k * (u + v - u * v) ^ k by
          rw [← neg_one_mul, mul_pow]]; ring
  rw [sum_congr rfl hk, ← mul_sum, sum_choose_pow (-(u + v - u * v)) 1 m,
    show -(u + v - u * v) + 1 = (1 - u) * (1 - v) by ring]; ring

private lemma coeff_linearization_rat_neg_nat (m l p q : ℕ) :
    (genLaguerre ℚ (-(((m + l + 1 : ℕ) : ℚ))) p *
        genLaguerre ℚ (-(((m + l + 1 : ℕ) : ℚ))) q).coeff l =
      (∑ j ∈ range (p + q + 1), C (genLaguerreLinearizationCoeff (-(((m + l + 1 : ℕ) : ℚ))) p q j) *
        genLaguerre ℚ (-(((m + l + 1 : ℕ) : ℚ))) j).coeff l := by
  set α : ℚ := -(((m + l + 1 : ℕ) : ℚ)); set M := m + l
  let lhsC : ℕ → ℕ → ℚ := fun p' q' ↦
    (l ! : ℚ) * (-1 : ℚ) ^ l * (genLaguerre ℚ α p' * genLaguerre ℚ α q').coeff l
  let rhsC : ℕ → ℕ → ℚ := fun p' q' ↦ (l ! : ℚ) * (-1 : ℚ) ^ l *
    (∑ j ∈ range (p' + q' + 1),
      C (genLaguerreLinearizationCoeff α p' q' j) * genLaguerre ℚ α j).coeff l
  have hlf : (l ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  have hp2 : (-1 : ℚ) ^ l * (-1 : ℚ) ^ l = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hcancel : ∀ x : ℚ, (l ! : ℚ) * (-1 : ℚ) ^ l * ((-1 : ℚ) ^ l * x / (l ! : ℚ)) = x :=
    fun x ↦ by field_simp [hlf]; linear_combination x * hp2
  have hlhs_val : ∀ p' q', lhsC p' q' = ∑ i ∈ range (l + 1), feldheimNegNatTerm m l i p' q' :=
    fun p' q' ↦ by
      dsimp only [lhsC, feldheimNegNatTerm]
      rw [coeff_genLaguerre_mul, genLaguerreFeldheimCoeff_def, hcancel]
      refine sum_congr rfl fun i hi ↦ ?_; have hil := Nat.lt_succ_iff.mp (mem_range.mp hi)
      split_ifs with h
      · have hp := Ring.choose_neg (((m + l + 1 : ℕ) : ℚ) - p') (p' - i)
        rw [show -(((m + l + 1 : ℕ) : ℚ) - p') = α + p' by dsimp [α]; ring, negOnePow_smul_eq,
          show ((m + l + 1 : ℕ) : ℚ) - p' + ((p' - i : ℕ) : ℚ) - 1 = ((m + l - i : ℕ) : ℚ) by
            rw [Nat.cast_sub h.1, Nat.cast_sub (hil.trans (Nat.le_add_left l m))]; push_cast; ring,
          Ring.choose_natCast] at hp
        have hq := Ring.choose_neg (((m + l + 1 : ℕ) : ℚ) - q') (q' + i - l)
        rw [show -(((m + l + 1 : ℕ) : ℚ) - q') = α + q' by dsimp [α]; ring, negOnePow_smul_eq,
          show ((m + l + 1 : ℕ) : ℚ) - q' + ((q' + i - l : ℕ) : ℚ) - 1 = ((m + i : ℕ) : ℚ) by
            rw [Nat.cast_sub h.2]; push_cast; ring, Ring.choose_natCast] at hq
        rw [hp, hq]; ring
      · rfl
  have hrhs_val : ∀ p' q', rhsC p' q' = ∑ j ∈ range (p' + q' + 1),
      ∑ r ∈ range ((p' + q' - j) / 2 + 1), watsonNegNatTerm m l p' q' j r := fun p' q' ↦ by
    dsimp only [rhsC, watsonNegNatTerm]; rw [finsetSum_coeff, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [coeff_C_mul, genLaguerreLinearizationCoeff_def,
      ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj)), coeff_genLaguerre]
    by_cases hlj : l ≤ j
    · rw [ite_eq_left hlj, show (l ! : ℚ) * (-1 : ℚ) ^ l * ((-1 : ℚ) ^ (p' + q' - j) * (j ! : ℚ) *
          (∑ r ∈ range ((p' + q' - j) / 2 + 1), if p' ≤ j + r ∧ q' ≤ j + r then
            (2 : ℚ) ^ (p' + q' - j - 2 * r) * (ascPochhammer ℚ r).eval (α + j + 1) /
              (((p' + q' - j - 2 * r)! : ℚ) * (r ! : ℚ) *
                ((j + r - p')! : ℚ) * ((j + r - q')! : ℚ)) else 0) *
          ((-1 : ℚ) ^ l * Ring.choose (α + j) (j - l) / (l ! : ℚ))) =
          (-1 : ℚ) ^ (p' + q' - j) * (j ! : ℚ) * Ring.choose (α + j) (j - l) *
            ∑ r ∈ range ((p' + q' - j) / 2 + 1), if p' ≤ j + r ∧ q' ≤ j + r then
              (2 : ℚ) ^ (p' + q' - j - 2 * r) * (ascPochhammer ℚ r).eval (α + j + 1) /
                (((p' + q' - j - 2 * r)! : ℚ) * (r ! : ℚ) *
                  ((j + r - p')! : ℚ) * ((j + r - q')! : ℚ)) else 0 by
          set S := ∑ r ∈ range ((p' + q' - j) / 2 + 1), if p' ≤ j + r ∧ q' ≤ j + r then
            (2 : ℚ) ^ (p' + q' - j - 2 * r) * (ascPochhammer ℚ r).eval (α + j + 1) /
              (((p' + q' - j - 2 * r)! : ℚ) * (r ! : ℚ) *
                ((j + r - p')! : ℚ) * ((j + r - q')! : ℚ)) else 0
          calc (l ! : ℚ) * (-1 : ℚ) ^ l * ((-1 : ℚ) ^ (p' + q' - j) * (j ! : ℚ) * S *
                ((-1 : ℚ) ^ l * Ring.choose (α + j) (j - l) / (l ! : ℚ)))
              = (l ! : ℚ) * (-1 : ℚ) ^ l * ((-1 : ℚ) ^ l * ((-1 : ℚ) ^ (p' + q' - j) * (j ! : ℚ) *
                  Ring.choose (α + j) (j - l) * S) / (l ! : ℚ)) := by ring
            _ = _ := hcancel _, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      by_cases hpq : p' ≤ j + r ∧ q' ≤ j + r
      · rw [ite_eq_left hpq, ite_eq_left ⟨hlj, hpq⟩]; set N := j + r
        have h1 := factorial_mul_ring_choose (α + (j : ℚ) + 1) r
        rw [show α + (j : ℚ) + 1 + r - 1 = α + N by dsimp [N]; push_cast; ring] at h1
        have h2 : (ascPochhammer ℚ r).eval (α + j + 1) / (r ! : ℚ) = Ring.choose (α + N) r := by
          rw [← h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr r.factorial_ne_zero)]
        have hsm := Ring.choose_smul_choose (α + (N : ℚ)) (show r ≤ N - l by omega)
        rw [nsmul_eq_mul, show α + (N : ℚ) - r = α + j by dsimp [N]; push_cast; ring,
          show N - l - r = j - l by omega] at hsm
        have hneg := Ring.choose_neg (((m + l + 1 : ℕ) : ℚ) - N) (N - l)
        rw [show -(((m + l + 1 : ℕ) : ℚ) - N) = α + N by dsimp [α]; ring, negOnePow_smul_eq,
          show ((m + l + 1 : ℕ) : ℚ) - N + ((N - l : ℕ) : ℚ) - 1 = (m : ℚ) by
            rw [Nat.cast_sub (hlj.trans (Nat.le_add_right j r))]; dsimp only [N]; push_cast; ring,
          Ring.choose_natCast] at hneg
        have hpoch : (ascPochhammer ℚ r).eval (α + j + 1) / (r ! : ℚ) *
            Ring.choose (α + j) (j - l) =
            ((N - l).choose r : ℚ) * (-1 : ℚ) ^ (N - l) * (m.choose (N - l) : ℚ) := by
          rw [h2, ← hsm, hneg, mul_assoc]
        rw [← hpoch]; ring
      · rw [ite_eq_right hpq, ite_eq_right (fun h ↦ hpq h.2), mul_zero]
    · rw [ite_eq_right hlj, mul_zero, mul_zero, eq_comm]
      exact sum_eq_zero fun _ _ ↦ ite_eq_right (fun h ↦ hlj h.1)
  have hgen_eq : ∀ u v : ℚ, (∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
      lhsC p' q' * u ^ p' * v ^ q') = ∑ p' ∈ range (M + 1), ∑ q' ∈ range (M + 1),
      rhsC p' q' * u ^ p' * v ^ q' := fun u v ↦ by
    simp_rw [hlhs_val, hrhs_val]
    exact (feldheim_neg_nat_gf m l u v).trans (watson_neg_nat_gf m l u v).symm
  have hcoeff_eq : lhsC p q = rhsC p q := by
    by_cases hpM : p ≤ M ∧ q ≤ M
    · exact eq_of_bivar_poly_rat hgen_eq hpM.1 hpM.2
    · have hl0 : lhsC p q = 0 := by
        rw [hlhs_val]; refine sum_eq_zero fun i hi ↦ ?_
        have := mem_range.mp hi; dsimp only [feldheimNegNatTerm]; split_ifs with h
        · rcases (by omega : M < p ∨ M < q) with hp' | hq'
          · rw [Nat.choose_eq_zero_of_lt (by omega : m + l - i < p - i), Nat.cast_zero]; ring
          · rw [Nat.choose_eq_zero_of_lt (by omega : m + i < q + i - l), Nat.cast_zero]; ring
        · rfl
      have hr0 : rhsC p q = 0 := by
        rw [hrhs_val]; refine sum_eq_zero fun j _ ↦ sum_eq_zero fun r _ ↦ ?_
        dsimp only [watsonNegNatTerm]; split_ifs with h
        · rw [Nat.choose_eq_zero_of_lt (by omega : m < j + r - l), Nat.cast_zero, mul_zero,
            mul_zero]
        · rfl
      rw [hl0, hr0]
  exact mul_left_cancel₀ (mul_ne_zero hlf (pow_ne_zero _ (by norm_num))) hcoeff_eq

private noncomputable def genLaguerreCoeffPoly (n i : ℕ) : ℚ[X] :=
  if i ≤ n then C ((-1 : ℚ) ^ i / ((i ! : ℚ) * ((n - i)! : ℚ))) *
    (ascPochhammer ℚ (n - i)).comp (X + C ((i : ℚ) + 1)) else 0

private lemma eval_map_genLaguerreCoeffPoly {K : Type*} [Field K] [CharZero K] (α : K) (n i : ℕ) :
    ((genLaguerreCoeffPoly n i).map (algebraMap ℚ K)).eval α = (genLaguerre K α n).coeff i := by
  dsimp only [genLaguerreCoeffPoly]; rw [coeff_genLaguerre]; split_ifs with hi
  · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, eval_C, map_div₀, map_pow, map_neg, map_one, map_mul, map_natCast,
      map_natCast, map_add, map_natCast, map_one]
    have hmc := factorial_mul_ring_choose (α + (i : K) + 1) (n - i)
    rw [show α + (i : K) + 1 + ((n - i : ℕ) : K) - 1 = α + n by rw [Nat.cast_sub hi]; ring] at hmc
    rw [← add_assoc, ← hmc]
    have hnif : ((n - i)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
    have hif : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    field_simp [hif, hnif]
  · simp

private noncomputable def genLaguerreLinCoeffPoly (p q j : ℕ) : ℚ[X] :=
  if j ≤ p + q then C ((-1 : ℚ) ^ (p + q - j) * (j ! : ℚ)) *
    ∑ r ∈ range ((p + q - j) / 2 + 1), if p ≤ j + r ∧ q ≤ j + r then
      C ((2 : ℚ) ^ (p + q - j - 2 * r) /
        (((p + q - j - 2 * r)! : ℚ) * (r ! : ℚ) * ((j + r - p)! : ℚ) * ((j + r - q)! : ℚ))) *
        (ascPochhammer ℚ r).comp (X + C ((j : ℚ) + 1)) else 0 else 0

private lemma eval_map_genLaguerreLinCoeffPoly {K : Type*} [Field K] [CharZero K]
    (α : K) (p q j : ℕ) : ((genLaguerreLinCoeffPoly p q j).map (algebraMap ℚ K)).eval α =
      genLaguerreLinearizationCoeff α p q j := by
  dsimp only [genLaguerreLinCoeffPoly]; rw [genLaguerreLinearizationCoeff_def]; split_ifs with hj
  · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum, eval_mul, eval_C,
      eval_finsetSum, map_mul, map_pow, map_neg, map_one, map_natCast]
    congr 1; refine sum_congr rfl fun r _ ↦ ?_; split_ifs with h
    · rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp, ascPochhammer_map,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_mul, eval_C, eval_comp,
        eval_add, eval_X, eval_C, map_div₀, map_pow, map_ofNat, map_mul, map_mul, map_mul,
        map_natCast, map_natCast, map_natCast, map_natCast, map_add, map_natCast, map_one,
        ← add_assoc]; ring
    · simp
  · simp

private noncomputable def genLaguerreLinDiffPoly (p q l : ℕ) : ℚ[X] :=
  (∑ ij ∈ antidiagonal l, genLaguerreCoeffPoly p ij.1 * genLaguerreCoeffPoly q ij.2) -
    ∑ j ∈ range (p + q + 1), genLaguerreLinCoeffPoly p q j * genLaguerreCoeffPoly j l

private lemma eval_map_genLaguerreLinDiffPoly {K : Type*} [Field K] [CharZero K]
    (α : K) (p q l : ℕ) : ((genLaguerreLinDiffPoly p q l).map (algebraMap ℚ K)).eval α =
      (genLaguerre K α p * genLaguerre K α q).coeff l -
        (∑ j ∈ range (p + q + 1),
          C (genLaguerreLinearizationCoeff α p q j) * genLaguerre K α j).coeff l := by
  dsimp only [genLaguerreLinDiffPoly]
  rw [Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_sum, eval_sub, eval_finsetSum,
    eval_finsetSum, coeff_mul, finsetSum_coeff]
  congr 1
  · exact sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.map_mul, eval_mul, eval_map_genLaguerreCoeffPoly,
        eval_map_genLaguerreCoeffPoly]
  · exact sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.map_mul, eval_mul, eval_map_genLaguerreLinCoeffPoly,
        eval_map_genLaguerreCoeffPoly, coeff_C_mul]

/-- **Sánchez-Ruiz–Watson product linearization** (`Finset.range (p + q + 1)` form):
`L_p^{(α)}(X) * L_q^{(α)}(X) = ∑ j ∈ range (p + q + 1), c_{p,q,j}(α) * L_j^{(α)}(X)`. -/
theorem genLaguerre_mul_eq_sum_range_linearization {K : Type*} [Field K] [CharZero K]
    (α : K) (p q : ℕ) : genLaguerre K α p * genLaguerre K α q =
      ∑ j ∈ Finset.range (p + q + 1), C (genLaguerreLinearizationCoeff α p q j) *
        genLaguerre K α j := by
  ext l
  have hQ_zero : genLaguerreLinDiffPoly p q l = 0 := eq_zero_of_infinite_isRoot _ <|
    (Set.infinite_range_of_injective (f := fun m : ℕ ↦ -(((m + l + 1 : ℕ) : ℚ)))
      fun m₁ m₂ hm ↦ Nat.add_right_cancel (Nat.add_right_cancel
        (Nat.cast_injective (neg_inj.mp hm)))).mono <| by
      rintro _ ⟨m, rfl⟩; rw [Set.mem_ofPred_eq, IsRoot.def]
      have hq := eval_map_genLaguerreLinDiffPoly (-(((m + l + 1 : ℕ) : ℚ))) p q l
      rw [Algebra.algebraMap_self, Polynomial.map_id] at hq
      rw [hq, coeff_linearization_rat_neg_nat m l p q, sub_self]
  have hK := eval_map_genLaguerreLinDiffPoly α p q l
  rw [hQ_zero, Polynomial.map_zero, eval_zero] at hK; exact sub_eq_zero.mp hK.symm

/-- **Sánchez-Ruiz–Watson product linearization** (`Finset.Icc` support form):
`L_p^{(α)}(X) * L_q^{(α)}(X) =
  ∑ j ∈ Icc (max p q - min p q) (p + q), c_{p,q,j}(α) * L_j^{(α)}(X)`. -/
theorem genLaguerre_mul_eq_sum_linearization {K : Type*} [Field K] [CharZero K] (α : K) (p q : ℕ) :
    genLaguerre K α p * genLaguerre K α q = ∑ j ∈ Finset.Icc (max p q - min p q) (p + q),
      C (genLaguerreLinearizationCoeff α p q j) * genLaguerre K α j := by
  rw [genLaguerre_mul_eq_sum_range_linearization α p q]; symm
  refine sum_subset (fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2))
    fun j hj hnot ↦ ?_
  have := mem_range.mp hj
  rw [genLaguerreLinearizationCoeff_eq_zero_of_lt_dist α (by rw [mem_Icc] at hnot; omega),
    map_zero, zero_mul]

/-- Concrete degree-`1` linearization benchmark:
`(L_1^{(0)}(X)) ^ 2 = L_0^{(0)}(X) - 2 * L_1^{(0)}(X) + 2 * L_2^{(0)}(X)`. -/
theorem genLaguerre_one_zero_sq {K : Type*} [Field K] [CharZero K] :
    genLaguerre K 0 1 ^ 2 =
      genLaguerre K 0 0 - C 2 * genLaguerre K 0 1 + C 2 * genLaguerre K 0 2 := by
  rw [sq, genLaguerre_mul_eq_sum_range_linearization 0 1 1]
  have hc0 : genLaguerreLinearizationCoeff (0 : K) 1 1 0 = 1 := by simp
  have hc1 : genLaguerreLinearizationCoeff (0 : K) 1 1 1 = -2 := by
    rw [genLaguerreLinearizationCoeff_def]; norm_num
  have hc2 : genLaguerreLinearizationCoeff (0 : K) 1 1 2 = 2 := by
    rw [genLaguerreLinearizationCoeff_def]; norm_num
  rw [show (1 + 1 + 1 : ℕ) = 3 from rfl, sum_range_succ, sum_range_succ, sum_range_one,
    hc0, hc1, hc2, map_one, one_mul, map_neg, map_ofNat]; ring

end Polynomial
