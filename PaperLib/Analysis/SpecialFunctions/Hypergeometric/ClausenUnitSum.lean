module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedSummation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Clausen-Type `₃F₂(a, b, c; b + 1, c + 1; 1)` Unit-Argument Summation Identities

This module develops the closed-form summation theory of the Clausen-type generalized
hypergeometric series `₃F₂(a, b, c; b + 1, c + 1; 1)` together with its `(n + 1)`-weighted and
`(n + 1)⁻¹`-weighted variants, over both `ℂ` and `ℝ`:

1. **Algebraic coefficient formulas and contiguous splitting**:
   - explicit rising-Pochhammer quotient `Hypergeometric.generalizedCoeff_clausen_one_eq` and
     reduced form `Hypergeometric.generalizedCoeff_clausen_one_eq_mul_div`;
   - partial-fraction contiguous decomposition into two unit-argument `₂F₁` series
     `Hypergeometric.generalizedCoeff_clausen_one_eq_contiguous_split`;
   - index-shift recurrences `Hypergeometric.generalizedCoeff_clausen_one_succ`,
     `Hypergeometric.succ_mul_generalizedCoeff_clausen_one_succ`, and
     `Hypergeometric.generalizedCoeff_clausen_one_div_succ`.
2. **Complex unit-argument summation and weighted series**:
   - absolute and unconditional summability
     `Hypergeometric.summable_norm_generalizedCoeff_clausen_one`,
     `Hypergeometric.summable_generalizedCoeff_clausen_one`, and closed-form Gamma evaluation
     `Hypergeometric.hasSum_generalized_clausen_one`, `Hypergeometric.generalized_clausen_one` for
     `a.re < 2`;
   - `(n + 1)`-weighted summability and closed-form evaluation
     `Hypergeometric.summable_norm_succ_mul_generalizedCoeff_clausen_one`,
     `Hypergeometric.summable_succ_mul_generalizedCoeff_clausen_one`,
     `Hypergeometric.hasSum_succ_mul_generalizedCoeff_clausen_one` for `a.re < 1`;
   - `(n + 1)⁻¹`-weighted summability and closed-form evaluation
     `Hypergeometric.summable_norm_generalizedCoeff_clausen_one_div_succ`,
     `Hypergeometric.summable_generalizedCoeff_clausen_one_div_succ`,
     `Hypergeometric.hasSum_generalizedCoeff_clausen_one_div_succ` for `a.re < 3`.
3. **Real-parameter specializations**:
   - real `summable_real_*` and `hasSum_real_*` specializations in terms of `Real.Gamma` and
     `(ascPochhammer ℝ n).eval`.
4. **Special evaluations and boundary divergence**:
   - terminating evaluation `Hypergeometric.generalized_clausen_one_neg_one` and
     non-terminating `π - 2` evaluation
     `Hypergeometric.hasSum_generalized_clausen_one_half_half_one`;
   - boundary divergence at the convergence abscissas
     `Hypergeometric.not_summable_generalizedCoeff_clausen_one_two` (`a = 2`),
     `Hypergeometric.not_summable_succ_mul_generalizedCoeff_clausen_one` (`a = 1`), and
     `Hypergeometric.not_summable_generalizedCoeff_clausen_one_div_succ` (`a = 3`).

## Main declarations

* `Hypergeometric.generalizedCoeff_clausen_one_eq`,
  `Hypergeometric.generalizedCoeff_clausen_one_eq_mul_div`,
  `Hypergeometric.generalizedCoeff_clausen_one_eq_contiguous_split`,
  `Hypergeometric.generalizedCoeff_clausen_one_succ`,
  `Hypergeometric.succ_mul_generalizedCoeff_clausen_one_succ`,
  `Hypergeometric.generalizedCoeff_clausen_one_div_succ`.
* `Hypergeometric.summable_norm_generalizedCoeff_clausen_one`,
  `Hypergeometric.summable_generalizedCoeff_clausen_one`,
  `Hypergeometric.hasSum_generalized_clausen_one`,
  `Hypergeometric.generalized_clausen_one`,
  `Hypergeometric.summable_norm_succ_mul_generalizedCoeff_clausen_one`,
  `Hypergeometric.summable_succ_mul_generalizedCoeff_clausen_one`,
  `Hypergeometric.hasSum_succ_mul_generalizedCoeff_clausen_one`,
  `Hypergeometric.summable_norm_generalizedCoeff_clausen_one_div_succ`,
  `Hypergeometric.summable_generalizedCoeff_clausen_one_div_succ`,
  `Hypergeometric.hasSum_generalizedCoeff_clausen_one_div_succ`.
* `Hypergeometric.summable_real_clausen_one`, `Hypergeometric.hasSum_real_clausen_one`,
  `Hypergeometric.summable_real_succ_mul_clausen_one`,
  `Hypergeometric.hasSum_real_succ_mul_clausen_one`,
  `Hypergeometric.summable_real_clausen_one_div_succ`,
  `Hypergeometric.hasSum_real_clausen_one_div_succ`.
* `Hypergeometric.generalized_clausen_one_neg_one`,
  `Hypergeometric.hasSum_generalized_clausen_one_half_half_one`,
  `Hypergeometric.not_summable_generalizedCoeff_clausen_one_two`,
  `Hypergeometric.not_summable_succ_mul_generalizedCoeff_clausen_one`,
  `Hypergeometric.not_summable_generalizedCoeff_clausen_one_div_succ`.

## References

* Koneri Chandrasekran, Devasir John Prabhakaran, *Geometric properties of Clausen's
  Hypergeometric Function $_3F_2(a,b,c;d,e;z)$*, arXiv:1912.11821 (2019) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Filter Finset Polynomial
open scoped Nat

/-! ### 1. Algebraic Coefficient Identities and Contiguous Splitting -/

section CoefficientIdentities

private lemma ascPochhammer_eval_ne_zero_of_add {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (n : ℕ) :
    (ascPochhammer ℂ n).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  exact hw k (by linear_combination hk)

private lemma add_one_add_nat_ne_zero {w : ℂ} (hw : ∀ k : ℕ, w + k ≠ 0) (k : ℕ) :
    (w + 1) + k ≠ 0 := by
  simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hw (k + 1)

private lemma sub_one_add_nat_ne_zero {w : ℂ} (hw1 : w ≠ 1) (hw : ∀ k : ℕ, w + k ≠ 0) (k : ℕ) :
    (w - 1) + k ≠ 0 := by
  cases k with
  | zero => simpa [sub_eq_zero] using hw1
  | succ k =>
    simpa [Nat.cast_succ, show (w - 1 : ℂ) + (k + 1) = w + k by ring] using hw k

private lemma nonResonantLower_clausen {b c : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) : NonResonantLower ![b + 1, c + 1] := by
  rw [nonResonantLower_iff]
  intro j m
  fin_cases j
  · exact add_one_add_nat_ne_zero hb m
  · exact add_one_add_nat_ne_zero hc m

/-- Explicit rising-Pochhammer quotient expansion of
`generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`. -/
theorem generalizedCoeff_clausen_one_eq (a b c : ℂ) (n : ℕ) :
    generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n =
      ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        (ascPochhammer ℂ n).eval c) /
        ((ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (c + 1) * (n ! : ℂ)) := by
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  ring

/-- Simplified coefficient formula for `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n` when
neither `b` nor `c` is a nonpositive integer. -/
theorem generalizedCoeff_clausen_one_eq_mul_div (a : ℂ) {b c : ℂ}
    (hb : ∀ k : ℕ, b + k ≠ 0) (hc : ∀ k : ℕ, c + k ≠ 0) (n : ℕ) :
    generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n =
      (b * c * (ascPochhammer ℂ n).eval a) / ((b + n) * (c + n) * (n ! : ℂ)) := by
  have hbn : b + (n : ℂ) ≠ 0 := hb n
  have hcn : c + (n : ℂ) ≠ 0 := hc n
  have hpb1 : (ascPochhammer ℂ n).eval (b + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add (add_one_add_nat_ne_zero hb) n
  have hpc1 : (ascPochhammer ℂ n).eval (c + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add (add_one_add_nat_ne_zero hc) n
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden1 : (ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (c + 1) *
      (n ! : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpb1 hpc1) hnf
  have hden2 : (b + (n : ℂ)) * (c + (n : ℂ)) * (n ! : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbn hcn) hnf
  have hsb : b * (ascPochhammer ℂ n).eval (b + 1) = (ascPochhammer ℂ n).eval b * (b + n) :=
    ascPochhammer_eval_succ n b
  have hsc : c * (ascPochhammer ℂ n).eval (c + 1) = (ascPochhammer ℂ n).eval c * (c + n) :=
    ascPochhammer_eval_succ n c
  rw [generalizedCoeff_clausen_one_eq, div_eq_div_iff hden1 hden2]
  linear_combination
    -(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval c * (c + n) * (n ! : ℂ) * hsb -
      (ascPochhammer ℂ n).eval a * b * (ascPochhammer ℂ n).eval (b + 1) * (n ! : ℂ) * hsc

/-- Partial-fraction contiguous decomposition of `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`
into two unit-argument `₂F₁(a - 1, ·; · + 1; 1)` coefficient sequences. -/
theorem generalizedCoeff_clausen_one_eq_contiguous_split {a b c : ℂ} (ha1 : a ≠ 1)
    (hb : ∀ k : ℕ, b + k ≠ 0) (hc : ∀ k : ℕ, c + k ≠ 0) (hbc : b ≠ c) (n : ℕ) :
    generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n =
      (c * (a - 1 - b) / ((c - b) * (a - 1))) *
        ordinaryHypergeometricCoefficient (a - 1) b (b + 1) n -
      (b * (a - 1 - c) / ((c - b) * (a - 1))) *
        ordinaryHypergeometricCoefficient (a - 1) c (c + 1) n := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hcb' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hbn : b + (n : ℂ) ≠ 0 := hb n
  have hcn : c + (n : ℂ) ≠ 0 := hc n
  have hpb1 : (ascPochhammer ℂ n).eval (b + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add (add_one_add_nat_ne_zero hb) n
  have hpc1 : (ascPochhammer ℂ n).eval (c + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add (add_one_add_nat_ne_zero hc) n
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hden0 : (b + (n : ℂ)) * (c + (n : ℂ)) * (n ! : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbn hcn) hnf
  have hden1 : (c - b) * (a - 1) * ((ascPochhammer ℂ n).eval (b + 1) * (n ! : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcb' ha1') (mul_ne_zero hpb1 hnf)
  have hden2 : (c - b) * (a - 1) * ((ascPochhammer ℂ n).eval (c + 1) * (n ! : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcb' ha1') (mul_ne_zero hpc1 hnf)
  have hsb : b * (ascPochhammer ℂ n).eval (b + 1) = (ascPochhammer ℂ n).eval b * (b + n) :=
    ascPochhammer_eval_succ n b
  have hsc : c * (ascPochhammer ℂ n).eval (c + 1) = (ascPochhammer ℂ n).eval c * (c + n) :=
    ascPochhammer_eval_succ n c
  have hsa : (a - 1) * (ascPochhammer ℂ n).eval a =
      (ascPochhammer ℂ n).eval (a - 1) * (a - 1 + n) := by
    simpa [sub_add_cancel] using ascPochhammer_eval_succ n (a - 1)
  have ho (k y : ℂ) : (k * (a - 1 - y) / ((c - b) * (a - 1))) *
      ordinaryHypergeometricCoefficient (a - 1) y (y + 1) n =
      (k * (a - 1 - y) * (ascPochhammer ℂ n).eval (a - 1) * (ascPochhammer ℂ n).eval y) /
        ((c - b) * (a - 1) * ((ascPochhammer ℂ n).eval (y + 1) * (n ! : ℂ))) := by
    rw [ordinaryHypergeometricCoefficient]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [generalizedCoeff_clausen_one_eq_mul_div a hb hc n, ho c b, ho b c,
    div_sub_div _ _ hden1 hden2, div_eq_div_iff hden0 (mul_ne_zero hden1 hden2)]
  linear_combination
    b * c * (c - b) ^ 2 * (a - 1) * (n ! : ℂ) ^ 2 *
        (ascPochhammer ℂ n).eval (b + 1) * (ascPochhammer ℂ n).eval (c + 1) * hsa +
      c * (a - 1 - b) * (c - b) * (a - 1) * (ascPochhammer ℂ n).eval (a - 1) *
        (c + n) * (n ! : ℂ) ^ 2 * (ascPochhammer ℂ n).eval (c + 1) * hsb -
      b * (a - 1 - c) * (c - b) * (a - 1) * (ascPochhammer ℂ n).eval (a - 1) *
        (b + n) * (n ! : ℂ) ^ 2 * (ascPochhammer ℂ n).eval (b + 1) * hsc

/-- Index-shift recurrence expressing the `(m + 1)`-th Clausen-type coefficient in terms of the
`m`-th coefficient with shifted parameters `(a + 1, b + 1, c + 1)`. -/
theorem generalizedCoeff_clausen_one_succ (a b c : ℂ) (m : ℕ) :
    generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 (m + 1) =
      (a * b * c / ((b + 1) * (c + 1) * ((m : ℂ) + 1))) *
        generalizedCoeff ![a + 1, b + 1, c + 1] ![b + 2, c + 2] 1 m := by
  have hb2 : b + 2 = (b + 1) + 1 := by ring
  have hc2 : c + 2 = (c + 1) + 1 := by ring
  rw [hb2, hc2, generalizedCoeff_clausen_one_eq, generalizedCoeff_clausen_one_eq,
    TauCeti.ascPochhammer_succ_eval_left m a, TauCeti.ascPochhammer_succ_eval_left m b,
    TauCeti.ascPochhammer_succ_eval_left m c, TauCeti.ascPochhammer_succ_eval_left m (b + 1),
    TauCeti.ascPochhammer_succ_eval_left m (c + 1), Nat.factorial_succ, div_mul_div_comm]
  push_cast
  congr 1 <;> ring

/-- Weighted index-shift identity for `((m : ℂ) + 1) * c_{m + 1}`. -/
theorem succ_mul_generalizedCoeff_clausen_one_succ (a b c : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 (m + 1) =
      (a * b * c / ((b + 1) * (c + 1))) *
        generalizedCoeff ![a + 1, b + 1, c + 1] ![b + 2, c + 2] 1 m := by
  have hm : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [generalizedCoeff_clausen_one_succ, ← mul_assoc]
  congr 1
  rw [mul_div_assoc', mul_comm ((m : ℂ) + 1), mul_div_mul_right _ _ hm]

/-- Inverse index-shift identity expressing `c_n / (n + 1)` as a scalar multiple of the
`(n + 1)`-th coefficient with parameters `(a - 1, b - 1, c - 1)`, assuming `a ≠ 1`,
`b, c ∉ {0, 1}`. -/
theorem generalizedCoeff_clausen_one_div_succ {a b c : ℂ} (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) (hb1 : b ≠ 1) (hc1 : c ≠ 1) (n : ℕ) :
    generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1) =
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        generalizedCoeff ![a - 1, b - 1, c - 1] ![b, c] 1 (n + 1) := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hshift := generalizedCoeff_clausen_one_succ (a - 1) (b - 1) (c - 1) n
  have ha_id : (![a - 1 + 1, b - 1 + 1, c - 1 + 1] : Fin 3 → ℂ) = ![a, b, c] := by
    funext i; fin_cases i <;> simp [sub_add_cancel]
  have hb_id : (![b - 1 + 1, c - 1 + 1] : Fin 2 → ℂ) = ![b, c] := by
    funext j; fin_cases j <;> simp [sub_add_cancel]
  have hb2_id : (![b - 1 + 2, c - 1 + 2] : Fin 2 → ℂ) = ![b + 1, c + 1] := by
    funext j; fin_cases j <;> simp [show ∀ z : ℂ, z - 1 + 2 = z + 1 from fun z ↦ by ring]
  rw [ha_id, hb_id, hb2_id, sub_add_cancel, sub_add_cancel] at hshift
  rw [hshift, ← mul_assoc]
  have hcoeff : (b * c / ((a - 1) * (b - 1) * (c - 1))) *
      ((a - 1) * (b - 1) * (c - 1) / (b * c * ((n : ℂ) + 1))) = ((n : ℂ) + 1)⁻¹ := by
    rw [div_mul_div_comm, ← one_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1' hb1') hc1')
        (mul_ne_zero (mul_ne_zero hb0 hc0) hn1)) hn1]
    ring
  rw [hcoeff, div_eq_inv_mul]

end CoefficientIdentities

/-! ### 2. Complex Unit-Argument Summation and Weighted Series -/

section ComplexSummation

private lemma balanceExcess_clausen (a b c : ℂ) :
    balanceExcess ![a, b, c] ![b + 1, c + 1] = 2 - a := by
  rw [balanceExcess_def, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

private lemma balanceExcess_clausen_re_pos {a b c : ℂ} (ha_re : a.re < 2) :
    0 < (balanceExcess ![a, b, c] ![b + 1, c + 1]).re := by
  rw [balanceExcess_clausen]
  simp only [Complex.sub_re, Complex.re_ofNat]
  linarith

/-- Absolute summability of `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1` for `a.re < 2`. -/
theorem summable_norm_generalizedCoeff_clausen_one {a b c : ℂ} (ha_re : a.re < 2)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ ‖generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖) :=
  summable_norm_generalizedCoeff_one_of_re_pos ![a, b, c] (nonResonantLower_clausen hb hc)
    (balanceExcess_clausen_re_pos ha_re)

/-- Unconditional summability of `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1` for
`a.re < 2`. -/
theorem summable_generalizedCoeff_clausen_one {a b c : ℂ} (ha_re : a.re < 2)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1) :=
  (summable_norm_generalizedCoeff_clausen_one ha_re hb hc).of_norm

private lemma clausen_gamma_branch_simplify (a w : ℂ) (ha1 : a ≠ 1) (hw0 : w ≠ 0) :
    ((a - 1 - w) / (a - 1)) * (Complex.Gamma (w + 1) * Complex.Gamma (2 - a) /
        (Complex.Gamma (2 - a + w) * Complex.Gamma 1)) =
      w * Complex.Gamma (1 - a) * (Complex.Gamma w / Complex.Gamma (1 - a + w)) := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hGw : Complex.Gamma (w + 1) = w * Complex.Gamma w := Complex.Gamma_add_one w hw0
  have hG1a : Complex.Gamma (2 - a) = (1 - a) * Complex.Gamma (1 - a) := by
    rw [show (2 : ℂ) - a = (1 - a) + 1 by ring, Complex.Gamma_add_one (1 - a) h1a]
  rw [Complex.Gamma_one, mul_one, hGw, hG1a]
  by_cases hab : 1 - a + w = 0
  · have hwa : a - 1 - w = 0 := by linear_combination -hab
    simp [hwa, hab, Complex.Gamma_zero]
  · have hGab : Complex.Gamma (2 - a + w) = (1 - a + w) * Complex.Gamma (1 - a + w) := by
      rw [show (2 : ℂ) - a + w = (1 - a + w) + 1 by ring, Complex.Gamma_add_one (1 - a + w) hab]
    rw [hGab]
    have hcoeff : ((a - 1 - w) / (a - 1)) *
        (w * Complex.Gamma w * ((1 - a) * Complex.Gamma (1 - a))) =
        (1 - a + w) * (w * Complex.Gamma (1 - a) * Complex.Gamma w) := by
      rw [div_mul_eq_mul_div, div_eq_iff ha1']
      ring
    rw [mul_div_assoc', hcoeff, mul_div_mul_left _ _ hab, mul_div_assoc']

/-- **Clausen-type unit-argument `₃F₂(a, b, c; b + 1, c + 1; 1)` summation identity**: for
`a.re < 2`, `a ≠ 1`, `b ≠ c`, and nonpositive-integer-avoiding `b, c`,
`HasSum (generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1)`
`((b * c / (c - b)) * Γ(1 - a) * (Γ(b) / Γ(1 - a + b) - Γ(c) / Γ(1 - a + c)))`. -/
theorem hasSum_generalized_clausen_one {a b c : ℂ} (ha_re : a.re < 2) (ha1 : a ≠ 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    HasSum (generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1)
      ((b * c / (c - b)) * Complex.Gamma (1 - a) *
        (Complex.Gamma b / Complex.Gamma (1 - a + b) -
          Complex.Gamma c / Complex.Gamma (1 - a + c))) := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hb1 : ∀ n : ℕ, (b + 1) + n ≠ 0 := add_one_add_nat_ne_zero hb
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := add_one_add_nat_ne_zero hc
  have h2a_re : 0 < (2 - a).re := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  have hb_sum := (Complex.hasSum_ordinaryHypergeometricCoefficient (a := a - 1) (b := b) hb1
    (by simpa [show (b + 1) - (a - 1) - b = 2 - a by ring] using h2a_re)).mul_left
    (c * (a - 1 - b) / ((c - b) * (a - 1)))
  have hc_sum := (Complex.hasSum_ordinaryHypergeometricCoefficient (a := a - 1) (b := c) hc1
    (by simpa [show (c + 1) - (a - 1) - c = 2 - a by ring] using h2a_re)).mul_left
    (b * (a - 1 - c) / ((c - b) * (a - 1)))
  have hsum := (hb_sum.sub hc_sum).congr_fun fun n ↦
    generalizedCoeff_clausen_one_eq_contiguous_split ha1 hb hc hbc n
  have htgt :
      (c * (a - 1 - b) / ((c - b) * (a - 1))) *
          (Complex.Gamma (b + 1) * Complex.Gamma (b + 1 - (a - 1) - b) /
            (Complex.Gamma (b + 1 - (a - 1)) * Complex.Gamma (b + 1 - b))) -
        (b * (a - 1 - c) / ((c - b) * (a - 1))) *
          (Complex.Gamma (c + 1) * Complex.Gamma (c + 1 - (a - 1) - c) /
            (Complex.Gamma (c + 1 - (a - 1)) * Complex.Gamma (c + 1 - c))) =
      (b * c / (c - b)) * Complex.Gamma (1 - a) *
        (Complex.Gamma b / Complex.Gamma (1 - a + b) -
          Complex.Gamma c / Complex.Gamma (1 - a + c)) := by
    have hsimp_b := clausen_gamma_branch_simplify a b ha1 hb0
    have hsimp_c := clausen_gamma_branch_simplify a c ha1 hc0
    have hsplit (k y : ℂ) : k * (a - 1 - y) / ((c - b) * (a - 1)) =
        (k / (c - b)) * ((a - 1 - y) / (a - 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [show (b + 1) - (a - 1) - b = 2 - a by ring,
      show (b + 1) - (a - 1) = 2 - a + b by ring, show (b + 1) - b = 1 by ring,
      show (c + 1) - (a - 1) - c = 2 - a by ring,
      show (c + 1) - (a - 1) = 2 - a + c by ring, show (c + 1) - c = 1 by ring,
      hsplit c b, hsplit b c, mul_assoc (c / (c - b)), hsimp_b, mul_assoc (b / (c - b)), hsimp_c]
    ring
  rwa [htgt] at hsum

/-- Closed-form evaluation of `Hypergeometric.generalized ![a, b, c] ![b + 1, c + 1] 1`. -/
theorem generalized_clausen_one {a b c : ℂ} (ha_re : a.re < 2) (ha1 : a ≠ 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    generalized ![a, b, c] ![b + 1, c + 1] 1 =
      (b * c / (c - b)) * Complex.Gamma (1 - a) *
        (Complex.Gamma b / Complex.Gamma (1 - a + b) -
          Complex.Gamma c / Complex.Gamma (1 - a + c)) :=
  (hasSum_generalized_one ![a, b, c] (nonResonantLower_clausen hb hc)
    (balanceExcess_clausen_re_pos ha_re)).unique
    (hasSum_generalized_clausen_one ha_re ha1 hb hc hbc)

/-- Absolute summability of `((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`
for `a.re < 1`. -/
theorem summable_norm_succ_mul_generalizedCoeff_clausen_one {a b c : ℂ} (ha_re : a.re < 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦
      ‖((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖) := by
  have hs0 : Summable (fun n : ℕ ↦ ‖generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖) :=
    summable_norm_generalizedCoeff_clausen_one (by linarith) hb hc
  have hs_shift :
      Summable (fun n : ℕ ↦ ‖(n : ℂ) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖) := by
    rw [← summable_nat_add_iff 1]
    have hs1 := (summable_norm_generalizedCoeff_clausen_one (a := a + 1) (b := b + 1) (c := c + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
      (add_one_add_nat_ne_zero hb) (add_one_add_nat_ne_zero hc)).mul_left
      ‖a * b * c / ((b + 1) * (c + 1))‖
    refine hs1.congr fun m ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, succ_mul_generalizedCoeff_clausen_one_succ, norm_mul,
      show (b + 1 : ℂ) + 1 = b + 2 by ring, show (c + 1 : ℂ) + 1 = c + 2 by ring]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs_shift.add hs0)
  rw [add_mul, one_mul]
  exact norm_add_le _ _

/-- Unconditional summability of `((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n`
for `a.re < 1`. -/
theorem summable_succ_mul_generalizedCoeff_clausen_one {a b c : ℂ} (ha_re : a.re < 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ ((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n) :=
  (summable_norm_succ_mul_generalizedCoeff_clausen_one ha_re hb hc).of_norm

/-- **`(n + 1)`-weighted Clausen-type unit-argument `₃F₂` summation identity**: for `a.re < 1`,
`b ≠ c`, and nonpositive-integer-avoiding `b, c`,
`HasSum (fun n ↦ (n + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n)`
`((b * c / (c - b)) * Γ(1 - a) *`
`((1 - b) * Γ(b) / Γ(1 - a + b) - (1 - c) * Γ(c) / Γ(1 - a + c)))`. -/
theorem hasSum_succ_mul_generalizedCoeff_clausen_one {a b c : ℂ} (ha_re : a.re < 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n)
      ((b * c / (c - b)) * Complex.Gamma (1 - a) *
        ((1 - b) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
          (1 - c) * Complex.Gamma c / Complex.Gamma (1 - a + c))) := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hGb_ne : Complex.Gamma b ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hb k (by linear_combination hk)
  have hGc_ne : Complex.Gamma c ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hc k (by linear_combination hk)
  have hGb1 : Complex.Gamma (1 + b) = b * Complex.Gamma b := by
    rw [add_comm, Complex.Gamma_add_one b hb0]
  have hGc1 : Complex.Gamma (1 + c) = c * Complex.Gamma c := by
    rw [add_comm, Complex.Gamma_add_one c hc0]
  by_cases ha0 : a = 0
  · subst ha0
    have hs1 : HasSum (fun n : ℕ ↦
        ((n : ℂ) + 1) * generalizedCoeff ![0, b, c] ![b + 1, c + 1] 1 n) 1 := by
      have hsingle := hasSum_single (0 : ℕ) (f := fun n : ℕ ↦
        ((n : ℂ) + 1) * generalizedCoeff ![0, b, c] ![b + 1, c + 1] 1 n) (fun n hn ↦ by
          have hpos : 0 < n := Nat.pos_of_ne_zero hn
          rw [generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 0) (m := 0) ![b + 1, c + 1] 1
            (by simp) hpos, mul_zero])
      simpa using hsingle
    have htgt :
        (b * c / (c - b)) * Complex.Gamma (1 - 0) *
          ((1 - b) * Complex.Gamma b / Complex.Gamma (1 - 0 + b) -
            (1 - c) * Complex.Gamma c / Complex.Gamma (1 - 0 + c)) = 1 := by
      rw [sub_zero, Complex.Gamma_one, mul_one, hGb1, hGc1,
        mul_div_mul_right _ _ hGb_ne, mul_div_mul_right _ _ hGc_ne,
        div_sub_div _ _ hb0 hc0, div_mul_div_comm,
        div_eq_one_iff_eq (mul_ne_zero hcb (mul_ne_zero hb0 hc0))]
      ring
    rwa [htgt]
  · have ha1 : a ≠ 1 := fun h ↦ by simp [h] at ha_re
    have hs0 := hasSum_generalized_clausen_one (by linarith : a.re < 2) ha1 hb hc hbc
    have hb1_ne : b + 1 ≠ 0 := by simpa [add_comm] using hb 1
    have hc1_ne : c + 1 ≠ 0 := by simpa [add_comm] using hc 1
    have hs_shift := (hasSum_generalized_clausen_one (a := a + 1) (b := b + 1) (c := c + 1)
      (by simp only [Complex.add_re, Complex.one_re]; linarith)
      (by intro h; apply ha0; linear_combination h)
      (add_one_add_nat_ne_zero hb) (add_one_add_nat_ne_zero hc)
      (by intro h; apply hbc; linear_combination h)).mul_left (a * b * c / ((b + 1) * (c + 1)))
    have hs_nat : HasSum (fun n : ℕ ↦ (n : ℂ) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n)
        ((a * b * c / ((b + 1) * (c + 1))) *
          (((b + 1) * (c + 1) / (c + 1 - (b + 1))) * Complex.Gamma (1 - (a + 1)) *
            (Complex.Gamma (b + 1) / Complex.Gamma (1 - (a + 1) + (b + 1)) -
              Complex.Gamma (c + 1) / Complex.Gamma (1 - (a + 1) + (c + 1))))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      refine hs_shift.congr_fun fun m ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, succ_mul_generalizedCoeff_clausen_one_succ,
        show (b + 1 : ℂ) + 1 = b + 2 by ring, show (c + 1 : ℂ) + 1 = c + 2 by ring]
    have hGa : Complex.Gamma (-a) = Complex.Gamma (1 - a) / (-a) := by
      rw [eq_div_iff (neg_ne_zero.mpr ha0), mul_comm,
        ← Complex.Gamma_add_one (-a) (neg_ne_zero.mpr ha0), show -a + 1 = 1 - a by ring]
    have hGb' : Complex.Gamma (b + 1) = b * Complex.Gamma b := Complex.Gamma_add_one b hb0
    have hGc' : Complex.Gamma (c + 1) = c * Complex.Gamma c := Complex.Gamma_add_one c hc0
    have hsum : HasSum (fun n : ℕ ↦
        ((n : ℂ) + 1) * generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n) _ :=
      (hs_nat.add hs0).congr_fun fun n ↦ by ring
    have htgt :
        (a * b * c / ((b + 1) * (c + 1))) *
          (((b + 1) * (c + 1) / (c + 1 - (b + 1))) * Complex.Gamma (1 - (a + 1)) *
            (Complex.Gamma (b + 1) / Complex.Gamma (1 - (a + 1) + (b + 1)) -
              Complex.Gamma (c + 1) / Complex.Gamma (1 - (a + 1) + (c + 1)))) +
          (b * c / (c - b)) * Complex.Gamma (1 - a) *
            (Complex.Gamma b / Complex.Gamma (1 - a + b) -
              Complex.Gamma c / Complex.Gamma (1 - a + c)) =
        (b * c / (c - b)) * Complex.Gamma (1 - a) *
          ((1 - b) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
            (1 - c) * Complex.Gamma c / Complex.Gamma (1 - a + c)) := by
      rw [show (1 : ℂ) - (a + 1) = -a by ring, show (c + 1 : ℂ) - (b + 1) = c - b by ring,
        show -a + (b + 1) = 1 - a + b by ring, show -a + (c + 1) = 1 - a + c by ring,
        hGb', hGc', hGa]
      have hpre : (a * b * c / ((b + 1) * (c + 1))) *
          ((b + 1) * (c + 1) / (c - b)) * (Complex.Gamma (1 - a) / (-a)) =
          -(b * c / (c - b)) * Complex.Gamma (1 - a) := by
        rw [div_mul_div_comm, div_mul_div_comm,
          show -(b * c / (c - b)) * Complex.Gamma (1 - a) =
            (-(b * c * Complex.Gamma (1 - a))) / (c - b) by ring,
          div_eq_div_iff
            (mul_ne_zero (mul_ne_zero (mul_ne_zero hb1_ne hc1_ne) hcb) (neg_ne_zero.mpr ha0))
            hcb]
        ring
      rw [← mul_assoc, ← mul_assoc, hpre]
      ring
    rwa [htgt] at hsum

/-- Absolute summability of `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1)`
for `a.re < 3`. -/
theorem summable_norm_generalizedCoeff_clausen_one_div_succ {a b c : ℂ} (ha_re : a.re < 3)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦
      ‖generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1)‖) := by
  by_cases ha_neg : ∃ m : ℕ, a = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := ha_neg
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun n hn ↦ ?_
    have hlt : m < n := by rw [mem_range, not_lt] at hn; omega
    rw [generalizedCoeff_neg_natCast_eq_zero_of_lt (i₀ := 0) ![b + 1, c + 1] 1 rfl hlt,
      zero_div, norm_zero]
  push Not at ha_neg
  have ha_all : ∀ (i : Fin 3) (m : ℕ), ![a, b, c] i ≠ -(m : ℂ) := by
    intro i m
    fin_cases i <;> dsimp
    · exact ha_neg m
    · exact fun hm ↦ hb m (by linear_combination hm)
    · exact fun hm ↦ hc m (by linear_combination hm)
  have heq := (isEquivalent_generalizedCoeff_one ![a, b, c] ha_all
    (nonResonantLower_clausen hb hc)).isBigO.norm_left
  let C : ℝ := ‖(∏ j : Fin 2, Complex.Gamma (![b + 1, c + 1] j)) /
    ∏ i : Fin 3, Complex.Gamma (![a, b, c] i)‖
  have hO1 : (fun n : ℕ ↦ ‖generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n‖) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (a.re - 3) := by
    refine heq.trans (Asymptotics.IsBigO.of_bound C ?_)
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hexp : (-balanceExcess ![a, b, c] ![b + 1, c + 1] - 1).re = a.re - 3 := by
      rw [balanceExcess_clausen]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.re_ofNat]
      ring
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hexp,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hO2 : (fun n : ℕ ↦ ‖((n : ℂ) + 1)⁻¹‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _), norm_inv,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hn1_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.rpow_neg_one, inv_le_inv₀ hn1_pos hn_pos]
    linarith
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (a.re - 4)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine summable_of_isBigO_nat hsum (((hO1.mul hO2).congr'
    (Eventually.of_forall fun n ↦ ?_) ?_))
  · simp only [div_eq_mul_inv, norm_mul]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [← Real.rpow_add hn_pos]
    congr 1
    ring

/-- Unconditional summability of `generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1)`
for `a.re < 3`. -/
theorem summable_generalizedCoeff_clausen_one_div_succ {a b c : ℂ} (ha_re : a.re < 3)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1)) :=
  (summable_norm_generalizedCoeff_clausen_one_div_succ ha_re hb hc).of_norm

/-- **`(n + 1)⁻¹`-weighted Clausen-type unit-argument `₃F₂` summation identity**: for `a.re < 3`,
`a ∉ {1, 2}`, `b, c ∉ {1}`, `b ≠ c`, and nonpositive-integer-avoiding `b, c`,
`HasSum (fun n ↦ generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / (n + 1))`
`((b * c / ((a - 1) * (b - 1) * (c - 1))) * (Γ(2 - a) / (c - b) *`
`((c - 1) * Γ(b) / Γ(1 - a + b) - (b - 1) * Γ(c) / Γ(1 - a + c)) - 1))`. -/
theorem hasSum_generalizedCoeff_clausen_one_div_succ {a b c : ℂ} (ha_re : a.re < 3)
    (ha1 : a ≠ 1) (ha2 : a ≠ 2) (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hb : ∀ n : ℕ, b + n ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ generalizedCoeff ![a, b, c] ![b + 1, c + 1] 1 n / ((n : ℂ) + 1))
      ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Complex.Gamma (2 - a) / (c - b) *
          ((c - 1) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
            (b - 1) * Complex.Gamma c / Complex.Gamma (1 - a + c)) - 1)) := by
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hs := hasSum_generalized_clausen_one (a := a - 1) (b := b - 1) (c := c - 1)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by intro h; apply ha2; linear_combination h)
    (sub_one_add_nat_ne_zero hb1 hb) (sub_one_add_nat_ne_zero hc1 hc)
    (by intro h; apply hbc; linear_combination h)
  have hb_id : (![b - 1 + 1, c - 1 + 1] : Fin 2 → ℂ) = ![b, c] := by
    funext j; fin_cases j <;> simp [sub_add_cancel]
  rw [hb_id] at hs
  have hs_tail := (hasSum_nat_add_iff' 1).mpr hs
  rw [Finset.sum_range_one, generalizedCoeff_zero] at hs_tail
  have hscaled := (hs_tail.mul_left (b * c / ((a - 1) * (b - 1) * (c - 1)))).congr_fun fun n ↦
    generalizedCoeff_clausen_one_div_succ ha1 hb0 hc0 hb1 hc1 n
  have hGb : Complex.Gamma b = (b - 1) * Complex.Gamma (b - 1) := by
    simpa using Complex.Gamma_add_one (b - 1) hb1'
  have hGc : Complex.Gamma c = (c - 1) * Complex.Gamma (c - 1) := by
    simpa using Complex.Gamma_add_one (c - 1) hc1'
  have htgt :
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        ((b - 1) * (c - 1) / ((c - 1) - (b - 1)) * Complex.Gamma (1 - (a - 1)) *
          (Complex.Gamma (b - 1) / Complex.Gamma (1 - (a - 1) + (b - 1)) -
            Complex.Gamma (c - 1) / Complex.Gamma (1 - (a - 1) + (c - 1))) - 1) =
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Complex.Gamma (2 - a) / (c - b) *
          ((c - 1) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
            (b - 1) * Complex.Gamma c / Complex.Gamma (1 - a + c)) - 1) := by
    rw [show (1 : ℂ) - (a - 1) = 2 - a by ring, show (c - 1 : ℂ) - (b - 1) = c - b by ring,
      show 2 - a + (b - 1) = 1 - a + b by ring, show 2 - a + (c - 1) = 1 - a + c by ring]
    congr 2
    rw [hGb, hGc]
    ring
  rwa [htgt] at hscaled

end ComplexSummation

/-! ### 3. Real-Parameter Specializations -/

section RealSpecializations

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_clausen_term (a b c : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval c /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
        (n ! : ℝ)) : ℝ) : ℂ) =
      generalizedCoeff ![(a : ℂ), (b : ℂ), (c : ℂ)] ![(b : ℂ) + 1, (c : ℂ) + 1] 1 n := by
  rw [generalizedCoeff_clausen_one_eq]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_natCast, ofReal_ascPochhammer_eval]

private lemma ofReal_add_nat_ne_zero {w : ℝ} (hw : ∀ n : ℕ, w + n ≠ 0) (n : ℕ) :
    (w : ℂ) + n ≠ 0 := by
  exact_mod_cast hw n

/-- Real-parameter summability of the Clausen-type `₃F₂(a, b, c; b + 1, c + 1; 1)` series for
`a < 2`. -/
theorem summable_real_clausen_one {a b c : ℝ} (ha_lt : a < 2) (hb : ∀ n : ℕ, b + n ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval c /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ))) := by
  have hs := Complex.reCLM.summable (summable_generalizedCoeff_clausen_one
    (by simpa using ha_lt : ((a : ℂ).re < 2))
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc))
  refine hs.congr fun n ↦ ?_
  rw [← ofReal_clausen_term, Complex.reCLM_apply, Complex.ofReal_re]

/-- Real-parameter Clausen-type `₃F₂(a, b, c; b + 1, c + 1; 1)` summation formula in terms of
`Real.Gamma`. -/
theorem hasSum_real_clausen_one {a b c : ℝ} (ha_lt : a < 2) (ha1 : a ≠ 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ)))
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hs := (Complex.reCLM.hasSum (hasSum_generalized_clausen_one
    (by simpa using ha_lt : ((a : ℂ).re < 2)) (by exact_mod_cast ha1)
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc) (by exact_mod_cast hbc))).congr_fun
    fun n ↦ by rw [← ofReal_clausen_term, Complex.reCLM_apply, Complex.ofReal_re]
  have htgt :
      Complex.reCLM ((b : ℂ) * c / (c - b) * Complex.Gamma (1 - a) *
        (Complex.Gamma b / Complex.Gamma (1 - a + b) -
          Complex.Gamma c / Complex.Gamma (1 - a + c))) =
      (b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c)) := by
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.Gamma_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re]
  rwa [htgt] at hs

/-- Real-parameter summability of the `(n + 1)`-weighted Clausen-type series for `a < 1`. -/
theorem summable_real_succ_mul_clausen_one {a b c : ℝ} (ha_lt : a < 1)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ((ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ)))) := by
  have hs := Complex.reCLM.summable (summable_succ_mul_generalizedCoeff_clausen_one
    (by simpa using ha_lt : ((a : ℂ).re < 1))
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc))
  refine hs.congr fun n ↦ ?_
  rw [← ofReal_clausen_term, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]

/-- Real-parameter `(n + 1)`-weighted Clausen-type summation formula in terms of `Real.Gamma`. -/
theorem hasSum_real_succ_mul_clausen_one {a b c : ℝ} (ha_lt : a < 1) (hb : ∀ n : ℕ, b + n ≠ 0)
    (hc : ∀ n : ℕ, c + n ≠ 0) (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * ((ascPochhammer ℝ n).eval a *
        (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ))))
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hs := (Complex.reCLM.hasSum (hasSum_succ_mul_generalizedCoeff_clausen_one
    (by simpa using ha_lt : ((a : ℂ).re < 1))
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc) (by exact_mod_cast hbc))).congr_fun
    fun n ↦ by
      rw [← ofReal_clausen_term, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  have htgt :
      Complex.reCLM ((b : ℂ) * c / (c - b) * Complex.Gamma (1 - a) *
        ((1 - b) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
          (1 - c) * Complex.Gamma c / Complex.Gamma (1 - a + c))) =
      (b * c / (c - b)) * Real.Gamma (1 - a) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c)) := by
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.Gamma_ofReal, Complex.reCLM_apply,
      Complex.ofReal_re]
  rwa [htgt] at hs

/-- Real-parameter summability of the `(n + 1)⁻¹`-weighted Clausen-type series for `a < 3`. -/
theorem summable_real_clausen_one_div_succ {a b c : ℝ} (ha_lt : a < 3)
    (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0) :
    Summable (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
      (ascPochhammer ℝ n).eval c /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ))) /
      ((n : ℝ) + 1)) := by
  have hs := Complex.reCLM.summable (summable_generalizedCoeff_clausen_one_div_succ
    (by simpa using ha_lt : ((a : ℂ).re < 3))
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc))
  refine hs.congr fun n ↦ ?_
  rw [← ofReal_clausen_term, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]

/-- Real-parameter `(n + 1)⁻¹`-weighted Clausen-type summation formula in terms of
`Real.Gamma`. -/
theorem hasSum_real_clausen_one_div_succ {a b c : ℝ} (ha_lt : a < 3) (ha1 : a ≠ 1) (ha2 : a ≠ 2)
    (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0)
    (hbc : b ≠ c) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ))) /
        ((n : ℝ) + 1))
      ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) := by
  have hs := (Complex.reCLM.hasSum (hasSum_generalizedCoeff_clausen_one_div_succ
    (by simpa using ha_lt : ((a : ℂ).re < 3)) (by exact_mod_cast ha1) (by exact_mod_cast ha2)
    (by exact_mod_cast hb1) (by exact_mod_cast hc1)
    (ofReal_add_nat_ne_zero hb) (ofReal_add_nat_ne_zero hc) (by exact_mod_cast hbc))).congr_fun
    fun n ↦ by
      rw [← ofReal_clausen_term, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_div, Complex.reCLM_apply, Complex.ofReal_re]
  have htgt :
      Complex.reCLM ((b : ℂ) * c / ((a - 1) * (b - 1) * (c - 1)) *
        (Complex.Gamma (2 - a) / (c - b) *
          ((c - 1) * Complex.Gamma b / Complex.Gamma (1 - a + b) -
            (b - 1) * Complex.Gamma c / Complex.Gamma (1 - a + c)) - 1)) =
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1) := by
    simp only [← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_one,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.Gamma_ofReal,
      Complex.reCLM_apply, Complex.ofReal_re]
  rwa [htgt] at hs

end RealSpecializations

/-! ### 4. Special Evaluations and Boundary Divergence -/

section SpecialEvaluations

private lemma ascPochhammer_eval_two_eq_factorial_succ (n : ℕ) :
    (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
  have h1 : (ascPochhammer ℂ (n + 1)).eval (1 : ℂ) =
      (1 : ℂ) * (ascPochhammer ℂ n).eval (2 : ℂ) := by
    simpa [one_add_one_eq_two] using
      TauCeti.ascPochhammer_succ_eval_left (R := ℂ) n (1 : ℂ)
  rw [ascPochhammer_eval_one, one_mul] at h1
  exact h1.symm

private lemma ascPochhammer_eval_three_eq_factorial_succ_succ_div_two (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 : ℂ) = ((n + 2)! : ℂ) / 2 := by
  have h1 : (ascPochhammer ℂ (n + 1)).eval (2 : ℂ) =
      (2 : ℂ) * (ascPochhammer ℂ n).eval (3 : ℂ) := by
    simpa [show (2 : ℂ) + 1 = 3 by norm_num] using
      TauCeti.ascPochhammer_succ_eval_left (R := ℂ) n (2 : ℂ)
  rw [ascPochhammer_eval_two_eq_factorial_succ (n + 1), show n + 1 + 1 = n + 2 by ring] at h1
  rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm, ← h1]

private lemma not_summable_const_div_nat_add (C : ℝ) (hC : C ≠ 0) (k : ℕ) :
    ¬ Summable (fun n : ℕ ↦ C / ((n : ℝ) + k)) := by
  intro hs
  have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + k)) := by
    refine (hs.mul_left C⁻¹).congr fun n ↦ ?_
    rw [mul_div_assoc', inv_mul_cancel₀ hC]
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff k]
    simpa [Nat.cast_add] using h1
  exact Real.not_summable_one_div_natCast h2

/-- Terminating evaluation: `₃F₂(-1, 1, 2; 2, 3; 1) = 2 / 3`. -/
theorem generalized_clausen_one_neg_one :
    generalized ![-(1 : ℂ), 1, 2] ![2, 3] 1 = 2 / 3 := by
  rw [← terminatingGeneralized_eq_generalized _ 1 (m := 1) (i₀ := 0) (by simp),
    terminatingGeneralized_def, sum_range_succ, sum_range_one, generalizedCoeff_zero,
    generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, ascPochhammer_one, eval_X, Nat.factorial_one,
    Nat.cast_one]
  norm_num

/-- Non-terminating evaluation: `₃F₂(1/2, 1/2, 1; 3/2, 2; 1) = π - 2`. -/
theorem hasSum_generalized_clausen_one_half_half_one :
    HasSum (generalizedCoeff ![(1 / 2 : ℂ), 1 / 2, 1] ![3 / 2, 2] 1) ((Real.pi : ℂ) - 2) := by
  have hb : ∀ n : ℕ, (1 / 2 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := hasSum_generalized_clausen_one (a := 1 / 2) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) hb hc (by norm_num)
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num] at hs
  have hGh : Complex.Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq]
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)]
  have hGh_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have htgt :
      (1 / 2 * 1 / (1 - 1 / 2)) * Complex.Gamma (1 - 1 / 2) *
        (Complex.Gamma (1 / 2) / Complex.Gamma (1 - 1 / 2 + 1 / 2) -
          Complex.Gamma 1 / Complex.Gamma (1 - 1 / 2 + 1)) = (Real.pi : ℂ) - 2 := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
      Complex.Gamma_one, hG32, hGh, div_one,
      show (1 / 2 : ℂ) * 1 / (1 / 2) = 1 by norm_num, one_mul, mul_sub,
      show (Real.sqrt Real.pi : ℂ) * (1 / ((1 / 2 : ℂ) * (Real.sqrt Real.pi : ℂ))) = 2 by
        rw [mul_one_div, div_eq_iff (mul_ne_zero (by norm_num) hGh_ne)]; ring,
      hsq]
  rwa [htgt] at hs

/-- Sharpness of `a.re < 2` in `hasSum_generalized_clausen_one`: at `(2, 1, 2; 2, 3)`, the
coefficients reduce to `2 / (n + 2)` and fail to be summable. -/
theorem not_summable_generalizedCoeff_clausen_one_two :
    ¬ Summable (generalizedCoeff ![2, 1, 2] ![2, 3] (1 : ℂ)) := by
  have hb : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∀ k : ℕ, (2 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM (generalizedCoeff ![2, 1, 2] ![2, 3] (1 : ℂ) n)) =
      fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2) := by
    funext n
    have hcoeff : generalizedCoeff ![2, 1, 2] ![2, 3] (1 : ℂ) n = 2 / ((n : ℂ) + 2) := by
      have h12 : (![(1 : ℂ) + 1, 2 + 1] : Fin 2 → ℂ) = ![2, 3] := by
        funext j; fin_cases j <;> norm_num
      have hsub := generalizedCoeff_clausen_one_eq_mul_div 2 hb hc n
      rw [h12] at hsub
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : (1 : ℂ) + (n : ℂ) ≠ 0 := hb n
      have hn2_ne : (2 : ℂ) + (n : ℂ) ≠ 0 := hc n
      rw [hsub, ascPochhammer_eval_two_eq_factorial_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hn1_ne hn2_ne) hn_ne)
          (by simpa [add_comm] using hn2_ne)]
      ring
    rw [hcoeff, Complex.reCLM_apply]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hterm] at hre
  exact not_summable_const_div_nat_add 2 (by norm_num) 2 hre

/-- Sharpness of `a.re < 1` in `hasSum_succ_mul_generalizedCoeff_clausen_one`: at
`(1, 1, 2; 2, 3)`, `((n : ℂ) + 1) * c_n = 2 / (n + 2)` is not summable. -/
theorem not_summable_succ_mul_generalizedCoeff_clausen_one :
    ¬ Summable (fun n : ℕ ↦ ((n : ℂ) + 1) * generalizedCoeff ![1, 1, 2] ![2, 3] (1 : ℂ) n) := by
  have hb : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∀ k : ℕ, (2 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM
      (((n : ℂ) + 1) * generalizedCoeff ![1, 1, 2] ![2, 3] (1 : ℂ) n)) =
      fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2) := by
    funext n
    have hcoeff : ((n : ℂ) + 1) * generalizedCoeff ![1, 1, 2] ![2, 3] (1 : ℂ) n =
        2 / ((n : ℂ) + 2) := by
      have h12 : (![(1 : ℂ) + 1, 2 + 1] : Fin 2 → ℂ) = ![2, 3] := by
        funext j; fin_cases j <;> norm_num
      have hsub := generalizedCoeff_clausen_one_eq_mul_div 1 hb hc n
      rw [h12] at hsub
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : (1 : ℂ) + (n : ℂ) ≠ 0 := hb n
      have hn2_ne : (2 : ℂ) + (n : ℂ) ≠ 0 := hc n
      rw [hsub, ascPochhammer_eval_one, mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hn1_ne hn2_ne) hn_ne)
          (by simpa [add_comm] using hn2_ne)]
      ring
    rw [hcoeff, Complex.reCLM_apply]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hterm] at hre
  exact not_summable_const_div_nat_add 2 (by norm_num) 2 hre

/-- Sharpness of `a.re < 3` in `hasSum_generalizedCoeff_clausen_one_div_succ`: at
`(3, 2, 3; 3, 4)`, `c_n / (n + 1) = 3 / (n + 3)` is not summable. -/
theorem not_summable_generalizedCoeff_clausen_one_div_succ :
    ¬ Summable (fun n : ℕ ↦ generalizedCoeff ![3, 2, 3] ![3, 4] (1 : ℂ) n / ((n : ℂ) + 1)) := by
  have hb : ∀ k : ℕ, (2 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : ∀ k : ℕ, (3 : ℂ) + k ≠ 0 := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM
      (generalizedCoeff ![3, 2, 3] ![3, 4] (1 : ℂ) n / ((n : ℂ) + 1))) =
      fun n : ℕ ↦ (3 : ℝ) / ((n : ℝ) + 3) := by
    funext n
    have hcoeff : generalizedCoeff ![3, 2, 3] ![3, 4] (1 : ℂ) n / ((n : ℂ) + 1) =
        3 / ((n : ℂ) + 3) := by
      have h12 : (![(2 : ℂ) + 1, 3 + 1] : Fin 2 → ℂ) = ![3, 4] := by
        funext j; fin_cases j <;> norm_num
      have hsub := generalizedCoeff_clausen_one_eq_mul_div 3 hb hc n
      rw [h12] at hsub
      have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hn2_ne : (2 : ℂ) + (n : ℂ) ≠ 0 := hb n
      have hn3_ne : (3 : ℂ) + (n : ℂ) ≠ 0 := hc n
      rw [hsub, ascPochhammer_eval_three_eq_factorial_succ_succ_div_two,
        Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      push_cast
      rw [mul_div_assoc', div_div, div_div, div_eq_div_iff _ (by simpa [add_comm] using hn3_ne)]
      · ring
      · exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hn2_ne hn3_ne) hn_ne) hn1_ne)
    rw [hcoeff, Complex.reCLM_apply]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hterm] at hre
  exact not_summable_const_div_nat_add 3 (by norm_num) 3 hre

end SpecialEvaluations

end Hypergeometric

end
