module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Binomial

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Complex Gamma-Pochhammer Symbols, Hypergeometric Partial-Sum Reversal, Thomae's Transformation,
# Binomial Generating Functions, and Pfaff's Jacobi Representation

This module develops four connected components of algebraic and complex-analytic hypergeometric and
orthogonal-polynomial theory:

1. **Complex Gamma-ratio Pochhammer symbol (`Complex.gammaPochhammer`)**:
   - Gamma quotient `(a)_ν = Γ(a + ν) / Γ(a)`, agreement with `(ascPochhammer ℂ k).eval a` at
     natural indices, additive shift law, negative-integer inversion, and symmetric integer (`Even`)
     and half-integer (`Odd`) Euler-reflection pairings.
2. **NIST DLMF 16.2.4 partial hypergeometric reversal**:
   - reversal of degree-`m` partial sums `∑ k ∈ Finset.range (m + 1), generalizedCoeff a b z k` into
     a terminating `_{q + 2}F_p` series over characteristic-zero fields, together with its general
     factorial-cancelled specialization when an upper parameter equals `1` (and the `_5F_4` case).
3. **Weber–Erdélyi / Thomae terminating `₃F₂(1)` transformation**:
   - pole-free commutative-ring identity `Hypergeometric.thomae_terminating_3F2_sum` obtained by
     iterating `Hypergeometric.sheppard_terminating_3F2_sum`, and quotient form
     `Hypergeometric.terminatingGeneralized_thomae_3F2` over characteristic-zero fields.
4. **Formal binomial generating functions and Pfaff's `₂F₁` Jacobi evaluation**:
   - Srivastava–Manocha `₃F₂` generating coefficient for
     `(PowerSeries.binomialSeries K (-lam)).rescale (-1)` and its `LaurentSeries` constant-term
     extraction;
   - Lagrange–Bürmann generating coefficient for `(jacobiPoly K (α - n) (β - n) n).eval x`, its
     `LaurentSeries` constant-term corollary, and Pfaff's `₂F₁` representation of `jacobiPoly`.

## Main declarations

* `Complex.gammaPochhammer`, `Complex.gammaPochhammer_zero`, `Complex.gammaPochhammer_natCast`,
  `Complex.gammaPochhammer_add`, `Complex.gammaPochhammer_neg_natCast_mul_ascPochhammer`,
  `Complex.gammaPochhammer_neg_natCast`, `Complex.neg_one_zpow_div_gammaPochhammer_refl_of_even`,
  `Complex.neg_one_zpow_div_gammaPochhammer_refl_of_odd`.
* `Hypergeometric.sum_range_generalizedCoeff_eq_terminatingGeneralized`,
  `Hypergeometric.sum_range_pochhammer_three_three_eq_terminatingGeneralized`,
  `Hypergeometric.thomae_terminating_3F2_sum`, `Hypergeometric.terminatingGeneralized_thomae_3F2`.
* `PowerSeries.coeff_rescale_neg_one_binomialSeries_eq_ascPochhammer_div_factorial`,
  `PowerSeries.coeff_rescale_neg_one_binomialSeries_mul_eq_terminatingGeneralized`,
  `PowerSeries.laurentSeries_coeff_zero_rescale_neg_one_binomialSeries_mul_single`,
  `PowerSeries.coeff_rescale_binomialSeries_mul_eq_jacobiPoly`,
  `PowerSeries.laurentSeries_coeff_zero_rescale_binomialSeries_mul_single`.
* `Polynomial.jacobiPoly_eval_eq_terminatingGeneralized_pfaff`.
* `Complex.neg_one_zpow_div_gammaPochhammer_refl_one_one_sixth`,
  `Hypergeometric.terminatingGeneralized_thomae_3F2_witness_rat`,
  `Hypergeometric.sum_range_pochhammer_three_three_witness_rat`,
  `Polynomial.jacobiPoly_eval_pfaff_witness_rat`.

## References

* Zhuohui Zhang, *Intertwining Operator for $Sp(4,\mathbb{R})$ and Orthogonal Polynomials*,
  arXiv:1909.01510 (2019) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

/-! ### 1. Complex Gamma-Ratio Pochhammer Symbol and Reflection Pairings -/

namespace Complex

/-- Complex Gamma-ratio Pochhammer symbol `(a)_ν = Γ(a + ν) / Γ(a)` for `a, ν : ℂ`. -/
def gammaPochhammer (a ν : ℂ) : ℂ :=
  Complex.Gamma (a + ν) / Complex.Gamma a

/-- Definitional expansion of `Complex.gammaPochhammer`. -/
theorem gammaPochhammer_def (a ν : ℂ) :
    gammaPochhammer a ν = Complex.Gamma (a + ν) / Complex.Gamma a := by rfl

@[simp]
theorem gammaPochhammer_zero (a : ℂ) (ha : Complex.Gamma a ≠ 0) :
    gammaPochhammer a 0 = 1 := by
  rw [gammaPochhammer_def, add_zero, div_self ha]

/-- At natural-number shifts `k : ℕ`, `Complex.gammaPochhammer a k` agrees with the rising
Pochhammer polynomial `(ascPochhammer ℂ k).eval a` whenever `Complex.Gamma a ≠ 0`. -/
theorem gammaPochhammer_natCast (a : ℂ) (k : ℕ) (ha : Complex.Gamma a ≠ 0) :
    gammaPochhammer a (k : ℂ) = (ascPochhammer ℂ k).eval a := by
  have ha' : ∀ m : ℕ, a ≠ -m := fun m hm ↦ ha ((Complex.Gamma_eq_zero_iff a).mpr ⟨m, hm⟩)
  exact Complex.Gamma_add_nat_div_Gamma_eq a ha'

/-- Multiplicative addition law `(a)_{ν + μ} = (a)_ν * (a + ν)_μ` whenever
`Complex.Gamma (a + ν) ≠ 0`. -/
theorem gammaPochhammer_add (a ν μ : ℂ) (haν : Complex.Gamma (a + ν) ≠ 0) :
    gammaPochhammer a (ν + μ) = gammaPochhammer a ν * gammaPochhammer (a + ν) μ := by
  rw [gammaPochhammer_def, gammaPochhammer_def, gammaPochhammer_def, ← add_assoc]
  by_cases ha : Complex.Gamma a = 0
  · simp [ha]
  · field_simp [ha, haν]

/-- Integer inversion law `(a)_{-k} * (1 - a)_k = (-1)^k` when `Complex.Gamma (a - j) ≠ 0` for all
`j ≤ k`. -/
theorem gammaPochhammer_neg_natCast_mul_ascPochhammer (a : ℂ) (k : ℕ)
    (ha : ∀ j ≤ k, Complex.Gamma (a - (j : ℂ)) ≠ 0) :
    gammaPochhammer a (-(k : ℂ)) * (ascPochhammer ℂ k).eval (1 - a) = (-1 : ℂ) ^ k := by
  induction k with
  | zero =>
    have ha0 : Complex.Gamma a ≠ 0 := by simpa using ha 0 le_rfl
    simp [ha0]
  | succ k ih =>
    have ih' := ih fun j hj ↦ ha j (Nat.le_succ_of_le hj)
    have hak1 : Complex.Gamma (a - ((k + 1 : ℕ) : ℂ)) ≠ 0 := ha (k + 1) le_rfl
    have hw_ne : a - ((k + 1 : ℕ) : ℂ) ≠ 0 := fun h0 ↦ hak1 (by rw [h0, Complex.Gamma_zero])
    have hstep : Complex.Gamma (a + -(k : ℂ)) =
        (a - ((k + 1 : ℕ) : ℂ)) * Complex.Gamma (a - ((k + 1 : ℕ) : ℂ)) := by
      have harg : a + -(k : ℂ) = (a - ((k + 1 : ℕ) : ℂ)) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_add_one _ hw_ne]
    rw [gammaPochhammer_def, ascPochhammer_succ_eval]
    rw [gammaPochhammer_def] at ih'
    have hlin : 1 - a + (k : ℂ) = -(a - ((k + 1 : ℕ) : ℂ)) := by push_cast; ring
    have hneg_arg : a + -((k + 1 : ℕ) : ℂ) = a - ((k + 1 : ℕ) : ℂ) := sub_eq_add_neg _ _
    rw [hlin, hneg_arg, pow_succ]
    calc Complex.Gamma (a - ↑(k + 1)) / Complex.Gamma a *
            ((ascPochhammer ℂ k).eval (1 - a) * -(a - ↑(k + 1)))
        = -(((a - ↑(k + 1)) * Complex.Gamma (a - ↑(k + 1))) / Complex.Gamma a *
            (ascPochhammer ℂ k).eval (1 - a)) := by ring
      _ = -(Complex.Gamma (a + -(k : ℂ)) / Complex.Gamma a *
            (ascPochhammer ℂ k).eval (1 - a)) := by rw [hstep]
      _ = (-1 : ℂ) ^ k * -1 := by rw [ih']; ring

/-- Quotient form of the negative-integer inversion law `(a)_{-k} = (-1)^k / (1 - a)_k` when
`Complex.Gamma (a - j) ≠ 0` for all `j ≤ k`. -/
theorem gammaPochhammer_neg_natCast (a : ℂ) (k : ℕ)
    (ha : ∀ j ≤ k, Complex.Gamma (a - (j : ℂ)) ≠ 0) :
    gammaPochhammer a (-(k : ℂ)) = (-1 : ℂ) ^ k / (ascPochhammer ℂ k).eval (1 - a) := by
  have hmul := gammaPochhammer_neg_natCast_mul_ascPochhammer a k ha
  have hne : (ascPochhammer ℂ k).eval (1 - a) ≠ 0 :=
    right_ne_zero_of_mul (hmul ▸ pow_ne_zero k (by norm_num))
  exact (eq_div_iff hne).mpr hmul

private lemma neg_one_zpow_even {m : ℤ} (hm : Even m) : (-1 : ℂ) ^ m = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [show k + k = 2 * k by ring, zpow_mul]
  norm_num

private lemma neg_one_zpow_odd {m : ℤ} (hm : Odd m) : (-1 : ℂ) ^ m = -1 := by
  rcases hm with ⟨k, rfl⟩
  rw [zpow_add₀ (by norm_num), zpow_one, zpow_mul]
  norm_num

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
  norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, inv_eq_iff_eq_inv]
  rcases Int.even_or_odd k with h | h
  · rw [neg_one_zpow_even h]; norm_num
  · rw [neg_one_zpow_odd h]; norm_num

private lemma sin_add_int_mul_pi (w : ℂ) (k : ℤ) :
    Complex.sin (w + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.sin w := by
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have harg : w + ((r + r : ℤ) : ℂ) * Real.pi = w + (r : ℂ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Complex.sin_add_int_mul_two_pi, neg_one_zpow_even ⟨r, rfl⟩, one_mul]
  · have harg : w + ((2 * r + 1 : ℤ) : ℂ) * Real.pi = (w + Real.pi) + (r : ℂ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Complex.sin_add_int_mul_two_pi, Complex.sin_add_pi, neg_one_zpow_odd ⟨r, rfl⟩,
      neg_one_mul]

private lemma gamma_ne_zero_of_ne_int {w : ℂ} (hw : ∀ n : ℤ, w ≠ n) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hw (-(m : ℤ)) (by simpa using hm)

private lemma sin_pi_mul_ne_zero_of_ne_int {w : ℂ} (hw : ∀ n : ℤ, w ≠ n) :
    Complex.sin (Real.pi * w) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp h0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact hw n (mul_left_cancel₀ hpi (by linear_combination hn))

private lemma gammaPochhammer_quad_product_eq {z : ℂ} (m : ℤ)
    (hz : Complex.Gamma z ≠ 0) (h1z : Complex.Gamma (1 - z) ≠ 0) :
    gammaPochhammer z ((m : ℂ) / 2) * gammaPochhammer z (-(m : ℂ) / 2) *
        gammaPochhammer (1 - z) ((m : ℂ) / 2) * gammaPochhammer (1 - z) (-(m : ℂ) / 2) =
      ((Complex.Gamma (z + (m : ℂ) / 2) * Complex.Gamma (1 - (z + (m : ℂ) / 2))) *
        (Complex.Gamma (z - (m : ℂ) / 2) * Complex.Gamma (1 - (z - (m : ℂ) / 2)))) /
        (Complex.Gamma z * Complex.Gamma (1 - z)) ^ 2 := by
  simp only [gammaPochhammer_def]
  have h1 : 1 - z + -(m : ℂ) / 2 = 1 - (z + (m : ℂ) / 2) := by ring
  have h2 : 1 - z + (m : ℂ) / 2 = 1 - (z - (m : ℂ) / 2) := by ring
  have h3 : z + -(m : ℂ) / 2 = z - (m : ℂ) / 2 := by ring
  rw [h1, h2, h3]
  field_simp [hz, h1z]

/-- **Symmetric even-integer Euler-reflection pairing for `Complex.gammaPochhammer`**: when `m : ℤ`
is even and `z : ℂ` avoids all integers, the four-factor shifted Gamma-Pochhammer product around `z`
and `1 - z` cancels identically with `(-1)^m` to `1`. -/
theorem neg_one_zpow_div_gammaPochhammer_refl_of_even {m : ℤ} (hm : Even m) {z : ℂ}
    (hz : ∀ n : ℤ, z ≠ n) :
    ((-1 : ℂ) ^ m) /
        (gammaPochhammer z ((m : ℂ) / 2) * gammaPochhammer z (-(m : ℂ) / 2) *
          gammaPochhammer (1 - z) ((m : ℂ) / 2) * gammaPochhammer (1 - z) (-(m : ℂ) / 2)) = 1 := by
  have h1z : ∀ n : ℤ, 1 - z ≠ n := fun n h ↦
    hz (1 - n) (by push_cast; linear_combination -h)
  have hGz := gamma_ne_zero_of_ne_int hz
  have hG1z := gamma_ne_zero_of_ne_int h1z
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero_of_ne_int hz
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  obtain ⟨k, rfl⟩ := hm
  have hm2 : (((k + k : ℤ) : ℂ) / 2) = (k : ℂ) := by
    push_cast; rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
  have hquad := gammaPochhammer_quad_product_eq (k + k) hGz hG1z
  rw [hquad, neg_one_zpow_even ⟨k, rfl⟩, hm2, Complex.Gamma_mul_Gamma_one_sub,
    Complex.Gamma_mul_Gamma_one_sub, Complex.Gamma_mul_Gamma_one_sub]
  have hs1 : Complex.sin (Real.pi * (z + (k : ℂ))) = (-1 : ℂ) ^ k * Complex.sin (Real.pi * z) := by
    rw [show (Real.pi : ℂ) * (z + (k : ℂ)) = Real.pi * z + (k : ℂ) * Real.pi by ring,
      sin_add_int_mul_pi]
  have hs2 : Complex.sin (Real.pi * (z - (k : ℂ))) = (-1 : ℂ) ^ k * Complex.sin (Real.pi * z) := by
    rw [show (Real.pi : ℂ) * (z - (k : ℂ)) = Real.pi * z + ((-k : ℤ) : ℂ) * Real.pi by
      push_cast; ring, sin_add_int_mul_pi, neg_one_zpow_neg]
  have hne_sign : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  rw [hs1, hs2]
  field_simp [hpi, hsin, hne_sign]
  rw [neg_one_zpow_sq]

/-- **Symmetric odd-integer Euler-reflection pairing for `Complex.gammaPochhammer`**: when `m : ℤ`
is odd and `2 * z` avoids all integers, `(-1)^m` divided by the four-factor shifted
Gamma-Pochhammer product around `z` and `1 - z` equals `(cos(π z) / sin(π z))^2`. -/
theorem neg_one_zpow_div_gammaPochhammer_refl_of_odd {m : ℤ} (hm : Odd m) {z : ℂ}
    (hz : ∀ n : ℤ, 2 * z ≠ n) :
    ((-1 : ℂ) ^ m) /
        (gammaPochhammer z ((m : ℂ) / 2) * gammaPochhammer z (-(m : ℂ) / 2) *
          gammaPochhammer (1 - z) ((m : ℂ) / 2) * gammaPochhammer (1 - z) (-(m : ℂ) / 2)) =
      (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)) ^ 2 := by
  have hz_int : ∀ n : ℤ, z ≠ n := fun n h ↦
    hz (2 * n) (by push_cast; linear_combination 2 * h)
  have h1z_int : ∀ n : ℤ, 1 - z ≠ n := fun n h ↦
    hz_int (1 - n) (by push_cast; linear_combination -h)
  have hGz := gamma_ne_zero_of_ne_int hz_int
  have hG1z := gamma_ne_zero_of_ne_int h1z_int
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero_of_ne_int hz_int
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos : Complex.cos (Real.pi * z) ≠ 0 := by
    intro hc0
    obtain ⟨n, hn⟩ := Complex.cos_eq_zero_iff.mp hc0
    refine hz (2 * n + 1) ?_
    apply mul_left_cancel₀ hpi
    push_cast
    linear_combination 2 * hn
  obtain ⟨k, rfl⟩ := hm
  have hquad := gammaPochhammer_quad_product_eq (2 * k + 1) hGz hG1z
  rw [hquad, neg_one_zpow_odd ⟨k, rfl⟩, Complex.Gamma_mul_Gamma_one_sub,
    Complex.Gamma_mul_Gamma_one_sub, Complex.Gamma_mul_Gamma_one_sub]
  have hs1 : Complex.sin (Real.pi * (z + ((2 * k + 1 : ℤ) : ℂ) / 2)) =
      (-1 : ℂ) ^ k * Complex.cos (Real.pi * z) := by
    have harg : (Real.pi : ℂ) * (z + ((2 * k + 1 : ℤ) : ℂ) / 2) =
        (Real.pi * z + Real.pi / 2) + (k : ℂ) * Real.pi := by push_cast; ring
    rw [harg, sin_add_int_mul_pi, Complex.sin_add_pi_div_two]
  have hs2 : Complex.sin (Real.pi * (z - ((2 * k + 1 : ℤ) : ℂ) / 2)) =
      -((-1 : ℂ) ^ k * Complex.cos (Real.pi * z)) := by
    have harg : (Real.pi : ℂ) * (z - ((2 * k + 1 : ℤ) : ℂ) / 2) =
        (Real.pi * z - Real.pi / 2) + ((-k : ℤ) : ℂ) * Real.pi := by push_cast; ring
    rw [harg, sin_add_int_mul_pi, neg_one_zpow_neg, Complex.sin_sub_pi_div_two, mul_neg]
  have hne_sign : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero k (by norm_num)
  rw [hs1, hs2]
  field_simp [hpi, hsin, hcos, hne_sign]
  rw [neg_one_zpow_sq]

/-- Concrete odd half-integer reflection benchmark at `m = 1` and `z = 1 / 6 : ℂ`, where
`(cos(π / 6) / sin(π / 6))^2 = 3`. -/
theorem neg_one_zpow_div_gammaPochhammer_refl_one_one_sixth :
    ((-1 : ℂ) ^ (1 : ℤ)) /
        (gammaPochhammer (1 / 6) (1 / 2) * gammaPochhammer (1 / 6) (-(1 : ℂ) / 2) *
          gammaPochhammer (1 - 1 / 6) (1 / 2) * gammaPochhammer (1 - 1 / 6) (-(1 : ℂ) / 2)) =
      3 := by
  have hz : ∀ n : ℤ, 2 * (1 / 6 : ℂ) ≠ n := by
    intro n h
    have h3 : ((1 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by push_cast; linear_combination 3 * h
    have h3z : (1 : ℤ) = 3 * n := Int.cast_injective h3
    omega
  have hmain := neg_one_zpow_div_gammaPochhammer_refl_of_odd (m := 1) ⟨0, by ring⟩ hz
  simp only [Int.cast_one] at hmain
  rw [hmain]
  have harg : (Real.pi : ℂ) * (1 / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  calc ((Real.sqrt 3 : ℂ) / 2 / (1 / 2)) ^ 2 = ((Real.sqrt 3 : ℂ)) ^ 2 := by ring
    _ = 3 := hsq

end Complex

/-! ### 2. NIST DLMF 16.2.4 Partial Hypergeometric Reversal -/

namespace Hypergeometric

private lemma ascPochhammer_eval_one_sub_nat_sub_mul {R : Type*} [CommRing R]
    {j m : ℕ} (hjm : j ≤ m) (u : R) :
    (ascPochhammer R j).eval (1 - (m : R) - u) * (ascPochhammer R (m - j)).eval u =
      (-1 : R) ^ j * (ascPochhammer R m).eval u := by
  rw [mul_comm]
  simpa only [Nat.sub_sub_self hjm] using
    TauCeti.ascPochhammer_eval_mul_ascPochhammer_eval_one_sub_sub u (Nat.sub_le m j)

private lemma ascPochhammer_eval_one_sub_nat_sub_ne_zero {K : Type*} [Field K]
    {j m : ℕ} (hjm : j ≤ m) {u : K} (hu : (ascPochhammer K m).eval u ≠ 0) :
    (ascPochhammer K j).eval (1 - (m : K) - u) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_one_sub_nat_sub_mul hjm u).symm ▸
      mul_ne_zero (pow_ne_zero j (by norm_num)) hu)

/-- **NIST DLMF 16.2.4 partial-sum reversal** for generalized hypergeometric coefficients over any
characteristic-zero field `K`: reversing the summation index `k ↦ m - k` expresses the degree-`m`
partial sum of `ₚF_q(a; b; z)` as a terminating `_{q + 2}F_p` series at argument
`(-1)^(p + q + 1) / z`. -/
theorem sum_range_generalizedCoeff_eq_terminatingGeneralized
    {K : Type*} [Field K] [CharZero K] {p q : ℕ} (m : ℕ)
    (a : Fin p → K) (b : Fin q → K) {z : K} (hz : z ≠ 0)
    (ha : ∀ i, (ascPochhammer K m).eval (a i) ≠ 0)
    (hb : ∀ j, (ascPochhammer K m).eval (b j) ≠ 0) :
    ∑ k ∈ range (m + 1), generalizedCoeff a b z k =
      ((∏ i, (ascPochhammer K m).eval (a i)) * z ^ m) /
        ((m ! : K) * ∏ j, (ascPochhammer K m).eval (b j)) *
      terminatingGeneralized m
        (Fin.cons (-(m : K)) (Fin.cons 1 (fun j ↦ 1 - (m : K) - b j)))
        (fun i ↦ 1 - (m : K) - a i)
        ((-1 : K) ^ (p + q + 1) / z) := by
  rw [← sum_range_reflect (fun k ↦ generalizedCoeff a b z k) (m + 1),
    terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub : m + 1 - 1 - j = m - j := by omega
  rw [hsub]
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmjf : ((m - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hbm_ne : (∏ r : Fin q, (ascPochhammer K m).eval (b r)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ hb r
  have hbmj_ne : (∏ r : Fin q, (ascPochhammer K (m - j)).eval (b r)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r _ ↦ TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.sub_le m j) (hb r)
  have haj_ne : (∏ i : Fin p, (ascPochhammer K j).eval (1 - (m : K) - a i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ ascPochhammer_eval_one_sub_nat_sub_ne_zero hjm (ha i)
  have ha_prod : ∏ i : Fin p, (ascPochhammer K m).eval (a i) =
      ((-1 : K) ^ j) ^ p * (∏ i : Fin p, (ascPochhammer K j).eval (1 - (m : K) - a i)) *
        ∏ i : Fin p, (ascPochhammer K (m - j)).eval (a i) := by
    have hstep : ∀ i : Fin p, (ascPochhammer K m).eval (a i) =
        (-1 : K) ^ j * ((ascPochhammer K j).eval (1 - (m : K) - a i) *
          (ascPochhammer K (m - j)).eval (a i)) := fun i ↦ by
      rw [ascPochhammer_eval_one_sub_nat_sub_mul hjm (a i), ← mul_assoc, ← mul_pow]; simp
    simp_rw [hstep, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]
  have hb_prod : (∏ r : Fin q, (ascPochhammer K j).eval (1 - (m : K) - b r)) *
      ∏ r : Fin q, (ascPochhammer K (m - j)).eval (b r) =
      ((-1 : K) ^ j) ^ q * ∏ r : Fin q, (ascPochhammer K m).eval (b r) := by
    rw [← prod_mul_distrib]
    simp_rw [ascPochhammer_eval_one_sub_nat_sub_mul hjm, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin]
  have hnegm : (ascPochhammer K j).eval (-(m : K)) * ((m - j)! : K) =
      (-1 : K) ^ j * (m ! : K) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer K (m : K) j,
      descPochhammer_eval_eq_descFactorial, mul_assoc]
    have hdesc : (m.descFactorial j : K) * ((m - j)! : K) = (m ! : K) := by
      exact_mod_cast (by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j !),
          Nat.choose_mul_factorial_mul_factorial hjm] : m.descFactorial j * (m - j)! = m !)
    rw [hdesc]
  have hz_split : z ^ m = z ^ (m - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hjm]
  have hzj_ne : z ^ j ≠ 0 := pow_ne_zero j hz
  have hsign : ((-1 : K) ^ j) ^ p * ((-1 : K) ^ (p + q + 1)) ^ j *
      (-1 : K) ^ j * ((-1 : K) ^ j) ^ q = 1 := by
    rw [← pow_mul (-1 : K) j p, ← pow_mul (-1 : K) (p + q + 1) j, ← pow_mul (-1 : K) j q,
      ← pow_add, ← pow_add, ← pow_add,
      show j * p + (p + q + 1) * j + j + j * q = 2 * (j * (p + q + 1)) by ring, pow_mul]
    norm_num
  rw [generalizedCoeff_def, generalizedCoeff_def, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [ascPochhammer_eval_one K j, div_pow,
    ← mul_div_assoc (_ * _) (((-1 : K) ^ (p + q + 1)) ^ j) (z ^ j), div_div, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hmjf hbmj_ne)
      (mul_ne_zero (mul_ne_zero hmf hbm_ne) (mul_ne_zero hzj_ne (mul_ne_zero hjf haj_ne))),
    ha_prod, hz_split]
  symm
  calc _ = ((∏ x, (ascPochhammer K (m - j)).eval (a x)) * z ^ (m - j) * z ^ j *
            (j ! : K) * (∏ i, (ascPochhammer K j).eval (1 - (m : K) - a i))) *
            ((ascPochhammer K j).eval (-(m : K)) * ((m - j)! : K)) *
            ((∏ r, (ascPochhammer K j).eval (1 - (m : K) - b r)) *
              ∏ r, (ascPochhammer K (m - j)).eval (b r)) *
            (((-1 : K) ^ j) ^ p * ((-1 : K) ^ (p + q + 1)) ^ j) := by ring
    _ = ((∏ x, (ascPochhammer K (m - j)).eval (a x)) * z ^ (m - j) * z ^ j *
            (j ! : K) * (∏ i, (ascPochhammer K j).eval (1 - (m : K) - a i))) *
            ((m ! : K) * ∏ r, (ascPochhammer K m).eval (b r)) *
            (((-1 : K) ^ j) ^ p * ((-1 : K) ^ (p + q + 1)) ^ j *
              (-1 : K) ^ j * ((-1 : K) ^ j) ^ q) := by
          rw [hnegm, hb_prod]; ring
    _ = _ := by rw [hsign]; ring

/-- **Factorial-cancelled `_5F_4` partial-sum reversal**: specializing DLMF 16.2.4 at
`p = 4`, `a = ![a₁, a₂, a₃, 1]`, `q = 3`, `b = ![b₁, b₂, b₃]` cancels `(1)_k = k!` on the left
and places `-(m : K)` in both upper and lower parameters at argument `z⁻¹`. -/
theorem sum_range_pochhammer_three_three_eq_terminatingGeneralized
    {K : Type*} [Field K] [CharZero K] (m : ℕ)
    (a₁ a₂ a₃ b₁ b₂ b₃ : K) {z : K} (hz : z ≠ 0)
    (ha₁ : (ascPochhammer K m).eval a₁ ≠ 0)
    (ha₂ : (ascPochhammer K m).eval a₂ ≠ 0)
    (ha₃ : (ascPochhammer K m).eval a₃ ≠ 0)
    (hb₁ : (ascPochhammer K m).eval b₁ ≠ 0)
    (hb₂ : (ascPochhammer K m).eval b₂ ≠ 0)
    (hb₃ : (ascPochhammer K m).eval b₃ ≠ 0) :
    ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval a₁ * (ascPochhammer K k).eval a₂ *
            (ascPochhammer K k).eval a₃) /
          ((ascPochhammer K k).eval b₁ * (ascPochhammer K k).eval b₂ *
            (ascPochhammer K k).eval b₃)) * z ^ k =
      (((ascPochhammer K m).eval a₁ * (ascPochhammer K m).eval a₂ *
          (ascPochhammer K m).eval a₃) /
        ((ascPochhammer K m).eval b₁ * (ascPochhammer K m).eval b₂ *
          (ascPochhammer K m).eval b₃)) * z ^ m *
      terminatingGeneralized m
        ![-(m : K), 1, 1 - (m : K) - b₁, 1 - (m : K) - b₂, 1 - (m : K) - b₃]
        ![-(m : K), 1 - (m : K) - a₁, 1 - (m : K) - a₂, 1 - (m : K) - a₃]
        z⁻¹ := by
  have h1m : (ascPochhammer K m).eval (1 : K) ≠ 0 := by
    rw [ascPochhammer_eval_one]
    exact Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have ha : ∀ i : Fin 4, (ascPochhammer K m).eval (![a₁, a₂, a₃, 1] i) ≠ 0 := fun i ↦ by
    fin_cases i <;> assumption
  have hb : ∀ j : Fin 3, (ascPochhammer K m).eval (![b₁, b₂, b₃] j) ≠ 0 := fun j ↦ by
    fin_cases j <;> assumption
  have hrev := sum_range_generalizedCoeff_eq_terminatingGeneralized m
    ![a₁, a₂, a₃, 1] ![b₁, b₂, b₃] hz ha hb
  have hlhs : ∑ k ∈ range (m + 1), generalizedCoeff ![a₁, a₂, a₃, 1] ![b₁, b₂, b₃] z k =
      ∑ k ∈ range (m + 1),
        (((ascPochhammer K k).eval a₁ * (ascPochhammer K k).eval a₂ *
            (ascPochhammer K k).eval a₃) /
          ((ascPochhammer K k).eval b₁ * (ascPochhammer K k).eval b₂ *
            (ascPochhammer K k).eval b₃)) * z ^ k := by
    refine sum_congr rfl fun k _ ↦ ?_
    have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ascPochhammer_eval_one]
    rw [show (ascPochhammer K k).eval a₁ * (ascPochhammer K k).eval a₂ *
        (ascPochhammer K k).eval a₃ * (k ! : K) * z ^ k =
        (k ! : K) * ((ascPochhammer K k).eval a₁ * (ascPochhammer K k).eval a₂ *
          (ascPochhammer K k).eval a₃ * z ^ k) by ring,
      mul_div_mul_left _ _ hkf, div_mul_eq_mul_div]
  have hmf : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hpref : ((∏ i : Fin 4, (ascPochhammer K m).eval (![a₁, a₂, a₃, 1] i)) * z ^ m) /
        ((m ! : K) * ∏ j : Fin 3, (ascPochhammer K m).eval (![b₁, b₂, b₃] j)) =
      (((ascPochhammer K m).eval a₁ * (ascPochhammer K m).eval a₂ *
          (ascPochhammer K m).eval a₃) /
        ((ascPochhammer K m).eval b₁ * (ascPochhammer K m).eval b₂ *
          (ascPochhammer K m).eval b₃)) * z ^ m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      ascPochhammer_eval_one]
    rw [show (ascPochhammer K m).eval a₁ * (ascPochhammer K m).eval a₂ *
        (ascPochhammer K m).eval a₃ * (m ! : K) * z ^ m =
        (m ! : K) * ((ascPochhammer K m).eval a₁ * (ascPochhammer K m).eval a₂ *
          (ascPochhammer K m).eval a₃ * z ^ m) by ring,
      mul_div_mul_left _ _ hmf, div_mul_eq_mul_div]
  have hupper : Fin.cons (-(m : K)) (Fin.cons 1 (fun j : Fin 3 ↦ 1 - (m : K) - ![b₁, b₂, b₃] j)) =
      ![-(m : K), 1, 1 - (m : K) - b₁, 1 - (m : K) - b₂, 1 - (m : K) - b₃] := by
    funext i; fin_cases i <;> rfl
  let τ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
      left_inv := fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hlower : (fun i : Fin 4 ↦ 1 - (m : K) - ![a₁, a₂, a₃, 1] i) =
      ![-(m : K), 1 - (m : K) - a₁, 1 - (m : K) - a₂, 1 - (m : K) - a₃] ∘ τ := by
    funext i; fin_cases i <;> simp [τ]
  have harg : (-1 : K) ^ (4 + 3 + 1) / z = z⁻¹ := by norm_num [one_div]
  rw [← hlhs, hrev, hpref, hupper, hlower, harg, terminatingGeneralized_comp_perm_lower]

/-! ### 3. Weber–Erdélyi / Thomae Terminating `₃F₂(1)` Transformation -/

/-- **Pole-free Weber–Erdélyi / Thomae terminating `₃F₂(1)` identity** over an arbitrary commutative
ring `R`, proved by three applications of `Hypergeometric.sheppard_terminating_3F2_sum`. -/
theorem thomae_terminating_3F2_sum {R : Type*} [CommRing R] (n : ℕ) (b c d e : R) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval b * (ascPochhammer R k).eval c *
        (ascPochhammer R (n - k)).eval (d + k) * (ascPochhammer R (n - k)).eval (e + k) =
      ∑ k ∈ range (n + 1), (n.choose k : R) *
        (ascPochhammer R k).eval (d - b) * (ascPochhammer R k).eval (e - b) *
        (ascPochhammer R (n - k)).eval (d + e - b - c + k) *
        (ascPochhammer R (n - k)).eval b := by
  have hsign_split : ∀ k ≤ n, (-1 : R) ^ n * (-1 : R) ^ (n - k) = (-1 : R) ^ k := fun k hkn ↦ by
    rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul]; norm_num
  have hstep1 := sheppard_terminating_3F2_sum n b c d e
  have hstep2 : ∑ k ∈ range (n + 1), (n.choose k : R) *
        (ascPochhammer R k).eval b * (ascPochhammer R k).eval (d - c) *
        (ascPochhammer R (n - k)).eval (d + k) * (ascPochhammer R (n - k)).eval (e - b) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
        (ascPochhammer R k).eval (d - b) * (ascPochhammer R k).eval (d - c) *
        (ascPochhammer R (n - k)).eval (d + e - b - c + k) *
        (ascPochhammer R (n - k)).eval (d + k) := by
    calc _ = (-1 : R) ^ n * ∑ k ∈ range (n + 1), (n.choose k : R) * (-1 : R) ^ k *
            (ascPochhammer R k).eval (d - c) * (ascPochhammer R k).eval b *
            (ascPochhammer R (n - k)).eval (d + k) *
            (ascPochhammer R (n - k)).eval ((1 + b - e - n) + k) := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hrefl := TauCeti.ascPochhammer_eval_one_sub_sub_add (e - b) n k
          rw [show 1 - (e - b) - (n : R) + (k : R) = (1 + b - e - n) + k by ring] at hrefl
          rw [hrefl]
          calc (n.choose k : R) * (ascPochhammer R k).eval b * (ascPochhammer R k).eval (d - c) *
                  (ascPochhammer R (n - k)).eval (d + k) * (ascPochhammer R (n - k)).eval (e - b)
              = ((-1 : R) ^ k * (-1 : R) ^ k) * ((n.choose k : R) *
                  (ascPochhammer R k).eval b * (ascPochhammer R k).eval (d - c) *
                  (ascPochhammer R (n - k)).eval (d + k) *
                  (ascPochhammer R (n - k)).eval (e - b)) := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
            _ = ((-1 : R) ^ n * (-1 : R) ^ (n - k)) * (-1 : R) ^ k *
                  ((n.choose k : R) * (ascPochhammer R k).eval (d - c) *
                    (ascPochhammer R k).eval b * (ascPochhammer R (n - k)).eval (d + k) *
                    (ascPochhammer R (n - k)).eval (e - b)) := by
                rw [hsign_split k hkn]; ring
            _ = _ := by ring
      _ = (-1 : R) ^ n * ∑ k ∈ range (n + 1), (n.choose k : R) *
            (ascPochhammer R k).eval (d - c) * (ascPochhammer R k).eval (d - b) *
            (ascPochhammer R (n - k)).eval (d + k) *
            (ascPochhammer R (n - k)).eval ((1 + b - e - n) - (d - c)) := by
          rw [sheppard_terminating_3F2_sum n (d - c) b d (1 + b - e - n)]
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hrefl := TauCeti.ascPochhammer_eval_one_sub_sub_add (d + e - b - c + k) n k
          rw [show 1 - (d + e - b - c + (k : R)) - (n : R) + (k : R) =
              (1 + b - e - n) - (d - c) by ring] at hrefl
          rw [hrefl]
          calc (-1 : R) ^ n * ((n.choose k : R) * (ascPochhammer R k).eval (d - c) *
                  (ascPochhammer R k).eval (d - b) * (ascPochhammer R (n - k)).eval (d + k) *
                  ((-1 : R) ^ (n - k) * (ascPochhammer R (n - k)).eval (d + e - b - c + k)))
              = ((-1 : R) ^ n * (-1 : R) ^ (n - k)) * ((n.choose k : R) *
                  (ascPochhammer R k).eval (d - b) * (ascPochhammer R k).eval (d - c) *
                  (ascPochhammer R (n - k)).eval (d + e - b - c + k) *
                  (ascPochhammer R (n - k)).eval (d + k)) := by ring
            _ = _ := by rw [hsign_split k hkn]; ring
  have hstep3 := sheppard_terminating_3F2_sum n (d - b) (d - c) (d + e - b - c) d
  rw [show d + e - b - c - (d - c) = e - b by ring, show d - (d - b) = b by ring] at hstep3
  exact hstep1.trans (hstep2.trans hstep3)

/-- **Weber–Erdélyi / Thomae terminating `₃F₂(1)` transformation** over any characteristic-zero
field `K`: when `(b)_n`, `(d)_n`, `(e)_n`, and `(d + e - b - c)_n` are nonzero,
`₃F₂(-n, b, c; d, e; 1) = ((b)_n * (d + e - b - c)_n) / ((d)_n * (e)_n) *`
`₃F₂(d - b, e - b, -n; d + e - b - c, 1 - b - n; 1)`. -/
theorem terminatingGeneralized_thomae_3F2
    {K : Type*} [Field K] [CharZero K] (n : ℕ) (b c d e : K)
    (hb : (ascPochhammer K n).eval b ≠ 0)
    (hd : (ascPochhammer K n).eval d ≠ 0)
    (he : (ascPochhammer K n).eval e ≠ 0)
    (hdebc : (ascPochhammer K n).eval (d + e - b - c) ≠ 0) :
    terminatingGeneralized n ![-(n : K), b, c] ![d, e] 1 =
      ((ascPochhammer K n).eval b * (ascPochhammer K n).eval (d + e - b - c)) /
        ((ascPochhammer K n).eval d * (ascPochhammer K n).eval e) *
      terminatingGeneralized n ![d - b, e - b, -(n : K)]
        ![d + e - b - c, 1 - b - (n : K)] 1 := by
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
      left_inv := fun i ↦ by fin_cases i <;> rfl,
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hperm : (![d - b, e - b, -(n : K)] : Fin 3 → K) = ![-(n : K), d - b, e - b] ∘ σ := by
    funext i; fin_cases i <;> rfl
  rw [hperm, terminatingGeneralized_comp_perm_upper, div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero hd he), terminatingGeneralized_def, terminatingGeneralized_def,
    sum_mul, mul_sum]
  have hlhs : ∑ k ∈ range (n + 1),
        generalizedCoeff ![-(n : K), b, c] ![d, e] 1 k *
          ((ascPochhammer K n).eval d * (ascPochhammer K n).eval e) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (-1 : K) ^ k *
        (ascPochhammer K k).eval b * (ascPochhammer K k).eval c *
        (ascPochhammer K (n - k)).eval (d + k) * (ascPochhammer K (n - k)).eval (e + k) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdk : (ascPochhammer K k).eval d ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hd
    have hek : (ascPochhammer K k).eval e ≠ 0 := TauCeti.ascPochhammer_eval_ne_zero_of_le hkn he
    have hds : (ascPochhammer K n).eval d =
        (ascPochhammer K k).eval d * (ascPochhammer K (n - k)).eval (d + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hes : (ascPochhammer K n).eval e =
        (ascPochhammer K k).eval e * (ascPochhammer K (n - k)).eval (e + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hneg : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) := by
      rw [TauCeti.ascPochhammer_eval_neg_natCast]; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [hds, hes, hneg]
    field_simp [hkf, hdk, hek]
  have hrhs : ∑ k ∈ range (n + 1),
        ((ascPochhammer K n).eval b * (ascPochhammer K n).eval (d + e - b - c)) *
          generalizedCoeff ![-(n : K), d - b, e - b] ![d + e - b - c, 1 - b - (n : K)] 1 k =
      ∑ k ∈ range (n + 1), (n.choose k : K) *
        (ascPochhammer K k).eval (d - b) * (ascPochhammer K k).eval (e - b) *
        (ascPochhammer K (n - k)).eval (d + e - b - c + k) *
        (ascPochhammer K (n - k)).eval b := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hdebck : (ascPochhammer K k).eval (d + e - b - c) ≠ 0 :=
      TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hdebc
    have hbk : (ascPochhammer K k).eval (1 - b - (n : K)) ≠ 0 := by
      simpa only [show 1 - (n : K) - b = 1 - b - (n : K) by ring] using
        ascPochhammer_eval_one_sub_nat_sub_ne_zero hkn hb
    have hdebcs : (ascPochhammer K n).eval (d + e - b - c) =
        (ascPochhammer K k).eval (d + e - b - c) *
          (ascPochhammer K (n - k)).eval (d + e - b - c + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkn, TauCeti.ascPochhammer_add_eval]
    have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hbs : (ascPochhammer K n).eval b =
        (-1 : K) ^ k * ((ascPochhammer K k).eval (1 - b - (n : K)) *
          (ascPochhammer K (n - k)).eval b) := by
      have hmul := ascPochhammer_eval_one_sub_nat_sub_mul hkn b
      rw [show 1 - (n : K) - b = 1 - b - (n : K) by ring] at hmul
      calc (ascPochhammer K n).eval b
          = (-1 : K) ^ k * ((-1 : K) ^ k * (ascPochhammer K n).eval b) := by
            rw [← mul_assoc, hsq, one_mul]
        _ = _ := by rw [← hmul]
    have hneg : (ascPochhammer K k).eval (-(n : K)) =
        (-1 : K) ^ k * (n.choose k : K) * (k ! : K) := by
      rw [TauCeti.ascPochhammer_eval_neg_natCast]; ring
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    rw [hdebcs, hbs, hneg]
    field_simp [hkf, hdebck, hbk]
    linear_combination ((n.choose k : K) * (ascPochhammer K k).eval (d - b) *
      (ascPochhammer K k).eval (e - b) *
      (ascPochhammer K (n - k)).eval (d + e - b - c + k) *
      (ascPochhammer K (n - k)).eval b) * hsq
  rw [hlhs, hrhs, thomae_terminating_3F2_sum]

end Hypergeometric

/-! ### 4. Formal Binomial Series, Srivastava–Manocha `₃F₂`, and Lagrange–Bürmann Jacobi -/

namespace PowerSeries

section BinomialSeries

variable {K : Type*} [Field K] [CharZero K]

/-- Rising-Pochhammer representation of the `k`-th coefficient of
`(PowerSeries.binomialSeries K α).rescale (-1)`:
`(-1)^k * Ring.choose α k = (-α)_k / k!`. -/
theorem coeff_rescale_neg_one_binomialSeries_eq_ascPochhammer_div_factorial
    (α : K) (k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.binomialSeries K α).rescale (-1 : K)) =
      (ascPochhammer K k).eval (-α) / (k ! : K) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : (-1 : K) ^ k * Ring.choose α k * (k ! : K) = (ascPochhammer K k).eval (-α) :=
      (eq_div_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ih
    have hchoose : ((k + 1 : ℕ) : K) * Ring.choose α (k + 1) = Ring.choose α k * (α - k) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose α (Nat.le_add_right k 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : K) ^ k * (k ! : K) * (-hchoose) + (-α + (k : K)) * hprev

omit [CharZero K] in
private lemma laurentSeries_coeff_zero_coe_mul_single (f g : PowerSeries K) (n : ℕ) :
    (((f : LaurentSeries K) * (g : LaurentSeries K) *
        HahnSeries.single (-(n : ℤ)) 1).coeff 0) = PowerSeries.coeff n (f * g) := by
  have hcast : (f : LaurentSeries K) * (g : LaurentSeries K) =
      ((f * g : PowerSeries K) : LaurentSeries K) :=
    (map_mul (HahnSeries.ofPowerSeries ℤ K) f g).symm
  rw [hcast, HahnSeries.coeff_mul_single, sub_neg_eq_add, zero_add, mul_one,
    LaurentSeries.coeff_coe_powerSeries]

/-- **Srivastava–Manocha `₃F₂` generating-function coefficient identity**: for `a b c lam z : K`
and `n : ℕ` with `(c)_n ≠ 0` and `(lam)_n ≠ 0`, the `n`-th formal power-series coefficient of
`(1 - X)^(-lam) * ₂F₁(a, b; c; z X)` equals `((lam)_n / n!) * ₃F₂(-n, a, b; c, 1 - n - lam; z)`. -/
theorem coeff_rescale_neg_one_binomialSeries_mul_eq_terminatingGeneralized
    (a b c lam z : K) (n : ℕ)
    (hc : (ascPochhammer K n).eval c ≠ 0)
    (hlam : (ascPochhammer K n).eval lam ≠ 0) :
    PowerSeries.coeff n
        ((PowerSeries.binomialSeries K (-lam)).rescale (-1 : K) *
          PowerSeries.mk (fun k ↦
            ((ascPochhammer K k).eval a * (ascPochhammer K k).eval b * z ^ k) /
              ((k ! : K) * (ascPochhammer K k).eval c))) =
      ((ascPochhammer K n).eval lam / (n ! : K)) *
        Hypergeometric.terminatingGeneralized n ![-(n : K), a, b] ![c, 1 - (n : K) - lam] z := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← sum_range_reflect _ (n + 1), Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  simp only [hsub1, hsub2, coeff_rescale_neg_one_binomialSeries_eq_ascPochhammer_div_factorial,
    neg_neg, PowerSeries.coeff_mk]
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hck : (ascPochhammer K k).eval c ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le hkn hc
  have hlamk : (ascPochhammer K k).eval (1 - (n : K) - lam) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_one_sub_nat_sub_ne_zero hkn hlam
  have hlam_split : (ascPochhammer K n).eval lam =
      (-1 : K) ^ k * ((ascPochhammer K k).eval (1 - (n : K) - lam) *
        (ascPochhammer K (n - k)).eval lam) := by
    rw [Hypergeometric.ascPochhammer_eval_one_sub_nat_sub_mul hkn lam, ← mul_assoc, ← mul_pow]
    simp
  have hnegn : (ascPochhammer K k).eval (-(n : K)) * ((n - k)! : K) =
      (-1 : K) ^ k * (n ! : K) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer K (n : K) k,
      descPochhammer_eval_eq_descFactorial, mul_assoc]
    have hdesc : (n.descFactorial k : K) * ((n - k)! : K) = (n ! : K) := by
      exact_mod_cast (by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k !),
          Nat.choose_mul_factorial_mul_factorial hkn] : n.descFactorial k * (n - k)! = n !)
    rw [hdesc]
  have hsq : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hlam_split]
  field_simp [hnf, hkf, hnkf, hck, hlamk]
  calc (ascPochhammer K (n - k)).eval lam * (ascPochhammer K k).eval a *
          (ascPochhammer K k).eval b * z ^ k * (n ! : K)
      = (ascPochhammer K (n - k)).eval lam * (ascPochhammer K k).eval a *
          (ascPochhammer K k).eval b * z ^ k * ((-1 : K) ^ k * ((-1 : K) ^ k * (n ! : K))) := by
          rw [← mul_assoc ((-1 : K) ^ k), hsq, one_mul]
    _ = _ := by rw [← hnegn]; ring

/-- **`LaurentSeries` constant-term form of the Srivastava–Manocha `₃F₂` generating identity**:
multiplying `(1 - X)^(-lam) * ₂F₁(a, b; c; z X)` in `LaurentSeries K` (`HahnSeries ℤ K`) by
`HahnSeries.single (-(n : ℤ)) 1` extracts `((lam)_n / n!) * ₃F₂(-n, a, b; c, 1 - n - lam; z)` as
its constant term (`coeff ... 0`). -/
theorem laurentSeries_coeff_zero_rescale_neg_one_binomialSeries_mul_single
    (a b c lam z : K) (n : ℕ)
    (hc : (ascPochhammer K n).eval c ≠ 0)
    (hlam : (ascPochhammer K n).eval lam ≠ 0) :
    ((((PowerSeries.binomialSeries K (-lam)).rescale (-1 : K) : LaurentSeries K) *
        (PowerSeries.mk (fun k ↦
          ((ascPochhammer K k).eval a * (ascPochhammer K k).eval b * z ^ k) /
            ((k ! : K) * (ascPochhammer K k).eval c)) : LaurentSeries K) *
        HahnSeries.single (-(n : ℤ)) 1).coeff 0) =
      ((ascPochhammer K n).eval lam / (n ! : K)) *
        Hypergeometric.terminatingGeneralized n ![-(n : K), a, b] ![c, 1 - (n : K) - lam] z := by
  rw [laurentSeries_coeff_zero_coe_mul_single]
  exact coeff_rescale_neg_one_binomialSeries_mul_eq_terminatingGeneralized a b c lam z n hc hlam

/-- **Lagrange–Bürmann shifted Jacobi generating-function coefficient**: for all `α β x : K` and
`n : ℕ`, the `n`-th coefficient of `(1 + ((x + 1)/2) X)^α * (1 + ((x - 1)/2) X)^β` equals
`(Polynomial.jacobiPoly K (α - n) (β - n) n).eval x`. -/
theorem coeff_rescale_binomialSeries_mul_eq_jacobiPoly (α β x : K) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.binomialSeries K α).rescale ((x + 1) / 2) *
          (PowerSeries.binomialSeries K β).rescale ((x - 1) / 2)) =
      (Polynomial.jacobiPoly K (α - (n : K)) (β - (n : K)) n).eval x := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.jacobiPoly_def, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    sub_add_cancel, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  ring

/-- **`LaurentSeries` constant-term form of the Lagrange–Bürmann shifted Jacobi identity**:
multiplying the rescaled formal binomial product in `LaurentSeries K` by
`HahnSeries.single (-(n : ℤ)) 1` extracts `(Polynomial.jacobiPoly K (α - n) (β - n) n).eval x` at
degree `0`. -/
theorem laurentSeries_coeff_zero_rescale_binomialSeries_mul_single (α β x : K) (n : ℕ) :
    ((((PowerSeries.binomialSeries K α).rescale ((x + 1) / 2) : LaurentSeries K) *
        ((PowerSeries.binomialSeries K β).rescale ((x - 1) / 2) : LaurentSeries K) *
        HahnSeries.single (-(n : ℤ)) 1).coeff 0) =
      (Polynomial.jacobiPoly K (α - (n : K)) (β - (n : K)) n).eval x := by
  rw [laurentSeries_coeff_zero_coe_mul_single, coeff_rescale_binomialSeries_mul_eq_jacobiPoly]

end BinomialSeries

end PowerSeries

/-! ### 5. Pfaff-Transformed Jacobi Evaluation -/

namespace Polynomial

section JacobiPfaff

private lemma factorial_mul_choose_eq_ascPochhammer_eval {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ringChoose_sub_mul_ascPochhammer_eq {K : Type*} [Field K] [CharZero K]
    (α : K) {j n : ℕ} (hjn : j ≤ n) :
    Ring.choose (α + n) (n - j) * (ascPochhammer K j).eval (α + 1) =
      Ring.choose (α + n) n * (n.descFactorial j : K) := by
  have hnj_ne : ((n - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
  have hdesc : (n.descFactorial j : K) * ((n - j)! : K) = (n ! : K) := by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j !),
        Nat.choose_mul_factorial_mul_factorial hjn] : n.descFactorial j * (n - j)! = n !)
  have hc_split : (ascPochhammer K j).eval (α + 1) *
      (((n - j)! : K) * Ring.choose (α + n) (n - j)) = (n ! : K) * Ring.choose (α + n) n := by
    rw [show α + n = (α + 1) + n - 1 by ring, factorial_mul_choose_eq_ascPochhammer_eval (α + 1) n,
      show (α + 1) + n - 1 = (α + 1 + j) + ((n - j : ℕ) : K) - 1 by
        rw [Nat.cast_sub hjn]; ring,
      factorial_mul_choose_eq_ascPochhammer_eval (α + 1 + j) (n - j),
      ← TauCeti.ascPochhammer_add_eval (α + 1) j (n - j), Nat.add_sub_of_le hjn]
  refine mul_right_cancel₀ hnj_ne ?_
  rw [mul_comm (Ring.choose (α + n) (n - j)), mul_assoc _ _ ((n - j)! : K),
    mul_comm _ ((n - j)! : K), hc_split, ← hdesc]
  ring

private lemma ascPochhammer_eval_ne_zero_of_forall_lt {K : Type*} [Field K]
    {u : K} {n : ℕ} (hu : ∀ k < n, u + k ≠ 0) :
    (ascPochhammer K n).eval u ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hku⟩
  exact hu k hk (by linear_combination hku)

/-- **Pfaff-transformed hypergeometric evaluation of `Polynomial.jacobiPoly`**: when `x + 1 ≠ 0`
and `α + 1 + k ≠ 0` for all `k < n`, `P_n^{(α, β)}(x)` equals
`Ring.choose (n + α) n * ((x + 1) / 2)^n * ₂F₁(-n, -n - β; α + 1; (x - 1) / (x + 1))`. -/
theorem jacobiPoly_eval_eq_terminatingGeneralized_pfaff
    {K : Type*} [Field K] [CharZero K] (α β x : K) (n : ℕ)
    (hx : x + 1 ≠ 0) (hα : ∀ k < n, α + 1 + k ≠ 0) :
    (Polynomial.jacobiPoly K α β n).eval x =
      Ring.choose (n + α) n * ((x + 1) / 2) ^ n *
        Hypergeometric.terminatingGeneralized n ![-(n : K), -(n : K) - β] ![α + 1]
          ((x - 1) / (x + 1)) := by
  have hαn : (ascPochhammer K n).eval (α + 1) ≠ 0 := ascPochhammer_eval_ne_zero_of_forall_lt hα
  rw [Polynomial.jacobiPoly_def, eval_finsetSum, ← sum_range_reflect _ (n + 1),
    Hypergeometric.terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  have hsub2 : n - (n - j) = j := by omega
  simp only [hsub1, hsub2, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hαj : (ascPochhammer K j).eval (α + 1) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero_of_le hjn hαn
  have hneg_n : (ascPochhammer K j).eval (-(n : K)) = (-1 : K) ^ j * (n.descFactorial j : K) := by
    rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hβ_eq : (ascPochhammer K j).eval (-(n : K) - β) =
      (-1 : K) ^ j * Ring.choose (β + n) j * (j ! : K) := by
    have hc := PowerSeries.coeff_rescale_neg_one_binomialSeries_eq_ascPochhammer_div_factorial
      (β + n) j
    rw [PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      show -(β + (n : K)) = -(n : K) - β by ring] at hc
    exact ((eq_div_iff hjf).mp hc).symm
  have hnum := ringChoose_sub_mul_ascPochhammer_eq α hjn
  have hx_pow : ((2 : K)⁻¹ * (x - 1)) ^ j * ((2 : K)⁻¹ * (x + 1)) ^ (n - j) =
      ((x + 1) / 2) ^ n * ((x - 1) / (x + 1)) ^ j := by
    have hsplit : (x + 1) ^ n = (x + 1) ^ (n - j) * (x + 1) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    have h2n : (2 : K) ^ n = (2 : K) ^ j * (2 : K) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    rw [div_pow, div_pow, mul_pow, mul_pow, inv_pow, inv_pow, hsplit, h2n]
    field_simp [pow_ne_zero j hx, pow_ne_zero j (two_ne_zero' K),
      pow_ne_zero (n - j) (two_ne_zero' K)]
  have hsq : (-1 : K) ^ j * (-1 : K) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [mul_assoc (Ring.choose (α + n) (n - j) * Ring.choose (β + n) j), hx_pow, hneg_n, hβ_eq,
    show (n : K) + α = α + n by ring]
  field_simp [hjf, hαj]
  calc Ring.choose (α + n) (n - j) * Ring.choose (β + n) j * ((x - 1) / (x + 1)) ^ j *
          (ascPochhammer K j).eval (α + 1)
      = (Ring.choose (α + n) (n - j) * (ascPochhammer K j).eval (α + 1)) *
          Ring.choose (β + n) j * ((x - 1) / (x + 1)) ^ j *
          ((-1 : K) ^ j * (-1 : K) ^ j) := by rw [hsq]; ring
    _ = _ := by rw [hnum]; ring

end JacobiPfaff

end Polynomial

/-! ### 6. Concrete Non-Vacuity and Benchmark Evaluations -/

namespace Hypergeometric

/-- Concrete non-Saalschützian benchmark for `Hypergeometric.terminatingGeneralized_thomae_3F2` at
`n = 2`, `(b, c, d, e) = (1, 2, 3, 4)` over `ℚ`, where both sides equal `43 / 60`. -/
theorem terminatingGeneralized_thomae_3F2_witness_rat :
    terminatingGeneralized 2 ![-(2 : ℚ), 1, 2] ![3, 4] 1 = 43 / 60 ∧
      ((ascPochhammer ℚ 2).eval 1 * (ascPochhammer ℚ 2).eval (3 + 4 - 1 - 2)) /
        ((ascPochhammer ℚ 2).eval 3 * (ascPochhammer ℚ 2).eval 4) *
      terminatingGeneralized 2 ![(3 : ℚ) - 1, 4 - 1, -(2 : ℚ)]
        ![3 + 4 - 1 - 2, 1 - 1 - (2 : ℚ)] 1 = 43 / 60 := by
  have hval : terminatingGeneralized 2 ![-(2 : ℚ), 1, 2] ![3, 4] 1 = 43 / 60 := by
    rw [terminatingGeneralized_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]
    norm_num
  have hp : ∀ x : ℚ, (ascPochhammer ℚ 2).eval x = x * (x + 1) := fun x ↦ by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one]; ring
  have hth := terminatingGeneralized_thomae_3F2 (K := ℚ) 2 1 2 3 4
    (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  exact ⟨hval, hth.symm.trans hval⟩

/-- Concrete degree-`1` `_5F_4` partial-sum reversal benchmark over `ℚ` at
`(a₁, a₂, a₃) = (1, 2, 3)`, `(b₁, b₂, b₃) = (2, 3, 4)`, `z = 2`, evaluating to `3 / 2`. -/
theorem sum_range_pochhammer_three_three_witness_rat :
    (((ascPochhammer ℚ 1).eval 1 * (ascPochhammer ℚ 1).eval 2 * (ascPochhammer ℚ 1).eval 3) /
        ((ascPochhammer ℚ 1).eval 2 * (ascPochhammer ℚ 1).eval 3 * (ascPochhammer ℚ 1).eval 4)) *
      (2 : ℚ) ^ 1 *
      terminatingGeneralized 1
        ![-(1 : ℚ), 1, 1 - (1 : ℚ) - 2, 1 - (1 : ℚ) - 3, 1 - (1 : ℚ) - 4]
        ![-(1 : ℚ), 1 - (1 : ℚ) - 1, 1 - (1 : ℚ) - 2, 1 - (1 : ℚ) - 3]
        (2 : ℚ)⁻¹ = 3 / 2 := by
  have hp : ∀ x : ℚ, (ascPochhammer ℚ 1).eval x = x := fun x ↦ by simp
  have hrev := sum_range_pochhammer_three_three_eq_terminatingGeneralized (K := ℚ) 1
    1 2 3 2 3 4 (z := 2) (by norm_num)
    (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by rw [hp]; norm_num)
    (by rw [hp]; norm_num) (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  simp only [Nat.cast_one] at hrev
  rw [← hrev, sum_range_succ, sum_range_one]
  simp only [ascPochhammer_zero, eval_one, hp]
  norm_num

end Hypergeometric

namespace Polynomial

/-- Concrete degree-`2` Pfaff-transformed Jacobi benchmark over `ℚ` at `α = 1`, `β = 2`, `n = 2`,
and `x = 3`, where `(jacobiPoly ℚ 1 2 2).eval 3 = 42` and the Pfaff `₂F₁` factor equals `7 / 2`. -/
theorem jacobiPoly_eval_pfaff_witness_rat :
    (jacobiPoly ℚ 1 2 2).eval 3 = 42 ∧
      Hypergeometric.terminatingGeneralized 2 ![-(2 : ℚ), -(2 : ℚ) - 2] ![1 + 1]
          ((3 - 1) / (3 + 1)) = 7 / 2 := by
  have h2f1 : Hypergeometric.terminatingGeneralized 2 ![-(2 : ℚ), -(2 : ℚ) - 2] ![1 + 1]
      ((3 - 1) / (3 + 1)) = 7 / 2 := by
    rw [Hypergeometric.terminatingGeneralized_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_succ_eval, ascPochhammer_zero,
      eval_one]
    norm_num
  have hα : ∀ k : ℕ, k < 2 → (1 : ℚ) + 1 + (k : ℚ) ≠ 0 := fun k _ ↦ by positivity
  have hpf := jacobiPoly_eval_eq_terminatingGeneralized_pfaff (K := ℚ) 1 2 3 2
    (by norm_num) hα
  have hch : Ring.choose ((2 : ℚ) + 1) 2 = 3 := by
    have h : ((3 : ℕ) : ℚ) = (2 : ℚ) + 1 := by norm_num
    rw [← h, Ring.choose_natCast]; norm_num
  push_cast at hpf
  rw [h2f1, hch] at hpf
  exact ⟨by norm_num at hpf ⊢; exact hpf, h2f1⟩

end Polynomial
