module

public import PaperLib.Combinatorics.Young.HookPolynomial
public import PaperLib.RingTheory.PowerSeries.BinomialEuler
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative

import PaperLib.Combinatorics.Young.CoreSeries
import PaperLib.Combinatorics.Young.DysonMacdonald
import PaperLib.Dynamics.FixedPoints.DoldCongruence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.Rat

/-!
# Nekrasov–Okounkov Hook-Length Formula and Logarithmic Euler Recurrence

This module formalizes the logarithmic-derivative recurrence for constant-exponent formal Euler
products in `PowerSeries.eulerProdBinomial`, verifies the small-degree specializations and
sharpness separations for Nekrasov–Okounkov polynomials, proves the Nekrasov–Okounkov
hook-length formula unconditionally under standard Lean axioms via Dyson–Macdonald–Han
specializations at $z = -t^2$ ($t \ge 1$) and rational polynomial interpolation, and derives its
scalar, generating-series, divisor-sum recurrence, partition-expansion, and specialization
corollaries.

## Main declarations

* `PowerSeries.X_mul_derivative_invOneSubPowBinomial`: logarithmic-derivative differential
  equation for `(1 - X) ^ (-r)`.
* `PowerSeries.mul_coeff_succ_eulerProdBinomial_const`: divisor-sum recurrence for the
  coefficients of `PowerSeries.eulerProdBinomial (fun _ ↦ r)` in any binomial ring.
* `Nat.Partition.coeff_zero_eulerProdBinomial_add_one`,
  `Nat.Partition.coeff_one_eulerProdBinomial_add_one`,
  `Nat.Partition.coeff_two_eulerProdBinomial_add_one`: base cases for `n = 0, 1, 2`.
* `Nat.Partition.nekrasovOkounkovPoly_one_ne_coeff_one_eulerProdBinomial_X`,
  `Nat.Partition.signedHookSum_one_ne_coeff_one_eulerProdBinomial_add_one`,
  `Nat.Partition.linearHookSum_two_ne_coeff_two_eulerProdBinomial`: sharpness witnesses.
* `Nat.Partition.nekrasov_okounkov_hookLength_formula`: unconditional proof of the
  Nekrasov–Okounkov hook-length identity over any commutative `ℚ`-algebra `R` with
  `BinomialRing R[X]`.
* `Nat.Partition.nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial`,
  `Nat.Partition.eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial`,
  `Nat.Partition.powerSeries_eval_nekrasovOkounkovPoly_eq_eulerProdBinomial`,
  `Nat.Partition.mul_nekrasovOkounkovPoly_succ`,
  `Nat.Partition.nekrasovOkounkovPoly_eq_sum_partitionMultichooseProd`,
  `Nat.Partition.eval_neg_one_nekrasovOkounkovPoly_eq_one_sub_one`: coefficientwise, scalar,
  generating-series, divisor-sum recurrence, partition-multichoose, and `z = -1` corollaries.

## References

* Bernhard Heim, Markus Neuhauser, with an appendix by Ken Ono, *Dominant Zeros of
  Nekrasov--Okounkov Polynomials*, arXiv:2606.15394 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace PowerSeries

private lemma coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (k : ℕ) :
    coeff k (X * derivative f) = (k : R) * coeff k f := by
  rcases k with _ | k
  · rw [mul_comm, coeff_zero_mul_X, Nat.cast_zero, zero_mul]
  · rw [mul_comm, coeff_succ_mul_X, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma X_mul_derivative_expand {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) (f : R⟦X⟧) :
    X * derivative (expand m hm f) = (m : ℕ) • expand m hm (X * derivative f) := by
  ext k
  rw [coeff_X_mul_derivative, coeff_expand, map_nsmul, nsmul_eq_mul, coeff_expand]
  split_ifs with hmk
  · rcases hmk with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), coeff_X_mul_derivative]
    push_cast
    ring
  · rw [mul_zero, mul_zero]

private lemma nsmul_expand_one_sub_log {R : Type*} [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (m : ℕ) • expand m hm (mk fun k ↦ if k = 0 then (0 : R) else 1) =
      mk fun k ↦ if k = 0 then (0 : R) else if m ∣ k then (m : R) else 0 := by
  ext k
  rw [map_nsmul, nsmul_eq_mul, coeff_expand, coeff_mk, coeff_mk]
  rcases k with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with hmk hdiv
    · have hpos : 0 < (k + 1) / m :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hmk) (Nat.pos_of_ne_zero hm)
      exact absurd hdiv hpos.ne'
    · exact mul_one _
    · exact mul_zero _

private lemma X_mul_derivative_prod {ι R : Type*} [CommRing R] (s : Finset ι)
    (f g : ι → R⟦X⟧) (h : ∀ i ∈ s, X * derivative (f i) = g i * f i) :
    X * derivative (∏ i ∈ s, f i) = (∑ i ∈ s, g i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, derivative_one, mul_zero, zero_mul]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, derivative.leibniz, smul_eq_mul, smul_eq_mul,
      mul_add, mul_left_comm X (f a), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi),
      mul_left_comm X (∏ i ∈ s, f i), h a (Finset.mem_insert_self a s)]
    ring

/-- Logarithmic-derivative identity for `(1 - X) ^ (-r)`:
`X * derivative (invOneSubPowBinomial r) = (C r * ∑ k ≥ 1, X^k) * invOneSubPowBinomial r`. -/
theorem X_mul_derivative_invOneSubPowBinomial {R : Type*} [CommRing R] [BinomialRing R] (r : R) :
    X * derivative (invOneSubPowBinomial r) =
      (C r * mk (fun k ↦ if k = 0 then (0 : R) else 1)) * invOneSubPowBinomial r := by
  ext n
  rw [coeff_X_mul_derivative, coeff_invOneSubPowBinomial]
  rcases n with _ | m
  · simp [coeff_mul]
  · rw [Nat.cast_succ, Ring.succ_mul_multichoose_eq_sum, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (C r * mk fun k ↦ if k = 0 then (0 : R) else 1) *
          coeff b (invOneSubPowBinomial r))]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [coeff_C_mul, mul_comm]

private lemma X_mul_derivative_invOneSubXPowBinomial {R : Type*} [CommRing R] [BinomialRing R]
    (m : ℕ) (hm : m ≠ 0) (r : R) :
    X * derivative (invOneSubXPowBinomial m hm r) =
      (C r * mk (fun k ↦ if k = 0 then (0 : R) else if m ∣ k then (m : R) else 0)) *
        invOneSubXPowBinomial m hm r := by
  rw [invOneSubXPowBinomial_def, X_mul_derivative_expand m hm,
    X_mul_derivative_invOneSubPowBinomial, map_mul, map_mul, expand_C, ← invOneSubXPowBinomial_def,
    ← smul_mul_assoc, ← mul_smul_comm, nsmul_expand_one_sub_log m hm]

private lemma sum_range_coeff_log_factor {R : Type*} [CommRing R] (n k : ℕ) (hk1 : 1 ≤ k)
    (hkn : k ≤ n + 1) :
    (∑ j ∈ Finset.range (n + 1),
      if j + 1 ∣ k then ((j + 1 : ℕ) : R) else 0) = (ArithmeticFunction.sigma 1 k : R) := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  have hshift :
      (∑ j ∈ Finset.range (n + 1), if j + 1 ∣ k then ((j + 1 : ℕ) : R) else 0) =
        ∑ d ∈ Finset.Icc 1 (n + 1), if d ∣ k then (d : R) else 0 := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun d hd ↦ ⟨d - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega),
        by have := Finset.mem_Icc.mp hd; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  refine ⟨fun h ↦ ⟨h.2, by omega⟩, fun h ↦ ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at h
  have hd_le : d ≤ k := Nat.le_of_dvd (by omega) h.1
  exact ⟨⟨hd_pos, le_trans hd_le hkn⟩, h.1⟩

/-- Logarithmic-derivative divisor-sum recurrence for the constant-exponent formal Euler product
`PowerSeries.eulerProdBinomial (fun _ ↦ r)` in any commutative binomial ring. -/
theorem mul_coeff_succ_eulerProdBinomial_const {R : Type*} [CommRing R] [BinomialRing R]
    (r : R) (n : ℕ) :
    ((n + 1 : ℕ) : R) * coeff (n + 1) (eulerProdBinomial (fun _ : ℕ ↦ r)) =
      r * ∑ k ∈ Finset.Icc 1 (n + 1),
        (ArithmeticFunction.sigma 1 k : R) *
          coeff (n + 1 - k) (eulerProdBinomial (fun _ : ℕ ↦ r)) := by
  let P : R⟦X⟧ := ∏ j ∈ Finset.range (n + 1),
    invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) r
  let a : ℕ → R⟦X⟧ := fun j ↦
    mk fun k ↦ if k = 0 then (0 : R) else if j + 1 ∣ k then ((j + 1 : ℕ) : R) else 0
  have hP : X * derivative P = (C r * ∑ j ∈ Finset.range (n + 1), a j) * P := by
    have hprod := X_mul_derivative_prod (Finset.range (n + 1))
      (fun j ↦ invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) r)
      (fun j ↦ C r * a j)
      fun j _ ↦ X_mul_derivative_invOneSubXPowBinomial (j + 1) (Nat.succ_ne_zero j) r
    simpa only [Finset.mul_sum] using hprod
  have hcoeff := congrArg (coeff (n + 1)) hP
  rw [coeff_X_mul_derivative, ← coeff_eulerProdBinomial_eq_coeff_prod (fun _ : ℕ ↦ r) le_rfl,
    mul_assoc, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k t ↦ coeff k (∑ j ∈ Finset.range (n + 1), a j) * coeff t P),
    Finset.sum_range_succ'] at hcoeff
  have h0 : coeff 0 (∑ j ∈ Finset.range (n + 1), a j) = 0 := by
    simp [a]
  rw [h0, zero_mul, add_zero] at hcoeff
  rw [hcoeff]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Finset.mem_range.mp hj⟩)
    (fun _ _ _ _ h ↦ Nat.succ.inj h)
    (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    (fun j hj ↦ ?_)
  have hj_lt : j < n + 1 := Finset.mem_range.mp hj
  have ha_coeff : coeff (j + 1) (∑ i ∈ Finset.range (n + 1), a i) =
      (ArithmeticFunction.sigma 1 (j + 1) : R) := by
    rw [map_sum]
    simp only [a, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    exact sum_range_coeff_log_factor n (j + 1) (Nat.succ_pos j) hj_lt
  have hP_coeff : coeff (n + 1 - (j + 1)) P =
      coeff (n + 1 - (j + 1)) (eulerProdBinomial (fun _ : ℕ ↦ r)) :=
    (coeff_eulerProdBinomial_eq_coeff_prod (fun _ : ℕ ↦ r) (Nat.sub_le (n + 1) (j + 1))).symm
  rw [ha_coeff, hP_coeff]

end PowerSeries

namespace Nat.Partition

attribute [local instance] TauCeti.moduleNNRat in
private lemma exists_binomialRing_polynomial (R : Type*) [CommRing R] [Algebra ℚ R] :
    Nonempty (BinomialRing R[X]) :=
  ⟨inferInstance⟩

private lemma cancel_two_of_ratAlgebra {R : Type*} [CommRing R] [Algebra ℚ R] {p q : R[X]}
    (h : (2 : R[X]) * p = (2 : R[X]) * q) : p = q := by
  have hq : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  have hhalf : Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R[X]) = 1 := by
    rw [← map_ofNat (Polynomial.C : R →+* R[X]) 2, ← Polynomial.C_mul,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul, hq, map_one, Polynomial.C_1]
  calc
    p = (Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R[X])) * p := by rw [hhalf, one_mul]
    _ = Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) * ((2 : R[X]) * p) := mul_assoc _ _ _
    _ = Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) * ((2 : R[X]) * q) := by rw [h]
    _ = (Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R[X])) * q := (mul_assoc _ _ _).symm
    _ = q := by rw [hhalf, one_mul]

/-! ### Base cases under standard Lean axioms -/

/-- Base case `n = 0`: the constant term of `eulerProdBinomial (fun _ ↦ X + 1)` equals
`nekrasovOkounkovPoly R 0`. -/
theorem coeff_zero_eulerProdBinomial_add_one
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] :
    PowerSeries.coeff 0 (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) =
      nekrasovOkounkovPoly R 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_eulerProdBinomial,
    nekrasovOkounkovPoly_zero]

/-- Base case `n = 1`: the linear term of `eulerProdBinomial (fun _ ↦ X + 1)` equals
`nekrasovOkounkovPoly R 1`. -/
theorem coeff_one_eulerProdBinomial_add_one
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] :
    PowerSeries.coeff 1 (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) =
      nekrasovOkounkovPoly R 1 := by
  rw [PowerSeries.coeff_eulerProdBinomial, Fintype.sum_unique,
    Subsingleton.elim default (indiscrete 1),
    PowerSeries.partitionMultichooseProd_indiscrete _ (le_refl 1), nekrasovOkounkovPoly_one,
    add_comm]

/-- Base case `n = 2`: the quadratic term of `eulerProdBinomial (fun _ ↦ X + 1)` equals
`nekrasovOkounkovPoly R 2`, proved from the logarithmic-derivative recurrence. -/
theorem coeff_two_eulerProdBinomial_add_one
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] :
    PowerSeries.coeff 2 (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) =
      nekrasovOkounkovPoly R 2 := by
  have hrec := PowerSeries.mul_coeff_succ_eulerProdBinomial_const
    (Polynomial.X + (1 : R[X])) 1
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  have hc0 := coeff_zero_eulerProdBinomial_add_one R
  have hc1 := coeff_one_eulerProdBinomial_add_one R
  rw [nekrasovOkounkovPoly_zero] at hc0
  rw [nekrasovOkounkovPoly_one] at hc1
  rw [hIcc, Finset.sum_pair (by decide), hs1, hs2, Nat.cast_one, Nat.cast_ofNat,
    show 2 - 1 = 1 by decide, Nat.sub_self, hc1, hc0] at hrec
  have hq : (4 : ℚ) * (1 / 4 : ℚ) = 1 := by norm_num
  have hfour : (4 : R[X]) * Polynomial.C (algebraMap ℚ R (1 / 4 : ℚ)) = 1 := by
    rw [← map_ofNat (Polynomial.C : R →+* R[X]) 4, ← Polynomial.C_mul,
      ← map_ofNat (algebraMap ℚ R) 4, ← map_mul, hq, map_one, Polynomial.C_1]
  have hno : (2 : R[X]) * nekrasovOkounkovPoly R 2 =
      (Polynomial.X + 1) * (1 * (1 + Polynomial.X) + 3 * 1) := by
    rw [nekrasovOkounkovPoly_two]
    calc
      (2 : R[X]) * (2 * (1 + Polynomial.X) *
          (1 + Polynomial.C (algebraMap ℚ R (1 / 4 : ℚ)) * Polynomial.X))
          = (Polynomial.X + 1) *
              (4 + (4 * Polynomial.C (algebraMap ℚ R (1 / 4 : ℚ))) * Polynomial.X) := by ring
      _ = (Polynomial.X + 1) * (4 + 1 * Polynomial.X) := by rw [hfour]
      _ = (Polynomial.X + 1) * (1 * (1 + Polynomial.X) + 3 * 1) := by ring
  refine cancel_two_of_ratAlgebra ?_
  calc
    (2 : R[X]) * PowerSeries.coeff 2
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X])))
        = ((1 + 1 : ℕ) : R[X]) * PowerSeries.coeff (1 + 1)
            (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) := by
          norm_num
    _ = (Polynomial.X + 1) * (1 * (1 + Polynomial.X) + 3 * 1) := hrec
    _ = (2 : R[X]) * nekrasovOkounkovPoly R 2 := hno.symm

/-! ### Sharpness theorems under standard Lean axioms -/

/-- Exponent-shift sharpness at `n = 1`: replacing `z + 1` by `z` in the Euler product exponent
fails already in degree `1` (`1 + X ≠ X`). -/
theorem nekrasovOkounkovPoly_one_ne_coeff_one_eulerProdBinomial_X
    (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] [BinomialRing R[X]] :
    nekrasovOkounkovPoly R 1 ≠
      PowerSeries.coeff 1 (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (Polynomial.X : R[X]))) := by
  rw [nekrasovOkounkovPoly_one, PowerSeries.coeff_eulerProdBinomial, Fintype.sum_unique,
    Subsingleton.elim default (indiscrete 1),
    PowerSeries.partitionMultichooseProd_indiscrete _ (le_refl 1)]
  intro hEq
  have h0 := congrArg (fun p : R[X] ↦ p.coeff 0) hEq
  simp at h0

/-- Sign sharpness at `n = 1`: flipping `+ z / h(c)^2` to `- z / h(c)^2` gives `1 - X ≠ 1 + X`.
-/
theorem signedHookSum_one_ne_coeff_one_eulerProdBinomial_add_one
    (R : Type*) [CommRing R] [Algebra ℚ R] [Nontrivial R] [BinomialRing R[X]] :
    (1 - Polynomial.X : R[X]) ≠
      PowerSeries.coeff 1
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) := by
  rw [coeff_one_eulerProdBinomial_add_one, nekrasovOkounkovPoly_one]
  intro hEq
  have h1 := congrArg (fun p : R[X] ↦ p.coeff 1) hEq
  have h1' : (-1 : R) = 1 := by simpa [Polynomial.coeff_one] using h1
  have h2 : (2 : R) = 0 := by
    have := sub_eq_zero.mpr h1'.symm
    ring_nf at this
    exact this
  have hq : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  have hunit : (1 : R) = 0 := by
    have hm : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, hq, map_one]
    rw [h2, mul_zero] at hm
    exact hm.symm
  exact one_ne_zero hunit

/-- Hook-exponent sharpness at `n = 2`: replacing `h(c)^2` by `h(c)` yields a polynomial distinct
from the `q^2` coefficient of `PowerSeries.eulerProdBinomial (fun _ ↦ X + 1)`. -/
theorem linearHookSum_two_ne_coeff_two_eulerProdBinomial :
    (∑ p : (2 : ℕ).Partition,
      ∏ c ∈ (YoungDiagram.ofPartition p).cells,
        (1 + Polynomial.C (((YoungDiagram.ofPartition p).hookLength c : ℚ)⁻¹) * Polynomial.X)) ≠
      PowerSeries.coeff 2
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X]))) := by
  rw [coeff_two_eulerProdBinomial_add_one]
  exact linearHookSum_two_ne_nekrasovOkounkovPoly_two.2.2.2

/-! ### Nekrasov–Okounkov hook-length formula and corollaries -/

private lemma eulerProdBinomial_neg_one (R : Type*) [CommRing R] [BinomialRing R] :
    PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R)) = PowerSeries.pentagonalSeries R := by
  have h1 : PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (1 : R)) =
      (PowerSeries.pentagonalSeries R).invOfUnit 1 := by
    ext d
    rw [PowerSeries.coeff_eulerProdBinomial_one, PowerSeries.invOfUnit_pentagonalSeries_coeff]
  have hmul : PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R)) *
      PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (1 : R)) = 1 :=
    PowerSeries.eulerProdBinomial_neg_mul (fun _ : ℕ ↦ (1 : R))
  have hpent : PowerSeries.pentagonalSeries R *
      (PowerSeries.pentagonalSeries R).invOfUnit 1 = 1 := by
    rw [mul_comm]
    exact PowerSeries.invOfUnit_mul (PowerSeries.pentagonalSeries R) 1
      (PowerSeries.constantCoeff_pentagonalSeries R)
  calc
    PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R))
        = PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R)) * 1 := (mul_one _).symm
    _ = PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R)) *
          ((PowerSeries.pentagonalSeries R).invOfUnit 1 * PowerSeries.pentagonalSeries R) := by
        rw [mul_comm _ (PowerSeries.pentagonalSeries R), hpent]
    _ = (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (-1 : R)) *
          PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ (1 : R))) *
          PowerSeries.pentagonalSeries R := by rw [← h1, mul_assoc]
    _ = PowerSeries.pentagonalSeries R := by rw [hmul, one_mul]

private lemma eulerProdBinomial_neg_natCast (R : Type*) [CommRing R] [BinomialRing R] (k : ℕ) :
    PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ -(k : R)) = PowerSeries.pentagonalSeries R ^ k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero]
    exact PowerSeries.eulerProdBinomial_zero
  | succ k ih =>
    have hfun : (fun _ : ℕ ↦ -((k + 1 : ℕ) : R)) =
        (fun _ : ℕ ↦ -(k : R)) + (fun _ : ℕ ↦ (-1 : R)) := by
      ext _
      simp only [Pi.add_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [hfun, PowerSeries.eulerProdBinomial_add, ih, eulerProdBinomial_neg_one, pow_succ]

private lemma eval_neg_sq_nekrasovOkounkovPoly_rat (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (nekrasovOkounkovPoly ℚ n).eval (-((t : ℚ) ^ 2)) =
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1)) := by
  rw [eval_nekrasovOkounkovPoly, YoungDiagram.dyson_core_coeff_eq (K := ℚ) ht n]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma eval_neg_sq_coeff_eulerProdBinomial_rat (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (PowerSeries.coeff n
      (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X])))).eval
        (-((t : ℚ) ^ 2)) =
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℚ ^ (t ^ 2 - 1)) := by
  have heval :
      (PowerSeries.coeff n
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X])))).eval
          (-((t : ℚ) ^ 2)) =
      PowerSeries.coeff n
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ -((t : ℚ) ^ 2) + 1)) := by
    change Polynomial.evalRingHom (-((t : ℚ) ^ 2))
        (PowerSeries.coeff n
          (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X])))) = _
    rw [← PowerSeries.coeff_map, PowerSeries.map_eulerProdBinomial]
    refine congrArg (PowerSeries.coeff n) (congrArg PowerSeries.eulerProdBinomial ?_)
    ext _
    simp
  have h1 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hexp : (-((t : ℚ) ^ 2) + 1 : ℚ) = -(((t ^ 2 - 1 : ℕ) : ℚ)) := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [heval]
  simp_rw [hexp]
  rw [eulerProdBinomial_neg_natCast]

private lemma polynomial_eq_of_eval_neg_succ_sq_eq {p q : ℚ[X]}
    (h : ∀ m : ℕ, p.eval (-(((m + 1 : ℕ) : ℚ) ^ 2)) = q.eval (-(((m + 1 : ℕ) : ℚ) ^ 2))) :
    p = q := by
  by_contra hpq
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  let f : ℕ → ℚ := fun m ↦ -(((m + 1 : ℕ) : ℚ) ^ 2)
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    have hsq : (((a + 1 : ℕ) : ℚ) ^ 2) = (((b + 1 : ℕ) : ℚ) ^ 2) := neg_inj.mp hab
    have hpos : (0 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    have hpos' : (0 : ℚ) ≤ ((b + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    have heq : ((a + 1 : ℕ) : ℚ) = ((b + 1 : ℕ) : ℚ) := by nlinarith
    exact Nat.succ.inj (Nat.cast_injective heq)
  let s : Finset ℚ := (Finset.range ((p - q).natDegree + 1)).image f
  have hs_card : s.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hs_sub : s ⊆ (p - q).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h m, sub_self]
  have hle : s.card ≤ (p - q).natDegree :=
    le_trans (Finset.card_le_card hs_sub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' (p - q)))
  omega

private lemma nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial_rat (n : ℕ) :
    nekrasovOkounkovPoly ℚ n =
      PowerSeries.coeff n
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X]))) := by
  refine polynomial_eq_of_eval_neg_succ_sq_eq fun m ↦ ?_
  rw [eval_neg_sq_nekrasovOkounkovPoly_rat n (Nat.succ_pos m),
    eval_neg_sq_coeff_eulerProdBinomial_rat n (Nat.succ_pos m)]

/-- **Nekrasov--Okounkov hook-length formula:** over any commutative `ℚ`-algebra `R` (with a
`BinomialRing R[X]` structure), the formal generating series of the Nekrasov--Okounkov
polynomials equals the formal Euler product $\prod_{m=1}^{\infty} (1 - q^m)^{-(z+1)}$ in
$R[X]\llbracket q \rrbracket$:
$$\sum_{n=0}^{\infty} \mathrm{NO}_n(z)\, q^n = \prod_{m=1}^{\infty} (1 - q^m)^{-(z+1)}.$$

Literature references: N. Nekrasov and A. Okounkov, *Seiberg--Witten theory and random
partitions*, in *The Unity of Mathematics*, Progr. Math. 244, Birkhäuser (2006), 525--596,
Eq. (6.12); B. Westbury, *Universal characters from the Macdonald identities*, Adv. Math. 202
(2006), 50--63, Theorem 1.1; G.-N. Han, *The Nekrasov--Okounkov hook length formula: refinement,
elementary proof and applications*, Ann. Inst. Fourier (Grenoble) 60 (2010), 1--29,
Theorem 1.2. -/
theorem nekrasov_okounkov_hookLength_formula
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] :
    PowerSeries.mk (Nat.Partition.nekrasovOkounkovPoly R) =
      PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X])) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, ← map_nekrasovOkounkovPoly (algebraMap ℚ R) n,
    nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial_rat n]
  change Polynomial.mapRingHom (algebraMap ℚ R)
      (PowerSeries.coeff n
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : ℚ[X])))) = _
  rw [← PowerSeries.coeff_map, PowerSeries.map_eulerProdBinomial]
  refine congrArg (PowerSeries.coeff n) (congrArg PowerSeries.eulerProdBinomial ?_)
  ext _
  simp

/-- Coefficientwise form of the Nekrasov–Okounkov hook-length formula in `R[X]`. -/
theorem nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] (n : ℕ) :
    nekrasovOkounkovPoly R n =
      PowerSeries.coeff n
        (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ Polynomial.X + (1 : R[X]))) := by
  have h := congrArg (PowerSeries.coeff n) (nekrasov_okounkov_hookLength_formula R)
  simpa only [PowerSeries.coeff_mk] using h

/-- Scalar evaluation form of the Nekrasov–Okounkov hook-length formula at `z : R`. -/
theorem eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R] (n : ℕ) (z : R) :
    (nekrasovOkounkovPoly R n).eval z =
      PowerSeries.coeff n (PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ z + 1)) := by
  obtain ⟨instRX⟩ := exists_binomialRing_polynomial R
  have h1 := @nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial R _ _ instRX n
  have h2 : (nekrasovOkounkovPoly R n).eval z =
      Polynomial.evalRingHom z
        (@PowerSeries.coeff R[X] _ n
          (@PowerSeries.eulerProdBinomial R[X] _ instRX
            (fun _ : ℕ ↦ Polynomial.X + (1 : R[X])))) :=
    congrArg (Polynomial.eval z) h1
  rw [h2, ← PowerSeries.coeff_map (Polynomial.evalRingHom z) n,
    @PowerSeries.map_eulerProdBinomial R[X] _ instRX R _ _ (Polynomial.evalRingHom z)]
  refine congrArg (PowerSeries.coeff n) (congrArg PowerSeries.eulerProdBinomial ?_)
  ext k
  simp

/-- Generating-series identity for scalar evaluations `(nekrasovOkounkovPoly R n).eval z`. -/
theorem powerSeries_eval_nekrasovOkounkovPoly_eq_eulerProdBinomial
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R] (z : R) :
    PowerSeries.mk (fun n ↦ (nekrasovOkounkovPoly R n).eval z) =
      PowerSeries.eulerProdBinomial (fun _ : ℕ ↦ z + 1) := by
  ext n
  rw [PowerSeries.coeff_mk, eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial]

/-- Divisor-sum recurrence for the Nekrasov–Okounkov polynomials over any commutative `ℚ`-algebra:
`(n + 1) * NO_{n+1}(X) = (X + 1) * ∑_{k=1}^{n+1} σ_1(k) * NO_{n+1-k}(X)`. -/
theorem mul_nekrasovOkounkovPoly_succ (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    ((n + 1 : ℕ) : R[X]) * nekrasovOkounkovPoly R (n + 1) =
      (Polynomial.X + 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
        Polynomial.C (ArithmeticFunction.sigma 1 k : R) * nekrasovOkounkovPoly R (n + 1 - k) := by
  obtain ⟨instRX⟩ := exists_binomialRing_polynomial R
  have hrec := @PowerSeries.mul_coeff_succ_eulerProdBinomial_const R[X] _ instRX
    (Polynomial.X + (1 : R[X])) n
  simp_rw [← @nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial R _ _ instRX] at hrec
  rw [hrec]
  simp only [Polynomial.C_eq_natCast]

/-- Partition multichoose expansion of `nekrasovOkounkovPoly R n`. -/
theorem nekrasovOkounkovPoly_eq_sum_partitionMultichooseProd
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R[X]] (n : ℕ) :
    nekrasovOkounkovPoly R n =
      ∑ p : n.Partition,
        PowerSeries.partitionMultichooseProd (fun _ : ℕ ↦ Polynomial.X + (1 : R[X])) p := by
  rw [nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial, PowerSeries.coeff_eulerProdBinomial]

/-- Specialization of the Nekrasov–Okounkov formula at `z = -1`, recovering `1` at `n = 0` and `0`
for all `n ≥ 1`. -/
theorem eval_neg_one_nekrasovOkounkovPoly_eq_one_sub_one
    (R : Type*) [CommRing R] [Algebra ℚ R] [BinomialRing R] (n : ℕ) :
    (nekrasovOkounkovPoly R n).eval (-1) = if n = 0 then 1 else 0 := by
  rw [eval_nekrasovOkounkovPoly_eq_coeff_eulerProdBinomial, neg_add_cancel]
  change PowerSeries.coeff n (PowerSeries.eulerProdBinomial (0 : ℕ → R)) = if n = 0 then 1 else 0
  rw [PowerSeries.eulerProdBinomial_zero, PowerSeries.coeff_one]

end Nat.Partition
