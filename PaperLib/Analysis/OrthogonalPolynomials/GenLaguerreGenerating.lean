module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Bateman Generating Function for Generalized Laguerre Polynomials

This module proves the classical Bateman generating function for the generalized Laguerre
polynomials `Polynomial.genLaguerre K ((m : K) - n) n`,
`∑' n : ℕ, (genLaguerre K ((m : K) - n) n).eval x * y ^ n = NormedSpace.exp (-x * y) * (1 + y) ^ m`,
over any complete characteristic-zero normed field `K` that is a normed `ℝ`-algebra, under
standard Lean axioms, together with `HasSum`, `Summable`, `tsum`, real (`Real.exp`), and complex
(`Complex.exp`) specializations.

## Main declarations

* `Polynomial.hasSum_genLaguerre_sub_mul_pow`, `Polynomial.summable_genLaguerre_sub_mul_pow`,
  `Polynomial.tsum_genLaguerre_sub_mul_pow`: Bateman generating function over any complete
  characteristic-zero normed `ℝ`-algebraic field `K`.
* `Polynomial.hasSum_genLaguerre_sub_mul_pow_real`,
  `Polynomial.tsum_genLaguerre_sub_mul_pow_real`: specialization to `ℝ` with `Real.exp`.
* `Polynomial.hasSum_genLaguerre_sub_mul_pow_complex`,
  `Polynomial.tsum_genLaguerre_sub_mul_pow_complex`: specialization to `ℂ` with `Complex.exp`.
* `Polynomial.tsum_genLaguerre_sub_mul_pow_real_witness`: non-vacuity witness at `m = 1`,
  `x = 1`, `y = 1 / 2`.

## References

* Nick Laskin, *Stretched Coherent States*, arXiv:2302.07563 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma hasSum_genLaguerre_piece {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℝ K] [CompleteSpace K] (m : ℕ) (x y : K) (j : ℕ) :
    HasSum
      (fun n : ℕ ↦
        if j ≤ n then (m.choose j : K) * y ^ j * ((-x * y) ^ (n - j) / ((n - j)! : K)) else 0)
      ((m.choose j : K) * y ^ j * NormedSpace.exp (-x * y)) := by
  rw [← hasSum_nat_add_iff' j]
  have hsum_zero :
      (∑ i ∈ range j,
        if j ≤ i then (m.choose j : K) * y ^ j * ((-x * y) ^ (i - j) / ((i - j)! : K)) else 0) =
        0 := by
    refine sum_eq_zero fun i hi ↦ ?_
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi))]
  rw [hsum_zero, sub_zero]
  have hexp : HasSum (fun n : ℕ ↦ (-x * y) ^ n / (n ! : K)) (NormedSpace.exp (-x * y)) :=
    NormedSpace.expSeries_div_hasSum_exp (-x * y)
  refine (hexp.mul_left ((m.choose j : K) * y ^ j)).congr_fun fun n ↦ ?_
  have hle : j ≤ n + j := Nat.le_add_left j n
  rw [ite_eq_left hle, Nat.add_sub_cancel]

private lemma sum_genLaguerre_piece_eq {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (x y : K) (n : ℕ) :
    (∑ j ∈ range (m + 1),
      if j ≤ n then (m.choose j : K) * y ^ j * ((-x * y) ^ (n - j) / ((n - j)! : K)) else 0) =
      (genLaguerre K ((m : K) - n) n).eval x * y ^ n := by
  let g : ℕ → K := fun j ↦ (m.choose j : K) * y ^ j * ((-x * y) ^ (n - j) / ((n - j)! : K))
  have hsub_m :
      (∑ j ∈ range (m + 1), if j ≤ n then g j else 0) =
        ∑ j ∈ range (min m n + 1), g j := by
    symm
    refine sum_subset_zero_on_sdiff (range_mono (Nat.succ_le_succ (min_le_left m n))) ?_ ?_
    · intro j hj
      rw [mem_sdiff, mem_range, mem_range, not_lt] at hj
      have hnot : ¬ j ≤ n := by omega
      rw [ite_eq_right hnot]
    · intro j hj
      have hjn : j ≤ n := by
        have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
        exact hj'.trans (min_le_right m n)
      rw [ite_eq_left hjn]
  have hsub_n : ∑ j ∈ range (min m n + 1), g j = ∑ j ∈ range (n + 1), g j := by
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_right m n))) fun j hj1 hj2 ↦ ?_
    rw [mem_range] at hj1 hj2
    have hm : m < j := by omega
    simp [g, Nat.choose_eq_zero_of_lt hm]
  have hreflect : ∑ j ∈ range (n + 1), g j = ∑ k ∈ range (n + 1), g (n - k) := by
    simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect g (n + 1)).symm
  rw [hsub_m, hsub_n, hreflect, genLaguerre_def, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [g, eval_mul, eval_C, eval_pow, eval_X]
  rw [sub_add_cancel, Ring.choose_natCast, Nat.sub_sub_self hkn]
  have hypow : y ^ n = y ^ (n - k) * y ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  have hxypow : (-x * y) ^ k = (-1 : K) ^ k * x ^ k * y ^ k := by
    rw [show -x * y = (-1 : K) * x * y by ring, mul_pow, mul_pow]
  rw [hypow, hxypow]
  ring

end Helpers

section GeneratingFunction

/-- **Bateman generating function for generalized Laguerre polynomials** over any complete
characteristic-zero normed `ℝ`-algebraic field `K`:
`HasSum (fun n ↦ (genLaguerre K ((m : K) - n) n).eval x * y ^ n) (exp (-x * y) * (1 + y) ^ m)`. -/
theorem hasSum_genLaguerre_sub_mul_pow {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℝ K] [CompleteSpace K] (m : ℕ) (x y : K) :
    HasSum (fun n : ℕ ↦ (genLaguerre K ((m : K) - n) n).eval x * y ^ n)
      (NormedSpace.exp (-x * y) * (1 + y) ^ m) := by
  have hsum := hasSum_sum (s := range (m + 1)) fun j _ ↦ hasSum_genLaguerre_piece m x y j
  have hrhs :
      (∑ j ∈ range (m + 1), (m.choose j : K) * y ^ j * NormedSpace.exp (-x * y)) =
        NormedSpace.exp (-x * y) * (1 + y) ^ m := by
    have hbin : (y + 1) ^ m = ∑ j ∈ range (m + 1), y ^ j * (1 : K) ^ (m - j) * (m.choose j : K) :=
      add_pow y 1 m
    simp only [one_pow, mul_one] at hbin
    rw [← sum_mul, mul_comm _ (NormedSpace.exp (-x * y)), add_comm (1 : K) y, hbin]
    refine congrArg (NormedSpace.exp (-x * y) * ·) (sum_congr rfl fun j _ ↦ ?_)
    ring
  rw [hrhs] at hsum
  exact hsum.congr_fun fun n ↦ (sum_genLaguerre_piece_eq m x y n).symm

/-- Summability of the Bateman generating series for `genLaguerre K ((m : K) - n) n` over any
complete characteristic-zero normed `ℝ`-algebraic field `K`. -/
theorem summable_genLaguerre_sub_mul_pow {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℝ K] [CompleteSpace K] (m : ℕ) (x y : K) :
    Summable (fun n : ℕ ↦ (genLaguerre K ((m : K) - n) n).eval x * y ^ n) :=
  (hasSum_genLaguerre_sub_mul_pow m x y).summable

/-- Series identity for the Bateman generating function of `genLaguerre K ((m : K) - n) n` over any
complete characteristic-zero normed `ℝ`-algebraic field `K`. -/
theorem tsum_genLaguerre_sub_mul_pow {K : Type*} [NormedField K] [CharZero K]
    [NormedAlgebra ℝ K] [CompleteSpace K] (m : ℕ) (x y : K) :
    (∑' n : ℕ, (genLaguerre K ((m : K) - n) n).eval x * y ^ n) =
      NormedSpace.exp (-x * y) * (1 + y) ^ m :=
  (hasSum_genLaguerre_sub_mul_pow m x y).tsum_eq

/-- Real specialization of the Bateman generating function for generalized Laguerre polynomials
with `Real.exp`. -/
theorem hasSum_genLaguerre_sub_mul_pow_real (m : ℕ) (x y : ℝ) :
    HasSum (fun n : ℕ ↦ (genLaguerre ℝ ((m : ℝ) - n) n).eval x * y ^ n)
      (Real.exp (-x * y) * (1 + y) ^ m) := by
  rw [Real.exp_eq_exp_ℝ]
  exact hasSum_genLaguerre_sub_mul_pow m x y

/-- Real `tsum` form of the Bateman generating function for generalized Laguerre polynomials with
`Real.exp`. -/
theorem tsum_genLaguerre_sub_mul_pow_real (m : ℕ) (x y : ℝ) :
    (∑' n : ℕ, (genLaguerre ℝ ((m : ℝ) - n) n).eval x * y ^ n) =
      Real.exp (-x * y) * (1 + y) ^ m :=
  (hasSum_genLaguerre_sub_mul_pow_real m x y).tsum_eq

/-- Complex specialization of the Bateman generating function for generalized Laguerre polynomials
with `Complex.exp`. -/
theorem hasSum_genLaguerre_sub_mul_pow_complex (m : ℕ) (x y : ℂ) :
    HasSum (fun n : ℕ ↦ (genLaguerre ℂ ((m : ℂ) - n) n).eval x * y ^ n)
      (Complex.exp (-x * y) * (1 + y) ^ m) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact hasSum_genLaguerre_sub_mul_pow m x y

/-- Complex `tsum` form of the Bateman generating function for generalized Laguerre polynomials with
`Complex.exp`. -/
theorem tsum_genLaguerre_sub_mul_pow_complex (m : ℕ) (x y : ℂ) :
    (∑' n : ℕ, (genLaguerre ℂ ((m : ℂ) - n) n).eval x * y ^ n) =
      Complex.exp (-x * y) * (1 + y) ^ m :=
  (hasSum_genLaguerre_sub_mul_pow_complex m x y).tsum_eq

end GeneratingFunction

section ConcreteWitnesses

/-- Concrete non-vacuity witness (`m = 1`, `x = 1`, `y = 1 / 2`) for the real Bateman generating
function: `∑' n, L_n^{(1 - n)}(1) * (1 / 2)^n = 3 / 2 * Real.exp (-1 / 2)`. -/
theorem tsum_genLaguerre_sub_mul_pow_real_witness :
    (∑' n : ℕ, (genLaguerre ℝ ((1 : ℝ) - n) n).eval 1 * (1 / 2 : ℝ) ^ n) =
      3 / 2 * Real.exp (-1 / 2) := by
  have h := tsum_genLaguerre_sub_mul_pow_real 1 1 (1 / 2)
  rw [Nat.cast_one] at h
  rw [h]
  ring_nf

end ConcreteWitnesses

end Polynomial
