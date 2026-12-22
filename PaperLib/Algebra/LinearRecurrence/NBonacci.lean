/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.LinearRecurrence.DominantRoot
public import PaperLib.Analysis.Real.GeomSumRoot
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Lagrange

/-!
# Generalized Fibonacci ($n$-bonacci) Sequences, Binet Formula, and Du--Dresden Rounding

This module develops the theory of generalized Fibonacci ($n$-bonacci) sequences `nBonacci n` for
`n : ℕ` over `ℕ`, `ℤ`, `ℚ`, `ℝ`, and `ℂ`, bridging algebraic linear recurrences, partial
geometric-sum roots (`Real.geomSumRoot`), and unique simple dominant-root asymptotics.

For `1 ≤ n`, `nBonacci n` satisfies `nBonacci n k = 0` for `k < n - 1`,
`nBonacci n (n - 1) = 1`, and the order-`n` recurrence
`nBonacci n (m + n) = ∑ i ∈ Finset.range n, nBonacci n (m + i)`, with characteristic polynomial
`nBonacciCharPoly R n = X ^ n - ∑ i ∈ Finset.range n, X ^ i`. Using the telescoping identity
`(X - 1) * nBonacciCharPoly R n = X ^ (n + 1) - 2 * X ^ n + 1`, we prove separability over any
characteristic-zero field, prove that every complex root `w` distinct from the dominant constant
`nBonacciConstant n = (Real.geomSumRoot n)⁻¹` satisfies `‖w‖ < 1` when `2 ≤ n`, derive the
Vandermonde--Binet expansion via Lagrange interpolation, identify `minCharPoly` and
`dominantCoeff`, prove the Du--Dresden nearest-integer rounding formula for all `n ≥ 2` and `k : ℕ`,
and supply Fibonacci (`n = 2`), tribonacci (`n = 3`), and `n = 1` boundary witnesses.

## Main declarations

* `LinearRecurrence.nBonacci`: the $n$-bonacci sequence on `ℕ`.
* `LinearRecurrence.nBonacciRecurrence`, `LinearRecurrence.isSolution_nBonacci`: canonical
  order-`n` linear recurrence for `nBonacci n`.
* `LinearRecurrence.nBonacciCharPoly`, `LinearRecurrence.X_sub_one_mul_nBonacciCharPoly`,
  `LinearRecurrence.separable_nBonacciCharPoly`: characteristic polynomial and separability over
  characteristic-zero fields.
* `LinearRecurrence.nBonacciConstant`,
  `LinearRecurrence.norm_lt_one_of_mem_rootSet_nBonacciCharPoly`,
  `LinearRecurrence.isUniqueSimpleDominantRoot_nBonacciCharPoly`,
  `LinearRecurrence.minCharPoly_nBonacci`,
  `LinearRecurrence.hasUniqueSimpleDominantRoot_nBonacci`:
  dominant root, subdominant unit-disc bound `‖w‖ < 1`, minimal polynomial, and dominant-root
  membership.
* `LinearRecurrence.nBonacciBinetCoeff`, `LinearRecurrence.nBonacci_eq_sum_binet_of_injective`,
  `LinearRecurrence.nBonacci_eq_sum_binet_complex`,
  `LinearRecurrence.vandermonde_transpose_mulVec_nBonacciBinetCoeff`:
  generalized Vandermonde--Binet formulas.
* `LinearRecurrence.dominantCoeff_nBonacci`, `LinearRecurrence.tendsto_nBonacci_div_pow`,
  `LinearRecurrence.tendsto_nBonacci_succ_div`: exact dominant coefficient and ratio limits.
* `LinearRecurrence.abs_nBonacci_sub_binet_lt_half`, `LinearRecurrence.nBonacci_eq_round`:
  uniform `< 1 / 2` error bound and Du--Dresden nearest-integer formula.

## References

* Mikhail Kornev, *$n$-valued Coset Groups and Dynamics*, arXiv:2401.12718 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial Filter
open scoped Matrix Topology

namespace LinearRecurrence

/-! ### 1. Definition, recurrence, and elementary identities -/

section Definition

/-- The generalized Fibonacci ($n$-bonacci) sequence `nBonacci n : ℕ → ℕ`. For `1 ≤ n`, it starts
with `n - 1` zeros followed by `1` (`nBonacci n (n - 1) = 1`) and satisfies
`nBonacci n (m + n) = ∑ i ∈ Finset.range n, nBonacci n (m + i)`; totalized to `0` at `n = 0`. -/
def nBonacci (n k : ℕ) : ℕ :=
  if _hn : n = 0 then 0
  else if _hk1 : k < n - 1 then 0
  else if _hk2 : k = n - 1 then 1
  else ∑ i : Fin n, nBonacci n (k - n + i)
termination_by k
decreasing_by
  have hi : (i : ℕ) < n := i.isLt
  omega

/-- Unfolding formula for `LinearRecurrence.nBonacci`. -/
theorem nBonacci_def (n k : ℕ) :
    nBonacci n k =
      if n = 0 then 0
      else if k < n - 1 then 0
      else if k = n - 1 then 1
      else ∑ i ∈ Finset.range n, nBonacci n (k - n + i) := by
  conv_lhs => rw [nBonacci]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rfl
  · exact Fin.sum_univ_eq_sum_range (fun i ↦ nBonacci n (k - n + i)) n

/-- At `n = 0`, `nBonacci 0 k` is totalized to `0`. -/
@[simp]
theorem nBonacci_zero_left (k : ℕ) : nBonacci 0 k = 0 := by
  rw [nBonacci_def]
  simp

/-- Initial zeros of the $n$-bonacci sequence: `nBonacci n k = 0` for `k < n - 1`. -/
@[simp]
theorem nBonacci_lt {n k : ℕ} (hk : k < n - 1) : nBonacci n k = 0 := by
  rw [nBonacci_def]
  split_ifs with h1
  · rfl
  · rfl

/-- Initial unit value of the $n$-bonacci sequence: `nBonacci n (n - 1) = 1` for `1 ≤ n`. -/
theorem nBonacci_pred {n : ℕ} (hn : 1 ≤ n) : nBonacci n (n - 1) = 1 := by
  rw [nBonacci_def]
  have h0 : n ≠ 0 := by omega
  simp [h0]

/-- Order-`n` step recurrence for `k ≥ n` when `1 ≤ n`. -/
theorem nBonacci_rec {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    nBonacci n k = ∑ i ∈ Finset.range n, nBonacci n (k - n + i) := by
  rw [nBonacci_def]
  have h0 : n ≠ 0 := by omega
  have h1 : ¬ k < n - 1 := by omega
  have h2 : k ≠ n - 1 := by omega
  simp [h0, h1, h2]

/-- Additive-index form of the $n$-bonacci recurrence: for `1 ≤ n` and `m : ℕ`,
`nBonacci n (m + n) = ∑ i ∈ Finset.range n, nBonacci n (m + i)`. -/
theorem nBonacci_add {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    nBonacci n (m + n) = ∑ i ∈ Finset.range n, nBonacci n (m + i) := by
  rw [nBonacci_rec hn (Nat.le_add_left n m), Nat.add_sub_cancel]

/-- At index `n`, `nBonacci n n = 1` for every `1 ≤ n`. -/
theorem nBonacci_self {n : ℕ} (hn : 1 ≤ n) : nBonacci n n = 1 := by
  have hrec := nBonacci_add hn 0
  rw [zero_add] at hrec
  rw [hrec]
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (n - 1)]
  · rw [zero_add]
    exact nBonacci_pred hn
  · intro i hi hne
    have hlt : i < n := Finset.mem_range.mp hi
    exact nBonacci_lt (by omega)
  · intro habs
    exact False.elim (habs hmem)

/-- For `n = 1`, the `1`-bonacci sequence is identically `1`. -/
@[simp]
theorem nBonacci_one (k : ℕ) : nBonacci 1 k = 1 := by
  induction k with
  | zero => simp [nBonacci_pred le_rfl]
  | succ k ih =>
    rw [nBonacci_add le_rfl k, Finset.sum_range_one, add_zero, ih]

/-- For `n = 2`, the `2`-bonacci sequence equals `Nat.fib`. -/
theorem nBonacci_two_eq_fib (k : ℕ) : nBonacci 2 k = Nat.fib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · simp
    · simpa using nBonacci_pred (n := 2) (by omega)
    · have hrec := nBonacci_add (n := 2) (by omega) k
      rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero] at hrec
      rw [hrec, ih k (by omega), ih (k + 1) (by omega), Nat.fib_add_two]

/-- Two-term difference identity in additive `ℕ` form: for `1 ≤ n` and `m : ℕ`,
`nBonacci n (m + n + 1) + nBonacci n m = 2 * nBonacci n (m + n)`. -/
theorem nBonacci_add_add_one_add {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    nBonacci n (m + n + 1) + nBonacci n m = 2 * nBonacci n (m + n) := by
  have h1 : nBonacci n (m + n) = ∑ i ∈ Finset.range n, nBonacci n (m + i) := nBonacci_add hn m
  have h2 : nBonacci n (m + n + 1) = ∑ i ∈ Finset.range n, nBonacci n (m + 1 + i) := by
    rw [show m + n + 1 = (m + 1) + n by omega, nBonacci_add hn (m + 1)]
  have hsum : (∑ i ∈ Finset.range n, nBonacci n (m + 1 + i)) + nBonacci n m =
      (∑ i ∈ Finset.range n, nBonacci n (m + i)) + nBonacci n (m + n) := by
    have hshift : ∑ i ∈ Finset.range n, nBonacci n (m + 1 + i) =
        ∑ i ∈ Finset.range n, nBonacci n (m + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring_nf
    rw [hshift]
    have hl : (∑ i ∈ Finset.range n, nBonacci n (m + (i + 1))) + nBonacci n m =
        ∑ i ∈ Finset.range (n + 1), nBonacci n (m + i) := by
      rw [Finset.sum_range_succ', add_zero]
    have hr : (∑ i ∈ Finset.range n, nBonacci n (m + i)) + nBonacci n (m + n) =
        ∑ i ∈ Finset.range (n + 1), nBonacci n (m + i) :=
      (Finset.sum_range_succ (fun i ↦ nBonacci n (m + i)) n).symm
    exact hl.trans hr.symm
  rw [h2, hsum, ← h1]
  ring

/-- Shifted two-term recurrence for `nBonacci`: for `1 ≤ n` and `m : ℕ`,
`nBonacci n (m + n + 1) = 2 * nBonacci n (m + n) - nBonacci n m`. -/
theorem nBonacci_add_add_one {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    nBonacci n (m + n + 1) = 2 * nBonacci n (m + n) - nBonacci n m := by
  have h := nBonacci_add_add_one_add hn m
  omega

/-- Every `nBonacci n` (`1 ≤ n`) is monotone nondecreasing. -/
theorem nBonacci_mono {n : ℕ} (hn : 1 ≤ n) : Monotone (nBonacci n) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  by_cases hk1 : k + 1 < n - 1
  · rw [nBonacci_lt hk1, nBonacci_lt (by omega)]
  · by_cases hk2 : k + 1 = n - 1
    · rw [nBonacci_lt (by omega), hk2, nBonacci_pred hn]
      exact zero_le_one
    · by_cases hk3 : k + 1 = n
      · have hk_eq : k = n - 1 := by omega
        have hn_eq : n - 1 + 1 = n := by omega
        rw [hk_eq, nBonacci_pred hn, hn_eq, nBonacci_self hn]
      · have hkn : n ≤ k := by omega
        set m := k - n
        have hm : k = m + n := (Nat.sub_add_cancel hkn).symm
        rw [hm]
        have hdiff := nBonacci_add_add_one_add hn m
        have hle : nBonacci n m ≤ nBonacci n (m + n) := by
          rw [nBonacci_add hn m]
          have h0 := Finset.single_le_sum (f := fun i ↦ nBonacci n (m + i))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
          simpa only [add_zero] using h0
        omega

/-- For `1 ≤ n`, every term of `nBonacci n` from index `n - 1` onward is strictly positive. -/
theorem nBonacci_pos {n k : ℕ} (hn : 1 ≤ n) (hk : n - 1 ≤ k) : 0 < nBonacci n k := by
  have hle := nBonacci_mono hn hk
  rw [nBonacci_pred hn] at hle
  exact hle

/-- The order-`n` homogeneous linear recurrence `u (m + n) = ∑ i : Fin n, u (m + i)` over a
commutative semiring `R`. -/
def nBonacciRecurrence (R : Type*) [CommSemiring R] (n : ℕ) : LinearRecurrence R :=
  ⟨n, fun _ ↦ 1⟩

/-- Definitional formula for `LinearRecurrence.nBonacciRecurrence`. -/
theorem nBonacciRecurrence_def (R : Type*) [CommSemiring R] (n : ℕ) :
    nBonacciRecurrence R n = ⟨n, fun _ ↦ 1⟩ :=
  rfl

/-- The order of `nBonacciRecurrence R n` is `n`. -/
@[simp, grind =]
theorem nBonacciRecurrence_order (R : Type*) [CommSemiring R] (n : ℕ) :
    (nBonacciRecurrence R n).order = n :=
  rfl

/-- Every coefficient of `nBonacciRecurrence R n` is `1`. -/
@[simp, grind =]
theorem nBonacciRecurrence_coeffs (R : Type*) [CommSemiring R] (n : ℕ)
    (i : Fin (nBonacciRecurrence R n).order) :
    (nBonacciRecurrence R n).coeffs i = 1 :=
  rfl

/-- Over any commutative semiring `R`, the cast sequence `k ↦ (nBonacci n k : R)` solves
`nBonacciRecurrence R n`. -/
theorem isSolution_nBonacci (R : Type*) [CommSemiring R] (n : ℕ) :
    (nBonacciRecurrence R n).IsSolution (fun k ↦ (nBonacci n k : R)) := by
  intro m
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nBonacciRecurrence_def]
  · simp only [nBonacciRecurrence_def, one_mul]
    rw [nBonacci_add hn m, Nat.cast_sum]
    exact (Fin.sum_univ_eq_sum_range (fun i ↦ (nBonacci n (m + i) : R)) n).symm

end Definition

/-! ### 2. Characteristic polynomial, separability, and root bounds -/

section CharPoly

/-- The $n$-bonacci characteristic polynomial `X ^ n - ∑ i ∈ Finset.range n, X ^ i` over a
commutative ring `R`. -/
noncomputable def nBonacciCharPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  X ^ n - ∑ i ∈ Finset.range n, X ^ i

/-- Definitional formula for `LinearRecurrence.nBonacciCharPoly`. -/
theorem nBonacciCharPoly_def (R : Type*) [CommRing R] (n : ℕ) :
    nBonacciCharPoly R n = X ^ n - ∑ i ∈ Finset.range n, X ^ i :=
  rfl

/-- At `n = 0`, `nBonacciCharPoly R 0 = 1`. -/
@[simp]
theorem nBonacciCharPoly_zero (R : Type*) [CommRing R] :
    nBonacciCharPoly R 0 = 1 := by
  simp [nBonacciCharPoly_def]

/-- At `n = 1`, `nBonacciCharPoly R 1 = X - 1`. -/
@[simp]
theorem nBonacciCharPoly_one (R : Type*) [CommRing R] :
    nBonacciCharPoly R 1 = X - 1 := by
  simp [nBonacciCharPoly_def]

/-- The characteristic polynomial of `nBonacciRecurrence R n` is `nBonacciCharPoly R n`. -/
@[simp]
theorem charPoly_nBonacciRecurrence (R : Type*) [CommRing R] (n : ℕ) :
    (nBonacciRecurrence R n).charPoly = nBonacciCharPoly R n := by
  simp only [nBonacciRecurrence_def, charPoly, nBonacciCharPoly_def,
    ← C_mul_X_pow_eq_monomial, map_one, one_mul]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (X : R[X]) ^ i) n

/-- Every `nBonacciCharPoly R n` is monic. -/
theorem nBonacciCharPoly_monic (R : Type*) [CommRing R] (n : ℕ) :
    (nBonacciCharPoly R n).Monic := by
  rw [← charPoly_nBonacciRecurrence R n]
  exact (nBonacciRecurrence R n).charPoly_monic

/-- Over a nontrivial commutative ring `R`, `nBonacciCharPoly R n ≠ 0`. -/
theorem nBonacciCharPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    nBonacciCharPoly R n ≠ 0 :=
  (nBonacciCharPoly_monic R n).ne_zero

/-- Over a nontrivial commutative ring `R`, `(nBonacciCharPoly R n).natDegree = n`. -/
@[simp]
theorem nBonacciCharPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (nBonacciCharPoly R n).natDegree = n := by
  rw [← charPoly_nBonacciRecurrence R n]
  exact natDegree_eq_of_degree_eq_some (nBonacciRecurrence R n).charPoly_degree_eq_order

/-- Mapping `nBonacciCharPoly R n` along a ring homomorphism `f : R →+* S` yields
`nBonacciCharPoly S n`. -/
@[simp]
theorem nBonacciCharPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (nBonacciCharPoly R n).map f = nBonacciCharPoly S n := by
  simp [nBonacciCharPoly_def, Polynomial.map_sum]

/-- For `1 ≤ n`, `(nBonacciCharPoly R n).eval 0 = -1`. -/
@[simp]
theorem eval_zero_nBonacciCharPoly (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    (nBonacciCharPoly R n).eval 0 = -1 := by
  rw [nBonacciCharPoly_def, eval_sub, eval_pow, eval_X, zero_pow (by omega), zero_sub,
    eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr hn))

/-- Evaluating `nBonacciCharPoly R n` at `1` yields `1 - (n : R)`. -/
@[simp]
theorem eval_one_nBonacciCharPoly (R : Type*) [CommRing R] (n : ℕ) :
    (nBonacciCharPoly R n).eval 1 = 1 - (n : R) := by
  simp [nBonacciCharPoly_def]

/-- Telescoping polynomial identity:
`(X - 1) * nBonacciCharPoly R n = X ^ (n + 1) - 2 * X ^ n + 1`. -/
theorem X_sub_one_mul_nBonacciCharPoly (R : Type*) [CommRing R] (n : ℕ) :
    (X - 1) * nBonacciCharPoly R n = X ^ (n + 1) - 2 * X ^ n + 1 := by
  calc
    (X - 1) * nBonacciCharPoly R n
        = (X - 1) * X ^ n - (∑ i ∈ Finset.range n, X ^ i) * (X - 1) := by
          rw [nBonacciCharPoly_def]
          ring
    _ = (X - 1) * X ^ n - (X ^ n - 1) := by rw [geom_sum_mul (X : R[X]) n]
    _ = X ^ (n + 1) - 2 * X ^ n + 1 := by ring

private lemma two_pow_pred_le_factorial : ∀ k : ℕ, 2 ^ (k - 1) ≤ k.factorial
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_pow_pred_le_factorial (k + 1)
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1]
    rw [h2] at ih
    rw [Nat.factorial_succ]
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih

private lemma succ_pow_lt_three_mul_pow {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ n < 3 * n ^ n := by
  have hn0 : (0 : ℚ) < n := by exact_mod_cast hn
  have h1 : ((n + 1 : ℚ) / n) ^ n < 3 := by
    have hsplit : (n + 1 : ℚ) / n = 1 + (1 : ℚ) / n := by
      field_simp [hn0.ne']
    rw [hsplit, add_pow]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((1 : ℚ) ^ k * ((1 : ℚ) / n) ^ (n - k) * (n.choose k : ℚ)) ≤
          (1 : ℚ) / (2 ^ (n - k - 1) : ℕ) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hdesc : n.choose (n - k) * (n - k).factorial ≤ n ^ (n - k) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n (n - k)
      have hpow2 : n.choose k * 2 ^ (n - k - 1) ≤ n ^ (n - k) := by
        rw [← Nat.choose_symm hkn]
        exact (Nat.mul_le_mul_left _ (two_pow_pred_le_factorial (n - k))).trans hdesc
      have hpow2Q : (n.choose k : ℚ) * (2 ^ (n - k - 1) : ℕ) ≤ (n : ℚ) ^ (n - k) := by
        exact_mod_cast hpow2
      have hnpos : (0 : ℚ) < (n : ℚ) ^ (n - k) := pow_pos hn0 (n - k)
      have h2pos : (0 : ℚ) < ((2 ^ (n - k - 1) : ℕ) : ℚ) := by positivity
      simp only [one_pow, one_mul, one_div_pow]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hnpos h2pos, one_mul]
      exact hpow2Q
    have hsum1 : ∑ k ∈ Finset.range (n + 1),
        (1 : ℚ) ^ k * ((1 : ℚ) / n) ^ (n - k) * (n.choose k : ℚ) ≤
        ∑ k ∈ Finset.range (n + 1), (1 : ℚ) / (2 ^ (n - k - 1) : ℕ) :=
      Finset.sum_le_sum hterm
    have hreflect : ∑ k ∈ Finset.range (n + 1), (1 : ℚ) / (2 ^ (n - k - 1) : ℕ) =
        ∑ j ∈ Finset.range (n + 1), (1 : ℚ) / (2 ^ (j - 1) : ℕ) := by
      rw [← Finset.sum_range_reflect (fun j ↦ (1 : ℚ) / (2 ^ (j - 1) : ℕ)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 3
    have hsplit_sum : ∑ j ∈ Finset.range (n + 1), (1 : ℚ) / (2 ^ (j - 1) : ℕ) =
        1 + ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ j := by
      rw [Finset.sum_range_succ']
      norm_num [one_div]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inv_pow, one_div]
    have hgeom : ∑ j ∈ Finset.range n, (1 / 2 : ℚ) ^ j = 2 * (1 - (1 / 2 : ℚ) ^ n) := by
      have hm := geom_sum_mul (1 / 2 : ℚ) n
      linarith
    have hpow_half : (0 : ℚ) < (1 / 2 : ℚ) ^ n := pow_pos (by norm_num) n
    linarith
  have hQ : ((n + 1 : ℚ) ^ n) < 3 * (n : ℚ) ^ n := by
    rw [div_pow] at h1
    exact (div_lt_iff₀ (pow_pos hn0 n)).mp h1
  exact_mod_cast hQ

private lemma three_mul_succ_le_two_pow_succ : ∀ n : ℕ, 3 ≤ n → 3 * (n + 1) ≤ 2 ^ (n + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | n + 4, _ => by
    have ih := three_mul_succ_le_two_pow_succ (n + 3) (by omega)
    have h3 : 3 ≤ 2 ^ (n + 4) :=
      (by norm_num : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc 3 * (n + 4 + 1) = 3 * (n + 3 + 1) + 3 := by ring
      _ ≤ 2 ^ (n + 4) + 2 ^ (n + 4) := Nat.add_le_add ih h3
      _ = 2 ^ (n + 4 + 1) := by rw [pow_succ]; ring

private lemma succ_pow_succ_lt_two_pow_mul_pow {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) ^ (n + 1) < 2 ^ (n + 1) * n ^ n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have h2 : (n + 1) ^ (n + 1) < 3 * (n + 1) * n ^ n := by
      have h1 := succ_pow_lt_three_mul_pow (by omega : 1 ≤ n)
      calc (n + 1) ^ (n + 1) = (n + 1) * (n + 1) ^ n := by ring
        _ < (n + 1) * (3 * n ^ n) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        _ = 3 * (n + 1) * n ^ n := by ring
    exact h2.trans_le (Nat.mul_le_mul_right _ (three_mul_succ_le_two_pow_succ n (by omega)))

/-- Over any characteristic-zero field `K`, if `2 ≤ n` and `w` is a root of
`nBonacciCharPoly K n`, then `(n + 1 : K) * w - 2 * (n : K) ≠ 0`. -/
theorem mul_sub_two_mul_ne_zero_of_isRoot_nBonacciCharPoly {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {w : K} (hw : (nBonacciCharPoly K n).IsRoot w) :
    (n + 1 : K) * w - 2 * (n : K) ≠ 0 := by
  intro heq
  have htel : (w - 1) * (nBonacciCharPoly K n).eval w = w ^ (n + 1) - 2 * w ^ n + 1 := by
    have h := congrArg (Polynomial.eval w) (X_sub_one_mul_nBonacciCharPoly K n)
    simpa [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat] using h
  rw [hw.eq_zero, mul_zero] at htel
  have hnp1 : (n + 1 : K) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hw_eq : w = ((2 * n : ℕ) : K) / ((n + 1 : ℕ) : K) := by
    have hlin : (n + 1 : K) * w = 2 * (n : K) := sub_eq_zero.mp heq
    push_cast
    rw [eq_div_iff hnp1, mul_comm]
    exact hlin
  have hmul : w ^ n * (2 - w) = 1 := by
    calc
      w ^ n * (2 - w) = -(w ^ (n + 1) - 2 * w ^ n + 1) + 1 := by rw [pow_succ']; ring
      _ = -0 + 1 := by rw [← htel]
      _ = 1 := by ring
  rw [hw_eq] at hmul
  have hpow0 : ((n + 1 : K) ^ (n + 1)) ≠ 0 := pow_ne_zero _ hnp1
  have hQ : (2 ^ (n + 1) * n ^ n : ℕ) = (n + 1) ^ (n + 1) := by
    have hK : ((2 ^ (n + 1) * n ^ n : ℕ) : K) = ((n + 1) ^ (n + 1) : ℕ) := by
      have hclear : (((2 * n : ℕ) : K) ^ n * (2 * ((n + 1 : ℕ) : K) - ((2 * n : ℕ) : K))) =
          ((n + 1 : ℕ) : K) ^ (n + 1) := by
        have h1 : (2 - ((2 * n : ℕ) : K) / ((n + 1 : ℕ) : K)) =
            (2 * ((n + 1 : ℕ) : K) - ((2 * n : ℕ) : K)) / ((n + 1 : ℕ) : K) := by
          field_simp [hnp1]
        rw [div_pow, h1, div_mul_div_comm, ← pow_succ] at hmul
        push_cast at hmul ⊢
        rw [div_eq_one_iff_eq hpow0] at hmul
        exact hmul
      push_cast at hclear ⊢
      linear_combination hclear
    exact Nat.cast_injective hK
  have hlt := succ_pow_succ_lt_two_pow_mul_pow hn
  omega

/-- Over any characteristic-zero field `K`, for `1 ≤ n`, the derivative of `nBonacciCharPoly K n`
does not vanish at any root `w` of `nBonacciCharPoly K n`. -/
theorem derivative_eval_ne_zero_of_isRoot_nBonacciCharPoly {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {w : K} (hw : (nBonacciCharPoly K n).IsRoot w) :
    (nBonacciCharPoly K n).derivative.eval w ≠ 0 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp [nBonacciCharPoly_one]
  · have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hw
      have hval := eval_zero_nBonacciCharPoly K hn
      rw [hw.eq_zero] at hval
      norm_num at hval
    have hw1 : w ≠ 1 := by
      intro h1
      rw [h1] at hw
      have hval := eval_one_nBonacciCharPoly K n
      rw [hw.eq_zero] at hval
      have hne : (1 - (n : K)) ≠ 0 := by
        intro hzero
        have hnat : ((n : ℕ) : K) = ((1 : ℕ) : K) := by
          simpa using (sub_eq_zero.mp hzero).symm
        have : n = 1 := Nat.cast_injective hnat
        omega
      exact hne hval.symm
    have hpoly : (X - 1) * nBonacciCharPoly K n = X ^ (n + 1) - C (2 : K) * X ^ n + 1 := by
      rw [X_sub_one_mul_nBonacciCharPoly K n, map_ofNat]
    have hderiv_poly := congrArg Polynomial.derivative hpoly
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_one,
      sub_zero, one_mul, add_zero, derivative_X_pow, derivative_C, zero_mul,
      zero_add, Nat.add_sub_cancel] at hderiv_poly
    have heval := congrArg (Polynomial.eval w) hderiv_poly
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_pow,
      hw.eq_zero, zero_add] at heval
    have hrhs : ((n + 1 : ℕ) : K) * w ^ n - 2 * ((n : K) * w ^ (n - 1)) =
        w ^ (n - 1) * ((n + 1 : K) * w - 2 * (n : K)) := by
      have hpow : w ^ n = w ^ (n - 1) * w := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      rw [hpow]
      push_cast
      ring
    rw [hrhs] at heval
    intro hder0
    rw [hder0, mul_zero] at heval
    have hne1 : w ^ (n - 1) ≠ 0 := pow_ne_zero _ hw0
    have hne2 := mul_sub_two_mul_ne_zero_of_isRoot_nBonacciCharPoly hn2 hw
    exact mul_ne_zero hne1 hne2 heval.symm

/-- Over `ℂ`, `nBonacciCharPoly ℂ n` is separable for every `n : ℕ`. -/
private lemma separable_nBonacciCharPoly_complex (n : ℕ) :
    (nBonacciCharPoly ℂ n).Separable := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [separable_def, ← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_degree_eq_zero]
    set g := EuclideanDomain.gcd (nBonacciCharPoly ℂ n) (nBonacciCharPoly ℂ n).derivative
    have hg0 : g ≠ 0 := by
      intro h0
      exact nBonacciCharPoly_ne_zero ℂ n
        (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    by_contra hdeg
    have hg_pos : 0 < g.degree := by
      have hbot : g.degree ≠ ⊥ := degree_eq_bot.not.mpr hg0
      cases hd : g.degree with
      | bot => exact False.elim (hbot hd)
      | coe m =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · exact False.elim (hdeg hd)
        · exact WithBot.coe_pos.mpr hm
    obtain ⟨w, hw⟩ := Complex.exists_root hg_pos
    have h1 : (nBonacciCharPoly ℂ n).IsRoot w := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left
        (nBonacciCharPoly ℂ n) (nBonacciCharPoly ℂ n).derivative
      rw [IsRoot.def, hq, eval_mul, hw.eq_zero, zero_mul]
    have h2 : (nBonacciCharPoly ℂ n).derivative.eval w = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right
        (nBonacciCharPoly ℂ n) (nBonacciCharPoly ℂ n).derivative
      rw [hq, eval_mul, hw.eq_zero, zero_mul]
    exact derivative_eval_ne_zero_of_isRoot_nBonacciCharPoly hn h1 h2

/-- Over any characteristic-zero field `K`, `nBonacciCharPoly K n` is separable (all roots in an
algebraic closure are simple). -/
theorem separable_nBonacciCharPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (nBonacciCharPoly K n).Separable := by
  have hQ : (nBonacciCharPoly ℚ n).Separable := by
    rw [← separable_map (algebraMap ℚ ℂ), nBonacciCharPoly_map]
    exact separable_nBonacciCharPoly_complex n
  rw [← nBonacciCharPoly_map (algebraMap ℚ K) n]
  exact hQ.map

/-- The $n$-bonacci dominant constant `nBonacciConstant n = (Real.geomSumRoot n)⁻¹`. For `n = 1`
this equals `1`, for `n = 2` it equals `Real.goldenRatio`, and for `n ≥ 2` it lies strictly in
`(1, 2)` and satisfies `u ^ n = ∑ i ∈ Finset.range n, u ^ i`. -/
noncomputable def nBonacciConstant (n : ℕ) : ℝ :=
  (Real.geomSumRoot n)⁻¹

/-- Definitional formula for `LinearRecurrence.nBonacciConstant`. -/
theorem nBonacciConstant_def (n : ℕ) :
    nBonacciConstant n = (Real.geomSumRoot n)⁻¹ :=
  rfl

/-- At `n = 1`, `nBonacciConstant 1 = 1`. -/
@[simp]
theorem nBonacciConstant_one : nBonacciConstant 1 = 1 := by
  simp [nBonacciConstant_def]

/-- At `n = 2`, `nBonacciConstant 2 = Real.goldenRatio`. -/
@[simp]
theorem nBonacciConstant_two : nBonacciConstant 2 = Real.goldenRatio := by
  rw [nBonacciConstant_def, Real.inv_geomSumRoot_two]

/-- For `1 ≤ n`, `nBonacciConstant n` is positive. -/
theorem nBonacciConstant_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nBonacciConstant n :=
  inv_pos.mpr (Real.geomSumRoot_pos hn)

/-- For `2 ≤ n`, `1 < nBonacciConstant n < 2`. -/
theorem nBonacciConstant_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    nBonacciConstant n ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨Real.one_lt_inv_geomSumRoot hn, Real.inv_geomSumRoot_lt_two (by omega)⟩

/-- For `1 ≤ n`, `nBonacciConstant n` is a root of `nBonacciCharPoly ℝ n`. -/
theorem isRoot_nBonacciCharPoly_nBonacciConstant {n : ℕ} (hn : 1 ≤ n) :
    (nBonacciCharPoly ℝ n).IsRoot (nBonacciConstant n) := by
  rw [IsRoot.def, nBonacciCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum]
  simp only [eval_pow, eval_X]
  exact sub_eq_zero.mpr (Real.inv_geomSumRoot_pow_eq_sum hn)

/-- For `1 ≤ n`, `(nBonacciConstant n : ℂ)` is a root of `nBonacciCharPoly ℂ n`. -/
theorem isRoot_nBonacciCharPoly_complex_nBonacciConstant {n : ℕ} (hn : 1 ≤ n) :
    (nBonacciCharPoly ℂ n).IsRoot (nBonacciConstant n : ℂ) := by
  rw [IsRoot.def, nBonacciCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum]
  simp only [eval_pow, eval_X]
  norm_cast
  exact sub_eq_zero.mpr (Real.inv_geomSumRoot_pow_eq_sum hn)

private lemma sum_inv_pow_Icc_eq_one {n : ℕ} {w : ℂ} (hw0 : w ≠ 0)
    (hroot : (nBonacciCharPoly ℂ n).IsRoot w) :
    ∑ j ∈ Finset.Icc 1 n, w⁻¹ ^ j = 1 := by
  have hpow : w ^ n = ∑ k ∈ Finset.range n, w ^ k := by
    have hr := hroot.eq_zero
    rw [nBonacciCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum] at hr
    simpa only [eval_pow, eval_X] using sub_eq_zero.mp hr
  have h1 : w⁻¹ ^ n * (∑ k ∈ Finset.range n, w ^ k) = 1 := by
    rw [← hpow, ← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  rw [Finset.mul_sum] at h1
  have hIcc : Finset.Icc 1 n = Finset.image (· + 1) (Finset.range n) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, he⟩ ↦ ⟨by omega, by omega⟩⟩
  calc ∑ j ∈ Finset.Icc 1 n, w⁻¹ ^ j
      = ∑ k ∈ Finset.range n, w⁻¹ ^ (k + 1) := by
        rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    _ = ∑ k ∈ Finset.range n, w⁻¹ ^ (n - 1 - k + 1) :=
        (Finset.sum_range_reflect (fun k ↦ w⁻¹ ^ (k + 1)) n).symm
    _ = ∑ k ∈ Finset.range n, w⁻¹ ^ (n - k) :=
        Finset.sum_congr rfl fun k hk ↦ by have := Finset.mem_range.mp hk; congr 1; omega
    _ = ∑ k ∈ Finset.range n, w⁻¹ ^ n * w ^ k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [show w⁻¹ ^ n * w ^ k = w⁻¹ ^ (n - k) * (w⁻¹ ^ k * w ^ k) by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hk).le],
          ← mul_pow, inv_mul_cancel₀ hw0, one_pow, mul_one]
    _ = 1 := h1

/-- **Subdominant root unit-disc bound.** For `2 ≤ n`, every complex root `w` of
`nBonacciCharPoly ℂ n` distinct from `(nBonacciConstant n : ℂ)` satisfies `‖w‖ < 1`. -/
theorem norm_lt_one_of_mem_rootSet_nBonacciCharPoly {n : ℕ} (hn : 2 ≤ n) {w : ℂ}
    (hw : w ∈ (nBonacciCharPoly ℂ n).rootSet ℂ) (hne : w ≠ (nBonacciConstant n : ℂ)) :
    ‖w‖ < 1 := by
  have hroot : (nBonacciCharPoly ℂ n).IsRoot w := by
    rw [mem_rootSet_of_ne (nBonacciCharPoly_ne_zero ℂ n), aeval_def, eval₂_eq_eval_map] at hw
    change ((nBonacciCharPoly ℂ n).map (RingHom.id ℂ)).eval w = 0 at hw
    rwa [Polynomial.map_id] at hw
  have hw0 : w ≠ 0 := by
    intro h0; rw [h0] at hroot
    have hval := eval_zero_nBonacciCharPoly ℂ (by omega : 1 ≤ n)
    rw [hroot.eq_zero] at hval; norm_num at hval
  have hw1 : w ≠ 1 := by
    intro h1; rw [h1] at hroot
    have hval := eval_one_nBonacciCharPoly ℂ n
    rw [hroot.eq_zero] at hval
    have hnat : ((n : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
      simpa using (sub_eq_zero.mp hval.symm).symm
    exact absurd (Nat.cast_injective hnat) (by omega)
  have htel : w ^ n * (2 - w) = 1 := by
    have h := congrArg (Polynomial.eval w) (X_sub_one_mul_nBonacciCharPoly ℂ n)
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_ofNat,
      hroot.eq_zero, mul_zero, pow_succ'] at h
    have hmul' : w * w ^ n - 2 * w ^ n + 1 = 0 := h.symm
    linear_combination -hmul'
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with hnorm1 | hnorm_gt
  · have h2w : ‖2 - w‖ = 1 := by
      have hnm := congrArg norm htel
      rwa [norm_mul, norm_pow, ← hnorm1, one_pow, one_mul, norm_one] at hnm
    have hsq1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm1.symm
      rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
    have hsq2 : (2 - w.re) ^ 2 + w.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) h2w
      rw [Complex.sq_norm, Complex.normSq_apply, show (2 - w).re = 2 - w.re by simp,
        show (2 - w).im = -w.im by simp] at this; linarith
    have hre : w.re = 1 := by linarith
    have him : w.im = 0 := by nlinarith [hsq1, hre]
    exact hw1 (Complex.ext hre (by simp [him]))
  · set y : ℝ := ‖w‖⁻¹
    have hy_pos : 0 < y := inv_pos.mpr (by linarith)
    have hge_geom : 1 ≤ Real.geomSum n y := by
      rw [show (1 : ℝ) = ‖∑ j ∈ Finset.Icc 1 n, w⁻¹ ^ j‖ by
        rw [sum_inv_pow_Icc_eq_one hw0 hroot, norm_one]]
      refine (norm_sum_le _ _).trans_eq ?_
      rw [Real.geomSum_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, norm_inv]
    have h2w_norm : ‖2 - w‖ = y ^ n := by
      have hnm := congrArg norm htel
      rw [norm_mul, norm_pow, norm_one] at hnm
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_right (mul_comm (‖w‖ ^ n) ‖2 - w‖ ▸ hnm)
    have hle_geom : Real.geomSum n y ≤ 1 := by
      have htri : (2 : ℝ) ≤ y ^ n + y⁻¹ := by
        calc (2 : ℝ) = ‖((2 : ℂ) - w) + w‖ := by norm_num [show ((2 : ℂ) - w) + w = 2 by ring]
          _ ≤ ‖2 - w‖ + ‖w‖ := norm_add_le _ _
          _ = y ^ n + y⁻¹ := by rw [h2w_norm, inv_inv]
      have hmul : 2 * y ≤ y ^ (n + 1) + 1 := by
        have := mul_le_mul_of_nonneg_right htri hy_pos.le
        rwa [add_mul, ← pow_succ, inv_mul_cancel₀ hy_pos.ne'] at this
      have hident := Real.geomSum_sub_one_mul n y
      nlinarith [sub_neg.mpr (inv_lt_one_of_one_lt₀ hnorm_gt)]
    have hy_eq : y = Real.geomSumRoot n :=
      (Real.eq_geomSumRoot_iff (by omega) hy_pos).mpr (le_antisymm hle_geom hge_geom)
    have hnorm_eq : ‖w‖ = nBonacciConstant n := by rw [nBonacciConstant_def, ← hy_eq, inv_inv]
    have hyw : y * ‖w‖ = 1 := inv_mul_cancel₀ (by linarith)
    have hpow_eq : y ^ n = 2 - ‖w‖ := by
      have hpow_g := Real.geomSumRoot_pow_eq (by omega : 1 ≤ n)
      rw [← hy_eq, pow_succ] at hpow_g
      calc y ^ n = (y ^ n * y) * ‖w‖ := by rw [mul_assoc, hyw, mul_one]
        _ = (2 * y - 1) * ‖w‖ := by rw [hpow_g]
        _ = 2 - ‖w‖ := by linear_combination 2 * hyw
    have hsq_eq : (2 - w.re) ^ 2 + w.im ^ 2 = (2 - ‖w‖) ^ 2 := by
      have hsq := congrArg (· ^ 2) (h2w_norm.trans hpow_eq)
      rw [Complex.sq_norm, Complex.normSq_apply, show (2 - w).re = 2 - w.re by simp,
        show (2 - w).im = -w.im by simp] at hsq; linarith
    have hwnorm_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre : w.re = ‖w‖ := by linarith
    have him : w.im = 0 := by nlinarith [hwnorm_sq, hre]
    exact hne (Complex.ext (by simpa [hnorm_eq] using hre) (by simp [him]))

/-- For every `1 ≤ n`, `nBonacciCharPoly ℂ n` has `(nBonacciConstant n : ℂ)` as its unique simple
dominant root. -/
theorem isUniqueSimpleDominantRoot_nBonacciCharPoly {n : ℕ} (hn : 1 ≤ n) :
    (nBonacciCharPoly ℂ n).IsUniqueSimpleDominantRoot (nBonacciConstant n : ℂ) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp only [nBonacciCharPoly_one, nBonacciConstant_one, Complex.ofReal_one]
    exact isUniqueSimpleDominantRoot_X_sub_C 1
  · have hroot := isRoot_nBonacciCharPoly_complex_nBonacciConstant hn
    have hsep := separable_nBonacciCharPoly ℂ n
    have hmult_pos : 0 < (nBonacciCharPoly ℂ n).rootMultiplicity (nBonacciConstant n : ℂ) :=
      (rootMultiplicity_pos (nBonacciCharPoly_ne_zero ℂ n)).mpr hroot
    have hmult_le := rootMultiplicity_le_one_of_separable hsep (nBonacciConstant n : ℂ)
    rw [isUniqueSimpleDominantRoot_iff]
    refine ⟨nBonacciCharPoly_ne_zero ℂ n, by omega, fun w hw hne ↦ ?_⟩
    have hlt := norm_lt_one_of_mem_rootSet_nBonacciCharPoly hn2 hw hne
    have hgt : 1 < nBonacciConstant n := (nBonacciConstant_mem_Ioo hn2).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (nBonacciConstant_pos hn)]
    exact hlt.trans hgt

/-- For `2 ≤ n`, the subdominant root norm of `nBonacciCharPoly ℂ n` is strictly less than `1`. -/
theorem subdominantNorm_nBonacciCharPoly_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (nBonacciCharPoly ℂ n).subdominantNorm (nBonacciConstant n : ℂ) < 1 :=
  (subdominantNorm_lt_iff zero_lt_one).mpr fun _ hw hne ↦
    norm_lt_one_of_mem_rootSet_nBonacciCharPoly hn hw hne

/-- Over any field `K`, for `1 ≤ n`, the minimal characteristic polynomial of `nBonacci n` is
`nBonacciCharPoly K n`. -/
theorem minCharPoly_nBonacci {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    minCharPoly (fun k ↦ (nBonacci n k : K)) = nBonacciCharPoly K n := by
  set u : ℕ → K := fun k ↦ (nBonacci n k : K)
  have hsol : (nBonacciRecurrence K n).IsSolution u := isSolution_nBonacci K n
  have hcf : IsCFinite u := hsol.isCFinite
  have hdvd : minCharPoly u ∣ nBonacciCharPoly K n := by
    rw [← charPoly_nBonacciRecurrence K n]
    exact (minCharPoly_dvd_charPoly_iff (nBonacciRecurrence K n) u).mpr hsol
  have hmon_min : (minCharPoly u).Monic := monic_minCharPoly hcf
  have hmon_n : (nBonacciCharPoly K n).Monic := nBonacciCharPoly_monic K n
  have hdeg_ge : n ≤ (minCharPoly u).natDegree := by
    by_contra hlt
    push Not at hlt
    set d := (minCharPoly u).natDegree
    have hsol_min : (minRecurrence u).IsSolution u := isSolution_minRecurrence hcf
    have hord : (minRecurrence u).order = d := minRecurrence_order u
    have heq := hsol_min (n - 1 - d)
    have hidx : n - 1 - d + (minRecurrence u).order = n - 1 := by omega
    rw [hidx] at heq
    have hu_pred : u (n - 1) = 1 := by simp [u, nBonacci_pred hn]
    have hu_zero : ∑ i : Fin (minRecurrence u).order,
        (minRecurrence u).coeffs i * u (n - 1 - d + i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : (i : ℕ) < d := hord ▸ i.isLt
      have hlt_pred : n - 1 - d + (i : ℕ) < n - 1 := by omega
      simp [u, nBonacci_lt hlt_pred]
    rw [hu_pred, hu_zero] at heq
    exact one_ne_zero heq
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := hmon_min.of_mul_monic_left (hQ ▸ hmon_n)
  have hdeg_sum : (minCharPoly u).natDegree + Q.natDegree = n := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [nBonacciCharPoly_natDegree K n,
      natDegree_mul hmon_min.ne_zero hQ_monic.ne_zero] at hdeg
    exact hdeg.symm
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  rw [hQ, hQ_one, mul_one]

/-- For every `1 ≤ n`, the rational $n$-bonacci sequence has `nBonacciConstant n` as its unique
simple dominant root. -/
theorem hasUniqueSimpleDominantRoot_nBonacci {n : ℕ} (hn : 1 ≤ n) :
    HasUniqueSimpleDominantRoot (fun k ↦ (nBonacci n k : ℚ)) (nBonacciConstant n) := by
  rw [hasUniqueSimpleDominantRoot_iff, hasUniqueSimpleDominantRealRoot_iff,
    minCharPoly_nBonacci hn, nBonacciCharPoly_map]
  exact isUniqueSimpleDominantRoot_nBonacciCharPoly hn

/-- For `2 ≤ n`, the subdominant root norm of the rational $n$-bonacci sequence is strictly less
than `1`. -/
theorem subdominantRootNorm_nBonacci_lt_one {n : ℕ} (hn : 2 ≤ n) :
    subdominantRootNorm (fun k ↦ (nBonacci n k : ℚ)) (nBonacciConstant n) < 1 := by
  rw [subdominantRootNorm_def, minCharPoly_nBonacci (by omega), nBonacciCharPoly_map]
  exact subdominantNorm_nBonacciCharPoly_lt_one hn

end CharPoly

/-! ### 3. Generalized Vandermonde--Binet formula -/

section Binet

/-- The Binet coefficient `(z - 1) / ((n + 1) * z - 2 * n)` associated to a characteristic root
`z` of `nBonacciCharPoly K n` for `n ≥ 2`. -/
noncomputable def nBonacciBinetCoeff {K : Type*} [Field K] (n : ℕ) (z : K) : K :=
  (z - 1) / ((n + 1 : K) * z - 2 * (n : K))

/-- Definitional formula for `LinearRecurrence.nBonacciBinetCoeff`. -/
theorem nBonacciBinetCoeff_def {K : Type*} [Field K] (n : ℕ) (z : K) :
    nBonacciBinetCoeff n z = (z - 1) / ((n + 1 : K) * z - 2 * (n : K)) :=
  rfl

/-- At `n = 1` and `z = 1`, `nBonacciBinetCoeff 1 1 = 0` (boundary witness showing why `2 ≤ n` is
required in the Vandermonde--Binet and Du--Dresden formulas). -/
@[simp]
theorem nBonacciBinetCoeff_one_one (K : Type*) [Field K] :
    nBonacciBinetCoeff 1 (1 : K) = 0 := by
  simp [nBonacciBinetCoeff_def]

private lemma isRoot_nBonacciCharPoly_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {z : K}
    (hz : (nBonacciCharPoly K n).IsRoot z) : z ≠ 0 := by
  intro h0
  rw [h0] at hz
  have hval := eval_zero_nBonacciCharPoly K hn
  rw [hz.eq_zero] at hval
  exact zero_ne_one (neg_inj.mp (neg_zero.trans hval))

private lemma nBonacciBinetCoeff_mul_zpow_eq_inv_deriv {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {z : K} (hz : (nBonacciCharPoly K n).IsRoot z) :
    nBonacciBinetCoeff n z * z ^ (1 - (n : ℤ)) =
      ((nBonacciCharPoly K n).derivative.eval z)⁻¹ := by
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1] at hz
    have hval := eval_one_nBonacciCharPoly K n
    rw [hz.eq_zero] at hval
    have hnat : ((n : ℕ) : K) = ((1 : ℕ) : K) := by
      simpa using (sub_eq_zero.mp hval.symm).symm
    have : n = 1 := Nat.cast_injective hnat
    omega
  have hpoly : (X - 1) * nBonacciCharPoly K n = X ^ (n + 1) - C (2 : K) * X ^ n + 1 := by
    rw [X_sub_one_mul_nBonacciCharPoly K n, map_ofNat]
  have hderiv_poly := congrArg Polynomial.derivative hpoly
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_one,
    sub_zero, one_mul, add_zero, derivative_X_pow, derivative_C, zero_mul,
    zero_add, Nat.add_sub_cancel] at hderiv_poly
  have heval := congrArg (Polynomial.eval z) hderiv_poly
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_one, eval_C, eval_pow,
    hz.eq_zero, zero_add] at heval
  have hrel : (z - 1) * (nBonacciCharPoly K n).derivative.eval z =
      z ^ (n - 1) * ((n + 1 : K) * z - 2 * (n : K)) := by
    rw [heval, show z ^ n = z ^ (n - 1) * z by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    push_cast; ring
  have hzpow : z ^ (1 - (n : ℤ)) = (z ^ (n - 1))⁻¹ := by
    rw [show (1 : ℤ) - (n : ℤ) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [nBonacciBinetCoeff_def, hzpow]
  calc (z - 1) / ((n + 1 : K) * z - 2 * (n : K)) * (z ^ (n - 1))⁻¹
      = (z - 1) / (z ^ (n - 1) * ((n + 1 : K) * z - 2 * (n : K))) := by
        rw [div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (z ^ (n - 1)), div_eq_mul_inv]
    _ = ((z - 1) * 1) / ((z - 1) * (nBonacciCharPoly K n).derivative.eval z) := by
        rw [← hrel, mul_one]
    _ = ((nBonacciCharPoly K n).derivative.eval z)⁻¹ := by
        rw [mul_div_mul_left _ _ (sub_ne_zero.mpr hz1), one_div]

private lemma nBonacciCharPoly_eq_prod_of_injective {K : Type*} [Field K] {n : ℕ}
    {lam : Fin n → K} (hinj : Function.Injective lam)
    (hroot : ∀ i, (nBonacciCharPoly K n).IsRoot (lam i)) :
    nBonacciCharPoly K n = ∏ i : Fin n, (X - C (lam i)) := by
  have hdvd : (∏ i : Fin n, (X - C (lam i))) ∣ nBonacciCharPoly K n :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
      isCoprime_X_sub_C_of_isUnit_sub <| IsUnit.mk0 _ (sub_ne_zero.mpr (hinj.ne hij)))
      fun i _ ↦ dvd_iff_isRoot.mpr (hroot i)
  have hmon_prod : (∏ i : Fin n, (X - C (lam i))).Monic :=
    monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)
  have hdeg_prod : (∏ i : Fin n, (X - C (lam i))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)]; simp
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := hmon_prod.of_mul_monic_left (hQ ▸ nBonacciCharPoly_monic K n)
  have hdeg_sum : n + Q.natDegree = n := by
    have h := congrArg Polynomial.natDegree hQ
    rw [nBonacciCharPoly_natDegree K n, natDegree_mul hmon_prod.ne_zero hQ_monic.ne_zero,
      hdeg_prod] at h
    exact h.symm
  rw [hQ, eq_one_of_monic_natDegree_zero hQ_monic (by omega), mul_one]

private lemma derivative_eval_prod_X_sub_C {K : Type*} [CommRing K] {n : ℕ} (lam : Fin n → K)
    (i : Fin n) :
    (∏ j : Fin n, (X - C (lam j))).derivative.eval (lam i) =
      ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
  have hprod : ∏ j : Fin n, (X - C (lam j)) =
      (X - C (lam i)) * ∏ j ∈ Finset.univ.erase i, (X - C (lam j)) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ X - C (lam j)) (Finset.mem_univ i)).symm
  rw [hprod, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- **Generalized Vandermonde--Binet formula (arbitrary distinct root enumeration).** Over any
characteristic-zero field `K`, for `2 ≤ n` and any injective tuple `lam : Fin n → K` of roots of
`nBonacciCharPoly K n`, `(nBonacci n k : K)` equals the exponential sum of
`nBonacciBinetCoeff n (lam i) * lam i ^ ((k : ℤ) - n + 1)`. -/
theorem nBonacci_eq_sum_binet_of_injective {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → K} (hinj : Function.Injective lam)
    (hroot : ∀ i, (nBonacciCharPoly K n).IsRoot (lam i)) (k : ℕ) :
    (nBonacci n k : K) =
      ∑ i : Fin n, nBonacciBinetCoeff n (lam i) * lam i ^ ((k : ℤ) - n + 1) := by
  let v : ℕ → K := fun m ↦ ∑ i : Fin n, nBonacciBinetCoeff n (lam i) * lam i ^ ((m : ℤ) - n + 1)
  change (nBonacci n k : K) = v k
  have hinit : ∀ m < n, (nBonacci n m : K) = v m := by
    intro m hm
    have hcoeff : ∑ i : Fin n, lam i ^ m / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) =
        ((X ^ m : K[X]).coeff (n - 1)) := by
      have hdeg : (X ^ m : K[X]).degree < (#(Finset.univ : Finset (Fin n)) : ℕ) := by
        simp only [Finset.card_fin]
        exact (degree_X_pow_le m).trans_lt (WithBot.coe_lt_coe.mpr hm)
      simpa only [Finset.card_fin, eval_pow, eval_X] using
        (Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin n))) (v := lam)
          hinj.injOn hdeg).symm
    have hv_eq : v m = ∑ i : Fin n, lam i ^ m / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi0 : lam i ≠ 0 := isRoot_nBonacciCharPoly_ne_zero (by omega) (hroot i)
      calc nBonacciBinetCoeff n (lam i) * lam i ^ ((m : ℤ) - n + 1)
          = lam i ^ m * (nBonacciBinetCoeff n (lam i) * lam i ^ (1 - (n : ℤ))) := by
            rw [show ((m : ℤ) - n + 1) = (m : ℤ) + (1 - (n : ℤ)) by ring,
              zpow_add₀ hi0, zpow_natCast]; ring
        _ = lam i ^ m / ∏ j ∈ Finset.univ.erase i, (lam i - lam j) := by
            rw [nBonacciBinetCoeff_mul_zpow_eq_inv_deriv hn (hroot i),
              nBonacciCharPoly_eq_prod_of_injective hinj hroot,
              derivative_eval_prod_X_sub_C lam i, div_eq_mul_inv]
    rw [hv_eq, hcoeff, coeff_X_pow]
    split_ifs with hmeq
    · subst hmeq; simp [nBonacci_pred (by omega : 1 ≤ n)]
    · simp [nBonacci_lt (by omega : m < n - 1)]
  have hv_sol : (nBonacciRecurrence K n).IsSolution v := by
    intro m
    simp only [nBonacciRecurrence_def, one_mul]
    have hstep : ∀ i : Fin n, lam i ^ (((m + n : ℕ) : ℤ) - n + 1) =
        ∑ j : Fin n, lam i ^ (((m + (j : ℕ) : ℕ) : ℤ) - n + 1) := by
      intro i
      have hi0 : lam i ≠ 0 := isRoot_nBonacciCharPoly_ne_zero (by omega) (hroot i)
      have hr : lam i ^ n = ∑ j : Fin n, lam i ^ (j : ℕ) := by
        have hri := (hroot i).eq_zero
        rw [nBonacciCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum,
          ← Fin.sum_univ_eq_sum_range] at hri
        simpa only [eval_pow, eval_X] using sub_eq_zero.mp hri
      rw [show (((m + n : ℕ) : ℤ) - n + 1) = ((m : ℤ) - n + 1) + (n : ℤ) by push_cast; ring,
        zpow_add₀ hi0, zpow_natCast, hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← zpow_natCast (lam i) (j : ℕ), ← zpow_add₀ hi0,
        show ((m : ℤ) - n + 1) + ((j : ℕ) : ℤ) = (((m + (j : ℕ) : ℕ) : ℤ) - n + 1) by
          push_cast; ring]
    calc
      v (m + n) = ∑ i : Fin n, nBonacciBinetCoeff n (lam i) *
          ∑ j : Fin n, lam i ^ (((m + (j : ℕ) : ℕ) : ℤ) - n + 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hstep i]
      _ = ∑ j : Fin n, ∑ i : Fin n,
          nBonacciBinetCoeff n (lam i) * lam i ^ (((m + (j : ℕ) : ℕ) : ℤ) - n + 1) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
      _ = ∑ j : Fin n, v (m + j) := rfl
  have heq_sol := ((nBonacciRecurrence K n).eq_iff_eqOn_range_order
    (fun m ↦ (nBonacci n m : K)) v (isSolution_nBonacci K n) hv_sol).mpr
    (fun m hm ↦ hinit m (nBonacciRecurrence_order K n ▸ Finset.mem_range.mp hm))
  exact congrFun heq_sol k

/-- **Vandermonde linear-system formulation.** For any injective tuple `lam : Fin n → K` of roots of
`nBonacciCharPoly K n` (`2 ≤ n`), multiplying the transposed Vandermonde matrix `(vandermonde lam)ᵀ`
by the vector `i ↦ nBonacciBinetCoeff n (lam i) * lam i ^ (1 - (n : ℤ))` yields the initial values
`(0, ..., 0, 1)` of `nBonacci n`. -/
theorem vandermonde_transpose_mulVec_nBonacciBinetCoeff {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → K} (hinj : Function.Injective lam)
    (hroot : ∀ i, (nBonacciCharPoly K n).IsRoot (lam i)) :
    (Matrix.vandermonde lam)ᵀ *ᵥ (fun i ↦ nBonacciBinetCoeff n (lam i) * lam i ^ (1 - (n : ℤ))) =
      fun j : Fin n ↦ (nBonacci n (j : ℕ) : K) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have h := nBonacci_eq_sum_binet_of_injective hn hinj hroot (j : ℕ)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi0 : lam i ≠ 0 := isRoot_nBonacciCharPoly_ne_zero (by omega) (hroot i)
  have hexp : ((j : ℕ) : ℤ) - n + 1 = ((j : ℕ) : ℤ) + (1 - (n : ℤ)) := by ring
  rw [hexp, zpow_add₀ hi0, zpow_natCast]
  ring

/-- Existence of an injective enumeration `lam : Fin n → ℂ` of all complex roots of
`nBonacciCharPoly ℂ n`. -/
theorem exists_injective_roots_nBonacciCharPoly_complex (n : ℕ) :
    ∃ lam : Fin n → ℂ, Function.Injective lam ∧ ∀ i, (nBonacciCharPoly ℂ n).IsRoot (lam i) := by
  have hsplit : (nBonacciCharPoly ℂ n).Splits := IsAlgClosed.splits _
  have hnodup : (nBonacciCharPoly ℂ n).roots.Nodup := nodup_roots (separable_nBonacciCharPoly ℂ n)
  have hcard : (nBonacciCharPoly ℂ n).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
      nBonacciCharPoly_natDegree ℂ n]
  let e : Fin n ≃ (nBonacciCharPoly ℂ n).roots.toFinset :=
    (Finset.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).val, Subtype.coe_injective.comp e.injective, fun i ↦ ?_⟩
  have hmem : (e i).val ∈ (nBonacciCharPoly ℂ n).roots := Multiset.mem_toFinset.mp (e i).property
  exact (mem_roots (nBonacciCharPoly_ne_zero ℂ n)).mp hmem

/-- **Canonical complex Vandermonde--Binet formula.** For every `2 ≤ n` and every `k : ℕ`,
`(nBonacci n k : ℂ)` equals the sum over all complex roots `w` of `nBonacciCharPoly ℂ n` of
`nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1)`. -/
theorem nBonacci_eq_sum_binet_complex {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (nBonacci n k : ℂ) =
      ∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset,
        nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1) := by
  obtain ⟨lam, hinj, hroot⟩ := exists_injective_roots_nBonacciCharPoly_complex n
  have himg : Finset.image lam Finset.univ = (nBonacciCharPoly ℂ n).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr ((mem_roots (nBonacciCharPoly_ne_zero ℂ n)).mpr (hroot i))
    · have hsplit : (nBonacciCharPoly ℂ n).Splits := IsAlgClosed.splits _
      have hnodup : (nBonacciCharPoly ℂ n).roots.Nodup :=
        nodup_roots (separable_nBonacciCharPoly ℂ n)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots,
        nBonacciCharPoly_natDegree ℂ n]
  rw [← himg, Finset.sum_image (fun i _ j _ h ↦ hinj h)]
  exact nBonacci_eq_sum_binet_of_injective hn hinj hroot k

end Binet

/-! ### 4. Dominant coefficient and ratio asymptotics -/

section Asymptotics

private lemma tendsto_binet_error_complex_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto
      (fun k : ℕ ↦ ∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset.erase (nBonacciConstant n : ℂ),
        nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1))
      atTop (nhds 0) := by
  have hsum :
      (∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset.erase (nBonacciConstant n : ℂ), (0 : ℂ)) = 0 :=
    Finset.sum_const_zero
  rw [← hsum]
  refine tendsto_finsetSum _ fun w hw ↦ ?_
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
  have hroot : (nBonacciCharPoly ℂ n).IsRoot w :=
    (mem_roots (nBonacciCharPoly_ne_zero ℂ n)).mp (Multiset.mem_toFinset.mp hmem)
  have hw0 : w ≠ 0 := isRoot_nBonacciCharPoly_ne_zero (by omega) hroot
  have hw_set : w ∈ (nBonacciCharPoly ℂ n).rootSet ℂ :=
    (mem_rootSet_of_ne (nBonacciCharPoly_ne_zero ℂ n)).mpr (by simpa [IsRoot.def] using hroot)
  have hnorm : ‖w‖ < 1 := norm_lt_one_of_mem_rootSet_nBonacciCharPoly hn hw_set hne
  have hmul : Tendsto (fun k : ℕ ↦ (nBonacciBinetCoeff n w * w ^ (1 - (n : ℤ))) * w ^ k)
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).const_mul
        (nBonacciBinetCoeff n w * w ^ (1 - (n : ℤ)))
  refine hmul.congr fun k ↦ ?_
  have hexp : ((k : ℤ) - n + 1) = (1 - (n : ℤ)) + (k : ℤ) := by ring
  rw [hexp, zpow_add₀ hw0, zpow_natCast]
  ring

private lemma binet_error_eq_re {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((nBonacci n k : ℝ) -
      nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ ((k : ℤ) - n + 1)) =
      (∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset.erase (nBonacciConstant n : ℂ),
        nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1)).re := by
  set r : ℝ := nBonacciConstant n
  have hr_mem : (r : ℂ) ∈ (nBonacciCharPoly ℂ n).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots (nBonacciCharPoly_ne_zero ℂ n)).mpr
      (isRoot_nBonacciCharPoly_complex_nBonacciConstant (by omega)))
  have hbin := nBonacci_eq_sum_binet_complex hn k
  rw [← Finset.add_sum_erase _ _ hr_mem] at hbin
  have hcast : ((nBonacciBinetCoeff n r * r ^ ((k : ℤ) - n + 1) : ℝ) : ℂ) =
      nBonacciBinetCoeff n (r : ℂ) * (r : ℂ) ^ ((k : ℤ) - n + 1) := by
    rw [nBonacciBinetCoeff_def, nBonacciBinetCoeff_def]; push_cast; rfl
  have hC : (((nBonacci n k : ℝ) - nBonacciBinetCoeff n r * r ^ ((k : ℤ) - n + 1) : ℝ) : ℂ) =
      ∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset.erase (r : ℂ),
        nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1) := by
    have hbin := nBonacci_eq_sum_binet_complex hn k
    rw [← Finset.add_sum_erase _ _ hr_mem] at hbin
    have hcoe : (nBonacci n k : ℂ) - nBonacciBinetCoeff n (r : ℂ) * (r : ℂ) ^ ((k : ℤ) - n + 1) =
        ∑ w ∈ (nBonacciCharPoly ℂ n).roots.toFinset.erase (r : ℂ),
          nBonacciBinetCoeff n w * w ^ ((k : ℤ) - n + 1) := by
      rw [hbin, add_sub_cancel_left]
    rw [← hcoe, nBonacciBinetCoeff_def, nBonacciBinetCoeff_def]
    push_cast; rfl
  rw [← hC, Complex.ofReal_re]

private lemma tendsto_binet_error_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ (nBonacci n k : ℝ) -
      nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ ((k : ℤ) - n + 1))
      atTop (nhds 0) := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_binet_error_complex_zero hn)
  rw [Complex.zero_re] at hre
  exact hre.congr fun k ↦ (binet_error_eq_re hn k).symm

/-- **Complex $n$-bonacci dominant asymptotics.** For `2 ≤ n`,
`(nBonacci n k : ℝ) / (nBonacciConstant n) ^ k` converges to
`nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ (1 - (n : ℤ))`. -/
theorem tendsto_nBonacci_div_pow {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ (nBonacci n k : ℝ) / (nBonacciConstant n) ^ k) atTop
      (nhds (nBonacciBinetCoeff n (nBonacciConstant n) *
        (nBonacciConstant n) ^ (1 - (n : ℤ)))) := by
  set r : ℝ := nBonacciConstant n
  have hr_pos : 0 < r := nBonacciConstant_pos (by omega)
  have hinv_lim : Tendsto (fun k : ℕ ↦ (r⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hr_pos.le)
      (inv_lt_one_of_one_lt₀ (nBonacciConstant_mem_Ioo hn).1)
  have herr : Tendsto (fun k : ℕ ↦
      ((nBonacci n k : ℝ) - nBonacciBinetCoeff n r * r ^ ((k : ℤ) - n + 1)) * (r⁻¹) ^ k)
      atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_binet_error_zero hn).mul hinv_lim
  have hadd := (tendsto_const_nhds (x := nBonacciBinetCoeff n r * r ^ (1 - (n : ℤ)))).add herr
  rw [add_zero] at hadd
  refine hadd.congr fun k ↦ ?_
  rw [show ((k : ℤ) - n + 1) = (1 - (n : ℤ)) + (k : ℤ) by ring, zpow_add₀ hr_pos.ne',
    zpow_natCast, inv_pow, ← div_eq_mul_inv]
  field_simp [pow_ne_zero k hr_pos.ne']
  ring

/-- **Explicit dominant coefficient of the $n$-bonacci sequence.** For `2 ≤ n`,
`dominantCoeff (fun k ↦ (nBonacci n k : ℚ)) (nBonacciConstant n)` equals
`nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ (1 - (n : ℤ))`. -/
theorem dominantCoeff_nBonacci {n : ℕ} (hn : 2 ≤ n) :
    dominantCoeff (fun k ↦ (nBonacci n k : ℚ)) (nBonacciConstant n) =
      nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ (1 - (n : ℤ)) := by
  rw [dominantCoeff_def]
  have heq : (fun k : ℕ ↦ ((nBonacci n k : ℚ) : ℝ) / (nBonacciConstant n) ^ k) =
      fun k : ℕ ↦ (nBonacci n k : ℝ) / (nBonacciConstant n) ^ k := by ext k; simp
  rw [heq]
  exact (tendsto_nBonacci_div_pow hn).limUnder_eq

/-- **Consecutive $n$-bonacci ratio limit.** For `2 ≤ n`, the ratio
`(nBonacci n (k + 1) : ℝ) / (nBonacci n k : ℝ)` converges to `nBonacciConstant n` as `k → ∞`. -/
theorem tendsto_nBonacci_succ_div {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ ↦ (nBonacci n (k + 1) : ℝ) / (nBonacci n k : ℝ)) atTop
      (nhds (nBonacciConstant n)) := by
  set r : ℝ := nBonacciConstant n
  have hr_pos : 0 < r := nBonacciConstant_pos (by omega)
  have hu := hasUniqueSimpleDominantRoot_nBonacci (by omega : 1 ≤ n)
  set A : ℝ := dominantCoeff (fun k ↦ (nBonacci n k : ℚ)) r
  have hA_ne : A ≠ 0 := dominantCoeff_ne_zero hu hr_pos.ne'
  have hlim : Tendsto (fun k : ℕ ↦ (nBonacci n k : ℝ) / r ^ k) atTop (nhds A) := by
    rw [show A = nBonacciBinetCoeff n r * r ^ (1 - (n : ℤ)) from dominantCoeff_nBonacci hn]
    exact tendsto_nBonacci_div_pow hn
  have hlim_succ := hlim.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto
      (fun k : ℕ ↦ r * (((nBonacci n (k + 1) : ℝ) / r ^ (k + 1)) /
        ((nBonacci n k : ℝ) / r ^ k))) atTop (nhds (r * (A / A))) :=
    tendsto_const_nhds.mul (hlim_succ.div hlim hA_ne)
  rw [div_self hA_ne, mul_one] at hdiv
  refine hdiv.congr' (eventually_atTop.mpr ⟨n - 1, fun k hk ↦ ?_⟩)
  have hFk : (nBonacci n k : ℝ) ≠ 0 := by exact_mod_cast (nBonacci_pos (by omega) hk).ne'
  rw [pow_succ']; field_simp [hr_pos.ne', hFk]

end Asymptotics

/-! ### 5. Du--Dresden nearest-integer rounding formula -/

section DuDresden

private lemma nBonacciBinetCoeff_eq_geomSumRoot {n : ℕ} (hn : 1 ≤ n) :
    nBonacciBinetCoeff n (nBonacciConstant n) =
      (1 - Real.geomSumRoot n) / (1 - (n : ℝ) * (Real.geomSumRoot n) ^ (n + 1)) := by
  set y : ℝ := Real.geomSumRoot n
  have hy0 : y ≠ 0 := (Real.geomSumRoot_pos hn).ne'
  rw [nBonacciBinetCoeff_def, nBonacciConstant_def, ← mul_div_mul_right _ _ hy0]
  have hnum : (y⁻¹ - 1) * y = 1 - y := by rw [sub_mul, inv_mul_cancel₀ hy0, one_mul]
  have hden : ((n + 1 : ℝ) * y⁻¹ - 2 * (n : ℝ)) * y = 1 - (n : ℝ) * y ^ (n + 1) := by
    calc ((n + 1 : ℝ) * y⁻¹ - 2 * (n : ℝ)) * y
        = (n + 1 : ℝ) * (y⁻¹ * y) - 2 * (n : ℝ) * y := by ring
      _ = 1 - (n : ℝ) * (2 * y - 1) := by rw [inv_mul_cancel₀ hy0, mul_one]; ring
      _ = 1 - (n : ℝ) * y ^ (n + 1) := by rw [Real.geomSumRoot_pow_eq hn]
  rw [hnum, hden]

private lemma n_mul_geomSumRoot_pow_lt_one {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (Real.geomSumRoot n) ^ n < 1 ∧ (n : ℝ) * (Real.geomSumRoot n) ^ (n + 1) < 1 := by
  set y : ℝ := Real.geomSumRoot n
  have hy_pos : 0 < y := Real.geomSumRoot_pos (by omega)
  have hy_lt : y < 1 := Real.geomSumRoot_lt_one hn
  have hsum : (n : ℝ) * y ^ n < 1 := by
    rw [← Real.geomSum_geomSumRoot (by omega : 1 ≤ n), Real.geomSum_def,
      show (n : ℝ) * y ^ n = ∑ _ ∈ Finset.Icc 1 n, y ^ n by simp]
    refine Finset.sum_lt_sum (fun j hj ↦
        pow_le_pow_of_le_one hy_pos.le hy_lt.le (Finset.mem_Icc.mp hj).2)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        pow_lt_pow_right_of_lt_one₀ hy_pos hy_lt (by omega)⟩
  exact ⟨hsum, by rw [pow_succ']; nlinarith⟩

private lemma nBonacciBinetCoeff_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) < nBonacciBinetCoeff n (nBonacciConstant n) ∧
      nBonacciBinetCoeff n (nBonacciConstant n) < 1 := by
  set y : ℝ := Real.geomSumRoot n
  have hy_pos : 0 < y := Real.geomSumRoot_pos (by omega)
  have hpow : 2 * y - 1 = y ^ (n + 1) := Real.geomSumRoot_pow_eq (by omega)
  have hlt1 := n_mul_geomSumRoot_pow_lt_one hn
  have hden_pos : 0 < 1 - (n : ℝ) * y ^ (n + 1) := sub_pos.mpr hlt1.2
  rw [nBonacciBinetCoeff_eq_geomSumRoot (by omega)]
  refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, (div_lt_one hden_pos).mpr ?_⟩
  · have hn_gt : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    nlinarith [pow_pos hy_pos (n + 1)]
  · have hny : (n : ℝ) * y ^ (n + 1) < y := by rw [pow_succ']; nlinarith [hlt1.1]
    linarith

private lemma nat_mul_fiftyFive_pow_lt_half :
    ∀ m : ℕ, 3 ≤ m → (m : ℝ) * (55 / 100 : ℝ) ^ (m + 1) < 1 / 2
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by norm_num
  | m + 4, _ => by
    have ih := nat_mul_fiftyFive_pow_lt_half (m + 3) (by omega)
    have hstep : (((m + 4 : ℕ) : ℝ) * (55 / 100 : ℝ)) ≤ ((m + 3 : ℕ) : ℝ) := by
      have hm : (3 : ℝ) ≤ (m + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
      push_cast; linarith
    calc ((m + 4 : ℕ) : ℝ) * (55 / 100 : ℝ) ^ (m + 4 + 1)
        = (((m + 4 : ℕ) : ℝ) * (55 / 100 : ℝ)) * (55 / 100 : ℝ) ^ (m + 4) := by
          rw [pow_succ]; ring
      _ ≤ ((m + 3 : ℕ) : ℝ) * (55 / 100 : ℝ) ^ (m + 3 + 1) :=
          mul_le_mul_of_nonneg_right hstep (by positivity)
      _ < 1 / 2 := ih

private lemma nBonacciBinetCoeff_mul_geomSumRoot_lt_half {n : ℕ} (hn : 2 ≤ n) :
    nBonacciBinetCoeff n (nBonacciConstant n) * Real.geomSumRoot n < 1 / 2 := by
  set y : ℝ := Real.geomSumRoot n
  have hden_pos : 0 < 1 - (n : ℝ) * y ^ (n + 1) := sub_pos.mpr (n_mul_geomSumRoot_pow_lt_one hn).2
  rw [nBonacciBinetCoeff_eq_geomSumRoot (by omega), div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
  rcases Nat.eq_or_lt_of_le hn with rfl | hn3
  · have hpow : 2 * y - 1 = y ^ 3 := by simpa using Real.geomSumRoot_pow_eq (n := 2) (by omega)
    have hy2 : y + y ^ 2 = 1 := by
      simpa [Real.geomSum_succ] using Real.geomSum_geomSumRoot (n := 2) (by omega)
    have hy_ub : y < 619 / 1000 := Real.geomSumRoot_two_mem_Ioo_approx.2
    push_cast; nlinarith [hpow, hy2]
  · have hy_le_y3 : y ≤ Real.geomSumRoot 3 :=
      Real.geomSumRoot_strictAnti.antitoneOn (Set.mem_Ici.mpr (by omega))
        (Set.mem_Ici.mpr (by omega)) (by omega : 3 ≤ n)
    have hy_ub : y < 55 / 100 :=
      hy_le_y3.trans_lt (by linarith [Real.geomSumRoot_three_mem_Ioo_approx.2])
    have hy_pos : 0 < y := Real.geomSumRoot_pos (by omega)
    have hpow_le : (n : ℝ) * y ^ (n + 1) < 1 / 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_pos.le hy_ub.le _)
        (by positivity)).trans_lt (nat_mul_fiftyFive_pow_lt_half n (by omega))
    nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.half_lt_geomSumRoot (by omega : 1 ≤ n)))]

private lemma binet_error_step {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    ((nBonacci n (m + n) : ℝ) - nBonacciBinetCoeff n (nBonacciConstant n) *
      (nBonacciConstant n) ^ (((m + n : ℕ) : ℤ) - n + 1)) =
      ∑ i ∈ Finset.range n, (Real.geomSumRoot n) ^ (i + 1) * ((nBonacci n (m + i) : ℝ) -
        nBonacciBinetCoeff n (nBonacciConstant n) *
          (nBonacciConstant n) ^ (((m + i : ℕ) : ℤ) - n + 1)) := by
  set r : ℝ := nBonacciConstant n
  set y : ℝ := Real.geomSumRoot n
  set E : ℕ → ℝ := fun k ↦ (nBonacci n k : ℝ) - nBonacciBinetCoeff n r * r ^ ((k : ℤ) - n + 1)
  have hy_pos : 0 < y := Real.geomSumRoot_pos (by omega)
  have hr_pos : 0 < r := nBonacciConstant_pos (by omega)
  have hE_rec : ∀ k : ℕ, E (k + n) = ∑ i ∈ Finset.range n, E (k + i) := fun k ↦ by
    have hF : (nBonacci n (k + n) : ℝ) = ∑ i ∈ Finset.range n, (nBonacci n (k + i) : ℝ) := by
      rw [nBonacci_add (by omega) k, Nat.cast_sum]
    have hpow : r ^ n = ∑ i ∈ Finset.range n, r ^ i := Real.inv_geomSumRoot_pow_eq_sum (by omega)
    have hG : nBonacciBinetCoeff n r * r ^ (((k + n : ℕ) : ℤ) - n + 1) =
        ∑ i ∈ Finset.range n, nBonacciBinetCoeff n r * r ^ (((k + i : ℕ) : ℤ) - n + 1) := by
      rw [show (((k + n : ℕ) : ℤ) - n + 1) = ((k : ℤ) - n + 1) + (n : ℤ) by push_cast; ring,
        zpow_add₀ hr_pos.ne', zpow_natCast, hpow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast r i, ← zpow_add₀ hr_pos.ne',
        show ((k : ℤ) - n + 1) + (i : ℤ) = (((k + i : ℕ) : ℤ) - n + 1) by push_cast; ring]
    simp only [E, hF, hG, Finset.sum_sub_distrib]
  let q : ℕ → ℝ := fun j ↦ Real.geomSum j y
  let v : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range n, q (j + 1) * E (k + j)
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
  have hqn : q n = 1 := Real.geomSum_geomSumRoot (by omega)
  have hv_step : ∀ k : ℕ, v (k + 1) = r * v k := fun k ↦ by
    have hrv : r * v k = (∑ j ∈ Finset.range (n - 1), (r * q (j + 2)) * E (k + (j + 1))) +
        (r * q 1) * E k := by
      simp only [v, Finset.mul_sum]; conv_lhs => rw [hn_eq, Finset.sum_range_succ']
      simp only [add_zero, mul_assoc]
    have hrq1 : r * q 1 = 1 := by
      rw [show q 1 = y by simp [q], show r = y⁻¹ from rfl, inv_mul_cancel₀ hy_pos.ne']
    have hrq : ∀ j : ℕ, r * q (j + 2) = 1 + q (j + 1) := fun j ↦ by
      rw [show q (j + 2) = Real.geomSum (j + 1 + 1) y from rfl,
        Real.geomSum_succ_eq_mul (j + 1) y, show r = y⁻¹ from rfl, ← mul_assoc,
        inv_mul_cancel₀ hy_pos.ne', one_mul]
    rw [hrv, hrq1, one_mul]; simp_rw [hrq]
    have hsum_split : (∑ j ∈ Finset.range (n - 1), (1 + q (j + 1)) * E (k + (j + 1))) + E k =
        (∑ j ∈ Finset.range (n - 1), q (j + 1) * E (k + 1 + j)) +
          ((∑ j ∈ Finset.range (n - 1), E (k + (j + 1))) + E k) := by
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [show k + (j + 1) = k + 1 + j by omega]]
      simp only [add_assoc, add_left_comm, add_comm]
    have htail : (∑ j ∈ Finset.range (n - 1), E (k + (j + 1))) + E k = E (k + n) := by
      have hs := Finset.sum_range_succ' (fun j ↦ E (k + j)) (n - 1)
      simp only [add_zero] at hs; rw [← hs, ← hn_eq, hE_rec k]
    rw [hsum_split, htail]
    have hv_rhs : v (k + 1) =
        (∑ j ∈ Finset.range (n - 1), q (j + 1) * E (k + 1 + j)) + E (k + n) := by
      simp only [v]; conv_lhs => rw [hn_eq, Finset.sum_range_succ]
      rw [← hn_eq, hqn, one_mul, show k + 1 + (n - 1) = k + n by omega]
    exact hv_rhs
  have hv_pow : ∀ k : ℕ, v k = r ^ k * v 0 := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [hv_step k, ih, pow_succ']; ring
  have hv_lim : Tendsto v atTop (nhds 0) := by
    rw [← (Finset.sum_const_zero : (∑ _ ∈ Finset.range n, (0 : ℝ)) = 0)]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hcomp : Tendsto (fun k ↦ E (k + j)) atTop (nhds 0) := by
      have h' : (fun k ↦ E (k + j)) =
          (fun m ↦ (nBonacci n m : ℝ) - nBonacciBinetCoeff n r * r ^ ((m : ℤ) - n + 1)) ∘
            (· + j) := rfl
      rw [h']; exact (tendsto_binet_error_zero hn).comp (tendsto_add_atTop_nat j)
    simpa only [mul_zero] using hcomp.const_mul (q (j + 1))
  have hv0 : v 0 = 0 := by
    by_contra hne
    have hnorm : Tendsto (fun k : ℕ ↦ |v k|) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (nBonacciConstant_mem_Ioo hn).1).atTop_mul_const
        (abs_pos.mpr hne)).congr fun k ↦ by rw [hv_pow k, abs_mul, abs_of_pos (pow_pos hr_pos k)]
    exact not_tendsto_nhds_of_tendsto_atTop hnorm 0 (by simpa only [abs_zero] using hv_lim.abs)
  have hm0 : (∑ j ∈ Finset.range (n - 1), q (j + 2) * E (m + (j + 1))) + q 1 * E m = 0 := by
    have h := (hv_pow m).trans (by rw [hv0, mul_zero])
    simp only [v] at h; conv_lhs at h => rw [hn_eq, Finset.sum_range_succ']
    simpa only [add_zero] using h
  have hm1 : (∑ j ∈ Finset.range (n - 1), q (j + 1) * E (m + (j + 1))) + E (m + n) = 0 := by
    have h := (hv_pow (m + 1)).trans (by rw [hv0, mul_zero])
    simp only [v] at h; conv_lhs at h => rw [hn_eq, Finset.sum_range_succ]
    rw [← hn_eq, hqn, one_mul, show m + 1 + (n - 1) = m + n by omega] at h
    rw [← h]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring_nf) rfl
  have hdiff : E (m + n) = q 1 * E m +
      ∑ j ∈ Finset.range (n - 1), (q (j + 2) - q (j + 1)) * E (m + (j + 1)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
  change E (m + n) = ∑ i ∈ Finset.range n, y ^ (i + 1) * E (m + i)
  rw [hdiff]
  simp_rw [show ∀ j, q (j + 2) - q (j + 1) = y ^ (j + 1 + 1) from fun j ↦ by
    simp [q, Real.geomSum_succ (j + 1) y], show q 1 = y ^ (0 + 1) by simp [q]]
  conv_rhs => rw [hn_eq, Finset.sum_range_succ']
  rw [add_zero, add_comm]

/-- **Du--Dresden uniform `< 1 / 2` error bound.** For every `2 ≤ n` and every `k : ℕ`, the
dominant Binet term approximates `nBonacci n k` strictly within `1 / 2`. -/
theorem abs_nBonacci_sub_binet_lt_half {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    |(nBonacci n k : ℝ) - nBonacciBinetCoeff n (nBonacciConstant n) *
      (nBonacciConstant n) ^ ((k : ℤ) - n + 1)| < 1 / 2 := by
  set r : ℝ := nBonacciConstant n
  set y : ℝ := Real.geomSumRoot n
  set c : ℝ := nBonacciBinetCoeff n r
  have hr_pos : 0 < r := nBonacciConstant_pos (by omega)
  have hr_gt : 1 < r := (nBonacciConstant_mem_Ioo hn).1
  have hc_Ioo := nBonacciBinetCoeff_mem_Ioo hn
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk1 : k < n - 1
    · rw [nBonacci_lt hk1, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_pos (mul_pos (by linarith) (zpow_pos hr_pos _))]
      have hle := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ hr_gt.le (by omega : (k : ℤ) - n + 1 ≤ -1)) (by linarith)
      rw [zpow_neg_one, show r = y⁻¹ from rfl, inv_inv] at hle
      exact hle.trans_lt (nBonacciBinetCoeff_mul_geomSumRoot_lt_half hn)
    · by_cases hk2 : k = n - 1
      · subst hk2
        rw [nBonacci_pred (by omega), Nat.cast_one,
          show ((n - 1 : ℕ) : ℤ) - n + 1 = 0 by omega, zpow_zero, mul_one,
          abs_of_pos (sub_pos.mpr hc_Ioo.2)]
        linarith
      · set m := k - n
        have hm : k = m + n := (Nat.sub_add_cancel (by omega : n ≤ k)).symm
        rw [hm, binet_error_step hn m]
        have hy_pos : 0 < y := Real.geomSumRoot_pos (by omega)
        calc |∑ i ∈ Finset.range n, y ^ (i + 1) * ((nBonacci n (m + i) : ℝ) -
              c * r ^ (((m + i : ℕ) : ℤ) - n + 1))|
            ≤ ∑ i ∈ Finset.range n, |y ^ (i + 1) * ((nBonacci n (m + i) : ℝ) -
                c * r ^ (((m + i : ℕ) : ℤ) - n + 1))| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range n, y ^ (i + 1) * |(nBonacci n (m + i) : ℝ) -
                c * r ^ (((m + i : ℕ) : ℤ) - n + 1)| :=
              Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos (pow_pos hy_pos _)]
          _ < ∑ i ∈ Finset.range n, y ^ (i + 1) * (1 / 2) :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i hi ↦
                mul_lt_mul_of_pos_left (ih (m + i) (by have := Finset.mem_range.mp hi; omega))
                  (pow_pos hy_pos _)
          _ = (∑ i ∈ Finset.range n, y ^ (i + 1)) * (1 / 2) := (Finset.sum_mul _ _ _).symm
          _ = 1 / 2 := by
              rw [← Real.geomSum_eq_sum_range, Real.geomSum_geomSumRoot (by omega), one_mul]

/-- **Du--Dresden nearest-integer formula.** For every `n ≥ 2` and every `k : ℕ`,
`round (nBonacciBinetCoeff n (nBonacciConstant n) * (nBonacciConstant n) ^ ((k : ℤ) - n + 1))`
equals `(nBonacci n k : ℤ)`. -/
theorem nBonacci_eq_round {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    round (nBonacciBinetCoeff n (nBonacciConstant n) *
      (nBonacciConstant n) ^ ((k : ℤ) - n + 1)) = (nBonacci n k : ℤ) := by
  have h := abs_nBonacci_sub_binet_lt_half hn k
  rw [abs_sub_lt_iff] at h
  refine round_eq_iff.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith

end DuDresden

/-! ### 6. Fibonacci, tribonacci, and `n = 1` boundary witnesses -/

section Witnesses

/-- Classical Fibonacci nearest-integer formula specialized from `nBonacci_eq_round` at `n = 2`:
`round (Real.goldenRatio ^ k / Real.sqrt 5) = Nat.fib k` for all `k : ℕ`. -/
theorem nBonacci_two_eq_round (k : ℕ) :
    round (Real.goldenRatio ^ k / Real.sqrt 5) = (Nat.fib k : ℤ) := by
  have h := nBonacci_eq_round (n := 2) (by omega) k
  rw [nBonacci_two_eq_fib, nBonacciConstant_two] at h
  have hcoeff : nBonacciBinetCoeff 2 Real.goldenRatio *
      Real.goldenRatio ^ ((k : ℤ) - (2 : ℕ) + 1) = Real.goldenRatio ^ k / Real.sqrt 5 := by
    have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (Real.goldenRatio - 1) * Real.sqrt 5 =
        Real.goldenRatio * ((2 + 1 : ℝ) * Real.goldenRatio - 2 * 2) := by
      have hphi_eq : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
      have hgsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      linear_combination (Real.sqrt 5 - 1) * hphi_eq - 3 * hgsq + (1 / 2 : ℝ) * h5
    have hden1 : (2 + 1 : ℝ) * Real.goldenRatio - 2 * 2 ≠ 0 := by
      have hsqrt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith [show Real.goldenRatio = (1 + Real.sqrt 5) / 2 from rfl]
    rw [nBonacciBinetCoeff_def, show ((k : ℤ) - (2 : ℕ) + 1) = (k : ℤ) + (-1 : ℤ) by omega,
      zpow_add₀ hphi_pos.ne', zpow_natCast, zpow_neg_one]
    push_cast
    calc (Real.goldenRatio - 1) / ((2 + 1 : ℝ) * Real.goldenRatio - 2 * 2) *
          (Real.goldenRatio ^ k * Real.goldenRatio⁻¹)
        = Real.goldenRatio ^ k * ((Real.goldenRatio - 1) /
            (Real.goldenRatio * ((2 + 1 : ℝ) * Real.goldenRatio - 2 * 2))) := by
          field_simp [hphi_pos.ne', hden1]
      _ = Real.goldenRatio ^ k * (1 / Real.sqrt 5) := by
          congr 1
          rw [div_eq_div_iff (mul_ne_zero hphi_pos.ne' hden1) hsq5.ne', one_mul]
          exact hmul
      _ = Real.goldenRatio ^ k / Real.sqrt 5 := by rw [mul_one_div]
  rwa [hcoeff] at h

/-- Concrete tribonacci (`n = 3`) evaluation witness: initial terms `[0, 0, 1, 1, 2, 4, 7, 13]`. -/
theorem nBonacci_three_witness :
    nBonacci 3 0 = 0 ∧ nBonacci 3 1 = 0 ∧ nBonacci 3 2 = 1 ∧ nBonacci 3 3 = 1 ∧
      nBonacci 3 4 = 2 ∧ nBonacci 3 5 = 4 ∧ nBonacci 3 6 = 7 ∧ nBonacci 3 7 = 13 := by
  have h0 : nBonacci 3 0 = 0 := nBonacci_lt (by omega)
  have h1 : nBonacci 3 1 = 0 := nBonacci_lt (by omega)
  have h2 : nBonacci 3 2 = 1 := nBonacci_pred (by omega)
  have h3 : nBonacci 3 3 = 1 := nBonacci_self (by omega)
  have hstep : ∀ m, nBonacci 3 (m + 3) =
      nBonacci 3 m + nBonacci 3 (m + 1) + nBonacci 3 (m + 2) := fun m ↦ by
    simpa [sum_range_succ, add_assoc] using nBonacci_add (n := 3) (by omega) m
  have h4 : nBonacci 3 4 = 2 := by have h := hstep 1; norm_num at h; omega
  have h5 : nBonacci 3 5 = 4 := by have h := hstep 2; norm_num at h; omega
  have h6 : nBonacci 3 6 = 7 := by have h := hstep 3; norm_num at h; omega
  have h7 : nBonacci 3 7 = 13 := by have h := hstep 4; norm_num at h; omega
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Negative boundary witness at `n = 1`: `nBonacciBinetCoeff 1 (nBonacciConstant 1) = 0`, so the
Du--Dresden rounding expression evaluates to `0 ≠ 1 = nBonacci 1 k` (showing `2 ≤ n` is sharp). -/
theorem nBonacci_one_boundary_witness (k : ℕ) :
    round (nBonacciBinetCoeff 1 (nBonacciConstant 1) *
      (nBonacciConstant 1) ^ ((k : ℤ) - 1 + 1)) = 0 ∧ (nBonacci 1 k : ℤ) = 1 := by
  simp

end Witnesses

end LinearRecurrence
