module

public import PaperLib.Algebra.LinearRecurrence.AffineStep
public import PaperLib.Algebra.LinearRecurrence.MetallicPell
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Foundations of Pisano Periods, $K$-Fibonacci Sequences, and Transition Matrices

This module establishes the core definitions and algebraic API for the modular periodicity of
second-order linear recurrences `horadam 0 1 a b`, building on `LinearRecurrence.kFib` and
`LinearRecurrence.kLucas` from `PaperLib.Algebra.LinearRecurrence.MetallicPell`:

1. **$K$-Fibonacci and $K$-Lucas extensions**: small-index evaluations `kFib_three`--`kFib_six`,
   `kFib_zero_param`, `kLucas_eq_kFib_add`, and the two-sided integer extension
   `LinearRecurrence.kFibInt` together with its `Int.fib` specialization and Cassini--Simson
   identities.
2. **The $(a, b)$-Fibonacci transition matrix** (`LinearRecurrence.abFibMatrix`), its determinant
   `-b`, homomorphism functoriality, vector and matrix power formulas, and the Horadam
   Cassini--Simson identity.
3. **Pure Pisano invariants** for moduli `m ≥ 1` with `Nat.Coprime b.natAbs m`: the Pisano period
   `LinearRecurrence.pisanoPeriod`, rank of appearance `LinearRecurrence.pisanoRank`, Pisano order
   `LinearRecurrence.pisanoOrder`, and Pisano residue `LinearRecurrence.pisanoResidue`.
4. **Eventual Pisano invariants** for arbitrary `(a, b)` and `m ≥ 1` without coprimality:
   `LinearRecurrence.eventualPisanoPeriod`, `LinearRecurrence.eventualPisanoPreperiod`, and
   `LinearRecurrence.eventualPisanoOrder`, coinciding with the pure invariants whenever
   `Nat.Coprime b.natAbs m`.

## Main declarations

* `LinearRecurrence.kFib_three`, `LinearRecurrence.kFib_four`, `LinearRecurrence.kFib_five`,
  `LinearRecurrence.kFib_six`, `LinearRecurrence.kFib_zero_param`,
  `LinearRecurrence.kLucas_eq_kFib_add`, `LinearRecurrence.kFib_sq_sub_mul`:
  supplementary $K$-Fibonacci and $K$-Lucas identities.
* `LinearRecurrence.kFibInt`, `LinearRecurrence.kFibInt_def`, `LinearRecurrence.kFibInt_natCast`,
  `LinearRecurrence.kFibInt_neg_natCast`, `LinearRecurrence.kFibInt_add_two`,
  `LinearRecurrence.kFibInt_neg`, `LinearRecurrence.kFibInt_one_eq_fib`,
  `LinearRecurrence.kFibInt_sq_sub_mul`: two-sided integer extension of `kFib`.
* `LinearRecurrence.abFibMatrix`, `LinearRecurrence.abFibMatrix_def`,
  `LinearRecurrence.det_abFibMatrix`, `LinearRecurrence.map_abFibMatrix`,
  `LinearRecurrence.abFibMatrix_pow_mulVec_one_zero`, `LinearRecurrence.abFibMatrix_pow_eq`,
  `LinearRecurrence.abFibMatrix_kFib_pow_eq`, `LinearRecurrence.horadam_sq_sub_mul`:
  transition matrix, powers, and Cassini--Simson identity.
* `LinearRecurrence.pisanoPeriod`, `LinearRecurrence.pisanoRank`,
  `LinearRecurrence.pisanoOrder`, `LinearRecurrence.pisanoResidue`:
  pure Pisano invariants and their existence, minimality, unit, and boundary APIs.
* `LinearRecurrence.eventualPisanoPeriod`, `LinearRecurrence.eventualPisanoPreperiod`,
  `LinearRecurrence.eventualPisanoOrder`:
  eventual Pisano invariants for general `(a, b)` and bridge to the coprime case.

## References

* Brennan Benfield, Oliver Lippard, *Connecting Zeros in Pisano Periods to Prime Factors of
  $K$-Fibonacci Numbers*, arXiv:2407.20048 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LinearRecurrence

/-! ### Supplementary $K$-Fibonacci and $K$-Lucas identities -/

section KFibonacci

/-- Explicit evaluation `kFib K 3 = K ^ 2 + 1`. -/
@[grind =]
theorem kFib_three (K : ℤ) : kFib K 3 = K ^ 2 + 1 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, kFib_add_two, kFib_two, kFib_one]
  ring

/-- Explicit evaluation `kFib K 4 = K ^ 3 + 2 * K`. -/
@[grind =]
theorem kFib_four (K : ℤ) : kFib K 4 = K ^ 3 + 2 * K := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, kFib_add_two, kFib_three, kFib_two]
  ring

/-- Explicit evaluation `kFib K 5 = K ^ 4 + 3 * K ^ 2 + 1`. -/
@[grind =]
theorem kFib_five (K : ℤ) : kFib K 5 = K ^ 4 + 3 * K ^ 2 + 1 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, kFib_add_two, kFib_four, kFib_three]
  ring

/-- Explicit evaluation `kFib K 6 = K ^ 5 + 4 * K ^ 3 + 3 * K`. -/
@[grind =]
theorem kFib_six (K : ℤ) : kFib K 6 = K ^ 5 + 4 * K ^ 3 + 3 * K := by
  rw [show (6 : ℕ) = 4 + 2 by rfl, kFib_add_two, kFib_five, kFib_four]
  ring

/-- At `K = 0`, `kFib 0 n` alternates between `0` (for even `n`) and `1` (for odd `n`). -/
theorem kFib_zero_param (n : ℕ) : kFib (0 : ℤ) n = if Even n then 0 else 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    simp [kFib_add_two, ih, Nat.even_add]

/-- Expression of `kLucas K n` as `kFib K (n + 1) + kFib K (n - 1)` for `1 ≤ n`. -/
theorem kLucas_eq_kFib_add {K : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    kLucas K n = kFib K (n + 1) + kFib K (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [kLucas_def, lucasV_succ_eq, Nat.add_sub_cancel, ← kFib_def, ← kFib_def,
    kFib_add_two]
  ring

end KFibonacci

/-! ### Integer-indexed $K$-Fibonacci sequence -/

section KFibonacciInt

/-- Two-sided extension of `kFib K` to all integers `n : ℤ`, satisfying
`kFibInt K n = kFib K n` for `n ≥ 0` and `kFibInt K (-n) = (-1) ^ (n + 1) * kFib K n` for
`n : ℕ`. -/
@[expose] def kFibInt (K : ℤ) (n : ℤ) : ℤ :=
  if 0 ≤ n then kFib K n.toNat else (-1) ^ ((-n).toNat + 1) * kFib K (-n).toNat

/-- Definitional formula for `LinearRecurrence.kFibInt`. -/
theorem kFibInt_def (K : ℤ) (n : ℤ) :
    kFibInt K n =
      if 0 ≤ n then kFib K n.toNat else (-1) ^ ((-n).toNat + 1) * kFib K (-n).toNat :=
  rfl

/-- Agreement of `kFibInt` with `kFib` on nonnegative integers `(n : ℕ)`. -/
@[simp, grind =]
theorem kFibInt_natCast (K : ℤ) (n : ℕ) : kFibInt K n = kFib K n := by
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  simp [kFibInt_def, hn]

/-- Initial value `kFibInt K 0 = 0`. -/
@[simp, grind =]
theorem kFibInt_zero (K : ℤ) : kFibInt K 0 = 0 := by
  simpa using kFibInt_natCast K 0

/-- Initial value `kFibInt K 1 = 1`. -/
@[simp, grind =]
theorem kFibInt_one (K : ℤ) : kFibInt K 1 = 1 := by
  simpa using kFibInt_natCast K 1

/-- Negative-integer reflection formula `kFibInt K (-n) = (-1) ^ (n + 1) * kFib K n`. -/
theorem kFibInt_neg_natCast (K : ℤ) (n : ℕ) :
    kFibInt K (-n) = (-1) ^ (n + 1) * kFib K n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [kFibInt_def]
    split_ifs with hneg
    · omega
    · rw [neg_neg, Int.toNat_natCast]

/-- Evaluation `kFibInt K (-1) = 1`. -/
@[simp, grind =]
theorem kFibInt_neg_one (K : ℤ) : kFibInt K (-1) = 1 := by
  simpa using kFibInt_neg_natCast K 1

/-- Parity reflection law for `kFibInt` on arbitrary integers `n : ℤ`. -/
theorem kFibInt_neg (K : ℤ) (n : ℤ) :
    kFibInt K (-n) = if Even n then -kFibInt K n else kFibInt K n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [kFibInt_neg_natCast, kFibInt_natCast]
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm' : Even ((k + k : ℕ) : ℤ) := ⟨(k : ℤ), by push_cast; ring⟩
      have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := by
        rw [pow_add, show k + k = 2 * k by omega, pow_mul]
        norm_num
      simp only [hm', ↓reduceIte, hpow]
      ring
    · have hm' : ¬ Even ((2 * k + 1 : ℕ) : ℤ) := by
        rintro ⟨t, ht⟩
        omega
      have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
        norm_num
      simp only [hm', ↓reduceIte, hpow, one_mul]
  · rw [neg_neg, kFibInt_natCast, kFibInt_neg_natCast]
    rcases m.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm' : Even (-((k + k : ℕ) : ℤ)) := ⟨-(k : ℤ), by push_cast; ring⟩
      have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := by
        rw [pow_add, show k + k = 2 * k by omega, pow_mul]
        norm_num
      simp only [hm', ↓reduceIte, hpow]
      ring
    · have hm' : ¬ Even (-((2 * k + 1 : ℕ) : ℤ)) := by
        rintro ⟨t, ht⟩
        omega
      have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
        norm_num
      simp only [hm', ↓reduceIte, hpow, one_mul]

/-- Two-sided recurrence `kFibInt K (n + 2) = K * kFibInt K (n + 1) + kFibInt K n` for all
`n : ℤ`. -/
theorem kFibInt_add_two (K : ℤ) (n : ℤ) :
    kFibInt K (n + 2) = K * kFibInt K (n + 1) + kFibInt K n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · have h2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
    have h1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
    rw [h2, h1, kFibInt_natCast, kFibInt_natCast, kFibInt_natCast, kFib_add_two]
  · cases m with
    | zero =>
      rw [Nat.cast_zero, neg_zero, zero_add, zero_add, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        kFibInt_natCast, kFibInt_one, kFibInt_zero, kFib_two]
      ring
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        cases j with
        | zero =>
          have h2 : -((2 : ℕ) : ℤ) + 2 = 0 := by omega
          have h1 : -((2 : ℕ) : ℤ) + 1 = -1 := by omega
          rw [h2, h1, kFibInt_zero, kFibInt_neg_one, kFibInt_neg_natCast]
          simp [pow_succ]
        | succ r =>
          have h2 : -((r + 3 : ℕ) : ℤ) + 2 = -((r + 1 : ℕ) : ℤ) := by omega
          have h1 : -((r + 3 : ℕ) : ℤ) + 1 = -((r + 2 : ℕ) : ℤ) := by omega
          have h0 : -((r + 1 + 1 + 1 : ℕ) : ℤ) = -((r + 3 : ℕ) : ℤ) := rfl
          rw [h0, h2, h1, kFibInt_neg_natCast, kFibInt_neg_natCast, kFibInt_neg_natCast]
          have hrec := kFib_add_two K (r + 1)
          rw [show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] at hrec
          have hpow1 : (-1 : ℤ) ^ (r + 3 + 1) = (-1 : ℤ) ^ (r + 1 + 1) := by
            rw [show r + 3 + 1 = (r + 1 + 1) + 2 by omega, pow_add]
            norm_num
          have hpow2 : (-1 : ℤ) ^ (r + 2 + 1) = -((-1 : ℤ) ^ (r + 1 + 1)) := by
            rw [show r + 2 + 1 = (r + 1 + 1) + 1 by omega, pow_succ]
            ring
          rw [hrec, hpow1, hpow2]
          ring

/-- At `K = 1`, `kFibInt 1` coincides with Mathlib's `Int.fib` on all integers. -/
@[simp]
theorem kFibInt_one_eq_fib (n : ℤ) : kFibInt 1 n = Int.fib n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [kFibInt_natCast, kFib_one_eq_fib, Int.fib_natCast]
  · rw [kFibInt_neg_natCast, kFib_one_eq_fib, Int.fib_neg_natCast]

end KFibonacciInt

/-! ### The $(a, b)$-Fibonacci transition matrix and Cassini--Simson identities -/

section TransitionMatrix

variable {R : Type*} [CommRing R]

/-- The $2 \times 2$ transition matrix `[[a, b], [1, 0]]` associated with the second-order
recurrence `W_{n + 2} = a * W_{n + 1} + b * W_n` over a commutative ring `R`. -/
@[expose] def abFibMatrix (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional formula for `LinearRecurrence.abFibMatrix`. -/
theorem abFibMatrix_def (a b : R) :
    abFibMatrix a b =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a
        | 0, 1 => b
        | 1, 0 => 1
        | 1, 1 => 0 :=
  rfl

@[simp, grind =]
theorem abFibMatrix_zero_zero (a b : R) : abFibMatrix a b 0 0 = a :=
  rfl

@[simp, grind =]
theorem abFibMatrix_zero_one (a b : R) : abFibMatrix a b 0 1 = b :=
  rfl

@[simp, grind =]
theorem abFibMatrix_one_zero (a b : R) : abFibMatrix a b 1 0 = 1 :=
  rfl

@[simp, grind =]
theorem abFibMatrix_one_one (a b : R) : abFibMatrix a b 1 1 = 0 :=
  rfl

/-- Determinant of `abFibMatrix a b` equals `-b`. -/
@[simp]
theorem det_abFibMatrix (a b : R) : (abFibMatrix a b).det = -b := by
  rw [Matrix.det_fin_two]
  simp

/-- Ring homomorphisms commute entrywise with `abFibMatrix`. -/
theorem map_abFibMatrix {S : Type*} [CommRing S] (f : R →+* S) (a b : R) :
    (abFibMatrix a b).map f = abFibMatrix (f a) (f b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Action of `abFibMatrix a b ^ n` on the standard basis vector `![1, 0]`. -/
theorem abFibMatrix_pow_mulVec_one_zero (a b : R) (n : ℕ) :
    (abFibMatrix a b ^ n).mulVec ![1, 0] = ![horadam 0 1 a b (n + 1), horadam 0 1 a b n] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;> simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, horadam_add_two]

/-- Explicit matrix formula for `abFibMatrix a b ^ n` when `1 ≤ n`. -/
theorem abFibMatrix_pow_eq (a b : R) {n : ℕ} (hn : 1 ≤ n) :
    abFibMatrix a b ^ n =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => horadam 0 1 a b (n + 1)
        | 0, 1 => b * horadam 0 1 a b n
        | 1, 0 => horadam 0 1 a b n
        | 1, 1 => b * horadam 0 1 a b (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    clear hn
    induction m with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> simp [abFibMatrix, horadam_add_two]
    | succ m ih =>
      rw [pow_succ', ih]
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, abFibMatrix, Matrix.of_apply]
        conv_rhs => rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, horadam_add_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, abFibMatrix, Matrix.of_apply,
          Nat.add_sub_cancel]
        conv_rhs => rw [show m + 1 + 1 = m + 2 by omega, horadam_add_two]
        ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, abFibMatrix, Matrix.of_apply,
          one_mul, zero_mul, add_zero]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, abFibMatrix, Matrix.of_apply,
          one_mul, zero_mul, add_zero, Nat.add_sub_cancel]

/-- Top-left entry `(abFibMatrix a b ^ n) 0 0 = horadam 0 1 a b (n + 1)` for all `n : ℕ`. -/
theorem abFibMatrix_pow_zero_zero (a b : R) (n : ℕ) :
    (abFibMatrix a b ^ n) 0 0 = horadam 0 1 a b (n + 1) := by
  cases n with
  | zero => simp
  | succ m => rw [abFibMatrix_pow_eq a b (Nat.succ_pos m)]; rfl

/-- Top-right entry `(abFibMatrix a b ^ n) 0 1 = b * horadam 0 1 a b n` for all `n : ℕ`. -/
theorem abFibMatrix_pow_zero_one (a b : R) (n : ℕ) :
    (abFibMatrix a b ^ n) 0 1 = b * horadam 0 1 a b n := by
  cases n with
  | zero => simp
  | succ m => rw [abFibMatrix_pow_eq a b (Nat.succ_pos m)]; rfl

/-- Bottom-left entry `(abFibMatrix a b ^ n) 1 0 = horadam 0 1 a b n` for all `n : ℕ`. -/
theorem abFibMatrix_pow_one_zero (a b : R) (n : ℕ) :
    (abFibMatrix a b ^ n) 1 0 = horadam 0 1 a b n := by
  cases n with
  | zero => simp
  | succ m => rw [abFibMatrix_pow_eq a b (Nat.succ_pos m)]; rfl

/-- **Cassini--Simson identity for `horadam 0 1 a b`.** Over any commutative ring `R`,
`horadam 0 1 a b (n + 1) ^ 2 - horadam 0 1 a b (n + 2) * horadam 0 1 a b n = (-b) ^ n`. -/
theorem horadam_sq_sub_mul (a b : R) (n : ℕ) :
    horadam 0 1 a b (n + 1) ^ 2 - horadam 0 1 a b (n + 2) * horadam 0 1 a b n = (-b) ^ n := by
  simp only [horadam_zero_one_eq_lucasU]
  exact lucasU_sq_sub_mul a (-b) n

end TransitionMatrix

/-- Specialization of `abFibMatrix_pow_eq` to the $K$-Fibonacci matrix `abFibMatrix K 1` when
`1 ≤ n`. -/
theorem abFibMatrix_kFib_pow_eq (K : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    abFibMatrix K 1 ^ n =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => kFib K (n + 1)
        | 0, 1 => kFib K n
        | 1, 0 => kFib K n
        | 1, 1 => kFib K (n - 1) := by
  rw [abFibMatrix_pow_eq K 1 hn]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kFib_eq_horadam]

/-- Cassini--Simson identity for `kFib K` when `1 ≤ n`. -/
theorem kFib_sq_sub_mul {K : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    kFib K n ^ 2 - kFib K (n + 1) * kFib K (n - 1) = (-1 : ℤ) ^ (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  simp only [kFib_eq_horadam]
  have h := horadam_sq_sub_mul K (1 : ℤ) m
  have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m + 1 + 1) := by
    rw [show m + 1 + 1 = m + 2 by omega, pow_add]
    norm_num
  simpa [hpow] using h

/-- Two-sided Cassini--Simson identity for `kFibInt K` over all integers `n : ℤ`. -/
theorem kFibInt_sq_sub_mul (K : ℤ) (n : ℤ) :
    kFibInt K n ^ 2 - kFibInt K (n + 1) * kFibInt K (n - 1) = (-1 : ℤ) ^ (n + 1).natAbs := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · cases m with
    | zero => simp
    | succ k =>
      have hnat : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hadd : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
      have habs : ((k + 2 : ℕ) : ℤ).natAbs = k + 2 := Int.natAbs_natCast (k + 2)
      rw [hadd, hnat, kFibInt_natCast, kFibInt_natCast, kFibInt_natCast, habs]
      rw [← show k + 1 + 1 = k + 2 by omega]
      exact kFib_sq_sub_mul (K := K) (Nat.succ_pos k)
  · cases m with
    | zero => simp
    | succ k =>
      have hadd : -((k + 1 : ℕ) : ℤ) + 1 = -((k : ℕ) : ℤ) := by omega
      have hsub : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by omega
      rw [hadd, hsub, kFibInt_neg_natCast, kFibInt_neg_natCast, kFibInt_neg_natCast]
      have habs : (-((k : ℕ) : ℤ)).natAbs = k := by omega
      rw [habs]
      have hcs := kFib_sq_sub_mul (K := K) (n := k + 1) (Nat.succ_pos k)
      rw [Nat.add_sub_cancel] at hcs
      have hsq : ((-1 : ℤ) ^ (k + 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hprod : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 3) = 1 := by
        rw [← pow_add, show k + 1 + (k + 3) = 2 * (k + 2) by omega, pow_mul]
        norm_num
      have hsign : (-1 : ℤ) ^ (k + 1 + 1) = (-1 : ℤ) ^ k := by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]
        norm_num
      calc
        ((-1 : ℤ) ^ (k + 1 + 1) * kFib K (k + 1)) ^ 2 -
            ((-1 : ℤ) ^ (k + 1) * kFib K k) * ((-1 : ℤ) ^ (k + 2 + 1) * kFib K (k + 2))
          = ((-1 : ℤ) ^ (k + 2)) ^ 2 * kFib K (k + 1) ^ 2 -
              ((-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 3)) * (kFib K (k + 2) * kFib K k) := by
            ring
        _ = kFib K (k + 1) ^ 2 - kFib K (k + 2) * kFib K k := by rw [hsq, hprod, one_mul, one_mul]
        _ = (-1 : ℤ) ^ (k + 1 + 1) := hcs
        _ = (-1 : ℤ) ^ k := hsign

/-! ### Pure Pisano invariants for coprime moduli -/

section PisanoDefinitions

/-- The Pisano period `\pi_{a,b}(m)` of the Horadam sequence `horadam 0 1 a b` modulo `m`,
defined as the least positive period of `n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)` when `1 ≤ m`
and `Nat.Coprime b.natAbs m`, and `0` otherwise. -/
@[expose] noncomputable def pisanoPeriod (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
    sInf {k : ℕ | 1 ≤ k ∧ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k}
  else 0

/-- The rank of appearance `\alpha_{a,b}(m)` of `m` in `horadam 0 1 a b`, defined as the least
positive index `k ≥ 1` with `m ∣ horadam 0 1 a b k` when `1 ≤ m` and `Nat.Coprime b.natAbs m`,
and `0` otherwise. -/
@[expose] noncomputable def pisanoRank (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
    sInf {k : ℕ | 1 ≤ k ∧ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0}
  else 0

/-- The Pisano order `\beta_{a,b}(m)`, defined as the number of indices `k < pisanoPeriod a b m`
satisfying `(horadam (0 : ℤ) 1 a b k : ZMod m) = 0` when `1 ≤ m` and `Nat.Coprime b.natAbs m`,
and `0` otherwise. -/
@[expose] noncomputable def pisanoOrder (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
    ((Finset.range (pisanoPeriod a b m)).filter
      fun k ↦ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0).card
  else 0

/-- The Pisano residue `\omega_{a,b}(m) := (horadam 0 1 a b (pisanoRank a b m + 1) : ZMod m)`. -/
@[expose] noncomputable def pisanoResidue (a b : ℤ) (m : ℕ) : ZMod m :=
  (horadam (0 : ℤ) 1 a b (pisanoRank a b m + 1) : ZMod m)

/-- Definitional formula for `LinearRecurrence.pisanoPeriod`. -/
theorem pisanoPeriod_def (a b : ℤ) (m : ℕ) :
    pisanoPeriod a b m =
      if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
        sInf {k : ℕ | 1 ≤ k ∧ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k}
      else 0 :=
  rfl

/-- Definitional formula for `LinearRecurrence.pisanoRank`. -/
theorem pisanoRank_def (a b : ℤ) (m : ℕ) :
    pisanoRank a b m =
      if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
        sInf {k : ℕ | 1 ≤ k ∧ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0}
      else 0 :=
  rfl

/-- Definitional formula for `LinearRecurrence.pisanoOrder`. -/
theorem pisanoOrder_def (a b : ℤ) (m : ℕ) :
    pisanoOrder a b m =
      if 1 ≤ m ∧ Nat.Coprime b.natAbs m then
        ((Finset.range (pisanoPeriod a b m)).filter
          fun k ↦ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0).card
      else 0 :=
  rfl

/-- Definitional formula for `LinearRecurrence.pisanoResidue`. -/
theorem pisanoResidue_def (a b : ℤ) (m : ℕ) :
    pisanoResidue a b m = (horadam (0 : ℤ) 1 a b (pisanoRank a b m + 1) : ZMod m) :=
  rfl

@[simp, grind =]
theorem pisanoPeriod_zero (a b : ℤ) : pisanoPeriod a b 0 = 0 := by
  simp [pisanoPeriod_def]

@[simp, grind =]
theorem pisanoRank_zero (a b : ℤ) : pisanoRank a b 0 = 0 := by
  simp [pisanoRank_def]

@[simp, grind =]
theorem pisanoOrder_zero (a b : ℤ) : pisanoOrder a b 0 = 0 := by
  simp [pisanoOrder_def]

@[simp, grind =]
theorem pisanoResidue_zero (a b : ℤ) : pisanoResidue a b 0 = 1 := by
  simp [pisanoResidue_def]

@[simp, grind =]
theorem pisanoPeriod_one (a b : ℤ) : pisanoPeriod a b 1 = 1 := by
  have h1 : 1 ≤ (1 : ℕ) ∧ Nat.Coprime b.natAbs 1 := ⟨le_rfl, Nat.coprime_one_right _⟩
  rw [pisanoPeriod_def]
  split_ifs
  refine le_antisymm (Nat.sInf_le ⟨le_rfl, fun n ↦ Subsingleton.elim _ _⟩) ?_
  exact le_csInf ⟨1, le_rfl, fun n ↦ Subsingleton.elim _ _⟩ fun k hk ↦ hk.1

@[simp, grind =]
theorem pisanoRank_one (a b : ℤ) : pisanoRank a b 1 = 1 := by
  have h1 : 1 ≤ (1 : ℕ) ∧ Nat.Coprime b.natAbs 1 := ⟨le_rfl, Nat.coprime_one_right _⟩
  rw [pisanoRank_def]
  split_ifs
  refine le_antisymm (Nat.sInf_le ⟨le_rfl, Subsingleton.elim _ _⟩) ?_
  exact le_csInf ⟨1, le_rfl, Subsingleton.elim _ _⟩ fun k hk ↦ hk.1

@[simp, grind =]
theorem pisanoOrder_one (a b : ℤ) : pisanoOrder a b 1 = 1 := by
  have h1 : 1 ≤ (1 : ℕ) ∧ Nat.Coprime b.natAbs 1 := ⟨le_rfl, Nat.coprime_one_right _⟩
  rw [pisanoOrder_def]
  split_ifs
  rw [pisanoPeriod_one, Finset.range_one,
    Finset.filter_true_of_mem (fun _ _ ↦ Subsingleton.elim _ _), Finset.card_singleton]

@[simp, grind =]
theorem pisanoResidue_one (a b : ℤ) : pisanoResidue a b 1 = 0 :=
  Subsingleton.elim _ _

@[simp, grind =]
theorem pisanoPeriod_of_not_coprime {a b : ℤ} {m : ℕ} (hb : ¬ Nat.Coprime b.natAbs m) :
    pisanoPeriod a b m = 0 := by
  rw [pisanoPeriod_def]
  split_ifs with h
  · exact absurd h.2 hb
  · rfl

@[simp, grind =]
theorem pisanoRank_of_not_coprime {a b : ℤ} {m : ℕ} (hb : ¬ Nat.Coprime b.natAbs m) :
    pisanoRank a b m = 0 := by
  rw [pisanoRank_def]
  split_ifs with h
  · exact absurd h.2 hb
  · rfl

@[simp, grind =]
theorem pisanoOrder_of_not_coprime {a b : ℤ} {m : ℕ} (hb : ¬ Nat.Coprime b.natAbs m) :
    pisanoOrder a b m = 0 := by
  rw [pisanoOrder_def]
  split_ifs with h
  · exact absurd h.2 hb
  · rfl

@[simp, grind =]
theorem pisanoResidue_of_not_coprime {a b : ℤ} {m : ℕ} (hb : ¬ Nat.Coprime b.natAbs m) :
    pisanoResidue a b m = 1 := by
  rw [pisanoResidue_def, pisanoRank_of_not_coprime hb]
  simp

private lemma horadam_zmod_eq (a b : ℤ) (m n : ℕ) :
    horadam (0 : ZMod m) 1 (a : ZMod m) (b : ZMod m) n =
      (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  simp

private lemma horadam_zmod_eq_abFibMatrix_pow (a b : ℤ) (m n : ℕ) :
    (abFibMatrix (a : ZMod m) (b : ZMod m) ^ n) 1 0 = (horadam (0 : ℤ) 1 a b n : ZMod m) := by
  rw [abFibMatrix_pow_one_zero, horadam_zmod_eq]

private lemma horadam_succ_zmod_eq_abFibMatrix_pow (a b : ℤ) (m n : ℕ) :
    (abFibMatrix (a : ZMod m) (b : ZMod m) ^ n) 0 0 =
      (horadam (0 : ℤ) 1 a b (n + 1) : ZMod m) := by
  rw [abFibMatrix_pow_zero_zero, horadam_zmod_eq]

private lemma isUnit_intCast_zmod_iff {b : ℤ} {m : ℕ} :
    IsUnit (b : ZMod m) ↔ Nat.Coprime b.natAbs m := by
  rw [← ZMod.isUnit_iff_coprime]
  obtain ⟨k, rfl | rfl⟩ := b.eq_nat_or_neg
  · simp
  · simp [Int.natAbs_neg, Int.natAbs_natCast]

/-- Periodicity of `n ↦ (horadam 0 1 a b n : ZMod m)` with period `k` is equivalent to the two
boundary congruences at `k` and `k + 1`. -/
theorem periodic_horadam_zmod_iff (a b : ℤ) (m k : ℕ) :
    Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k ↔
      (horadam (0 : ℤ) 1 a b k : ZMod m) = 0 ∧
        (horadam (0 : ℤ) 1 a b (k + 1) : ZMod m) = 1 := by
  constructor
  · intro hper
    refine ⟨?_, ?_⟩
    · simpa using hper 0
    · simpa [add_comm] using hper 1
  · rintro ⟨hk0, hk1⟩ n
    induction n using Nat.twoStepInduction with
    | zero => simpa using hk0
    | one => simpa [add_comm] using hk1
    | more n ih0 ih1 =>
      have h1 : n + 2 + k = n + k + 2 := by omega
      have h2 : n + 1 + k = n + k + 1 := by omega
      dsimp only at ih0 ih1 ⊢
      rw [h1, horadam_add_two, horadam_add_two, ← h2, ih1, ih0]

/-- For `1 ≤ k`, `k` is a period of `n ↦ (horadam 0 1 a b n : ZMod m)` if and only if
`abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1`. -/
theorem periodic_horadam_zmod_iff_abFibMatrix_pow {a b : ℤ} {m k : ℕ} (hk : 1 ≤ k) :
    Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k ↔
      abFibMatrix (a : ZMod m) (b : ZMod m) ^ k = 1 := by
  rw [periodic_horadam_zmod_iff]
  constructor
  · rintro ⟨hk0, hk1⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hrec : (b : ZMod m) * (horadam (0 : ℤ) 1 a b r : ZMod m) = 1 := by
      have h := horadam_add_two ((0 : ℤ) : ZMod m) 1 (a : ZMod m) (b : ZMod m) r
      rw [show r + 2 = r + 1 + 1 by omega, hk1, hk0, mul_zero, zero_add] at h
      exact h.symm
    rw [abFibMatrix_pow_eq (a : ZMod m) (b : ZMod m) hk]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.of_apply, horadam_zmod_eq, Matrix.one_apply_eq]; exact hk1
    · simp only [Matrix.of_apply, horadam_zmod_eq, hk0, mul_zero]; rfl
    · simp only [Matrix.of_apply, horadam_zmod_eq, hk0]; rfl
    · simp only [Matrix.of_apply, Nat.add_sub_cancel, horadam_zmod_eq, hrec]; rfl
  · intro hmat
    refine ⟨?_, ?_⟩
    · rw [← horadam_zmod_eq_abFibMatrix_pow, hmat]
      rfl
    · rw [← horadam_succ_zmod_eq_abFibMatrix_pow, hmat]
      rfl

/-- Existence of a positive period of `n ↦ (horadam 0 1 a b n : ZMod m)` whenever `1 ≤ m` and
`Nat.Coprime b.natAbs m`. -/
theorem exists_pos_periodic_horadam_zmod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    ∃ k : ℕ, 1 ≤ k ∧ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k := by
  have : NeZero m := ⟨by omega⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod m) := abFibMatrix (a : ZMod m) (b : ZMod m)
  have hunit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, det_abFibMatrix, IsUnit.neg_iff]
    exact isUnit_intCast_zmod_iff.mpr hb
  obtain ⟨u, hu⟩ := hunit
  have hpow : ∃ k : ℕ, 1 ≤ k ∧ M ^ k = 1 := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ u ^ k)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have hdiv : u ^ (j - i) = 1 := by
        calc
          u ^ (j - i) = u ^ j * (u ^ i)⁻¹ := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
              Nat.cast_sub hlt.le, sub_eq_add_neg, add_comm]
          _ = u ^ i * (u ^ i)⁻¹ := by rw [hij]
          _ = 1 := mul_inv_cancel _
      simpa [← hu] using congrArg Units.val hdiv
    · refine ⟨i - j, by omega, ?_⟩
      have hdiv : u ^ (i - j) = 1 := by
        calc
          u ^ (i - j) = u ^ i * (u ^ j)⁻¹ := by
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
              Nat.cast_sub hlt.le, sub_eq_add_neg, add_comm]
          _ = u ^ j * (u ^ j)⁻¹ := by rw [hij]
          _ = 1 := mul_inv_cancel _
      simpa [← hu] using congrArg Units.val hdiv
  obtain ⟨k, hk, hMk⟩ := hpow
  exact ⟨k, hk, (periodic_horadam_zmod_iff_abFibMatrix_pow hk).mpr hMk⟩

/-- When `1 ≤ m` and `Nat.Coprime b.natAbs m`, `pisanoPeriod a b m` is the least positive period
of `n ↦ (horadam 0 1 a b n : ZMod m)`. -/
theorem isLeastPosPeriod_pisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    Function.IsLeastPosPeriod (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m))
      (pisanoPeriod a b m) := by
  classical
  rw [pisanoPeriod_def]
  split_ifs with hcond
  · have hex : Set.Nonempty
        {k : ℕ | 1 ≤ k ∧ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k} :=
      exists_pos_periodic_horadam_zmod (a := a) hm hb
    have hmem := Nat.sInf_mem hex
    rw [Function.isLeastPosPeriod_iff]
    refine ⟨hmem.1, hmem.2, fun q hqpos hqper ↦ ?_⟩
    exact Nat.sInf_le ⟨hqpos, hqper⟩
  · exact absurd ⟨hm, hb⟩ hcond

/-- Strict positivity of `pisanoPeriod a b m` when `1 ≤ m` and `Nat.Coprime b.natAbs m`. -/
theorem pisanoPeriod_pos {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    0 < pisanoPeriod a b m :=
  (isLeastPosPeriod_pisanoPeriod hm hb).pos

/-- Periodicity of `n ↦ (horadam 0 1 a b n : ZMod m)` with period `pisanoPeriod a b m`. -/
theorem periodic_pisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) (pisanoPeriod a b m) :=
  (isLeastPosPeriod_pisanoPeriod hm hb).periodic

/-- Every period `k` of `n ↦ (horadam 0 1 a b n : ZMod m)` is a multiple of `pisanoPeriod a b m`. -/
theorem pisanoPeriod_dvd_iff_periodic {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    pisanoPeriod a b m ∣ k ↔
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b n : ZMod m)) k := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [mul_comm]
    exact (periodic_pisanoPeriod hm hb).nat_mul t
  · intro hk
    exact (isLeastPosPeriod_pisanoPeriod hm hb).dvd_of_periodic hk

/-- Identification of `pisanoPeriod a b m` with the multiplicative order of
`abFibMatrix (a : ZMod m) (b : ZMod m)`. -/
theorem pisanoPeriod_eq_orderOf {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    pisanoPeriod a b m = orderOf (abFibMatrix (a : ZMod m) (b : ZMod m)) := by
  have hpos := pisanoPeriod_pos (a := a) hm hb
  have hper := periodic_pisanoPeriod (a := a) hm hb
  have hpow : abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoPeriod a b m = 1 :=
    (periodic_horadam_zmod_iff_abFibMatrix_pow hpos).mp hper
  refine ((orderOf_eq_iff hpos).mpr ⟨hpow, fun k hk hkpos ↦ ?_⟩).symm
  intro hk1
  have hkper := (periodic_horadam_zmod_iff_abFibMatrix_pow hkpos).mpr hk1
  exact absurd ((isLeastPosPeriod_pisanoPeriod hm hb).le_of_periodic hkpos hkper) (not_le_of_gt hk)

/-- Existence of a positive zero index of `horadam 0 1 a b` modulo `m` when `1 ≤ m` and
`Nat.Coprime b.natAbs m`. -/
theorem exists_pos_horadam_zmod_eq_zero {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    ∃ k : ℕ, 1 ≤ k ∧ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0 := by
  refine ⟨pisanoPeriod a b m, pisanoPeriod_pos hm hb, ?_⟩
  have hper := periodic_pisanoPeriod (a := a) hm hb
  exact ((periodic_horadam_zmod_iff a b m (pisanoPeriod a b m)).mp hper).1

/-- Strict positivity of `pisanoRank a b m` when `1 ≤ m` and `Nat.Coprime b.natAbs m`. -/
theorem pisanoRank_pos {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    0 < pisanoRank a b m := by
  classical
  rw [pisanoRank_def]
  split_ifs with hcond
  · have hex : Set.Nonempty {k : ℕ | 1 ≤ k ∧ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0} :=
      exists_pos_horadam_zmod_eq_zero hm hb
    exact (Nat.sInf_mem hex).1
  · exact absurd ⟨hm, hb⟩ hcond

/-- Vanishing of `horadam 0 1 a b (pisanoRank a b m)` modulo `m`. -/
theorem horadam_pisanoRank_zmod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    (horadam (0 : ℤ) 1 a b (pisanoRank a b m) : ZMod m) = 0 := by
  classical
  rw [pisanoRank_def]
  split_ifs with hcond
  · have hex : Set.Nonempty {k : ℕ | 1 ≤ k ∧ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0} :=
      exists_pos_horadam_zmod_eq_zero hm hb
    exact (Nat.sInf_mem hex).2
  · exact absurd ⟨hm, hb⟩ hcond

/-- Minimality of `pisanoRank a b m`: it bounds below every positive index `k` where
`horadam 0 1 a b k` vanishes modulo `m`. -/
theorem pisanoRank_le_of_eq_zero {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m)
    (hk : 1 ≤ k) (h0 : (horadam (0 : ℤ) 1 a b k : ZMod m) = 0) :
    pisanoRank a b m ≤ k := by
  rw [pisanoRank_def]
  split_ifs with hcond
  · exact Nat.sInf_le ⟨hk, h0⟩
  · exact absurd ⟨hm, hb⟩ hcond

/-- Non-vanishing of `horadam 0 1 a b k` modulo `m` for `0 < k < pisanoRank a b m`. -/
theorem horadam_zmod_ne_zero_of_lt_pisanoRank {a b : ℤ} {m k : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) (hk_pos : 0 < k) (hk_lt : k < pisanoRank a b m) :
    (horadam (0 : ℤ) 1 a b k : ZMod m) ≠ 0 :=
  fun h0 ↦ absurd (pisanoRank_le_of_eq_zero hm hb hk_pos h0) (not_le_of_gt hk_lt)

/-- Upper bound `pisanoRank a b m ≤ pisanoPeriod a b m`. -/
theorem pisanoRank_le_pisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    pisanoRank a b m ≤ pisanoPeriod a b m := by
  have hper := ((periodic_horadam_zmod_iff a b m (pisanoPeriod a b m)).mp
    (periodic_pisanoPeriod hm hb)).1
  exact pisanoRank_le_of_eq_zero hm hb (pisanoPeriod_pos hm hb) hper

/-- Evaluation formula for `pisanoOrder a b m` as a filtered cardinality when `1 ≤ m` and
`Nat.Coprime b.natAbs m`. -/
theorem pisanoOrder_eq_card {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    pisanoOrder a b m =
      ((Finset.range (pisanoPeriod a b m)).filter
        fun k ↦ (horadam (0 : ℤ) 1 a b k : ZMod m) = 0).card := by
  rw [pisanoOrder_def]
  split_ifs with hcond
  · rfl
  · exact absurd ⟨hm, hb⟩ hcond

/-- Strict positivity of `pisanoOrder a b m` when `1 ≤ m` and `Nat.Coprime b.natAbs m`. -/
theorem pisanoOrder_pos {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    0 < pisanoOrder a b m := by
  rw [pisanoOrder_eq_card hm hb, Finset.card_pos]
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pisanoPeriod_pos hm hb), by simp⟩⟩

/-- Matrix power at the rank of appearance:
`abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoRank a b m` is the scalar matrix
`pisanoResidue a b m • 1`. -/
theorem abFibMatrix_pow_pisanoRank {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    abFibMatrix (a : ZMod m) (b : ZMod m) ^ pisanoRank a b m = pisanoResidue a b m • 1 := by
  have hrpos := pisanoRank_pos (a := a) hm hb
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hrpos.ne'
  have hr0_rank : horadam (0 : ZMod m) 1 (a : ZMod m) (b : ZMod m) (pisanoRank a b m) = 0 := by
    simpa using horadam_pisanoRank_zmod hm hb
  have hr0 : (horadam (0 : ℤ) 1 a b (r + 1) : ZMod m) = 0 := by
    rw [← hr]
    exact horadam_pisanoRank_zmod hm hb
  have hrec : (b : ZMod m) * horadam (0 : ZMod m) 1 (a : ZMod m) (b : ZMod m) r =
      pisanoResidue a b m := by
    rw [pisanoResidue_def, hr]
    have h := horadam_add_two ((0 : ℤ) : ZMod m) 1 (a : ZMod m) (b : ZMod m) r
    rw [show r + 2 = r + 1 + 1 by omega, hr0, mul_zero, zero_add] at h
    simpa using h.symm
  rw [abFibMatrix_pow_eq (a : ZMod m) (b : ZMod m) hrpos]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pisanoResidue_def]
  · simp [hr0_rank]
  · simp [hr0_rank]
  · simp [hr, hrec]

/-- Squaring identity `pisanoResidue a b m ^ 2 = (-b : ZMod m) ^ pisanoRank a b m`. -/
theorem pisanoResidue_sq {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    pisanoResidue a b m ^ 2 = (-b : ZMod m) ^ pisanoRank a b m := by
  have hdet := congrArg Matrix.det (abFibMatrix_pow_pisanoRank (a := a) hm hb)
  rw [Matrix.det_pow, det_abFibMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
    mul_one] at hdet
  exact hdet.symm

/-- Invertibility of `pisanoResidue a b m` in `ZMod m` whenever `1 ≤ m` and
`Nat.Coprime b.natAbs m`. -/
theorem isUnit_pisanoResidue {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) (hb : Nat.Coprime b.natAbs m) :
    IsUnit (pisanoResidue a b m) := by
  have hsq : IsUnit (pisanoResidue a b m * pisanoResidue a b m) := by
    rw [← sq, pisanoResidue_sq hm hb]
    exact ((isUnit_intCast_zmod_iff.mpr hb).neg).pow _
  exact isUnit_of_mul_isUnit_left hsq

end PisanoDefinitions

/-! ### Eventual Pisano invariants without coprimality -/

section EventualPisano

/-- The eventual Pisano period of `horadam 0 1 a b` modulo `m ≥ 1`, defined without assuming
`Nat.Coprime b.natAbs m` as the least positive `k` such that
`n ↦ (horadam 0 1 a b (n + N) : ZMod m)` is `k`-periodic for some `N : ℕ`
(and `0` when `m = 0`). -/
@[expose] noncomputable def eventualPisanoPeriod (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m then
    sInf {k : ℕ | 1 ≤ k ∧ ∃ N : ℕ,
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k}
  else 0

/-- The eventual Pisano preperiod of `horadam 0 1 a b` modulo `m ≥ 1`, defined as the least index
`N : ℕ` from which `horadam 0 1 a b` modulo `m` has period `eventualPisanoPeriod a b m` (and `0`
when `m = 0`). -/
@[expose] noncomputable def eventualPisanoPreperiod (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m then
    sInf {N : ℕ | Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m))
      (eventualPisanoPeriod a b m)}
  else 0

/-- The eventual Pisano order of `horadam 0 1 a b` modulo `m ≥ 1`, counting zeros modulo `m` over
one cycle `[N₀, N₀ + P)` where `N₀ = eventualPisanoPreperiod a b m` and
`P = eventualPisanoPeriod a b m` (and `0` when `m = 0`). -/
@[expose] noncomputable def eventualPisanoOrder (a b : ℤ) (m : ℕ) : ℕ :=
  if 1 ≤ m then
    ((Finset.range (eventualPisanoPeriod a b m)).filter
      fun k ↦ (horadam (0 : ℤ) 1 a b (eventualPisanoPreperiod a b m + k) : ZMod m) = 0).card
  else 0

/-- Definitional formula for `LinearRecurrence.eventualPisanoPeriod`. -/
theorem eventualPisanoPeriod_def (a b : ℤ) (m : ℕ) :
    eventualPisanoPeriod a b m =
      if 1 ≤ m then
        sInf {k : ℕ | 1 ≤ k ∧ ∃ N : ℕ,
          Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k}
      else 0 :=
  rfl

/-- Definitional formula for `LinearRecurrence.eventualPisanoPreperiod`. -/
theorem eventualPisanoPreperiod_def (a b : ℤ) (m : ℕ) :
    eventualPisanoPreperiod a b m =
      if 1 ≤ m then
        sInf {N : ℕ | Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m))
          (eventualPisanoPeriod a b m)}
      else 0 :=
  rfl

/-- Definitional formula for `LinearRecurrence.eventualPisanoOrder`. -/
theorem eventualPisanoOrder_def (a b : ℤ) (m : ℕ) :
    eventualPisanoOrder a b m =
      if 1 ≤ m then
        ((Finset.range (eventualPisanoPeriod a b m)).filter
          fun k ↦ (horadam (0 : ℤ) 1 a b (eventualPisanoPreperiod a b m + k) : ZMod m) = 0).card
      else 0 :=
  rfl

@[simp, grind =]
theorem eventualPisanoPeriod_zero (a b : ℤ) : eventualPisanoPeriod a b 0 = 0 := by
  simp [eventualPisanoPeriod_def]

@[simp, grind =]
theorem eventualPisanoPreperiod_zero (a b : ℤ) : eventualPisanoPreperiod a b 0 = 0 := by
  simp [eventualPisanoPreperiod_def]

@[simp, grind =]
theorem eventualPisanoOrder_zero (a b : ℤ) : eventualPisanoOrder a b 0 = 0 := by
  simp [eventualPisanoOrder_def]

@[simp, grind =]
theorem eventualPisanoPeriod_one (a b : ℤ) : eventualPisanoPeriod a b 1 = 1 := by
  simp only [eventualPisanoPeriod_def, le_rfl, ↓reduceIte]
  refine le_antisymm (Nat.sInf_le ⟨le_rfl, 0, fun n ↦ Subsingleton.elim _ _⟩) ?_
  exact le_csInf ⟨1, le_rfl, 0, fun n ↦ Subsingleton.elim _ _⟩ fun k hk ↦ hk.1

@[simp, grind =]
theorem eventualPisanoPreperiod_one (a b : ℤ) : eventualPisanoPreperiod a b 1 = 0 := by
  simp only [eventualPisanoPreperiod_def, le_rfl, ↓reduceIte]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le fun n ↦ Subsingleton.elim _ _)

@[simp, grind =]
theorem eventualPisanoOrder_one (a b : ℤ) : eventualPisanoOrder a b 1 = 1 := by
  rw [eventualPisanoOrder_def]
  split_ifs
  · rw [eventualPisanoPeriod_one, Finset.range_one,
      Finset.filter_true_of_mem (fun _ _ ↦ Subsingleton.elim _ _), Finset.card_singleton]
  · omega

private lemma horadam_zmod_state_succ (a b : ℤ) (m n : ℕ) :
    ((horadam (0 : ℤ) 1 a b (n + 2) : ZMod m), (horadam (0 : ℤ) 1 a b (n + 1) : ZMod m)) =
      ((a : ZMod m) * (horadam (0 : ℤ) 1 a b (n + 1) : ZMod m) +
        (b : ZMod m) * (horadam (0 : ℤ) 1 a b n : ZMod m),
        (horadam (0 : ℤ) 1 a b (n + 1) : ZMod m)) := by
  ext <;> simp [horadam_add_two]

/-- Every Horadam sequence modulo `m ≥ 1` is eventually periodic, without any coprimality
assumption on `b` and `m`. -/
theorem exists_pos_eventually_periodic_horadam_zmod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ∃ k N : ℕ, 1 ≤ k ∧
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k := by
  have : NeZero m := ⟨by omega⟩
  let S : ℕ → ZMod m × ZMod m :=
    fun n ↦ ((horadam (0 : ℤ) 1 a b (n + 1) : ZMod m), (horadam (0 : ℤ) 1 a b n : ZMod m))
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite S
  have hshift : ∀ x y : ℕ, S x = S y → ∀ r : ℕ, S (x + r) = S (y + r) := by
    intro x y hxy r
    induction r with
    | zero => simpa using hxy
    | succ r ih =>
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only [S] at h1 h2 ⊢
      rw [show x + (r + 1) + 1 = x + r + 2 by omega,
        show y + (r + 1) + 1 = y + r + 2 by omega,
        show x + (r + 1) = x + r + 1 by omega,
        show y + (r + 1) = y + r + 1 by omega]
      rw [horadam_zmod_state_succ, horadam_zmod_state_succ, h1, h2]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - i, i, by omega, fun n ↦ ?_⟩
    have heq := congrArg Prod.snd (hshift i j hij n)
    dsimp only [S] at heq ⊢
    rw [show n + (j - i) + i = j + n by omega, show n + i = i + n by omega]
    exact heq.symm
  · refine ⟨i - j, j, by omega, fun n ↦ ?_⟩
    have heq := congrArg Prod.snd (hshift j i hij.symm n)
    dsimp only [S] at heq ⊢
    rw [show n + (i - j) + j = i + n by omega, show n + j = j + n by omega]
    exact heq.symm

/-- Strict positivity of `eventualPisanoPeriod a b m` for `1 ≤ m`. -/
theorem eventualPisanoPeriod_pos {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    0 < eventualPisanoPeriod a b m := by
  classical
  simp only [eventualPisanoPeriod_def, hm, ↓reduceIte]
  have hex : Set.Nonempty {k : ℕ | 1 ≤ k ∧ ∃ N : ℕ,
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k} := by
    obtain ⟨k, N, hk, hper⟩ := exists_pos_eventually_periodic_horadam_zmod (a := a) (b := b) hm
    exact ⟨k, hk, N, hper⟩
  exact (Nat.sInf_mem hex).1

private lemma exists_preperiod_eventualPisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : ℕ, Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m))
      (eventualPisanoPeriod a b m) := by
  classical
  simp only [eventualPisanoPeriod_def, hm, ↓reduceIte]
  have hex : Set.Nonempty {k : ℕ | 1 ≤ k ∧ ∃ N : ℕ,
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k} := by
    obtain ⟨k, N, hk, hper⟩ := exists_pos_eventually_periodic_horadam_zmod (a := a) (b := b) hm
    exact ⟨k, hk, N, hper⟩
  exact (Nat.sInf_mem hex).2

/-- The shifted sequence `n ↦ (horadam 0 1 a b (n + eventualPisanoPreperiod a b m) : ZMod m)` is
periodic with period `eventualPisanoPeriod a b m`. -/
theorem periodic_eventualPisanoPreperiod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    Function.Periodic
      (fun n ↦ (horadam (0 : ℤ) 1 a b (n + eventualPisanoPreperiod a b m) : ZMod m))
      (eventualPisanoPeriod a b m) := by
  classical
  simp only [eventualPisanoPreperiod_def, hm, ↓reduceIte]
  have hex : Set.Nonempty {N : ℕ |
      Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m))
        (eventualPisanoPeriod a b m)} :=
    exists_preperiod_eventualPisanoPeriod hm
  exact Nat.sInf_mem hex

/-- `eventualPisanoPeriod a b m` is the least positive period of the eventual cycle starting at
`eventualPisanoPreperiod a b m`. -/
theorem isLeastPosPeriod_eventualPisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    Function.IsLeastPosPeriod
      (fun n ↦ (horadam (0 : ℤ) 1 a b (n + eventualPisanoPreperiod a b m) : ZMod m))
      (eventualPisanoPeriod a b m) := by
  rw [Function.isLeastPosPeriod_iff]
  refine ⟨eventualPisanoPeriod_pos hm, periodic_eventualPisanoPreperiod hm,
    fun q hq_pos hq_per ↦ ?_⟩
  simp only [eventualPisanoPeriod_def, hm, ↓reduceIte]
  exact Nat.sInf_le ⟨hq_pos, eventualPisanoPreperiod a b m, hq_per⟩

/-- Every eventual period `k` starting from any `N` is divisible by
`eventualPisanoPeriod a b m`. -/
theorem eventualPisanoPeriod_dvd_of_eventually_periodic {a b : ℤ} {m N k : ℕ} (hm : 1 ≤ m)
    (hper : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k) :
    eventualPisanoPeriod a b m ∣ k := by
  set N₀ := eventualPisanoPreperiod a b m
  have hP := periodic_eventualPisanoPreperiod (a := a) (b := b) hm
  have hper_max : Function.Periodic
      (fun n ↦ (horadam (0 : ℤ) 1 a b (n + max N N₀) : ZMod m)) k := by
    intro n
    dsimp only
    have hidx1 : n + k + max N N₀ = (n + (max N N₀ - N)) + k + N := by omega
    have hidx2 : n + max N N₀ = (n + (max N N₀ - N)) + N := by omega
    rw [hidx1, hidx2]
    exact hper _
  have hP_max : Function.Periodic
      (fun n ↦ (horadam (0 : ℤ) 1 a b (n + max N N₀) : ZMod m))
      (eventualPisanoPeriod a b m) := by
    intro n
    dsimp only
    have hidx1 : n + eventualPisanoPeriod a b m + max N N₀ =
        (n + (max N N₀ - N₀)) + eventualPisanoPeriod a b m + N₀ := by omega
    have hidx2 : n + max N N₀ = (n + (max N N₀ - N₀)) + N₀ := by omega
    rw [hidx1, hidx2]
    exact hP _
  have hgcd : Function.Periodic
      (fun n ↦ (horadam (0 : ℤ) 1 a b (n + max N N₀) : ZMod m))
      (Nat.gcd (eventualPisanoPeriod a b m) k) :=
    hP_max.nat_gcd hper_max
  have hgcd_pos : 0 < Nat.gcd (eventualPisanoPeriod a b m) k :=
    Nat.gcd_pos_of_pos_left k (eventualPisanoPeriod_pos hm)
  have hle : eventualPisanoPeriod a b m ≤ Nat.gcd (eventualPisanoPeriod a b m) k := by
    have hs : sInf {k : ℕ | 1 ≤ k ∧ ∃ N : ℕ,
        Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k} ≤
        Nat.gcd (eventualPisanoPeriod a b m) k :=
      Nat.sInf_le ⟨hgcd_pos, max N N₀, hgcd⟩
    simpa only [eventualPisanoPeriod_def, hm, ↓reduceIte] using hs
  have hge : Nat.gcd (eventualPisanoPeriod a b m) k ≤ eventualPisanoPeriod a b m :=
    Nat.gcd_le_left k (eventualPisanoPeriod_pos hm)
  have heq : Nat.gcd (eventualPisanoPeriod a b m) k = eventualPisanoPeriod a b m :=
    le_antisymm hge hle
  rw [← heq]
  exact Nat.gcd_dvd_right _ _

/-- `eventualPisanoPreperiod a b m` is bounded above by every starting index `N` admitting a
positive eventual period `k ≥ 1`. -/
theorem eventualPisanoPreperiod_le_of_periodic {a b : ℤ} {m N k : ℕ} (hm : 1 ≤ m)
    (hk_pos : 1 ≤ k)
    (hper : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) k) :
    eventualPisanoPreperiod a b m ≤ N := by
  obtain ⟨N₀, hP⟩ := exists_preperiod_eventualPisanoPeriod (a := a) (b := b) hm
  set P := eventualPisanoPeriod a b m
  have hper_P : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 a b (n + N) : ZMod m)) P := by
    intro n
    dsimp only
    have hmul : ∀ t r : ℕ,
        (horadam (0 : ℤ) 1 a b (r + t * k + N) : ZMod m) =
          (horadam (0 : ℤ) 1 a b (r + N) : ZMod m) :=
      fun t r ↦ hper.nat_mul t r
    have hge : N₀ ≤ n + N₀ * k + N := by
      have : N₀ ≤ N₀ * k := Nat.le_mul_of_pos_right N₀ hk_pos
      omega
    have h1 : (horadam (0 : ℤ) 1 a b (n + P + N) : ZMod m) =
        (horadam (0 : ℤ) 1 a b ((n + P) + N₀ * k + N) : ZMod m) :=
      (hmul N₀ (n + P)).symm
    have h2 : (horadam (0 : ℤ) 1 a b (n + N) : ZMod m) =
        (horadam (0 : ℤ) 1 a b (n + N₀ * k + N) : ZMod m) :=
      (hmul N₀ n).symm
    have hidx : (n + P) + N₀ * k + N = (n + N₀ * k + N - N₀) + P + N₀ := by omega
    have hidx2 : n + N₀ * k + N = (n + N₀ * k + N - N₀) + N₀ := by omega
    have hP' := hP (n + N₀ * k + N - N₀)
    dsimp only at hP'
    rw [h1, hidx, hP', ← hidx2, ← h2]
  simp only [eventualPisanoPreperiod_def, hm, ↓reduceIte]
  exact Nat.sInf_le hper_P

/-- Evaluation formula for `eventualPisanoOrder a b m` when `1 ≤ m`. -/
theorem eventualPisanoOrder_eq_card {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    eventualPisanoOrder a b m =
      ((Finset.range (eventualPisanoPeriod a b m)).filter
        fun k ↦ (horadam (0 : ℤ) 1 a b (eventualPisanoPreperiod a b m + k) : ZMod m) = 0).card := by
  simp only [eventualPisanoOrder_def, hm, ↓reduceIte]

/-- When `1 ≤ m` and `Nat.Coprime b.natAbs m`, the eventual preperiod vanishes. -/
theorem eventualPisanoPreperiod_eq_zero {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    eventualPisanoPreperiod a b m = 0 := by
  exact Nat.eq_zero_of_le_zero
    (eventualPisanoPreperiod_le_of_periodic hm (pisanoPeriod_pos hm hb)
      (by simpa using periodic_pisanoPeriod (a := a) hm hb))

/-- Characterization of pure periodicity: for `1 ≤ m`, `eventualPisanoPreperiod a b m = 0` if
and only if `Nat.Coprime b.natAbs m`. -/
theorem eventualPisanoPreperiod_eq_zero_iff {a b : ℤ} {m : ℕ} (hm : 1 ≤ m) :
    eventualPisanoPreperiod a b m = 0 ↔ Nat.Coprime b.natAbs m := by
  constructor
  · intro h0
    have hper := periodic_eventualPisanoPreperiod (a := a) (b := b) hm
    rw [h0] at hper
    simp only [add_zero] at hper
    have hP := eventualPisanoPeriod_pos (a := a) (b := b) hm
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_one_of_ne_zero hP.ne'
    have hbd := (periodic_horadam_zmod_iff a b m (eventualPisanoPeriod a b m)).mp hper
    have hrec := horadam_add_two ((0 : ℤ) : ZMod m) 1 (a : ZMod m) (b : ZMod m) r
    rw [show r + 2 = r + 1 + 1 by omega, ← hr, hbd.1, hbd.2, mul_zero, zero_add] at hrec
    rw [← isUnit_intCast_zmod_iff]
    exact IsUnit.of_mul_eq_one _ hrec.symm
  · exact eventualPisanoPreperiod_eq_zero hm

/-- When `1 ≤ m` and `Nat.Coprime b.natAbs m`, `eventualPisanoPeriod a b m = pisanoPeriod a b m`. -/
theorem eventualPisanoPeriod_eq_pisanoPeriod {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    eventualPisanoPeriod a b m = pisanoPeriod a b m := by
  have h1 : eventualPisanoPeriod a b m ∣ pisanoPeriod a b m := by
    refine eventualPisanoPeriod_dvd_of_eventually_periodic (N := 0) hm ?_
    intro n
    dsimp only
    rw [add_zero, add_zero]
    exact periodic_pisanoPeriod (a := a) hm hb n
  have h2 : pisanoPeriod a b m ∣ eventualPisanoPeriod a b m := by
    rw [pisanoPeriod_dvd_iff_periodic hm hb]
    have h := periodic_eventualPisanoPreperiod (a := a) (b := b) hm
    rw [eventualPisanoPreperiod_eq_zero hm hb] at h
    intro n
    simpa [add_zero] using h n
  exact Nat.dvd_antisymm h1 h2

/-- When `1 ≤ m` and `Nat.Coprime b.natAbs m`, `eventualPisanoOrder a b m = pisanoOrder a b m`. -/
theorem eventualPisanoOrder_eq_pisanoOrder {a b : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hb : Nat.Coprime b.natAbs m) :
    eventualPisanoOrder a b m = pisanoOrder a b m := by
  rw [eventualPisanoOrder_eq_card hm, pisanoOrder_eq_card hm hb,
    eventualPisanoPreperiod_eq_zero hm hb, eventualPisanoPeriod_eq_pisanoPeriod hm hb]
  simp

end EventualPisano

/-! ### Non-vacuity and negative witnesses -/

/-- Fibonacci modulo `2`: `pisanoPeriod 1 1 2 = 3`, `pisanoRank 1 1 2 = 3`,
`pisanoOrder 1 1 2 = 1`, and `pisanoResidue 1 1 2 = 1`. -/
theorem pisano_fib_two_witness :
    pisanoPeriod 1 1 2 = 3 ∧ pisanoRank 1 1 2 = 3 ∧
      pisanoOrder 1 1 2 = 1 ∧ pisanoResidue 1 1 2 = 1 := by
  have hper3 : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 2)) 3 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot1 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 2)) 1 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hpi : pisanoPeriod 1 1 2 = 3 := by
    refine (isLeastPosPeriod_pisanoPeriod (a := 1) (b := 1) (m := 2) (by decide)
      (by decide)).unique ?_
    rw [Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd (by decide)]
    refine ⟨hper3, fun q hq3 hqlt ↦ ?_⟩
    have hq1 : q = 1 := by
      rcases hq3 with ⟨t, ht⟩
      have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact hq1 ▸ hnot1
  have hrk : pisanoRank 1 1 2 = 3 := by
    refine le_antisymm (pisanoRank_le_of_eq_zero (by decide) (by decide) (by decide)
      (by decide)) ?_
    by_contra! hlt
    have hk_pos : 0 < pisanoRank 1 1 2 := pisanoRank_pos (by decide) (by decide)
    have h0 := horadam_pisanoRank_zmod (a := 1) (b := 1) (m := 2) (by decide) (by decide)
    have hcases : pisanoRank 1 1 2 = 1 ∨ pisanoRank 1 1 2 = 2 := by omega
    rcases hcases with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  have hord : pisanoOrder 1 1 2 = 1 := by
    rw [pisanoOrder_eq_card (by decide) (by decide), hpi]
    decide
  have hres : pisanoResidue 1 1 2 = 1 := by
    rw [pisanoResidue_def, hrk]
    decide
  exact ⟨hpi, hrk, hord, hres⟩

/-- Fibonacci modulo `3`: `pisanoPeriod 1 1 3 = 8`, `pisanoRank 1 1 3 = 4`,
`pisanoOrder 1 1 3 = 2`, and `pisanoResidue 1 1 3 = 2`. -/
theorem pisano_fib_three_witness :
    pisanoPeriod 1 1 3 = 8 ∧ pisanoRank 1 1 3 = 4 ∧
      pisanoOrder 1 1 3 = 2 ∧ pisanoResidue 1 1 3 = 2 := by
  have hper8 : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 3)) 8 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot1 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 3)) 1 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot2 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 3)) 2 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot4 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (1 : ℤ) n : ZMod 3)) 4 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hpi : pisanoPeriod 1 1 3 = 8 := by
    refine (isLeastPosPeriod_pisanoPeriod (a := 1) (b := 1) (m := 3) (by decide)
      (by decide)).unique ?_
    rw [Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd (by decide)]
    refine ⟨hper8, fun q hq8 hqlt ↦ ?_⟩
    have hq_cases : q = 1 ∨ q = 2 ∨ q = 4 := by
      rcases hq8 with ⟨t, ht⟩
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hq_cases with rfl | rfl | rfl
    · exact hnot1
    · exact hnot2
    · exact hnot4
  have hrk : pisanoRank 1 1 3 = 4 := by
    refine le_antisymm (pisanoRank_le_of_eq_zero (by decide) (by decide) (by decide)
      (by decide)) ?_
    by_contra! hlt
    have hk_pos : 0 < pisanoRank 1 1 3 := pisanoRank_pos (by decide) (by decide)
    have h0 := horadam_pisanoRank_zmod (a := 1) (b := 1) (m := 3) (by decide) (by decide)
    have hcases : pisanoRank 1 1 3 = 1 ∨ pisanoRank 1 1 3 = 2 ∨ pisanoRank 1 1 3 = 3 := by omega
    rcases hcases with h | h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  have hord : pisanoOrder 1 1 3 = 2 := by
    rw [pisanoOrder_eq_card (by decide) (by decide), hpi]
    decide
  have hres : pisanoResidue 1 1 3 = 2 := by
    rw [pisanoResidue_def, hrk]
    decide
  exact ⟨hpi, hrk, hord, hres⟩

/-- Non-unit parameter `(a, b) = (1, 2)` modulo `3`: `pisanoPeriod 1 2 3 = 6`,
`pisanoRank 1 2 3 = 3`, `pisanoOrder 1 2 3 = 2`, and `pisanoResidue 1 2 3 = 2`. -/
theorem pisano_one_two_three_witness :
    pisanoPeriod 1 2 3 = 6 ∧ pisanoRank 1 2 3 = 3 ∧
      pisanoOrder 1 2 3 = 2 ∧ pisanoResidue 1 2 3 = 2 := by
  have hper6 : Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 3)) 6 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot1 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 3)) 1 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot2 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 3)) 2 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hnot3 :
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 3)) 3 := by
    rw [periodic_horadam_zmod_iff]
    decide
  have hpi : pisanoPeriod 1 2 3 = 6 := by
    refine (isLeastPosPeriod_pisanoPeriod (a := 1) (b := 2) (m := 3) (by decide)
      (by decide)).unique ?_
    rw [Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd (by decide)]
    refine ⟨hper6, fun q hq6 hqlt ↦ ?_⟩
    have hq_cases : q = 1 ∨ q = 2 ∨ q = 3 := by
      rcases hq6 with ⟨t, ht⟩
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hq_cases with rfl | rfl | rfl
    · exact hnot1
    · exact hnot2
    · exact hnot3
  have hrk : pisanoRank 1 2 3 = 3 := by
    refine le_antisymm (pisanoRank_le_of_eq_zero (by decide) (by decide) (by decide)
      (by decide)) ?_
    by_contra! hlt
    have hk_pos : 0 < pisanoRank 1 2 3 := pisanoRank_pos (by decide) (by decide)
    have h0 := horadam_pisanoRank_zmod (a := 1) (b := 2) (m := 3) (by decide) (by decide)
    have hcases : pisanoRank 1 2 3 = 1 ∨ pisanoRank 1 2 3 = 2 := by omega
    rcases hcases with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  have hord : pisanoOrder 1 2 3 = 2 := by
    rw [pisanoOrder_eq_card (by decide) (by decide), hpi]
    decide
  have hres : pisanoResidue 1 2 3 = 2 := by
    rw [pisanoResidue_def, hrk]
    decide
  exact ⟨hpi, hrk, hord, hres⟩

private lemma horadam_one_two_zmod_two (n : ℕ) (hn : 1 ≤ n) :
    (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 2) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp [horadam_add_two]
    | succ k =>
      have hrec := horadam_add_two ((0 : ℤ) : ZMod 2) 1 ((1 : ℤ) : ZMod 2) ((2 : ℤ) : ZMod 2)
        (k + 1)
      rw [show k + 1 + 1 + 1 = k + 1 + 2 by omega, hrec]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      have h1 : ((1 : ℤ) : ZMod 2) = 1 := rfl
      rw [h2, h1, zero_mul, add_zero, one_mul]
      exact ih (by omega)

/-- Non-coprime witness and negative periodicity witness: for `(a, b) = (1, 2)` and `m = 2`,
the sequence modulo `2` is `(0, 1, 1, 1, ...)`, which has no positive pure period, so
`pisanoPeriod 1 2 2 = 0`, while `eventualPisanoPeriod 1 2 2 = 1`,
`eventualPisanoPreperiod 1 2 2 = 1`, and `eventualPisanoOrder 1 2 2 = 0`. -/
theorem pisano_noncoprime_witness :
    pisanoPeriod 1 2 2 = 0 ∧
      (∀ k : ℕ, 1 ≤ k →
        ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 2)) k) ∧
      eventualPisanoPeriod 1 2 2 = 1 ∧
      eventualPisanoPreperiod 1 2 2 = 1 ∧
      eventualPisanoOrder 1 2 2 = 0 := by
  have hcop : ¬ Nat.Coprime (2 : ℤ).natAbs 2 := by decide
  have hpi : pisanoPeriod 1 2 2 = 0 := pisanoPeriod_of_not_coprime hcop
  have hnper : ∀ k : ℕ, 1 ≤ k →
      ¬ Function.Periodic (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) n : ZMod 2)) k := by
    intro k hk hper
    rw [periodic_horadam_zmod_iff] at hper
    have h1 := horadam_one_two_zmod_two k hk
    rw [hper.1] at h1
    exact absurd h1 (by decide)
  have hev_per1 : Function.Periodic
      (fun n ↦ (horadam (0 : ℤ) 1 (1 : ℤ) (2 : ℤ) (n + 1) : ZMod 2)) 1 := by
    intro n
    dsimp only
    rw [horadam_one_two_zmod_two (n + 1 + 1) (by omega),
      horadam_one_two_zmod_two (n + 1) (by omega)]
  have hevP : eventualPisanoPeriod 1 2 2 = 1 := by
    refine le_antisymm ?_ (eventualPisanoPeriod_pos (by decide))
    simp only [eventualPisanoPeriod_def, (by decide : 1 ≤ 2), ↓reduceIte]
    exact Nat.sInf_le ⟨le_rfl, 1, hev_per1⟩
  have hevN : eventualPisanoPreperiod 1 2 2 = 1 := by
    refine le_antisymm ?_ ?_
    · exact eventualPisanoPreperiod_le_of_periodic (by decide) le_rfl hev_per1
    · by_contra! hlt
      have h0 : eventualPisanoPreperiod 1 2 2 = 0 := by omega
      exact absurd h0 ((eventualPisanoPreperiod_eq_zero_iff (by decide)).not.mpr hcop)
  have hevO : eventualPisanoOrder 1 2 2 = 0 := by
    rw [eventualPisanoOrder_eq_card (by decide), hevP, hevN]
    decide
  exact ⟨hpi, hnper, hevP, hevN, hevO⟩

end LinearRecurrence
