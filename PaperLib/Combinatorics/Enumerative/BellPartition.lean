/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.Combinatorics.Enumerative.BellPolynomial

import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Bell Partition Expansions and Formal Inverse / Logarithm Coefficient Formulas

This module develops the finite multiplicity-vector calculus for integer partitions of weight $n$,
proves the exact factorial divisibility underlying Bell partition coefficients, establishes the
multinomial partition representation of the partial ordinary Bell polynomials `ordBellPoly`, and
derives Merca-type partition expansions for the multiplicative inverse and formal logarithm of any
formal power series with constant term $1$. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Combinatorics.weightPartitions`: finite set of multiplicity vectors `c : Fin n → ℕ`
  of total weight $\sum_{i = 0}^{n - 1} (i + 1) c_i = n$.
- `PaperLib.Combinatorics.bellPartitions`: subset of `weightPartitions n` with exact part count
  $\sum_{i = 0}^{n - 1} c_i = k$.
- `PaperLib.Combinatorics.bellPartCoeff`: natural-number Bell partition coefficient
  $\frac{n!}{\prod_{i = 0}^{n - 1} (i + 1)!^{c_i}\, c_i!}$.

## Main results

- `PaperLib.Combinatorics.mem_weightPartitions_iff`,
  `PaperLib.Combinatorics.mem_bellPartitions_iff`: membership characterizations for
  weight-constrained and part-count-constrained partition sets.
- `PaperLib.Combinatorics.prod_factorial_pow_mul_factorial_dvd_factorial`,
  `PaperLib.Combinatorics.bellPartCoeff_mul_prod`: exact natural-number factorial divisibility for
  partition vectors of weight $n$.
- `PaperLib.Combinatorics.ordBellPoly_eq_sum_bellPartitions`: multinomial partition formula for
  `ordBellPoly` over any commutative semiring.
- `PaperLib.PowerSeries.coeff_invOfUnit_one_eq_sum_weightPartitions`,
  `PaperLib.PowerSeries.coeff_inv_eq_sum_weightPartitions`,
  `PaperLib.PowerSeries.coeff_logOf_eq_sum_weightPartitions`: Merca-type partition expansions for
  the multiplicative inverse and formal logarithm of a formal power series with constant term $1$.

## References

- L. Comtet, *Advanced Combinatorics*, Springer, 1974, `doi:10.1007/978-94-010-2196-8`.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- D. Birmajer, J. B. Gil, and M. D. Weiner, *Some Convolution Identities and an Inverse Relation
  Involving Partial Bell Polynomials*, Electron. J. Combin. **19** (2012), no. 4,
  `doi:10.37236/2476`.
- D. Cvijović, *New identities for the partial Bell polynomials*, Appl. Math. Lett. **24** (2011),
  no. 9, 1544–1547, `doi:10.1016/j.aml.2011.03.043`.
- M. Mihoubi, *Bell polynomials and binomial type sequences*, Discrete Math. **308** (2007),
  no. 12, 2450–2459, `doi:10.1016/j.disc.2007.05.010`.
* Pawan Singh Mehta, *A note on the multiple zeta functions and their variants at identical
  arguments*, arXiv:2603.27266 (2026) (source licensed under CC BY 4.0).

## Tags

Bell polynomials, integer partitions, formal power series, formal logarithm, multinomial
-/

public section

open Finset
open scoped _root_.PowerSeries
open _root_.PowerSeries (HasSubst coeff coeff_log coeff_mul coeff_pow_of_constantCoeff_eq_zero
  coeff_smul coeff_subst' constantCoeff invOfUnit invOfUnit_eq' log logOf logOf_eq mul_invOfUnit)

namespace PaperLib

namespace Combinatorics

/-! ### 1. Weight- and Part-Constrained Partitions and Factorial Divisibility -/

section Partitions

/-- The finite set of integer-partition multiplicity vectors `c : Fin n → ℕ` of total weight `n`,
satisfying $\sum_{i = 0}^{n - 1} (i + 1) c_i = n$. -/
def weightPartitions (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (n + 1)).filter
    fun c ↦ ∑ i : Fin n, (i.val + 1) * c i = n

/-- Membership characterization for `PaperLib.Combinatorics.weightPartitions`. -/
@[simp, grind =]
theorem mem_weightPartitions_iff {n : ℕ} {c : Fin n → ℕ} :
    c ∈ weightPartitions n ↔ ∑ i : Fin n, (i.val + 1) * c i = n := by
  simp only [weightPartitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hterm : c i ≤ (i.val + 1) * c i := Nat.le_mul_of_pos_left (c i) (Nat.succ_pos i.val)
  have hle := Finset.single_le_sum (f := fun j : Fin n ↦ (j.val + 1) * c j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The finite set of integer-partition multiplicity vectors `c : Fin n → ℕ` of total weight `n`
and exact part count `k`, satisfying $\sum_{i} (i + 1) c_i = n$ and $\sum_i c_i = k$. -/
def bellPartitions (n k : ℕ) : Finset (Fin n → ℕ) :=
  (weightPartitions n).filter fun c ↦ ∑ i : Fin n, c i = k

/-- Membership characterization for `PaperLib.Combinatorics.bellPartitions`. -/
@[simp, grind =]
theorem mem_bellPartitions_iff {n k : ℕ} {c : Fin n → ℕ} :
    c ∈ bellPartitions n k ↔ (∑ i : Fin n, (i.val + 1) * c i = n) ∧ ∑ i : Fin n, c i = k := by
  simp only [bellPartitions, Finset.mem_filter, mem_weightPartitions_iff]

/-- The natural-number Bell partition coefficient
$\frac{n!}{\prod_{i = 0}^{n - 1} (i + 1)!^{c_i}\, c_i!}$. -/
@[expose] def bellPartCoeff (n : ℕ) (c : Fin n → ℕ) : ℕ :=
  n.factorial / ∏ i : Fin n, (i.val + 1).factorial ^ c i * (c i).factorial

private lemma sum_le_of_mem_weightPartitions {n : ℕ} {c : Fin n → ℕ}
    (hc : c ∈ weightPartitions n) : ∑ i : Fin n, c i ≤ n :=
  calc
    ∑ i : Fin n, c i ≤ ∑ i : Fin n, (i.val + 1) * c i :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (c i) (Nat.succ_pos i.val)
    _ = n := mem_weightPartitions_iff.mp hc

private lemma one_le_sum_of_mem_weightPartitions {n : ℕ} {c : Fin n → ℕ}
    (hn : 1 ≤ n) (hc : c ∈ weightPartitions n) : 1 ≤ ∑ i : Fin n, c i := by
  by_contra h0
  have hz : ∑ i : Fin n, c i = 0 := by omega
  have hci : ∀ i : Fin n, c i = 0 := fun i ↦
    Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans hz.le)
  have hwt := mem_weightPartitions_iff.mp hc
  simp only [hci, mul_zero, Finset.sum_const_zero] at hwt
  omega

private lemma factorial_pow_mul_factorial_dvd_factorial_mul {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    a.factorial ^ c * c.factorial ∣ (a * c).factorial := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hstep : (a * (c + 1)).factorial =
        (c + 1) * (a * c + a - 1).choose (a - 1) * a.factorial * (a * c).factorial := by
      have hmul : a * (a * c + a).choose a =
          (a * c + a) * (a * c + a - 1).choose (a - 1) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ha
        have hpos : a * c + a = (a * c + k) + 1 := by omega
        rw [hpos, hk, Nat.add_one_sub_one, Nat.add_one_sub_one, Nat.mul_comm (k + 1),
          ← Nat.add_one_mul_choose_eq, mul_comm]
      have hch : (a * c + a).choose a = (c + 1) * (a * c + a - 1).choose (a - 1) := by
        refine Nat.mul_left_cancel ha ?_
        calc
          a * (a * c + a).choose a
              = (a * c + a) * (a * c + a - 1).choose (a - 1) := hmul
          _ = a * ((c + 1) * (a * c + a - 1).choose (a - 1)) := by ring
      have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left a (a * c))
      rw [Nat.add_sub_cancel] at hfac
      rw [mul_add, mul_one, ← hfac, hch]
    obtain ⟨q, hq⟩ := ih
    refine ⟨(a * c + a - 1).choose (a - 1) * q, ?_⟩
    rw [hstep, hq, pow_succ, Nat.factorial_succ c]
    ring

/-- Exact natural-number factorial divisibility for partition vectors of weight `n`:
$\prod_{i} (i + 1)!^{c_i}\, c_i! \mid n!$ whenever $\sum_i (i + 1) c_i = n$. -/
theorem prod_factorial_pow_mul_factorial_dvd_factorial {n : ℕ} {c : Fin n → ℕ}
    (hc : c ∈ weightPartitions n) :
    (∏ i : Fin n, (i.val + 1).factorial ^ c i * (c i).factorial) ∣ n.factorial := by
  have hdvd1 :
      (∏ i : Fin n, (i.val + 1).factorial ^ c i * (c i).factorial) ∣
        ∏ i : Fin n, ((i.val + 1) * c i).factorial :=
    Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦
      factorial_pow_mul_factorial_dvd_factorial_mul (Nat.succ_pos i.val) (c i)
  have hdvd2 := Nat.prod_factorial_dvd_factorial_sum Finset.univ fun i : Fin n ↦ (i.val + 1) * c i
  rw [mem_weightPartitions_iff.mp hc] at hdvd2
  exact dvd_trans hdvd1 hdvd2

/-- Cleared-denominator natural-number identity for `PaperLib.Combinatorics.bellPartCoeff`. -/
theorem bellPartCoeff_mul_prod {n : ℕ} {c : Fin n → ℕ} (hc : c ∈ weightPartitions n) :
    bellPartCoeff n c * ∏ i : Fin n, ((i.val + 1).factorial ^ c i * (c i).factorial) =
      n.factorial :=
  Nat.div_mul_cancel (prod_factorial_pow_mul_factorial_dvd_factorial hc)

end Partitions

/-! ### 2. Multinomial Partition Expansion of `ordBellPoly` -/

section OrdBellPartition

variable {R : Type*} [CommSemiring R]

/-- Partition-multinomial expansion of `ordBellPoly` over any commutative semiring $R$:
$\widehat{B}_{n, k}(x) =
\sum_{c \in \mathcal{P}_{n, k}} \binom{k}{c_0, \dots, c_{n - 1}} \prod_{i} x_{i + 1}^{c_i}$. -/
theorem ordBellPoly_eq_sum_bellPartitions (n k : ℕ) (x : ℕ → R) :
    ordBellPoly n k x =
      ∑ c ∈ bellPartitions n k,
        (Nat.multinomial Finset.univ c : R) * ∏ i : Fin n, x (i.val + 1) ^ c i := by
  rw [← Polynomial.coeff_pow_sum_Icc_of_le x (le_rfl : n ≤ n) k]
  have hsum_Icc :
      ∑ m ∈ Finset.Icc 1 n, Polynomial.C (x m) * Polynomial.X ^ m =
        ∑ i : Fin n, Polynomial.C (x (i.val + 1)) * Polynomial.X ^ (i.val + 1) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ i.val + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun m hm ↦ ⟨⟨m - 1, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; omega⟩,
        Finset.mem_univ _, by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; simp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_Icc, Finset.sum_pow_eq_sum_piAntidiag, Polynomial.finsetSum_coeff]
  have hterm : ∀ c : Fin n → ℕ,
      ((Nat.multinomial Finset.univ c : Polynomial R) *
          ∏ i : Fin n, (Polynomial.C (x (i.val + 1)) * Polynomial.X ^ (i.val + 1)) ^ c i).coeff n =
        if ∑ i : Fin n, (i.val + 1) * c i = n then
          (Nat.multinomial Finset.univ c : R) * ∏ i : Fin n, x (i.val + 1) ^ c i
        else 0 := by
    intro c
    have hprod :
        ∏ i : Fin n, (Polynomial.C (x (i.val + 1)) * Polynomial.X ^ (i.val + 1)) ^ c i =
          Polynomial.C (∏ i : Fin n, x (i.val + 1) ^ c i) *
            Polynomial.X ^ (∑ i : Fin n, (i.val + 1) * c i) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext c
  simp [Finset.mem_piAntidiag, and_comm]

end OrdBellPartition

-- Non-vacuity and concrete separation check for Bell partition sets and coefficients over `ℕ`.
example :
    Nontrivial (Fin 4 → ℕ) ∧
      (![2, 1, 0, 0] : Fin 4 → ℕ) ∈ bellPartitions 4 3 ∧
      bellPartCoeff 4 ![2, 1, 0, 0] = 6 := by
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [mem_bellPartitions_iff, Fin.sum_univ_four, Fin.sum_univ_four]
    decide
  · decide

end Combinatorics

/-! ### 3. Merca-Type Power-Series Inverse and Logarithm Partition Expansions -/

namespace PowerSeries

open Combinatorics

/-- Coefficient of the formal inverse (`PowerSeries.invOfUnit f 1`) of any formal power series `f`
with constant term $1$ over a commutative ring $R$, expressed as a partition sum over
`PaperLib.Combinatorics.weightPartitions`:
$[X^n](f^{-1}) = \sum_{\sum (i + 1) c_i = n}
(-1)^{\sum c_i} \binom{\sum c_i}{c_0, \dots, c_{n - 1}} \prod_i ([X^{i + 1}] f)^{c_i}$. -/
theorem coeff_invOfUnit_one_eq_sum_weightPartitions {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n (invOfUnit f 1) =
      ∑ c ∈ weightPartitions n,
        (-1 : R) ^ (∑ i : Fin n, c i) * (Nat.multinomial Finset.univ c : R) *
          ∏ i : Fin n, coeff (i.val + 1) f ^ c i := by
  -- Step 1: approximate `invOfUnit f 1` up to degree `n` by the truncated geometric sum `q`.
  let h : R⟦X⟧ := f - 1
  have hh0 : constantCoeff h = 0 := by simp [h, hf]
  have hnh0 : constantCoeff (-h) = 0 := by simp [hh0]
  let q : R⟦X⟧ := ∑ k ∈ Finset.range (n + 1), (-h) ^ k
  have hfq : f * q = 1 - (-h) ^ (n + 1) := by
    have hf1 : f = 1 - (-h) := by simp [h]
    have hgeom := geom_sum_mul (-h) (n + 1)
    rw [hf1]
    change (1 - -h) * q = 1 - (-h) ^ (n + 1)
    linear_combination -hgeom
  have hrem_zero : ∀ j ≤ n, coeff j (f * q - 1) = 0 := by
    intro j hj
    rw [hfq, sub_sub_cancel_left, map_neg, coeff_pow_of_constantCoeff_eq_zero hnh0,
      ordBellPoly_eq_zero_of_lt (by omega : j < n + 1), neg_zero]
  have hinv_diff : coeff n (q - invOfUnit f 1) = 0 := by
    have hmul : invOfUnit f 1 * (f * q - 1) = q - invOfUnit f 1 := by
      rw [mul_sub, mul_one, ← mul_assoc, mul_comm (invOfUnit f 1) f,
        mul_invOfUnit f 1 (by simpa using hf), one_mul]
    rw [← hmul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [hrem_zero (n - j) (by omega), mul_zero]
  -- Step 2: expand each `coeff n ((-h) ^ k)` via `ordBellPoly_eq_sum_bellPartitions`.
  have hq_eq : coeff n (invOfUnit f 1) = coeff n q := (sub_eq_zero.mp hinv_diff).symm
  rw [hq_eq]
  simp only [q, map_sum]
  have hpow_smul : ∀ k, (-h) ^ k = (-1 : R) ^ k • h ^ k := fun k ↦ by
    rw [← neg_one_smul R h, smul_pow]
  have hcoeff_h : ∀ k, coeff n (h ^ k) = ordBellPoly n k (fun m ↦ coeff m f) := fun k ↦ by
    rw [coeff_pow_of_constantCoeff_eq_zero hh0]
    exact ordBellPoly_congr fun m hm1 _ ↦ by simp [h, show m ≠ 0 by omega]
  have hsum_step :
      ∑ k ∈ Finset.range (n + 1), coeff n ((-h) ^ k) =
        ∑ k ∈ Finset.range (n + 1), ∑ c ∈ weightPartitions n,
          if ∑ i : Fin n, c i = k then
            (-1 : R) ^ k * (Nat.multinomial Finset.univ c : R) *
              ∏ i : Fin n, coeff (i.val + 1) f ^ c i
          else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpow_smul k, coeff_smul, smul_eq_mul, hcoeff_h k, ordBellPoly_eq_sum_bellPartitions,
      Finset.mul_sum, bellPartitions, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> ring
  -- Step 3: swap the `k` and `c` sums using `∑ i, c i ≤ n` for `c ∈ weightPartitions n`.
  rw [hsum_step, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (sum_le_of_mem_weightPartitions hc)))]

/-- Field specialization of `PaperLib.PowerSeries.coeff_invOfUnit_one_eq_sum_weightPartitions`
for `f⁻¹`. -/
theorem coeff_inv_eq_sum_weightPartitions {k : Type*} [Field k] {f : k⟦X⟧}
    (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n f⁻¹ =
      ∑ c ∈ weightPartitions n,
        (-1 : k) ^ (∑ i : Fin n, c i) * (Nat.multinomial Finset.univ c : k) *
          ∏ i : Fin n, coeff (i.val + 1) f ^ c i := by
  have h := coeff_invOfUnit_one_eq_sum_weightPartitions hf n
  rw [invOfUnit_eq' f (1 : kˣ) (by simpa using hf)] at h
  exact h

private lemma rat_log_term_eq {n k : ℕ} (hk1 : 1 ≤ k) {c : Fin n → ℕ} (hck : ∑ i : Fin n, c i = k) :
    (-1 : ℚ) ^ (k + 1) / (k : ℚ) * (Nat.multinomial Finset.univ c : ℚ) =
      (-1 : ℚ) ^ (k - 1) *
        (((k - 1).factorial : ℚ) / ∏ i : Fin n, ((c i).factorial : ℚ)) := by
  have hmult : (∏ i : Fin n, (c i).factorial) * Nat.multinomial Finset.univ c = k.factorial := by
    rw [← hck]
    exact Nat.multinomial_spec Finset.univ c
  have hmult_q :
      (∏ i : Fin n, ((c i).factorial : ℚ)) * (Nat.multinomial Finset.univ c : ℚ) =
        (k.factorial : ℚ) := by
    exact_mod_cast hmult
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : (∏ i : Fin n, ((c i).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hpow : (-1 : ℚ) ^ (k' + 1 + 1) = (-1 : ℚ) ^ k' := by
    rw [add_assoc, pow_add]
    norm_num
  rw [Nat.add_sub_cancel, hpow]
  field_simp [hk_ne, hc_ne]
  rw [mul_comm (Nat.multinomial Finset.univ c : ℚ) _, hmult_q, Nat.factorial_succ]
  push_cast
  ring

/-- Merca-type partition expansion for the $n$-th coefficient ($n \ge 1$) of `PowerSeries.logOf f`
whenever `constantCoeff f = 1` over a commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\log f = \sum_{\sum (i + 1) c_i = n}
\frac{(-1)^{\sum c_i - 1} (\sum c_i - 1)!}{\prod_i c_i!} \prod_i ([X^{i + 1}] f)^{c_i}$. -/
theorem coeff_logOf_eq_sum_weightPartitions {R : Type*} [CommRing R] [Algebra ℚ R] {f : R⟦X⟧}
    (hf : constantCoeff f = 1) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (logOf f) =
      ∑ c ∈ weightPartitions n,
        algebraMap ℚ R ((-1 : ℚ) ^ (∑ i : Fin n, c i - 1) *
          (((∑ i : Fin n, c i - 1).factorial : ℚ) / ∏ i : Fin n, ((c i).factorial : ℚ))) *
          ∏ i : Fin n, coeff (i.val + 1) f ^ c i := by
  -- Step 1: truncate the substitution `logOf f = (log R).subst (f - 1)` to `1 ≤ k ≤ n`.
  have hh0 : constantCoeff (f - 1) = 0 := by simp [hf]
  have hsub : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' hh0
  rw [logOf_eq, coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.Icc 1 n)]
  · -- Step 2: expand each `coeff n ((f - 1) ^ k)` via `ordBellPoly_eq_sum_bellPartitions`.
    have hlog_coeff : ∀ k ∈ Finset.Icc 1 n,
        coeff k (log R) • coeff n ((f - 1) ^ k) =
          ∑ c ∈ weightPartitions n, if ∑ i : Fin n, c i = k then
            algebraMap ℚ R ((-1 : ℚ) ^ (k - 1) *
              (((k - 1).factorial : ℚ) / ∏ i : Fin n, ((c i).factorial : ℚ))) *
              ∏ i : Fin n, coeff (i.val + 1) f ^ c i
          else 0 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [coeff_log, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), smul_eq_mul,
        coeff_pow_of_constantCoeff_eq_zero hh0,
        ordBellPoly_congr (y := fun m ↦ coeff m f) fun m hm1 _ ↦ by
          simp [show m ≠ 0 by omega],
        ordBellPoly_eq_sum_bellPartitions, Finset.mul_sum, bellPartitions, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hck
      · rw [← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul, rat_log_term_eq hk.1 hck]
      · rfl
    -- Step 3: swap the `k` and `c` sums using `1 ≤ ∑ i, c i ≤ n` for `c ∈ weightPartitions n`.
    rw [Finset.sum_congr rfl hlog_coeff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Icc.mpr
      ⟨one_le_sum_of_mem_weightPartitions hn hc, sum_le_of_mem_weightPartitions hc⟩)]
  · intro k hk
    rw [Finset.coe_Icc, Set.mem_Icc]
    by_contra hnot
    simp only [Function.mem_support, ne_eq] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hk
    · have hnk : n < k := by omega
      rw [coeff_pow_of_constantCoeff_eq_zero hh0, ordBellPoly_eq_zero_of_lt hnk, smul_zero] at hk
      exact hk rfl

end PowerSeries

end PaperLib

end

