module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.Combinatorics.TypeBStirling.Generating
public import PaperLib.Combinatorics.TypeBStirling.SignedPartition
public import Mathlib.Combinatorics.Enumerative.Stirling

import PaperLib.Combinatorics.TypeBStirling.SignedEnumeration
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Type D Stirling Numbers and Type B Bell Numbers

This module develops the type D Stirling numbers of the second kind `Nat.stirlingSecondD`, proves
Suter's identity $S_D(n, k) + n \cdot 2^{n - 1 - k} S(n - 1, k) = S_B(n, k)$ together with its
exponential generating series, introduces the type B Bell (Dowling) numbers `Nat.bellB`, proves
Dowling's binomial recurrence, derives both the formal and convergent exponential generating series
for $B_n^B$ and its Dobiński-type series representation, and establishes a concrete non-vacuity
witness on $\{-2, -1, 0, 1, 2\}$.

## Main declarations

- `Nat.stirlingSecondD`, `Nat.stirlingSecondD_add_eq_stirlingSecondB`,
  `Nat.cast_stirlingSecondD_int`: type D Stirling numbers of the second kind $S_D(n, k)$ and
  Suter's identity.
- `PowerSeries.stirlingSecondDPow`, `PowerSeries.stirlingSecondDPow_eq_inv_factorial_smul`:
  formal exponential generating series of $S_D(n, k)$ over any commutative $\mathbb{Q}$-algebra.
- `Nat.bellB`, `Nat.bellB_eq_sum_stirlingSecondB`, `Nat.bellB_succ`: type B Bell numbers $B_n^B$
  and Dowling's binomial recurrence.
- `PowerSeries.egf_bellB`, `Complex.hasSum_bellB_div_factorial`,
  `Real.hasSum_bellB_div_factorial`, `Real.hasSum_bellB_dobinski`,
  `Real.bellB_eq_exp_neg_half_tsum`: formal and analytic exponential generating series and
  Dobiński formula for $B_n^B$.
- `Finpartition.exists_signed_and_typeD_witness`: concrete non-vacuity and separation witness on
  $\{-2, -1, 0, 1, 2\}$.

## References

* Hasan Arslan, Nazmiye Alemdar, Mariam Zaarour, Hüseyin Altındiş, *On Bell numbers of type
  $D$*, arXiv:2504.16522 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### Type D Stirling numbers, Suter's identity, and Type B Bell numbers -/

namespace Nat

/-- Type D Stirling number of the second kind $S_D(n, k) \in \mathbb{N}$ (Reiner 1997; Suter
2000), defined as the number of type D set partitions of `Finset.signedIcc n` with $k$ paired
non-zero block pairs (equivalently $2k + 1$ total blocks). -/
def stirlingSecondD (n k : ℕ) : ℕ :=
  #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD ∧ P.pairedBlockCount = k}

/-- Unfolding identity for `Nat.stirlingSecondD`. -/
theorem stirlingSecondD_def (n k : ℕ) :
    Nat.stirlingSecondD n k =
      #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD ∧ P.pairedBlockCount = k} := by
  rfl

/-- Characterization of `Nat.stirlingSecondD n k` via total block count $2k + 1$. -/
theorem stirlingSecondD_eq_card_parts (n k : ℕ) :
    Nat.stirlingSecondD n k =
      #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD ∧ #P.parts = 2 * k + 1} := by
  rw [stirlingSecondD_def]
  refine congrArg Finset.card (Finset.filter_congr fun P _ ↦ ?_)
  exact and_congr_right fun hP ↦ hP.isSigned.pairedBlockCount_eq_iff

/-- Suter's identity relating type D, type B, and classical Stirling numbers of the second kind:
$S_D(n, k) + n \cdot 2^{n - 1 - k} S(n - 1, k) = S_B(n, k)$. -/
theorem stirlingSecondD_add_eq_stirlingSecondB (n k : ℕ) :
    Nat.stirlingSecondD n k + n * 2 ^ (n - 1 - k) * (n - 1).stirlingSecond k =
      Nat.stirlingSecondB n k := by
  rw [stirlingSecondD_def, ← Finpartition.card_isSigned_pairedBlockCount_eq,
    ← Finpartition.card_isSigned_posZeroBlock_card_one n k]
  have hsplit :
      #{P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ P.pairedBlockCount = k} =
        #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD ∧ P.pairedBlockCount = k} +
          #{P : Finpartition (Finset.signedIcc n) |
            P.IsSigned ∧ #P.posZeroBlock = 1 ∧ P.pairedBlockCount = k} := by
    let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
      {P : Finpartition (Finset.signedIcc n) | P.IsSigned ∧ P.pairedBlockCount = k}
    have hD :
        #{P : Finpartition (Finset.signedIcc n) | P.IsTypeD ∧ P.pairedBlockCount = k} =
          #(S₀.filter fun P ↦ #P.posZeroBlock ≠ 1) := by
      refine congrArg Finset.card ?_
      ext P
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.isTypeD_iff]
      tauto
    have h1 :
        #{P : Finpartition (Finset.signedIcc n) |
            P.IsSigned ∧ #P.posZeroBlock = 1 ∧ P.pairedBlockCount = k} =
          #(S₀.filter fun P ↦ #P.posZeroBlock = 1) := by
      refine congrArg Finset.card ?_
      ext P
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hD, h1, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := S₀)
      (fun P ↦ #P.posZeroBlock = 1)).symm
  exact hsplit.symm

/-- Integer subtraction form of Suter's identity:
$S_D(n, k) = S_B(n, k) - n \cdot 2^{n - 1 - k} S(n - 1, k)$ in $\mathbb{Z}$. -/
theorem cast_stirlingSecondD_int (n k : ℕ) :
    (Nat.stirlingSecondD n k : ℤ) =
      (Nat.stirlingSecondB n k : ℤ) -
        (n : ℤ) * 2 ^ (n - 1 - k) * ((n - 1).stirlingSecond k : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (stirlingSecondD_add_eq_stirlingSecondB n k)
  push_cast at h
  omega

/-- Base value $S_D(0, 0) = 1$. -/
theorem stirlingSecondD_zero_zero : Nat.stirlingSecondD 0 0 = 1 := by
  have h := stirlingSecondD_add_eq_stirlingSecondB 0 0
  simpa using h

/-- Boundary vanishing $S_D(0, k + 1) = 0$. -/
@[simp]
theorem stirlingSecondD_zero_succ (k : ℕ) : Nat.stirlingSecondD 0 (k + 1) = 0 := by
  have h := stirlingSecondD_add_eq_stirlingSecondB 0 (k + 1)
  simpa using h

/-- At $(1, 0)$, $S_D(1, 0) = 0$ because the unique signed partition $\{\{-1, 0, 1\}\}$ of
$\{-1, 0, 1\}$ with one block has a singleton positive zero-block $\{1\}$. -/
@[simp]
theorem stirlingSecondD_one_zero : Nat.stirlingSecondD 1 0 = 0 := by
  have h := stirlingSecondD_add_eq_stirlingSecondB 1 0
  simp only [Nat.stirlingSecondB_zero_right, Nat.sub_self, pow_zero, Nat.stirlingSecond_zero,
    mul_one] at h
  omega

/-- Base evaluation $S_D(1, 1) = 1$. -/
theorem stirlingSecondD_one_one : Nat.stirlingSecondD 1 1 = 1 := by
  have h := stirlingSecondD_add_eq_stirlingSecondB 1 1
  simpa using h

/-- Type D Stirling numbers of the second kind vanish above the main diagonal ($n < k$). -/
theorem stirlingSecondD_eq_zero_of_lt {n k : ℕ} (h : n < k) : Nat.stirlingSecondD n k = 0 := by
  have hsum := stirlingSecondD_add_eq_stirlingSecondB n k
  rw [Nat.stirlingSecondB_eq_zero_of_lt h] at hsum
  omega

/-- Main-diagonal evaluation $S_D(n, n) = 1$ for all $n \in \mathbb{N}$. -/
@[simp]
theorem stirlingSecondD_self (n : ℕ) : Nat.stirlingSecondD n n = 1 := by
  cases n with
  | zero => exact stirlingSecondD_zero_zero
  | succ n =>
    have h := stirlingSecondD_add_eq_stirlingSecondB (n + 1) (n + 1)
    rw [Nat.add_sub_cancel, Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self, mul_zero, add_zero,
      Nat.stirlingSecondB_self] at h
    exact h

/-- Type B Bell number (Dowling number) $B_n^B \in \mathbb{N}$ (OEIS A007405), defined as the
total number of signed set partitions of `Finset.signedIcc n`. -/
def bellB (n : ℕ) : ℕ :=
  #{P : Finpartition (Finset.signedIcc n) | P.IsSigned}

/-- Unfolding identity for `Nat.bellB`. -/
theorem bellB_def (n : ℕ) :
    Nat.bellB n = #{P : Finpartition (Finset.signedIcc n) | P.IsSigned} := by
  rfl

private lemma card_parts_le_ground {α : Type*} [DecidableEq α] {s : Finset α}
    (P : Finpartition s) : #P.parts ≤ #s := by
  have hsum : ∑ B ∈ P.parts, #B = #s := by
    simpa [P.biUnion_parts] using
      (Finset.card_biUnion (s := P.parts) (t := id)
        (fun A hA B hB hne ↦ P.disjoint hA hB hne)).symm
  calc
    #P.parts = ∑ _B ∈ P.parts, 1 := by simp
    _ ≤ ∑ B ∈ P.parts, #B :=
      Finset.sum_le_sum fun B hB ↦ Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)
    _ = #s := hsum

/-- Row-sum identity $B_n^B = \sum_{k=0}^{n} S_B(n, k)$ expressing the type B Bell number as the
sum of the $n$-th row of type B Stirling numbers of the second kind. -/
theorem bellB_eq_sum_stirlingSecondB (n : ℕ) :
    Nat.bellB n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k := by
  rw [bellB_def]
  let S₀ : Finset (Finpartition (Finset.signedIcc n)) :=
    {P : Finpartition (Finset.signedIcc n) | P.IsSigned}
  have hfiber :
      #S₀ = ∑ k ∈ Finset.range (n + 1), #{P ∈ S₀ | P.pairedBlockCount = k} := by
    refine Finset.card_eq_sum_card_fiberwise (s := S₀) (f := Finpartition.pairedBlockCount)
      fun P hP ↦ Finset.mem_range.mpr ?_
    have hPsig := (Finset.mem_filter.mp hP).2
    have hle := card_parts_le_ground P
    rw [hPsig.card_parts_eq_two_mul_pairedBlockCount_add_one, Finset.card_signedIcc] at hle
    omega
  change #S₀ = _
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finpartition.card_isSigned_pairedBlockCount_eq n k]
  refine congrArg Finset.card ?_
  ext P
  simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Base evaluation $B_0^B = 1$. -/
@[simp]
theorem bellB_zero : Nat.bellB 0 = 1 := by
  simp [bellB_eq_sum_stirlingSecondB]

/-- Evaluation $B_1^B = 2$. -/
@[simp]
theorem bellB_one : Nat.bellB 1 = 2 := by
  simp [bellB_eq_sum_stirlingSecondB, Finset.sum_range_succ]

/-- Evaluation $B_2^B = 6$. -/
theorem bellB_two : Nat.bellB 2 = 6 := by
  simp [bellB_eq_sum_stirlingSecondB, Finset.sum_range_succ]

private lemma stirlingSecond_succ_eq_sum_choose (i r : ℕ) :
    (i + 1).stirlingSecond (r + 1) =
      ∑ j ∈ Finset.range (i + 1), i.choose j * j.stirlingSecond r := by
  induction i generalizing r with
  | zero =>
    cases r with
    | zero => simp [Nat.stirlingSecond_self]
    | succ r => simp [Nat.stirlingSecond_eq_zero_of_lt]
  | succ i ih =>
    cases r with
    | zero =>
      rw [Nat.stirlingSecond_one_right, Finset.sum_range_succ']
      simp
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingSecond_zero_succ, mul_zero, add_zero, Nat.choose_succ_succ, add_mul,
        Finset.sum_add_distrib]
      have hshift :
          ∑ k ∈ Finset.range (i + 1), i.choose (k + 1) * (k + 1).stirlingSecond (r + 1) =
            (i + 1).stirlingSecond (r + 2) := by
        have h1 :
            ∑ j ∈ Finset.range (i + 2), i.choose j * j.stirlingSecond (r + 1) =
              ∑ k ∈ Finset.range (i + 1), i.choose (k + 1) * (k + 1).stirlingSecond (r + 1) := by
          rw [Finset.sum_range_succ']
          simp
        have h2 :
            ∑ j ∈ Finset.range (i + 2), i.choose j * j.stirlingSecond (r + 1) =
              ∑ j ∈ Finset.range (i + 1), i.choose j * j.stirlingSecond (r + 1) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i), zero_mul,
            add_zero]
        rw [← h1, h2, ih (r + 1)]
      have hstep :
          ∑ k ∈ Finset.range (i + 1), i.choose k * (k + 1).stirlingSecond (r + 1) =
            (r + 1) * (i + 1).stirlingSecond (r + 2) + (i + 1).stirlingSecond (r + 1) := by
        have hterm : ∀ k ∈ Finset.range (i + 1),
            i.choose k * (k + 1).stirlingSecond (r + 1) =
              (r + 1) * (i.choose k * k.stirlingSecond (r + 1)) +
                i.choose k * k.stirlingSecond r := by
          intro k _
          rw [Nat.stirlingSecond_succ_succ k r]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih (r + 1),
          ← ih r]
      rw [hshift, hstep, Nat.stirlingSecond_succ_succ (i + 1) (r + 1)]
      ring

private def posZeroEmptyBell (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (i + 1), 2 ^ (i - r) * i.stirlingSecond r

private lemma bellB_eq_sum_choose_posZeroEmptyBell (n : ℕ) :
    Nat.bellB n = ∑ i ∈ Finset.range (n + 1), n.choose i * posZeroEmptyBell i := by
  rw [bellB_eq_sum_stirlingSecondB]
  simp_rw [stirlingSecondB_eq_sum_range_choose_stirlingSecond]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [posZeroEmptyBell, Finset.mul_sum]
  have hsub : ∑ k ∈ Finset.range (n + 1), 2 ^ (i - k) * n.choose i * i.stirlingSecond k =
      ∑ k ∈ Finset.range (i + 1), 2 ^ (i - k) * n.choose i * i.stirlingSecond k := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_).symm
    have hlt : i < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma posZeroEmptyBell_succ (i : ℕ) :
    posZeroEmptyBell (i + 1) =
      ∑ j ∈ Finset.range (i + 1), i.choose j * 2 ^ (i - j) * posZeroEmptyBell j := by
  rw [posZeroEmptyBell, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, mul_zero, add_zero, Nat.succ_sub_succ_eq_sub,
    stirlingSecond_succ_eq_sum_choose, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [posZeroEmptyBell, Finset.mul_sum]
  have hsub : ∑ r ∈ Finset.range (i + 1), 2 ^ (i - r) * (i.choose j * j.stirlingSecond r) =
      ∑ r ∈ Finset.range (j + 1), 2 ^ (i - r) * (i.choose j * j.stirlingSecond r) := by
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot ↦ ?_).symm
    have hlt : j < r := by simp only [Finset.mem_range, not_lt] at hnot; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero, mul_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpow : 2 ^ (i - r) = 2 ^ (i - j) * 2 ^ (j - r) := by
    rw [← pow_add, show (i - j) + (j - r) = i - r by omega]
  rw [hpow]
  ring

/-- Dowling's binomial recurrence for type B Bell numbers:
$B_{n+1}^B = B_n^B + \sum_{k=0}^{n} 2^k \binom{n}{k} B_{n - k}^B$. -/
theorem bellB_succ (n : ℕ) :
    Nat.bellB (n + 1) =
      Nat.bellB n + ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * Nat.bellB (n - k) := by
  rw [bellB_eq_sum_choose_posZeroEmptyBell (n + 1), Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.choose_succ_succ, add_mul,
    Finset.sum_add_distrib]
  have hfirst : ∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * posZeroEmptyBell (k + 1) +
      posZeroEmptyBell 0 = Nat.bellB n := by
    have h1 :
        ∑ i ∈ Finset.range (n + 2), n.choose i * posZeroEmptyBell i =
          posZeroEmptyBell 0 +
            ∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * posZeroEmptyBell (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
      simp
    have h2 :
        ∑ i ∈ Finset.range (n + 2), n.choose i * posZeroEmptyBell i =
          ∑ i ∈ Finset.range (n + 1), n.choose i * posZeroEmptyBell i := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
    rw [add_comm _ (posZeroEmptyBell 0), ← h1, h2, bellB_eq_sum_choose_posZeroEmptyBell n]
  have hsecond : ∑ i ∈ Finset.range (n + 1), n.choose i * posZeroEmptyBell (i + 1) =
      ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * Nat.bellB (n - k) := by
    simp_rw [posZeroEmptyBell_succ, Finset.mul_sum]
    have hreflect : ∀ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (i + 1), n.choose i * (i.choose j * 2 ^ (i - j) * posZeroEmptyBell j) =
        ∑ k ∈ Finset.range (i + 1),
          2 ^ k * n.choose k * ((n - k).choose (i - k) * posZeroEmptyBell (i - k)) := by
      intro i hi
      rw [← Finset.sum_range_reflect (fun j ↦
        n.choose i * (i.choose j * 2 ^ (i - j) * posZeroEmptyBell j)) (i + 1)]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : i - (i - k) = k := by omega
      have hchoose : n.choose i * i.choose (i - k) = n.choose k * (n - k).choose (i - k) := by
        rw [Nat.choose_symm hki, Nat.choose_mul hki]
      rw [hsub]
      calc
        n.choose i * (i.choose (i - k) * 2 ^ k * posZeroEmptyBell (i - k))
            = (n.choose i * i.choose (i - k)) * 2 ^ k * posZeroEmptyBell (i - k) := by ring
        _ = 2 ^ k * n.choose k * ((n - k).choose (i - k) * posZeroEmptyBell (i - k)) := by
          rw [hchoose]
          ring
    rw [Finset.sum_congr rfl hreflect,
      Finset.sum_range_diag_flip (n + 1)
        (fun k j ↦ 2 ^ k * n.choose k * ((n - k).choose j * posZeroEmptyBell j))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum, show n + 1 - k = n - k + 1 by omega,
      ← bellB_eq_sum_choose_posZeroEmptyBell (n - k)]
  calc
    (∑ k ∈ Finset.range (n + 1), n.choose k * posZeroEmptyBell (k + 1) +
        ∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * posZeroEmptyBell (k + 1)) +
        posZeroEmptyBell 0
        = (∑ k ∈ Finset.range (n + 1), n.choose (k + 1) * posZeroEmptyBell (k + 1) +
            posZeroEmptyBell 0) +
            ∑ k ∈ Finset.range (n + 1), n.choose k * posZeroEmptyBell (k + 1) := by omega
    _ = Nat.bellB n + ∑ k ∈ Finset.range (n + 1), 2 ^ k * n.choose k * Nat.bellB (n - k) := by
      rw [hfirst, hsecond]

end Nat

/-! ### Exponential generating series and Dobiński formula -/

namespace PowerSeries

section BellBEgf

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series of the type D Stirling numbers of the second kind
$S_D(n, k)$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def stirlingSecondDPow (k : ℕ) : R⟦X⟧ :=
  PowerSeries.egf fun n ↦ (Nat.stirlingSecondD n k : R)

/-- Definitional unfolding of `PowerSeries.stirlingSecondDPow`. -/
theorem stirlingSecondDPow_def (k : ℕ) :
    stirlingSecondDPow R k = PowerSeries.egf fun n ↦ (Nat.stirlingSecondD n k : R) := by
  rfl

/-- Coefficient evaluation for `PowerSeries.stirlingSecondDPow`. -/
@[simp, grind =]
theorem coeff_stirlingSecondDPow (k n : ℕ) :
    coeff n (stirlingSecondDPow R k) =
      algebraMap ℚ R ((Nat.stirlingSecondD n k : ℚ) / (n.factorial : ℚ)) := by
  rw [stirlingSecondDPow_def, coeff_egf, ← map_natCast (algebraMap ℚ R), ← map_mul, one_div,
    inv_mul_eq_div]

/-- Closed-form exponential generating series for type D Stirling numbers of the second kind:
$\sum_{n \ge 0} S_D(n, k) \frac{X^n}{n!} = \frac{1}{2^k k!} (e^X - X) (e^{2X} - 1)^k$. -/
theorem stirlingSecondDPow_eq_inv_factorial_smul (k : ℕ) :
    stirlingSecondDPow R k =
      algebraMap ℚ R (1 / (2 ^ k * k.factorial : ℚ)) •
        ((exp R - X) * (rescale (2 : R) (exp R) - 1) ^ k) := by
  have hS :
      stirlingSecondBPow R k -
          X * (algebraMap ℚ R (1 / (2 ^ k : ℚ)) • rescale (2 : R) (stirlingSecondPow R k)) =
        stirlingSecondDPow R k := by
    ext n
    rw [map_sub, coeff_stirlingSecondBPow, coeff_stirlingSecondDPow]
    cases n with
    | zero =>
      rw [coeff_zero_X_mul, sub_zero, Nat.factorial_zero]
      cases k with
      | zero => simp
      | succ k => simp [Nat.stirlingSecondD_zero_succ, Nat.stirlingSecondB_zero_succ]
    | succ m =>
      rw [coeff_succ_X_mul, coeff_smul, coeff_rescale, coeff_stirlingSecondPow, smul_eq_mul]
      have hq :
          (Nat.stirlingSecondB (m + 1) k : ℚ) / ((m + 1).factorial : ℚ) -
              (2 : ℚ) ^ m *
                ((1 / (2 ^ k : ℚ)) * ((m.stirlingSecond k : ℚ) / (m.factorial : ℚ))) =
            (Nat.stirlingSecondD (m + 1) k : ℚ) / ((m + 1).factorial : ℚ) := by
        have hSuterQ : (Nat.stirlingSecondD (m + 1) k : ℚ) =
            (Nat.stirlingSecondB (m + 1) k : ℚ) -
              ((m + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (m - k) * (m.stirlingSecond k : ℚ) := by
          exact_mod_cast Nat.cast_stirlingSecondD_int (m + 1) k
        rw [hSuterQ]
        by_cases hkm : k ≤ m
        · have h2 : (2 : ℚ) ^ m = (2 : ℚ) ^ k * (2 : ℚ) ^ (m - k) := by
            rw [← pow_add, Nat.add_sub_cancel' hkm]
          rw [h2, Nat.factorial_succ m]
          push_cast
          have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
          have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [hm0, hm1, h2k]
        · have hlt : m < k := by omega
          simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      have h2m : (2 : R) ^ m = algebraMap ℚ R ((2 : ℚ) ^ m) := by simp [map_ofNat]
      rw [h2m, ← map_mul, ← map_mul, ← map_sub, mul_left_comm (1 / (2 ^ k : ℚ)) ((2 : ℚ) ^ m), hq]
  have hrescale_smul : ∀ (c : R) (F : R⟦X⟧), rescale (2 : R) (c • F) = c • rescale (2 : R) F := by
    intro c F
    ext m
    simp only [coeff_rescale, coeff_smul, smul_eq_mul]
    ring
  rw [← hS, stirlingSecondBPow_eq_inv_factorial_smul,
    stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, hrescale_smul, map_pow, map_sub,
    map_one]
  have h1 :
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
          (exp R * (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)) ^ k) =
        algebraMap ℚ R (1 / (2 ^ k * k.factorial : ℚ)) •
          (exp R * (rescale (2 : R) (exp R) - 1) ^ k) := by
    rw [smul_pow, mul_smul_comm, smul_smul, ← map_pow, ← map_mul]
    congr 2
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [div_pow, one_pow]
    field_simp [hkf, h2k]
  have h2 :
      X * (algebraMap ℚ R (1 / (2 ^ k : ℚ)) •
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (rescale (2 : R) (exp R) - 1) ^ k)) =
        algebraMap ℚ R (1 / (2 ^ k * k.factorial : ℚ)) •
          (X * (rescale (2 : R) (exp R) - 1) ^ k) := by
    rw [smul_smul, mul_smul_comm, ← map_mul]
    congr 1
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp [hkf, h2k]
  rw [h1, h2, ← smul_sub, sub_mul]

/-- Formal exponential generating series of the type B Bell numbers:
$\sum_{n \ge 0} B_n^B \frac{X^n}{n!} = \exp(X) \exp\bigl(\frac{e^{2X} - 1}{2}\bigr)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem egf_bellB :
    PowerSeries.egf (fun n ↦ (Nat.bellB n : R)) =
      exp R * (exp R).subst (algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)) := by
  let W : R⟦X⟧ := algebraMap ℚ R (1 / 2) • (rescale (2 : R) (exp R) - 1)
  have hW0 : constantCoeff W = 0 := by
    have hconst : constantCoeff (rescale (2 : R) (exp R)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
    simp [W, hconst]
  have hd_rescale : d⁄dX (rescale (2 : R) (exp R)) = (2 : R) • rescale (2 : R) (exp R) := by
    ext n
    rw [coeff_derivative, coeff_rescale, coeff_smul, coeff_rescale, coeff_exp, coeff_exp,
      smul_eq_mul]
    have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [mul_assoc, h1, ← map_mul, Nat.factorial_succ n]
    have hq : 1 / (((n + 1 : ℕ) * n.factorial : ℕ) : ℚ) * ((n : ℚ) + 1) =
        1 / (n.factorial : ℚ) := by
      push_cast
      have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hn, hn1]
    rw [hq, pow_succ]
    ring
  have hdW : d⁄dX W = rescale (2 : R) (exp R) := by
    have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num,
        map_one]
    dsimp only [W]
    rw [Derivation.map_smul, map_sub, derivative_one, sub_zero, hd_rescale, smul_smul,
      mul_comm (algebraMap ℚ R (1 / 2)) 2, h2, one_smul]
  have hF_ode :
      (1 : R⟦X⟧) * d⁄dX (egf fun n ↦ (Nat.bellB n : R)) =
        (1 + rescale (2 : R) (exp R)) * egf (fun n ↦ (Nat.bellB n : R)) + 0 := by
    rw [one_mul, add_zero, derivative_egf]
    have hconv : rescale (2 : R) (exp R) * egf (fun n ↦ (Nat.bellB n : R)) =
        egf (fun n ↦ ∑ k ∈ Finset.range (n + 1), (2 : R) ^ k * (n.choose k : R) *
          (Nat.bellB (n - k) : R)) := by
      have h2exp : rescale (2 : R) (exp R) = egf (fun k ↦ (2 : R) ^ k) := by
        ext k
        rw [coeff_rescale, coeff_exp, coeff_egf, one_div]
        ring
      rw [h2exp, egf_mul]
      congr 1
      funext n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [add_mul, one_mul, hconv, ← egf_add]
    congr 1
    funext n
    have hb := congrArg (Nat.cast : ℕ → R) (Nat.bellB_succ n)
    push_cast at hb
    exact hb
  have hG_ode :
      (1 : R⟦X⟧) * d⁄dX (exp R * (exp R).subst W) =
        (1 + rescale (2 : R) (exp R)) * (exp R * (exp R).subst W) + 0 := by
    rw [one_mul, add_zero, Derivation.leibniz, derivative_exp,
      derivative_subst (HasSubst.of_constantCoeff_zero' hW0), derivative_exp, hdW]
    ring
  refine eq_of_mul_derivative_eq_linear (U := (1 : R⟦X⟧)) (P := 1 + rescale (2 : R) (exp R))
    (R := 0) isUnit_one ?_ hF_ode hG_ode
  rw [constantCoeff_egf, Nat.bellB_zero, Nat.cast_one, map_mul, constantCoeff_exp, one_mul]
  change (1 : R) = constantCoeff ((exp R).subst W)
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hW0, constantCoeff_exp,
    Algebra.algebraMap_self_apply]

end BellBEgf

end PowerSeries

section Analytic

open PowerSeries

private lemma derivative_taylorSeries (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    d⁄dX (TauCeti.taylorSeries f 0) = TauCeti.taylorSeries (deriv f) 0 := by
  ext n
  have hdf : AnalyticAt ℂ (deriv f) 0 := hf.deriv
  rw [PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    hdf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars, iteratedDeriv_succ']
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hn1, hnf]

private lemma iteratedDeriv_cexp_two_mul (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (2 * w)) =
      fun w ↦ (2 : ℂ) ^ n * Complex.exp (2 * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext w
    have hd : HasDerivAt (fun t : ℂ ↦ (2 : ℂ) ^ n * Complex.exp (2 * t))
        ((2 : ℂ) ^ n * (Complex.exp (2 * w) * 2)) w := by
      have he : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t)) (Complex.exp (2 * w) * 2) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
      exact he.const_mul ((2 : ℂ) ^ n)
    rw [hd.deriv]
    ring

namespace Complex

/-- Convergent complex exponential generating series for type B Bell numbers:
$\sum_{n=0}^{\infty} B_n^B \frac{z^n}{n!} = \exp\bigl(\frac{e^{2z} - 1}{2} + z\bigr)$ for
all $z \in \mathbb{C}$. -/
theorem hasSum_bellB_div_factorial (z : ℂ) :
    HasSum (fun n : ℕ ↦ (Nat.bellB n : ℂ) * z ^ n / (n.factorial : ℂ))
      (Complex.exp ((Complex.exp (2 * z) - 1) / 2 + z)) := by
  let g : ℂ → ℂ := fun w ↦ Complex.exp ((Complex.exp (2 * w) - 1) / 2 + w)
  have hg_diff : Differentiable ℂ g :=
    (((Complex.differentiable_exp.comp ((differentiable_const 2).mul differentiable_id)).sub
      (differentiable_const 1)).div_const 2 |>.add differentiable_id).cexp
  have hg_an : AnalyticAt ℂ g 0 := hg_diff.analyticAt 0
  have hderiv : deriv g = fun w ↦ (1 + Complex.exp (2 * w)) * g w := by
    ext w
    have hd1 : HasDerivAt (fun t : ℂ ↦ (Complex.exp (2 * t) - 1) / 2 + t)
        ((Complex.exp (2 * w) * 2) / 2 + 1) w := by
      have he : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t)) (Complex.exp (2 * w) * 2) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
      exact ((he.sub_const 1).div_const 2).add (hasDerivAt_id w)
    have hmul : ((Complex.exp (2 * w) * 2) / 2 + 1) = 1 + Complex.exp (2 * w) := by ring
    rw [hmul] at hd1
    simpa [g, mul_comm] using hd1.cexp.deriv
  have hts_rescale : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (2 * w)) 0 =
      PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
    ext n
    have ha : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (2 * w)) 0 := by fun_prop
    rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      iteratedDeriv_cexp_two_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_inv_mul, mul_comm]
  have hts_ode :
      (1 : ℂ⟦X⟧) * d⁄dX (TauCeti.taylorSeries g 0) =
        (1 + PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) * TauCeti.taylorSeries g 0 + 0 := by
    rw [one_mul, add_zero, derivative_taylorSeries g hg_an, hderiv]
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 : ℂ) + Complex.exp (2 * w)) 0 := by fun_prop
    rw [show (fun w : ℂ ↦ (1 + Complex.exp (2 * w)) * g w) =
        (fun w : ℂ ↦ (1 : ℂ) + Complex.exp (2 * w)) * g from rfl,
      TauCeti.taylorSeries_mul ha1 hg_an,
      show (fun w : ℂ ↦ (1 : ℂ) + Complex.exp (2 * w)) =
        (fun _ ↦ (1 : ℂ)) + fun w ↦ Complex.exp (2 * w) from rfl,
      TauCeti.taylorSeries_add analyticAt_const (by fun_prop),
      TauCeti.taylorSeries_const, hts_rescale, map_one]
  have hts_eq : TauCeti.taylorSeries g 0 = PowerSeries.egf (fun n ↦ (Nat.bellB n : ℂ)) := by
    have hbell_ode :
        (1 : ℂ⟦X⟧) * d⁄dX (PowerSeries.egf (fun n ↦ (Nat.bellB n : ℂ))) =
          (1 + PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) *
            PowerSeries.egf (fun n ↦ (Nat.bellB n : ℂ)) + 0 := by
      rw [PowerSeries.egf_bellB ℂ, one_mul, add_zero, Derivation.leibniz,
        PowerSeries.derivative_exp, PowerSeries.derivative_subst
          (PowerSeries.HasSubst.of_constantCoeff_zero' (by
            have hc : PowerSeries.constantCoeff
                (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) = 1 := by
              rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
                pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
                PowerSeries.constantCoeff_exp]
            simp [hc])),
        PowerSeries.derivative_exp]
      have hW_deriv :
          d⁄dX (algebraMap ℚ ℂ (1 / 2) •
              (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) - 1)) =
            PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
        have ht : d⁄dX (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) =
            (2 : ℂ) • PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ) := by
          rw [← hts_rescale, derivative_taylorSeries _ (by fun_prop)]
          have hder : deriv (fun w : ℂ ↦ Complex.exp (2 * w)) =
              fun w ↦ 2 * Complex.exp (2 * w) := by
            ext w
            have hw : HasDerivAt (fun t : ℂ ↦ Complex.exp (2 * t))
                (Complex.exp (2 * w) * 2) w := by
              simpa [mul_comm] using ((hasDerivAt_id w).const_mul (2 : ℂ)).cexp
            rw [hw.deriv, mul_comm]
          rw [hder, show (fun w : ℂ ↦ 2 * Complex.exp (2 * w)) =
              (fun _ ↦ (2 : ℂ)) * fun w ↦ Complex.exp (2 * w) from rfl,
            TauCeti.taylorSeries_mul analyticAt_const (by fun_prop), TauCeti.taylorSeries_const,
            hts_rescale, PowerSeries.smul_eq_C_mul, map_ofNat]
        rw [Derivation.map_smul, map_sub, PowerSeries.derivative_one, sub_zero, ht, smul_smul,
          eq_ratCast]
        norm_num
      rw [hW_deriv]
      ring
    refine PowerSeries.eq_of_mul_derivative_eq_linear
      (U := (1 : ℂ⟦X⟧)) (P := 1 + PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)) (R := 0)
      isUnit_one ?_ hts_ode hbell_ode
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hg_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      PowerSeries.coeff_egf]
    simp [g]
  have hsum := Complex.hasSum_taylorSeries_of_entire hg_diff 0 z
  refine hsum.congr_fun fun n ↦ ?_
  have hc : (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries g 0) := by
    rw [hg_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hc, hts_eq, PowerSeries.coeff_egf,
    eq_ratCast]
  push_cast
  ring

end Complex

namespace Real

/-- Convergent real exponential generating series for type B Bell numbers:
$\sum_{n=0}^{\infty} B_n^B \frac{x^n}{n!} = \exp\bigl(\frac{e^{2x} - 1}{2} + x\bigr)$ for all
$x \in \mathbb{R}$. -/
theorem hasSum_bellB_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.bellB n : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp ((Real.exp (2 * x) - 1) / 2 + x)) := by
  have hC := Complex.hasSum_re (Complex.hasSum_bellB_div_factorial (x : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.bellB n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.bellB n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : Complex.exp ((Complex.exp (2 * (x : ℂ)) - 1) / 2 + (x : ℂ)) =
        ((Real.exp ((Real.exp (2 * x) - 1) / 2 + x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

private lemma hasSum_descFactorial_div_two_pow_factorial (k : ℕ) :
    HasSum (fun r : ℕ ↦ (r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) / (2 : ℝ) ^ k) := by
  have hexp : HasSum (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) / (2 : ℝ) ^ k)
      (Real.exp (1 / 2) / (2 : ℝ) ^ k) := by
    have hbase : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) (Real.exp (1 / 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
    exact hbase.div_const ((2 : ℝ) ^ k)
  let F : ℕ → ℝ := fun r ↦ (r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ))
  have hshift : HasSum (F ∘ fun m : ℕ ↦ m + k) (Real.exp (1 / 2) / (2 : ℝ) ^ k) := by
    refine hexp.congr_fun fun m ↦ ?_
    dsimp [F]
    have hdesc : (m + k).descFactorial k * m.factorial = (m + k).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm,
        ← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)]
      simp
      ring
    have hdescR : ((m + k).descFactorial k : ℝ) * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
      exact_mod_cast hdesc
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmkf : ((m + k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    have h2 : (2 : ℝ) ^ (m + k) ≠ 0 := by positivity
    rw [pow_add, ← hdescR, div_pow, one_pow]
    field_simp [hmf, hmkf, h2]
  rw [← (add_left_injective k).hasSum_iff]
  · exact hshift
  · intro r hr
    have hlt : r < k := by
      by_contra hge
      exact hr ⟨r - k, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
    simp [Nat.descFactorial_of_lt hlt]

private lemma hasSum_two_mul_pow_div_two_pow_factorial (i : ℕ) :
    HasSum (fun r : ℕ ↦ (2 * (r : ℝ)) ^ i / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) * ∑ k ∈ Finset.range (i + 1),
        (2 : ℝ) ^ (i - k) * (i.stirlingSecond k : ℝ)) := by
  have hsum :
      HasSum (fun r : ℕ ↦ ∑ k ∈ Finset.range (i + 1),
          ((2 : ℝ) ^ i * (i.stirlingSecond k : ℝ)) *
            ((r.descFactorial k : ℝ) / (2 ^ r * (r.factorial : ℝ))))
        (∑ k ∈ Finset.range (i + 1),
          ((2 : ℝ) ^ i * (i.stirlingSecond k : ℝ)) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)) :=
    hasSum_sum fun k _ ↦ (hasSum_descFactorial_div_two_pow_factorial k).mul_left _
  have hcongr :
      HasSum (fun r : ℕ ↦ (2 * (r : ℝ)) ^ i / (2 ^ r * (r.factorial : ℝ)))
        (∑ k ∈ Finset.range (i + 1),
          ((2 : ℝ) ^ i * (i.stirlingSecond k : ℝ)) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)) := by
    refine hsum.congr_fun fun r ↦ ?_
    have hr : (r : ℝ) ^ i =
        ∑ k ∈ Finset.range (i + 1), (i.stirlingSecond k : ℝ) * (r.descFactorial k : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial r i
    rw [mul_pow, hr, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have heq :
      (∑ k ∈ Finset.range (i + 1),
          ((2 : ℝ) ^ i * (i.stirlingSecond k : ℝ)) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)) =
        Real.exp (1 / 2) * ∑ k ∈ Finset.range (i + 1),
          (2 : ℝ) ^ (i - k) * (i.stirlingSecond k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (2 : ℝ) ^ i / (2 : ℝ) ^ k = (2 : ℝ) ^ (i - k) := by
      have h2i : (2 : ℝ) ^ i = (2 : ℝ) ^ k * (2 : ℝ) ^ (i - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hki]
      rw [h2i, mul_div_cancel_left₀ _ (by positivity)]
    calc
      (2 : ℝ) ^ i * (i.stirlingSecond k : ℝ) * (Real.exp (1 / 2) / (2 : ℝ) ^ k)
          = Real.exp (1 / 2) * (((2 : ℝ) ^ i / (2 : ℝ) ^ k) * (i.stirlingSecond k : ℝ)) := by ring
      _ = Real.exp (1 / 2) * ((2 : ℝ) ^ (i - k) * (i.stirlingSecond k : ℝ)) := by rw [hpow]
  exact heq ▸ hcongr

/-- Dobiński-type series identity for type B Bell numbers:
$\sum_{r=0}^{\infty} \frac{(2r + 1)^n}{2^r r!} = e^{1/2} B_n^B$ for every $n \in \mathbb{N}$. -/
theorem hasSum_bellB_dobinski (n : ℕ) :
    HasSum (fun r : ℕ ↦ (2 * (r : ℝ) + 1) ^ n / (2 ^ r * (r.factorial : ℝ)))
      (Real.exp (1 / 2) * (Nat.bellB n : ℝ)) := by
  have hsum :
      HasSum (fun r : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ((2 * (r : ℝ)) ^ i / (2 ^ r * (r.factorial : ℝ))))
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          (Real.exp (1 / 2) * ∑ k ∈ Finset.range (i + 1),
            (2 : ℝ) ^ (i - k) * (i.stirlingSecond k : ℝ))) :=
    hasSum_sum fun i _ ↦ (hasSum_two_mul_pow_div_two_pow_factorial i).mul_left _
  refine hsum.congr_fun (fun r ↦ ?_) |>.trans_eq ?_
  · rw [add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [one_pow, mul_one]
    ring
  · have hcut :
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (Real.exp (1 / 2) * ∑ k ∈ Finset.range (i + 1),
              (2 : ℝ) ^ (i - k) * (i.stirlingSecond k : ℝ)) =
          Real.exp (1 / 2) * ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (i - k) * (n.choose i : ℝ) * (i.stirlingSecond k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub :
          ∑ k ∈ Finset.range (i + 1),
              (2 : ℝ) ^ (i - k) * (n.choose i : ℝ) * (i.stirlingSecond k : ℝ) =
            ∑ k ∈ Finset.range (n + 1),
              (2 : ℝ) ^ (i - k) * (n.choose i : ℝ) * (i.stirlingSecond k : ℝ) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
        have hlt : i < k := by simp only [Finset.mem_range, not_lt] at hnot; omega
        simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      rw [← hsub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcut, Finset.sum_comm]
    have hst :
        ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
            (2 : ℝ) ^ (i - k) * (n.choose i : ℝ) * (i.stirlingSecond k : ℝ) =
          (Nat.bellB n : ℝ) := by
      rw [Nat.bellB_eq_sum_stirlingSecondB, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact_mod_cast (Nat.stirlingSecondB_eq_sum_range_choose_stirlingSecond n k).symm
    rw [hst]

/-- Explicit `tsum` Dobiński-type formula for type B Bell numbers:
$B_n^B = e^{-1/2} \sum_{r \ge 0} \frac{(2r + 1)^n}{2^r r!}$ for all $n \in \mathbb{N}$. -/
theorem bellB_eq_exp_neg_half_tsum (n : ℕ) :
    (Nat.bellB n : ℝ) =
      Real.exp (-1 / 2) * ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ n / (2 ^ r * (r.factorial : ℝ)) := by
  rw [(hasSum_bellB_dobinski n).tsum_eq, ← mul_assoc, ← Real.exp_add]
  have h0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  rw [h0, Real.exp_zero, one_mul]

end Real

end Analytic

namespace Finpartition

/-- Concrete non-vacuity and strict separation witness on $\{-2, -1, 0, 1, 2\}$:
$B_2^B = 6$, $S_B(2, 1) = 4$, $S_D(2, 1) = 2$, and there exist both a type D partition $P$ and a
signed partition $Q$ that is not of type D. -/
theorem exists_signed_and_typeD_witness :
    Nat.bellB 2 = 6 ∧ Nat.stirlingSecondB 2 1 = 4 ∧ Nat.stirlingSecondD 2 1 = 2 ∧
      ∃ P Q : Finpartition (Finset.signedIcc 2), P.IsTypeD ∧ Q.IsSigned ∧ ¬ Q.IsTypeD := by
  have hsB : Nat.stirlingSecondB 2 1 = 4 := by decide
  have hsD : Nat.stirlingSecondD 2 1 = 2 := by
    have h := Nat.stirlingSecondD_add_eq_stirlingSecondB 2 1
    have hs1 : Nat.stirlingSecond 1 1 = 1 := rfl
    rw [hsB, hs1] at h
    omega
  have hexP : ∃ P : Finpartition (Finset.signedIcc 2), P.IsTypeD := by
    have hpos :
        0 < #{P : Finpartition (Finset.signedIcc 2) | P.IsTypeD ∧ P.pairedBlockCount = 1} := by
      rw [← Nat.stirlingSecondD_def, hsD]
      omega
    obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
    exact ⟨P, (Finset.mem_filter.mp hP).2.1⟩
  have hexQ : ∃ Q : Finpartition (Finset.signedIcc 2), Q.IsSigned ∧ ¬ Q.IsTypeD := by
    by_contra! hsub_all
    have hle : #{Q : Finpartition (Finset.signedIcc 2) | Q.IsSigned ∧ Q.pairedBlockCount = 1} ≤
        #{Q : Finpartition (Finset.signedIcc 2) | Q.IsTypeD ∧ Q.pairedBlockCount = 1} := by
      refine Finset.card_le_card fun Q hQ ↦ ?_
      rcases (Finset.mem_filter.mp hQ).2 with ⟨hQs, hQk⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_all Q hQs, hQk⟩
    rw [card_isSigned_pairedBlockCount_eq, ← Nat.stirlingSecondD_def, hsB, hsD] at hle
    omega
  obtain ⟨P, hP⟩ := hexP
  obtain ⟨Q, hQ⟩ := hexQ
  exact ⟨Nat.bellB_two, hsB, hsD, P, Q, hP, hQ.1, hQ.2⟩

end Finpartition
