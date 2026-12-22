module

public import PaperLib.InformationTheory.Coding.MSequence.Basic
public import PaperLib.InformationTheory.Coding.MSequence.ArithmeticCorrelation
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Arithmetic Autocorrelation Bounds and Conjecture for Binary $m$-Sequences

This module specializes the $2$-adic arithmetic autocorrelation theory of periodic binary sequences
to binary maximal-length LFSR sequences ($m$-sequences) of order $n \ge 1$ and period
$T = 2^n - 1$, establishes their two-valued classical autocorrelation and Mandelbaum /
Goresky--Klapper upper bound, states the open Chen--Niu--Sang--Wu / Goresky--Klapper arithmetic
autocorrelation distribution conjecture, and proves unconditional small-order verifications under
standard Lean axioms:

1. **Classical autocorrelation and Mandelbaum / Goresky--Klapper upper bound**: proves that every
   binary $m$-sequence `m` of order `n` has zero-shift classical autocorrelation `2 ^ n - 1`
   (`PaperLib.InformationTheory.IsBinaryMSequence.classicalAutocorrelation_zero`) and constant
   off-peak classical autocorrelation `-1`
   (`PaperLib.InformationTheory.IsBinaryMSequence.classicalAutocorrelation_eq_neg_one`) via the
   shift-and-add property and balance of ones, and deduces the sharp upper bound
   `|arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1`
   (`PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le`, together with
   real and rational forms) from the universal weight-transfer inequality.
2. **Chen--Niu--Sang--Wu / Goresky--Klapper arithmetic autocorrelation conjecture**: formalizes the
   open distribution conjecture at fixed order `n`
   (`PaperLib.InformationTheory.MSequenceArithmeticAutocorrelationConjectureAt`) and across all
   orders `n ≥ 1` (`PaperLib.InformationTheory.MSequenceArithmeticAutocorrelationConjecture`) as
   canonical `Prop` predicates with `_def` and `_iff` unfolding APIs, and shows that the
   conjecture implies the classical bound
   (`PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le_of_conjecture`).
3. **Unconditional small-order base cases and concrete order-`3` witness**: proves
   `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_one`,
   `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_two` (for all binary
   $m$-sequences of order `2`), the concrete evaluation and distribution verification on the
   order-`3` witness `PaperLib.InformationTheory.witnessMSeq3`, and
   `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_three` (for all
   binary $m$-sequences of order `3`).

## Main definitions

* `PaperLib.InformationTheory.MSequenceArithmeticAutocorrelationConjectureAt`: canonical `Prop`
  predicate for the open $2$-adic arithmetic autocorrelation distribution conjecture at fixed order
  `n` (`PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_def`,
  `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_iff`).
* `PaperLib.InformationTheory.MSequenceArithmeticAutocorrelationConjecture`: universal open
  conjecture predicate across all orders `n ≥ 1`
  (`PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjecture_def`,
  `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjecture_iff`).

## Main results

* `PaperLib.InformationTheory.IsBinaryMSequence.classicalAutocorrelation_zero`,
  `PaperLib.InformationTheory.IsBinaryMSequence.arithmeticAutocorrelation_zero`,
  `PaperLib.InformationTheory.IsBinaryMSequence.classicalAutocorrelation_eq_neg_one`: exact
  zero-shift and nontrivial-shift classical and arithmetic autocorrelation evaluations for binary
  $m$-sequences.
* `PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le`,
  `PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le_real`,
  `PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le_rat`: the
  Mandelbaum / Goresky--Klapper upper bound $|A_m(\tau)| \le 2^{n - 1} - 1$ for
  $1 \le \tau < 2^n - 1$ in $\mathbb{Z}$, $\mathbb{R}$, and $\mathbb{Q}$.
* Deduction of the classical bound from the conjecture:
`PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le_of_conjecture`
  and
`PaperLib.InformationTheory.IsBinaryMSequence.abs_arithmeticAutocorrelation_le_of_global_conjecture`
  derive `|A_m(τ)| ≤ 2 ^ (n - 1) - 1` from the distribution conjecture.
* `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_one`,
  `PaperLib.InformationTheory.IsBinaryMSequence.arithmeticAutocorrelation_order_two`,
  `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_two`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_one`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_two`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_three`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_four`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_five`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_witness3_six`,
  `PaperLib.InformationTheory.witnessMSeq3_arithmeticAutocorrelation_distribution`,
  `PaperLib.InformationTheory.witnessMSeq3_signed_counts`,
  `PaperLib.InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_three`: unconditional
  small-order theorems and concrete order-`3` witness verification.

## References

* D. Mandelbaum, "Arithmetic codes with large distance," *IEEE Transactions on Information Theory*
  **13** (1967), doi:10.1109/tit.1967.1054015.
* M. Goresky and A. Klapper, *Algebraic Shift Register Sequences*, Cambridge University Press, 2012,
  ISBN 978-1-107-01499-2, doi:10.1017/cbo9781139057448 (Theorem 11.4.4 and Conjecture 11.4.5).
* R. Hofer and A. Winterhof, "On the arithmetic autocorrelation of binary sequences,"
  *Designs, Codes and Cryptography* **81** (2016), 279--291.
* J.-H. Chen, Z.-H. Niu, Y.-M. Sang, and C.-K. Wu, arithmetic autocorrelation distribution of
  binary $m$-sequences.
* S. W. Golomb, *Shift Register Sequences*, Holden-Day, 1967 (3rd rev. ed., World Scientific, 2014,
  doi:10.1142/9361).
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications, Vol. 20, Cambridge University Press, 1997, ISBN 978-0-521-39231-0,
  doi:10.1017/cbo9780511525926.
* Zhixiong Chen, Zhihua Niu, Yuqi Sang, Chenhuang Wu, *Arithmetic Autocorrelation of Binary
  $m$-Sequences*, arXiv:2111.11176 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.InformationTheory

open Finset

/-! ### 1. Classical Autocorrelation and Mandelbaum / Goresky--Klapper Upper Bound -/

section ClassicalAndUpperBound

private lemma zmod_two_ne_zero_iff_eq_one (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  revert c
  decide

private lemma card_filter_shift_range_eq {s : ℕ → ZMod 2} {T : ℕ} (hT : 0 < T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    ((Finset.range T).filter (fun i ↦ s (i + τ) = 1)).card =
      ((Finset.range T).filter (fun i ↦ s i = 1)).card := by
  refine Finset.card_bij (fun i _ ↦ (i + τ) % T)
    (fun i hi ↦ ?_) (fun i hi j hj hij ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hT, ?_⟩
    rw [Function.Periodic.map_mod_nat hs]
    exact hi.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hcongr : i + τ ≡ j + τ [MOD T] := hij
    have hcongr' : i ≡ j [MOD T] := Nat.ModEq.add_right_cancel' τ hcongr
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at hcongr'
    exact hcongr'
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    let r := τ % T
    have hr_lt : r < T := Nat.mod_lt τ hT
    let i₀ := (j + (T - r)) % T
    have hi₀_lt : i₀ < T := Nat.mod_lt _ hT
    have hmod_eq : (i₀ + τ) % T = j := by
      have h1 : i₀ + τ ≡ (j + (T - r)) + r [MOD T] :=
        (Nat.mod_modEq _ T).add (Nat.mod_modEq τ T).symm
      have h2 : (j + (T - r)) + r = j + T := by omega
      rw [h2] at h1
      rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hj.1] at h1
      exact h1
    refine ⟨i₀, ⟨hi₀_lt, ?_⟩, hmod_eq⟩
    rw [← Function.Periodic.map_mod_nat hs, hmod_eq]
    exact hj.2

/-- At shift `τ = 0`, the classical periodic autocorrelation of a binary $m$-sequence `m` of
order `n` over one full period `2 ^ n - 1` equals `2 ^ n - 1`. -/
theorem IsBinaryMSequence.classicalAutocorrelation_zero {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    classicalAutocorrelation m (2 ^ n - 1) 0 = 2 ^ n - 1 := by
  rw [classicalAutocorrelation_zero_shift]
  have hpow : 1 ≤ 2 ^ n := le_trans hm.one_le_order Nat.lt_two_pow_self.le
  rw [Nat.cast_sub hpow]
  simp

/-- At shift `τ = 0`, the $2$-adic arithmetic autocorrelation of a binary $m$-sequence `m` of
order `n` over one full period `2 ^ n - 1` equals `2 ^ n - 1`. -/
theorem IsBinaryMSequence.arithmeticAutocorrelation_zero {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) :
    arithmeticAutocorrelation m (2 ^ n - 1) 0 = 2 ^ n - 1 := by
  rw [arithmeticAutocorrelation_zero_shift hm.periodic]
  have hpow : 1 ≤ 2 ^ n := le_trans hm.one_le_order Nat.lt_two_pow_self.le
  rw [Nat.cast_sub hpow]
  simp

/-- **Two-valued classical autocorrelation of binary $m$-sequences**: for every binary
$m$-sequence `m` of order `n` and every nontrivial shift `1 ≤ τ < 2 ^ n - 1`, the classical
periodic autocorrelation over one full period `2 ^ n - 1` equals `-1`. -/
theorem IsBinaryMSequence.classicalAutocorrelation_eq_neg_one {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    classicalAutocorrelation m (2 ^ n - 1) τ = -1 := by
  obtain ⟨τ', _, _, hadd⟩ := hm.shift_and_add hτ1 hτ2
  have hpos : 0 < 2 ^ n - 1 := lt_of_lt_of_le Nat.zero_lt_one (le_trans hτ1 hτ2.le)
  have hfilter : ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i + m (i + τ) ≠ 0)) =
      (Finset.range (2 ^ n - 1)).filter (fun i ↦ m (i + τ') = 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hadd i, zmod_two_ne_zero_iff_eq_one]
  have hcard : ((Finset.range (2 ^ n - 1)).filter (fun i ↦ m i + m (i + τ) ≠ 0)).card =
      2 ^ (n - 1) := by
    rw [hfilter, card_filter_shift_range_eq hpos hm.periodic τ', hm.card_filter_eq_one]
  rw [classicalAutocorrelation_eq_sub_two_mul_weight_range m (2 ^ n - 1) τ, hcard]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.one_le_order
  rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.one_le_pow (k + 1) 2 (by decide))]
  push_cast
  rw [pow_succ']
  ring

/-- **Mandelbaum / Goresky--Klapper classical bound on $2$-adic arithmetic autocorrelation**:
for every binary $m$-sequence `m` of order `n` and every nontrivial shift `1 ≤ τ < 2 ^ n - 1`,
`|arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1`. -/
theorem IsBinaryMSequence.abs_arithmeticAutocorrelation_le {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    |arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1 := by
  have hT : 1 ≤ 2 ^ n - 1 := le_trans hτ1 hτ2.le
  have hbound := two_mul_abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation
    hT hm.periodic τ
  rw [hm.classicalAutocorrelation_eq_neg_one hτ1 hτ2] at hbound
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm.one_le_order
  rw [Nat.add_sub_cancel]
  rw [Nat.cast_sub (Nat.one_le_pow (k + 1) 2 (by decide))] at hbound
  push_cast at hbound ⊢
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
  linarith

/-- Real-valued form of the Mandelbaum / Goresky--Klapper upper bound on the $2$-adic arithmetic
autocorrelation of a binary $m$-sequence at a nontrivial shift `1 ≤ τ < 2 ^ n - 1`. -/
theorem IsBinaryMSequence.abs_arithmeticAutocorrelation_le_real {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    |(arithmeticAutocorrelation m (2 ^ n - 1) τ : ℝ)| ≤ (2 ^ (n - 1) : ℝ) - 1 := by
  exact_mod_cast hm.abs_arithmeticAutocorrelation_le hτ1 hτ2

/-- Rational-valued form of the Mandelbaum / Goresky--Klapper upper bound on the $2$-adic
arithmetic autocorrelation of a binary $m$-sequence at a nontrivial shift
`1 ≤ τ < 2 ^ n - 1`. -/
theorem IsBinaryMSequence.abs_arithmeticAutocorrelation_le_rat {n : ℕ} {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence n m) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    |(arithmeticAutocorrelation m (2 ^ n - 1) τ : ℚ)| ≤ (2 ^ (n - 1) : ℚ) - 1 := by
  exact_mod_cast hm.abs_arithmeticAutocorrelation_le hτ1 hτ2

end ClassicalAndUpperBound

/-! ### 2. Chen--Niu--Sang--Wu / Goresky--Klapper Arithmetic Autocorrelation Conjecture -/

section OpenConjecture

/-- The Chen--Niu--Sang--Wu / Goresky--Klapper $2$-adic arithmetic autocorrelation distribution
conjecture at order `n`: for every binary $m$-sequence `m` of order `n`, every nontrivial shift
`1 ≤ τ < 2 ^ n - 1` satisfies `|arithmeticAutocorrelation m (2 ^ n - 1) τ| = 2 ^ k - 1` for some
`1 ≤ k < n`, and each magnitude `2 ^ k - 1` occurs for `2 ^ (n - k)` nontrivial shifts. -/
@[expose] def MSequenceArithmeticAutocorrelationConjectureAt (n : ℕ) : Prop :=
  ∀ m : ℕ → ZMod 2, IsBinaryMSequence n m →
    (∀ τ : ℕ, 1 ≤ τ → τ < 2 ^ n - 1 →
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
        (arithmeticAutocorrelation m (2 ^ n - 1) τ = (2 ^ k : ℤ) - 1 ∨
          arithmeticAutocorrelation m (2 ^ n - 1) τ = -((2 ^ k : ℤ) - 1))) ∧
    (∀ k : ℕ, 1 ≤ k → k < n →
      ((Finset.Ico 1 (2 ^ n - 1)).filter
        (fun τ ↦ |arithmeticAutocorrelation m (2 ^ n - 1) τ| = (2 ^ k : ℤ) - 1)).card =
        2 ^ (n - k))

/-- Defining equation for `MSequenceArithmeticAutocorrelationConjectureAt`. -/
theorem mSequenceArithmeticAutocorrelationConjectureAt_def (n : ℕ) :
    MSequenceArithmeticAutocorrelationConjectureAt n =
      (∀ m : ℕ → ZMod 2, IsBinaryMSequence n m →
        (∀ τ : ℕ, 1 ≤ τ → τ < 2 ^ n - 1 →
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            (arithmeticAutocorrelation m (2 ^ n - 1) τ = (2 ^ k : ℤ) - 1 ∨
              arithmeticAutocorrelation m (2 ^ n - 1) τ = -((2 ^ k : ℤ) - 1))) ∧
        (∀ k : ℕ, 1 ≤ k → k < n →
          ((Finset.Ico 1 (2 ^ n - 1)).filter
            (fun τ ↦ |arithmeticAutocorrelation m (2 ^ n - 1) τ| = (2 ^ k : ℤ) - 1)).card =
            2 ^ (n - k))) :=
  rfl

/-- Characterization of `MSequenceArithmeticAutocorrelationConjectureAt`. -/
@[grind =]
theorem mSequenceArithmeticAutocorrelationConjectureAt_iff {n : ℕ} :
    MSequenceArithmeticAutocorrelationConjectureAt n ↔
      ∀ m : ℕ → ZMod 2, IsBinaryMSequence n m →
        (∀ τ : ℕ, 1 ≤ τ → τ < 2 ^ n - 1 →
          ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
            (arithmeticAutocorrelation m (2 ^ n - 1) τ = (2 ^ k : ℤ) - 1 ∨
              arithmeticAutocorrelation m (2 ^ n - 1) τ = -((2 ^ k : ℤ) - 1))) ∧
        (∀ k : ℕ, 1 ≤ k → k < n →
          ((Finset.Ico 1 (2 ^ n - 1)).filter
            (fun τ ↦ |arithmeticAutocorrelation m (2 ^ n - 1) τ| = (2 ^ k : ℤ) - 1)).card =
            2 ^ (n - k)) :=
  Iff.rfl

/-- The open Chen--Niu--Sang--Wu / Goresky--Klapper $2$-adic arithmetic autocorrelation
distribution conjecture for all orders `n ≥ 1`. -/
@[expose] def MSequenceArithmeticAutocorrelationConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → MSequenceArithmeticAutocorrelationConjectureAt n

/-- Defining equation for `MSequenceArithmeticAutocorrelationConjecture`. -/
theorem mSequenceArithmeticAutocorrelationConjecture_def :
    MSequenceArithmeticAutocorrelationConjecture =
      (∀ n : ℕ, 1 ≤ n → MSequenceArithmeticAutocorrelationConjectureAt n) :=
  rfl

/-- Characterization of `MSequenceArithmeticAutocorrelationConjecture`. -/
@[grind =]
theorem mSequenceArithmeticAutocorrelationConjecture_iff :
    MSequenceArithmeticAutocorrelationConjecture ↔
      ∀ n : ℕ, 1 ≤ n → MSequenceArithmeticAutocorrelationConjectureAt n :=
  Iff.rfl

/-- Assuming `MSequenceArithmeticAutocorrelationConjectureAt n`, every binary $m$-sequence `m` of
order `n` satisfies `|arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1` for
every nontrivial shift `1 ≤ τ < 2 ^ n - 1`. -/
theorem IsBinaryMSequence.abs_arithmeticAutocorrelation_le_of_conjecture
    {n : ℕ} {m : ℕ → ZMod 2} (hm : IsBinaryMSequence n m)
    (hconj : MSequenceArithmeticAutocorrelationConjectureAt n)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    |arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1 := by
  rw [mSequenceArithmeticAutocorrelationConjectureAt_iff] at hconj
  obtain ⟨k, _hk1, hkn, hval⟩ := (hconj m hm).1 τ hτ1 hτ2
  have hk_le : k ≤ n - 1 := by omega
  have hpow_le : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hpow_ge : (1 : ℤ) ≤ (2 : ℤ) ^ k :=
    one_le_pow₀ (by norm_num)
  rcases hval with h | h <;> rw [h]
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith

/-- Assuming `MSequenceArithmeticAutocorrelationConjecture`, every binary $m$-sequence `m` of
order `n` satisfies `|arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1` for
every nontrivial shift `1 ≤ τ < 2 ^ n - 1`. -/
theorem IsBinaryMSequence.abs_arithmeticAutocorrelation_le_of_global_conjecture
    {n : ℕ} {m : ℕ → ZMod 2} (hm : IsBinaryMSequence n m)
    (hconj : MSequenceArithmeticAutocorrelationConjecture)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ n - 1) :
    |arithmeticAutocorrelation m (2 ^ n - 1) τ| ≤ (2 ^ (n - 1) : ℤ) - 1 :=
  hm.abs_arithmeticAutocorrelation_le_of_conjecture (hconj n hm.one_le_order) hτ1 hτ2

end OpenConjecture

/-! ### 3. Unconditional Small-Order Base Cases and Concrete Witness Verification -/

section SmallOrderBaseCases

private def popcountFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + popcountFuel k (n / 2)

private lemma popcountFuel_eq_popcount : ∀ {k n : ℕ}, n < 2 ^ k → popcountFuel k n = n.popcount
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [popcountFuel]
  | k + 1, n, hn => by
    rw [popcountFuel]
    have hdiv_lt : n / 2 < 2 ^ k := by
      rw [pow_succ'] at hn
      omega
    rw [popcountFuel_eq_popcount hdiv_lt]
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have hmul : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hmul, Nat.popcount_two_mul]
      omega
    · have hmul : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hmul, Nat.popcount_two_mul_add_one]
      omega

private def sumUpTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumUpTo f n + f n

private lemma sumUpTo_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    sumUpTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumUpTo]
  | succ n ih => rw [sumUpTo, Finset.sum_range_succ, ih]

private lemma sumUpTo_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumUpTo, sumUpTo, ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma sumUpTo_bit_mul_two_pow_lt (x : ℕ → Bool) :
    ∀ T : ℕ, sumUpTo (fun i ↦ cond (x i) 1 0 * 2 ^ i) T < 2 ^ T
  | 0 => by simp [sumUpTo]
  | T + 1 => by
    rw [sumUpTo, pow_succ']
    have ih := sumUpTo_bit_mul_two_pow_lt x T
    cases x T
    · simp only [Bool.cond_false, zero_mul, add_zero]
      omega
    · simp only [Bool.cond_true, one_mul]
      omega

private def arithAutoBool (T : ℕ) (x : ℕ → Bool) (τ : ℕ) : ℤ :=
  let a := sumUpTo (fun i ↦ cond (x i) 1 0 * 2 ^ i) T
  let b := sumUpTo (fun i ↦ cond (x ((i + τ) % T)) 1 0 * 2 ^ i) T
  if Nat.ble b a then (T : ℤ) - 2 * (popcountFuel T (a - b) : ℤ)
  else 2 * (popcountFuel T (b - a) : ℤ) - (T : ℤ)

private lemma arithAutoBool_congr {T : ℕ} (hT : 0 < T) {x y : ℕ → Bool}
    (h : ∀ i < T, x i = y i) (τ : ℕ) :
    arithAutoBool T x τ = arithAutoBool T y τ := by
  have ha : sumUpTo (fun i ↦ cond (x i) 1 0 * 2 ^ i) T =
      sumUpTo (fun i ↦ cond (y i) 1 0 * 2 ^ i) T :=
    sumUpTo_congr fun i hi ↦ by rw [h i hi]
  have hb : sumUpTo (fun i ↦ cond (x ((i + τ) % T)) 1 0 * 2 ^ i) T =
      sumUpTo (fun i ↦ cond (y ((i + τ) % T)) 1 0 * 2 ^ i) T :=
    sumUpTo_congr fun i _ ↦ by rw [h ((i + τ) % T) (Nat.mod_lt _ hT)]
  dsimp only [arithAutoBool]
  rw [ha, hb]

private def bitOfZMod (z : ZMod 2) : Bool :=
  z == 1

private lemma zmod_val_eq_cond_bitOfZMod (z : ZMod 2) :
    z.val = cond (bitOfZMod z) 1 0 := by
  revert z
  decide

private lemma arithmeticAutocorrelation_eq_arithAutoBool {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    arithmeticAutocorrelation s T τ = arithAutoBool T (fun i ↦ bitOfZMod (s i)) τ := by
  let x : ℕ → Bool := fun i ↦ bitOfZMod (s i)
  set a : ℕ := sumUpTo (fun i ↦ cond (x i) 1 0 * 2 ^ i) T
  set b : ℕ := sumUpTo (fun i ↦ cond (x ((i + τ) % T)) 1 0 * 2 ^ i) T
  have ha_lt : a < 2 ^ T := sumUpTo_bit_mul_two_pow_lt x T
  have hb_lt : b < 2 ^ T := sumUpTo_bit_mul_two_pow_lt (fun i ↦ x ((i + τ) % T)) T
  have ha : (∑ i ∈ Finset.range T, ((s i).val : ℤ) * 2 ^ i) = (a : ℤ) := by
    dsimp only [a, x]
    rw [sumUpTo_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zmod_val_eq_cond_bitOfZMod]
  have hb : (∑ i ∈ Finset.range T, ((s (i + τ)).val : ℤ) * 2 ^ i) = (b : ℤ) := by
    dsimp only [b, x]
    rw [sumUpTo_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.Periodic.map_mod_nat hs, zmod_val_eq_cond_bitOfZMod]
  dsimp only [arithAutoBool]
  change arithmeticAutocorrelation s T τ =
    if Nat.ble b a then (T : ℤ) - 2 * (popcountFuel T (a - b) : ℤ)
    else 2 * (popcountFuel T (b - a) : ℤ) - (T : ℤ)
  rcases le_or_gt b a with hba | hab
  · rw [Nat.ble_eq.mpr hba]
    simp only [↓reduceIte]
    have hba_int : (b : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr hba
    rw [arithmeticAutocorrelation_eq_of_ge hT hs τ (by rw [ha, hb]; exact hba_int), ha, hb]
    have htoNat : ((a : ℤ) - (b : ℤ)).toNat = a - b := by omega
    rw [htoNat, popcountFuel_eq_popcount (by omega)]
  · have hble : Nat.ble b a = false :=
      Bool.eq_false_iff.mpr (fun h ↦ hab.not_ge (Nat.ble_eq.mp h))
    rw [hble]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hab_int : (a : ℤ) < (b : ℤ) := Int.ofNat_lt.mpr hab
    rw [arithmeticAutocorrelation_eq_of_lt hT hs τ (by rw [ha, hb]; exact hab_int), ha, hb]
    have htoNat : ((b : ℤ) - (a : ℤ)).toNat = b - a := by omega
    rw [htoNat, popcountFuel_eq_popcount (by omega)]

/-- Unconditional order-`1` base case of the arithmetic autocorrelation distribution conjecture:
for `n = 1`, `2 ^ 1 - 1 = 1` so there are no nontrivial shifts `1 ≤ τ < 1`. -/
theorem mSequenceArithmeticAutocorrelationConjectureAt_one :
    MSequenceArithmeticAutocorrelationConjectureAt 1 := by
  rw [mSequenceArithmeticAutocorrelationConjectureAt_iff]
  intro m _
  refine ⟨fun τ hτ1 hτ2 ↦ ?_, fun k hk1 hkn ↦ ?_⟩
  · omega
  · omega

private def boolSeqOfThree (x₀ x₁ x₂ : Bool) : ℕ → Bool
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | _ => false

private def checkOrder2 (x₀ x₁ x₂ : Bool) : Bool :=
  let s := boolSeqOfThree x₀ x₁ x₂
  if sumUpTo (fun i ↦ cond (s i) 1 0) 3 == 2 then
    (arithAutoBool 3 s 1 == -1) && (arithAutoBool 3 s 2 == 1)
  else
    true

private lemma checkOrder2_all : ∀ x₀ x₁ x₂ : Bool, checkOrder2 x₀ x₁ x₂ = true := by
  decide

/-- For every binary $m$-sequence `m` of order `2` (period `2 ^ 2 - 1 = 3`), the $2$-adic
arithmetic autocorrelations at shifts `1` and `2` are `-1` and `1`, respectively. -/
theorem IsBinaryMSequence.arithmeticAutocorrelation_order_two {m : ℕ → ZMod 2}
    (hm : IsBinaryMSequence 2 m) :
    arithmeticAutocorrelation m 3 1 = -1 ∧ arithmeticAutocorrelation m 3 2 = 1 := by
  have hper : Function.Periodic m 3 := hm.periodic
  let b₀ := bitOfZMod (m 0)
  let b₁ := bitOfZMod (m 1)
  let b₂ := bitOfZMod (m 2)
  have hagree : ∀ i < 3, bitOfZMod (m i) = boolSeqOfThree b₀ b₁ b₂ i := by
    intro i hi
    interval_cases i <;> rfl
  have hone : sumUpTo (fun i ↦ cond (boolSeqOfThree b₀ b₁ b₂ i) 1 0) 3 = 2 := by
    have hc := hm.card_filter_eq_one
    rw [show 2 ^ 2 - 1 = 3 by rfl, show 2 ^ (2 - 1) = 2 by rfl, Finset.card_filter] at hc
    rw [sumUpTo_eq_sum_range, ← hc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [← hagree i hi]
    have hbit : (if m i = 1 then 1 else 0) = cond (bitOfZMod (m i)) 1 0 := by
      generalize m i = z
      revert z
      decide
    exact hbit.symm
  have hcheck := checkOrder2_all b₀ b₁ b₂
  dsimp only [checkOrder2] at hcheck
  have hbeq : (sumUpTo (fun i ↦ cond (boolSeqOfThree b₀ b₁ b₂ i) 1 0) 3 == 2) = true :=
    beq_iff_eq.mpr hone
  rw [hbeq] at hcheck
  simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcheck
  rw [arithmeticAutocorrelation_eq_arithAutoBool (by decide) hper 1,
    arithmeticAutocorrelation_eq_arithAutoBool (by decide) hper 2,
    arithAutoBool_congr (by decide) hagree 1,
    arithAutoBool_congr (by decide) hagree 2]
  exact hcheck

/-- Unconditional order-`2` base case of the arithmetic autocorrelation distribution conjecture:
for every binary $m$-sequence `m` of order `2`, `arithmeticAutocorrelation m 3 1 = -1` and
`arithmeticAutocorrelation m 3 2 = 1`, so `|A_m(τ)| = 2 ^ 1 - 1 = 1` for both shifts
`τ ∈ {1, 2}` (`2 = 2 ^ (2 - 1)` shifts). -/
theorem mSequenceArithmeticAutocorrelationConjectureAt_two :
    MSequenceArithmeticAutocorrelationConjectureAt 2 := by
  rw [mSequenceArithmeticAutocorrelationConjectureAt_iff]
  intro m hm
  obtain ⟨h1, h2⟩ := hm.arithmeticAutocorrelation_order_two
  rw [show 2 ^ 2 - 1 = 3 by rfl]
  refine ⟨fun τ hτ1 hτ2 ↦ ?_, fun k hk1 hkn ↦ ?_⟩
  · refine ⟨1, le_rfl, by decide, ?_⟩
    have hτ : τ = 1 ∨ τ = 2 := by omega
    rcases hτ with rfl | rfl
    · exact Or.inr h1
    · exact Or.inl h2
  · have hk : k = 1 := by omega
    subst hk
    have hfilt : (Finset.Ico 1 3).filter
        (fun τ ↦ |arithmeticAutocorrelation m 3 τ| = (2 ^ 1 : ℤ) - 1) = Finset.Ico 1 3 := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hτ
      have hτ_cases : τ = 1 ∨ τ = 2 := by omega
      rcases hτ_cases with rfl | rfl
      · rw [h1]
        decide
      · rw [h2]
        decide
    rw [hfilt]
    decide

private def boolSeqOfSeven (x₀ x₁ x₂ x₃ x₄ x₅ x₆ : Bool) : ℕ → Bool
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄
  | 5 => x₅
  | 6 => x₆
  | _ => false

private lemma witnessMSeq3_agree :
    ∀ i < 7, bitOfZMod (witnessMSeq3 i) =
      boolSeqOfSeven true false false true true true false i := by
  have h0 : witnessMSeq3 0 = 1 := by
    rw [witnessMSeq3_def]
    convert LinearRecurrence.mkSol_eq_init witnessRecurrence3
      (![1, 0, 0] : Fin witnessRecurrence3.order → ZMod 2) ⟨0, by decide⟩
    rfl
  have h1 : witnessMSeq3 1 = 0 := by
    rw [witnessMSeq3_def]
    convert LinearRecurrence.mkSol_eq_init witnessRecurrence3
      (![1, 0, 0] : Fin witnessRecurrence3.order → ZMod 2) ⟨1, by decide⟩
    rfl
  have h2 : witnessMSeq3 2 = 0 := by
    rw [witnessMSeq3_def]
    convert LinearRecurrence.mkSol_eq_init witnessRecurrence3
      (![1, 0, 0] : Fin witnessRecurrence3.order → ZMod 2) ⟨2, by decide⟩
    rfl
  have hsol : ∀ i : ℕ, witnessMSeq3 (i + 3) = witnessMSeq3 i + witnessMSeq3 (i + 2) := by
    intro i
    have h := witnessRecurrence3.is_sol_mkSol ![1, 0, 0] i
    rw [← witnessMSeq3_def] at h
    have hsum : (∑ j : Fin witnessRecurrence3.order,
        witnessRecurrence3.coeffs j * witnessMSeq3 (i + (j : ℕ))) =
        witnessMSeq3 i + witnessMSeq3 (i + 2) := by
      change (∑ j : Fin 3, (![1, 0, 1] : Fin 3 → ZMod 2) j * witnessMSeq3 (i + (j : ℕ))) =
        witnessMSeq3 i + witnessMSeq3 (i + 2)
      rw [Fin.sum_univ_three]
      simp [one_mul, zero_mul, add_zero]
    exact h.trans hsum
  have h3 : witnessMSeq3 3 = 1 := by
    have := hsol 0
    rw [zero_add, zero_add, h0, h2] at this
    exact this
  have h4 : witnessMSeq3 4 = 1 := by
    have := hsol 1
    rw [show 1 + 3 = 4 by rfl, show 1 + 2 = 3 by rfl, h1, h3] at this
    exact this
  have h5 : witnessMSeq3 5 = 1 := by
    have := hsol 2
    rw [show 2 + 3 = 5 by rfl, show 2 + 2 = 4 by rfl, h2, h4] at this
    exact this
  have h6 : witnessMSeq3 6 = 0 := by
    have := hsol 3
    rw [show 3 + 3 = 6 by rfl, show 3 + 2 = 5 by rfl, h3, h5] at this
    exact this
  intro i hi
  interval_cases i
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl
  · rw [h5]; rfl
  · rw [h6]; rfl

private lemma arithmeticAutocorrelation_witness3_eq (τ : ℕ) :
    arithmeticAutocorrelation witnessMSeq3 7 τ =
      arithAutoBool 7 (boolSeqOfSeven true false false true true true false) τ := by
  have hper : Function.Periodic witnessMSeq3 7 := isBinaryMSequence_witness3.periodic
  rw [arithmeticAutocorrelation_eq_arithAutoBool (by decide) hper τ,
    arithAutoBool_congr (by decide) witnessMSeq3_agree τ]

/-- At shift `τ = 1`, `arithmeticAutocorrelation witnessMSeq3 7 1 = -1`. -/
theorem arithmeticAutocorrelation_witness3_one :
    arithmeticAutocorrelation witnessMSeq3 7 1 = -1 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

/-- At shift `τ = 2`, `arithmeticAutocorrelation witnessMSeq3 7 2 = 1`. -/
theorem arithmeticAutocorrelation_witness3_two :
    arithmeticAutocorrelation witnessMSeq3 7 2 = 1 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

/-- At shift `τ = 3`, `arithmeticAutocorrelation witnessMSeq3 7 3 = 3`. -/
theorem arithmeticAutocorrelation_witness3_three :
    arithmeticAutocorrelation witnessMSeq3 7 3 = 3 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

/-- At shift `τ = 4`, `arithmeticAutocorrelation witnessMSeq3 7 4 = -3`. -/
theorem arithmeticAutocorrelation_witness3_four :
    arithmeticAutocorrelation witnessMSeq3 7 4 = -3 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

/-- At shift `τ = 5`, `arithmeticAutocorrelation witnessMSeq3 7 5 = -1`. -/
theorem arithmeticAutocorrelation_witness3_five :
    arithmeticAutocorrelation witnessMSeq3 7 5 = -1 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

/-- At shift `τ = 6`, `arithmeticAutocorrelation witnessMSeq3 7 6 = 1`. -/
theorem arithmeticAutocorrelation_witness3_six :
    arithmeticAutocorrelation witnessMSeq3 7 6 = 1 := by
  rw [arithmeticAutocorrelation_witness3_eq]
  rfl

private lemma countP_shifts_eq_card_filter (p : ℕ → Bool) :
    ([1, 2, 3, 4, 5, 6] : List ℕ).countP p =
      ((Finset.Ico 1 7).filter (fun τ ↦ p τ = true)).card := by
  have hIco : Finset.Ico 1 7 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIco]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : p 1 = true <;> by_cases h2 : p 2 = true <;>
    by_cases h3 : p 3 = true <;> by_cases h4 : p 4 = true <;>
    by_cases h5 : p 5 = true <;> by_cases h6 : p 6 = true <;>
    simp [h1, h2, h3, h4, h5, h6]

/-- Concrete verification of the arithmetic autocorrelation distribution conjecture on the
order-`3` binary $m$-sequence `witnessMSeq3` (`2 ^ 3 - 1 = 7`): every nontrivial shift
`1 ≤ τ < 7` satisfies `|arithmeticAutocorrelation witnessMSeq3 7 τ| ∈ {1, 3}`, magnitude `1`
occurs `4 = 2 ^ (3 - 1)` times, and magnitude `3` occurs `2 = 2 ^ (3 - 2)` times. -/
theorem witnessMSeq3_arithmeticAutocorrelation_distribution :
    (∀ τ : ℕ, 1 ≤ τ → τ < 2 ^ 3 - 1 →
      ∃ k : ℕ, 1 ≤ k ∧ k < 3 ∧
        (arithmeticAutocorrelation witnessMSeq3 (2 ^ 3 - 1) τ = (2 ^ k : ℤ) - 1 ∨
          arithmeticAutocorrelation witnessMSeq3 (2 ^ 3 - 1) τ = -((2 ^ k : ℤ) - 1))) ∧
    (∀ k : ℕ, 1 ≤ k → k < 3 →
      ((Finset.Ico 1 (2 ^ 3 - 1)).filter
        (fun τ ↦ |arithmeticAutocorrelation witnessMSeq3 (2 ^ 3 - 1) τ| =
          (2 ^ k : ℤ) - 1)).card = 2 ^ (3 - k)) := by
  rw [show 2 ^ 3 - 1 = 7 by rfl]
  refine ⟨fun τ hτ1 hτ2 ↦ ?_, fun k hk1 hkn ↦ ?_⟩
  · interval_cases τ
    · exact ⟨1, le_rfl, by decide, Or.inr arithmeticAutocorrelation_witness3_one⟩
    · exact ⟨1, le_rfl, by decide, Or.inl arithmeticAutocorrelation_witness3_two⟩
    · exact ⟨2, by decide, by decide, Or.inl arithmeticAutocorrelation_witness3_three⟩
    · exact ⟨2, by decide, by decide, Or.inr arithmeticAutocorrelation_witness3_four⟩
    · exact ⟨1, le_rfl, by decide, Or.inr arithmeticAutocorrelation_witness3_five⟩
    · exact ⟨1, le_rfl, by decide, Or.inl arithmeticAutocorrelation_witness3_six⟩
  · have hrew : (Finset.Ico 1 7).filter
        (fun τ ↦ |arithmeticAutocorrelation witnessMSeq3 7 τ| = (2 ^ k : ℤ) - 1) =
        (Finset.Ico 1 7).filter
          (fun τ ↦ (|arithAutoBool 7 (boolSeqOfSeven true false false true true true false) τ| ==
            (2 ^ k : ℤ) - 1) = true) := by
      ext τ
      simp only [Finset.mem_filter, beq_iff_eq, arithmeticAutocorrelation_witness3_eq]
    rw [hrew, ← countP_shifts_eq_card_filter]
    interval_cases k
    · rfl
    · rfl

/-- Exact signed-value multiplicities of `arithmeticAutocorrelation witnessMSeq3 7 τ` over
`1 ≤ τ < 7`: each of `1` and `-1` occurs `2` times, and each of `3` and `-3` occurs `1`
time. -/
theorem witnessMSeq3_signed_counts :
    ((Finset.Ico 1 7).filter
      (fun τ ↦ arithmeticAutocorrelation witnessMSeq3 7 τ = 1)).card = 2 ∧
    ((Finset.Ico 1 7).filter
      (fun τ ↦ arithmeticAutocorrelation witnessMSeq3 7 τ = -1)).card = 2 ∧
    ((Finset.Ico 1 7).filter
      (fun τ ↦ arithmeticAutocorrelation witnessMSeq3 7 τ = 3)).card = 1 ∧
    ((Finset.Ico 1 7).filter
      (fun τ ↦ arithmeticAutocorrelation witnessMSeq3 7 τ = -3)).card = 1 := by
  have hrew : ∀ v : ℤ, (Finset.Ico 1 7).filter
      (fun τ ↦ arithmeticAutocorrelation witnessMSeq3 7 τ = v) =
      (Finset.Ico 1 7).filter
        (fun τ ↦ (arithAutoBool 7 (boolSeqOfSeven true false false true true true false) τ ==
          v) = true) := by
    intro v
    ext τ
    simp only [Finset.mem_filter, beq_iff_eq, arithmeticAutocorrelation_witness3_eq]
  simp_rw [hrew, ← countP_shifts_eq_card_filter]
  decide

private def boolLfsrSeq3 (c₁ c₂ x₀ x₁ x₂ : Bool) : ℕ → Bool :=
  let x₃ := xor x₀ (xor (c₁ && x₁) (c₂ && x₂))
  let x₄ := xor x₁ (xor (c₁ && x₂) (c₂ && x₃))
  let x₅ := xor x₂ (xor (c₁ && x₃) (c₂ && x₄))
  let x₆ := xor x₃ (xor (c₁ && x₄) (c₂ && x₅))
  boolSeqOfSeven x₀ x₁ x₂ x₃ x₄ x₅ x₆

private def checkOrder3Case (c₁ c₂ x₀ x₁ x₂ : Bool) : Bool :=
  if (c₁ != c₂) && (x₀ || x₁ || x₂) then
    let w := boolLfsrSeq3 c₁ c₂ x₀ x₁ x₂
    let shifts : List ℕ := [1, 2, 3, 4, 5, 6]
    shifts.all (fun τ ↦
      let v := arithAutoBool 7 w τ
      v == 1 || v == -1 || v == 3 || v == -3) &&
    (shifts.countP (fun τ ↦ |arithAutoBool 7 w τ| == 1) == 4) &&
    (shifts.countP (fun τ ↦ |arithAutoBool 7 w τ| == 3) == 2)
  else
    true

private lemma checkOrder3Case_all :
    ∀ c₁ c₂ x₀ x₁ x₂ : Bool, checkOrder3Case c₁ c₂ x₀ x₁ x₂ = true := by
  decide

private lemma bitOfZMod_add (a b : ZMod 2) :
    bitOfZMod (a + b) = xor (bitOfZMod a) (bitOfZMod b) := by
  revert a b
  decide

private lemma bitOfZMod_mul (a b : ZMod 2) :
    bitOfZMod (a * b) = (bitOfZMod a && bitOfZMod b) := by
  revert a b
  decide

/-- Unconditional order-`3` base case of the arithmetic autocorrelation distribution conjecture:
for every binary $m$-sequence `m` of order `3` (period `7`), every nontrivial shift `1 ≤ τ < 7`
has `arithmeticAutocorrelation m 7 τ ∈ {1, -1, 3, -3}`, with `|A_m(τ)| = 1` occurring `4` times
and `|A_m(τ)| = 3` occurring `2` times. -/
theorem mSequenceArithmeticAutocorrelationConjectureAt_three :
    MSequenceArithmeticAutocorrelationConjectureAt 3 := by
  rw [mSequenceArithmeticAutocorrelationConjectureAt_iff]
  intro m hm
  have hper : Function.Periodic m 7 := hm.periodic
  rw [isBinaryMSequence_iff] at hm
  obtain ⟨_, E, hord, hprim, hsol, hm0⟩ := hm
  let c₀ : ZMod 2 := E.charPoly.coeff 0
  let c₁ : ZMod 2 := E.charPoly.coeff 1
  let c₂ : ZMod 2 := E.charPoly.coeff 2
  have hc_eq : ∀ j : Fin 3, E.coeffs ⟨j.val, by omega⟩ = E.charPoly.coeff j.val := by
    intro j
    rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial,
      Finsupp.single_apply, Polynomial.finsetSum_coeff]
    have hj_lt : j.val < E.order := by omega
    have hsum : (∑ x : Fin E.order,
        (Polynomial.monomial (x : ℕ) (E.coeffs x)).coeff j.val) =
        E.coeffs ⟨j.val, hj_lt⟩ := by
      simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single (⟨j.val, hj_lt⟩ : Fin E.order)]
      · simp
      · intro k _ hk
        have hkne : (k : ℕ) ≠ j.val := fun h ↦ hk (Fin.ext h)
        simp [hkne]
      · intro hmem
        exact absurd (Finset.mem_univ (⟨j.val, hj_lt⟩ : Fin E.order)) hmem
    split_ifs with heq
    · omega
    · rw [hsum, zero_sub]
      have hz : ∀ z : ZMod 2, -z = z := by decide
      exact (hz _).symm
  have hrec : ∀ i : ℕ, m (i + 3) = c₀ * m i + c₁ * m (i + 1) + c₂ * m (i + 2) := by
    intro i
    have hi := hsol i
    have hi' : m (i + 3) =
        ∑ j : Fin E.order, E.coeffs j * m (i + (j : ℕ)) := by
      have h3 : i + 3 = i + E.order := by omega
      rw [h3]
      exact hi
    rw [hi']
    let e : Fin 3 ≃ Fin E.order :=
      { toFun := fun j ↦ ⟨j.val, by omega⟩
        invFun := fun j ↦ ⟨j.val, by omega⟩
        left_inv := fun j ↦ Fin.ext rfl
        right_inv := fun j ↦ Fin.ext rfl }
    rw [← Equiv.sum_comp e (fun j : Fin E.order ↦ E.coeffs j * m (i + (j : ℕ)))]
    rw [Fin.sum_univ_three]
    change E.coeffs ⟨0, by omega⟩ * m (i + 0) + E.coeffs ⟨1, by omega⟩ * m (i + 1) +
        E.coeffs ⟨2, by omega⟩ * m (i + 2) =
      c₀ * m i + c₁ * m (i + 1) + c₂ * m (i + 2)
    rw [hc_eq ⟨0, by decide⟩, hc_eq ⟨1, by decide⟩, hc_eq ⟨2, by decide⟩]
    simp only [add_zero]
    ring
  have hc₀_ne : c₀ ≠ 0 := by
    have hev := hprim.eval_zero_ne_zero
    rwa [← Polynomial.coeff_zero_eq_eval_zero] at hev
  have hc₀ : c₀ = 1 := (zmod_two_ne_zero_iff_eq_one c₀).mp hc₀_ne
  have hrec' : ∀ i : ℕ, m (i + 3) = m i + c₁ * m (i + 1) + c₂ * m (i + 2) := by
    intro i
    rw [hrec i, hc₀, one_mul]
  have heval1_ne : E.charPoly.eval 1 ≠ 0 := by
    intro hev
    rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot] at hev
    rcases hev with ⟨q, hq⟩
    rcases hprim.irreducible.isUnit_or_isUnit hq with hu | hu
    · have hdeg1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hdeg1' : (Polynomial.X - Polynomial.C (1 : ZMod 2)).natDegree = 1 := by
        compute_degree!
      omega
    · have hdegq := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hne0 : E.charPoly ≠ 0 := hprim.irreducible.ne_zero
      have hq0 : q ≠ 0 := fun h0 ↦ hne0 (by rw [hq, h0, mul_zero])
      have hmul : E.charPoly.natDegree =
          (Polynomial.X - Polynomial.C (1 : ZMod 2)).natDegree + q.natDegree := by
        rw [hq]
        exact Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero 1) hq0
      have hdeg1' : (Polynomial.X - Polynomial.C (1 : ZMod 2)).natDegree = 1 := by
        compute_degree!
      have hdeg3 := hprim.natDegree_eq
      omega
  have hchar_eq : E.charPoly = Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ := by
    ext k
    have hdeg3 := hprim.natDegree_eq
    have hmon := hprim.monic
    rcases lt_trichotomy k 3 with hk | rfl | hk
    · interval_cases k
      · simp [c₀]
      · simp [c₁]
      · simp [c₂]
    · have hlc : E.charPoly.coeff 3 = 1 := hdeg3 ▸ hmon.leadingCoeff
      rw [hlc]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg3 ▸ hk)]
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      have hk3 : k ≠ 3 := by omega
      simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, hk1, hk2, hk3]
  have hc12 : c₁ + c₂ = 1 := by
    have hev : E.charPoly.eval 1 = 1 + c₂ + c₁ + c₀ := by
      rw [hchar_eq]
      simp
    rw [hev, hc₀] at heval1_ne
    have hsum : 1 + c₂ + c₁ + 1 = c₁ + c₂ := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc 1 + c₂ + c₁ + 1 = (c₁ + c₂) + 2 := by ring
        _ = (c₁ + c₂) + 0 := by rw [h2]
        _ = c₁ + c₂ := add_zero _
    rw [hsum] at heval1_ne
    exact (zmod_two_ne_zero_iff_eq_one (c₁ + c₂)).mp heval1_ne
  have hinit_ne : ¬ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hm0
    ext i
    rw [Pi.zero_apply]
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases lt_trichotomy i 3 with hi | rfl | hi
      · interval_cases i
        · exact h0
        · exact h1
        · exact h2
      · rw [show (3 : ℕ) = 0 + 3 by rfl, hrec' 0, h0, h1, h2, mul_zero, add_zero,
          mul_zero, add_zero]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ i)
        rw [hrec' k, ih k (by omega), ih (k + 1) (by omega), ih (k + 2) (by omega),
          mul_zero, add_zero, mul_zero, add_zero]
  let bc₁ := bitOfZMod c₁
  let bc₂ := bitOfZMod c₂
  let bx₀ := bitOfZMod (m 0)
  let bx₁ := bitOfZMod (m 1)
  let bx₂ := bitOfZMod (m 2)
  have hagree : ∀ i < 7, bitOfZMod (m i) = boolLfsrSeq3 bc₁ bc₂ bx₀ bx₁ bx₂ i := by
    have hrec_bool : ∀ k : ℕ, bitOfZMod (m (k + 3)) =
        xor (bitOfZMod (m k)) (xor (bc₁ && bitOfZMod (m (k + 1)))
          (bc₂ && bitOfZMod (m (k + 2)))) := by
      intro k
      rw [hrec' k, add_assoc, bitOfZMod_add, bitOfZMod_add, bitOfZMod_mul, bitOfZMod_mul]
    have hb3 : bitOfZMod (m 3) = xor bx₀ (xor (bc₁ && bx₁) (bc₂ && bx₂)) :=
      hrec_bool 0
    have hb4 : bitOfZMod (m 4) =
        xor bx₁ (xor (bc₁ && bx₂) (bc₂ && bitOfZMod (m 3))) :=
      hrec_bool 1
    have hb5 : bitOfZMod (m 5) =
        xor bx₂ (xor (bc₁ && bitOfZMod (m 3)) (bc₂ && bitOfZMod (m 4))) :=
      hrec_bool 2
    have hb6 : bitOfZMod (m 6) =
        xor (bitOfZMod (m 3)) (xor (bc₁ && bitOfZMod (m 4)) (bc₂ && bitOfZMod (m 5))) :=
      hrec_bool 3
    intro i hi
    interval_cases i
    · rfl
    · rfl
    · rfl
    · exact hb3
    · rw [hb4, hb3]; rfl
    · rw [hb5, hb4, hb3]; rfl
    · rw [hb6, hb5, hb4, hb3]; rfl
  have hcheck := checkOrder3Case_all bc₁ bc₂ bx₀ bx₁ bx₂
  dsimp only [checkOrder3Case] at hcheck
  have hcond1 : (bc₁ != bc₂) = true := by
    dsimp only [bc₁, bc₂]
    generalize c₁ = u at hc12
    generalize c₂ = v at hc12
    revert u v hc12
    decide
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hcond2 : (bx₀ || bx₁ || bx₂) = true := by
    rcases hz2 (m 0) with h0 | h0 <;>
      rcases hz2 (m 1) with h1 | h1 <;>
      rcases hz2 (m 2) with h2 | h2
    · exact False.elim (hinit_ne ⟨h0, h1, h2⟩)
    all_goals
      dsimp only [bx₀, bx₁, bx₂]
      rw [h0, h1, h2]
      decide
  have hcond : ((bc₁ != bc₂) && (bx₀ || bx₁ || bx₂)) = true := by
    rw [hcond1, hcond2, Bool.and_self]
  rw [hcond] at hcheck
  change (([1, 2, 3, 4, 5, 6] : List ℕ).all (fun τ ↦
      let v := arithAutoBool 7 (boolLfsrSeq3 bc₁ bc₂ bx₀ bx₁ bx₂) τ
      v == 1 || v == -1 || v == 3 || v == -3) &&
    (([1, 2, 3, 4, 5, 6] : List ℕ).countP
      (fun τ ↦ |arithAutoBool 7 (boolLfsrSeq3 bc₁ bc₂ bx₀ bx₁ bx₂) τ| == 1) == 4) &&
    (([1, 2, 3, 4, 5, 6] : List ℕ).countP
      (fun τ ↦ |arithAutoBool 7 (boolLfsrSeq3 bc₁ bc₂ bx₀ bx₁ bx₂) τ| == 3) == 2)) =
    true at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨hall, hcnt1⟩, hcnt3⟩
  rw [show 2 ^ 3 - 1 = 7 by rfl]
  refine ⟨fun τ hτ1 hτ2 ↦ ?_, fun k hk1 hkn ↦ ?_⟩
  · have hmem : τ = 1 ∨ τ = 2 ∨ τ = 3 ∨ τ = 4 ∨ τ = 5 ∨ τ = 6 := by omega
    have hval := hall τ hmem
    rw [arithmeticAutocorrelation_eq_arithAutoBool (by decide) hper τ,
      arithAutoBool_congr (by decide) hagree τ]
    rcases hval with ((h | h) | h) | h
    · exact ⟨1, le_rfl, by decide, Or.inl h⟩
    · exact ⟨1, le_rfl, by decide, Or.inr h⟩
    · exact ⟨2, by decide, by decide, Or.inl h⟩
    · exact ⟨2, by decide, by decide, Or.inr h⟩
  · have hrew : (Finset.Ico 1 7).filter
        (fun τ ↦ |arithmeticAutocorrelation m 7 τ| = (2 ^ k : ℤ) - 1) =
        (Finset.Ico 1 7).filter
          (fun τ ↦ (|arithAutoBool 7 (boolLfsrSeq3 bc₁ bc₂ bx₀ bx₁ bx₂) τ| ==
            (2 ^ k : ℤ) - 1) = true) := by
      ext τ
      simp only [Finset.mem_filter, beq_iff_eq]
      refine and_congr_right fun _ ↦ ?_
      rw [arithmeticAutocorrelation_eq_arithAutoBool (by decide) hper τ,
        arithAutoBool_congr (by decide) hagree τ]
    rw [hrew, ← countP_shifts_eq_card_filter]
    interval_cases k
    · simpa using hcnt1
    · simpa using hcnt3

end SmallOrderBaseCases

end PaperLib.InformationTheory
