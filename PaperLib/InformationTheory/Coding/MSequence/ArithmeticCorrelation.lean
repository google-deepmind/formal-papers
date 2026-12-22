module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Nat.Popcount

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# 2-Adic Arithmetic Autocorrelation, Binary Subtraction, and Weight Transfer

This module develops the $2$-adic integer representation of infinite binary sequences
`s : ℕ → ZMod 2`, the $2$-adic difference sequence `diffSeq s τ` associated with a shift `τ`,
the periodic arithmetic autocorrelation `arithmeticAutocorrelation s T τ` of Mandelbaum and
Goresky--Klapper, its exact binary Hamming-weight evaluation (Hofer--Winterhof / Goresky--Klapper),
the signed-digit subtraction calculus `signedSub`, `signedWeight`, and `signedCount`, the
disjoint-support carry weight-transfer bounds `weight_transfer_bound`, and the general inequality
relating arithmetic and classical autocorrelation for arbitrary $T$-periodic binary sequences,
under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.padicSeqVal`: canonical $2$-adic evaluation
  $\sum_{n=0}^{\infty} s_n 2^n \in \mathbb{Z}_2$ of a binary sequence `s : ℕ → ZMod 2`.
* `PaperLib.InformationTheory.binaryDigits`: the `T`-bit binary expansion
  `i ↦ ((n / 2 ^ (i : ℕ) : ℕ) : ZMod 2)` of a natural number `n`.
* `PaperLib.InformationTheory.diffSeq`: the unique $2$-adic difference sequence satisfying
  $\mathrm{val}_2(\mathrm{diffSeq}(s, \tau)) = \mathrm{val}_2(s) - \mathrm{val}_2(\sigma^\tau s)$.
* `PaperLib.InformationTheory.arithmeticAutocorrelation`: arithmetic autocorrelation over a full
  period window of `diffSeq s τ` starting at its least $T$-periodicity threshold.
* `PaperLib.InformationTheory.classicalAutocorrelation`: classical periodic autocorrelation
  $\sum_{i=0}^{T-1} (-1)^{s_i + s_{i+\tau}}$ over window `T`.
* `PaperLib.InformationTheory.signedSub`, `PaperLib.InformationTheory.signedWeight`, and
  `PaperLib.InformationTheory.signedCount`: coordinatewise signed integer subtraction
  `α i - β i ∈ {-1, 0, 1}`, nonzero signed Hamming weight, and signed digit multiplicities.

## Main results

* `PaperLib.InformationTheory.appr_padicSeqVal`,
  `PaperLib.InformationTheory.padicSeqVal_injective`,
  `PaperLib.InformationTheory.existsUnique_padicSeqVal`,
  `PaperLib.InformationTheory.padicSeqVal_shift_eq`,
  `PaperLib.InformationTheory.one_sub_two_pow_mul_padicSeqVal_of_periodic`: finite-prefix
  approximations, bijectivity with $\mathbb{Z}_2$, shift formula, and periodicity relation
  $(1 - 2^T)\,\mathrm{val}_2(s) = S_2$.
* `PaperLib.InformationTheory.sum_binaryDigits_mul_two_pow`,
  `PaperLib.InformationTheory.popcount_sum_zmod_two_mul_pow`,
  `PaperLib.InformationTheory.card_filter_binaryDigits_ne_zero`: binary reconstruction and
  population-count identities.
* `PaperLib.InformationTheory.padicSeqVal_diffSeq`,
  `PaperLib.InformationTheory.periodic_diffSeq_from`,
  `PaperLib.InformationTheory.eventuallyPeriodic_diffSeq`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_eq_sum_of_periodic_from`: characteristic
  $2$-adic difference identity, eventual $T$-periodicity from index $T$, and window-invariance
  from any periodicity threshold.
* `PaperLib.InformationTheory.arithmeticAutocorrelation_eq_of_ge`,
  `PaperLib.InformationTheory.arithmeticAutocorrelation_eq_of_lt`,
  `PaperLib.InformationTheory.abs_arithmeticAutocorrelation_eq_digits`: exact Hamming-weight
  evaluation of `arithmeticAutocorrelation` in terms of $|S_2 - S_{\tau, 2}|$.
* `PaperLib.InformationTheory.weight_transfer_bound`,
  `PaperLib.InformationTheory.two_mul_abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation`
  (integer form),
  `PaperLib.InformationTheory.abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation`
  (real form), and
  `PaperLib.InformationTheory.abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation_rat`
  (rational form): carry weight-transfer bounds and the universal inequality
  $2 |A_s(\tau)| \le T + C_s(\tau)$ in $\mathbb{Z}$, $\mathbb{R}$, and $\mathbb{Q}$.

## References

* M. Goresky and A. Klapper, *Algebraic Shift Register Sequences*, Cambridge University Press,
  2012, ISBN 978-1-107-01499-2, doi:10.1017/cbo9781139057448 (2-adic sequence expansion,
  difference sequences, and arithmetic autocorrelation).
* R. Hofer and A. Winterhof, "On the arithmetic autocorrelation of binary sequences,"
  *Designs, Codes and Cryptography* **81** (2016), 279--291 (binary evaluation of arithmetic
  autocorrelation, signed subtraction weight transfer, and correlation bounds).
* R. Hofer, L. Mérai, and A. Winterhof, "Measures of Pseudorandomness: Arithmetic Autocorrelation
  and Correlation Measure," in *Number-Theoretic Methods in Cryptology*, Lecture Notes in
  Computer Science, Springer, Cham, 2017, doi:10.1007/978-3-319-55357-3_15 (signed-digit
  subtraction weight transfer and correlation inequalities).
* Zhixiong Chen, Zhihua Niu, Yuqi Sang, Chenhuang Wu, *Arithmetic Autocorrelation of Binary
  $m$-Sequences*, arXiv:2111.11176 (2021) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.InformationTheory

open Finset

/-! ### 2-Adic Sequence Representation -/

section PadicRepresentation

/-- Canonical $2$-adic integer $\sum_{n=0}^{\infty} s_n 2^n \in \mathbb{Z}_2$ associated with an
infinite binary sequence `s : ℕ → ZMod 2`. -/
noncomputable def padicSeqVal (s : ℕ → ZMod 2) : ℤ_[2] :=
  ∑' n : ℕ, (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2])

/-- Defining equation for `padicSeqVal`. -/
theorem padicSeqVal_def (s : ℕ → ZMod 2) :
    padicSeqVal s = ∑' n : ℕ, (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2]) := by
  rfl

/-- The series defining `padicSeqVal s` is unconditionally summable in `ℤ_[2]`. -/
theorem summable_padicSeqVal (s : ℕ → ZMod 2) :
    Summable fun n : ℕ ↦ (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2]) := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)) fun n ↦ ?_
  have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  rw [norm_mul, norm_pow, h2]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

/-- `HasSum` witness for the $2$-adic series `padicSeqVal s`. -/
theorem hasSum_padicSeqVal (s : ℕ → ZMod 2) :
    HasSum (fun n : ℕ ↦ (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2])) (padicSeqVal s) :=
  (summable_padicSeqVal s).hasSum

/-- The all-zero binary sequence evaluates to `0 : ℤ_[2]`. -/
@[simp, grind =]
theorem padicSeqVal_zero : padicSeqVal (0 : ℕ → ZMod 2) = 0 := by
  simp [padicSeqVal_def]

private lemma sum_zmod_val_mul_two_pow_lt (s : ℕ → ZMod 2) (N : ℕ) :
    ∑ n ∈ range N, (s n).val * 2 ^ n < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have hlt : (s N).val < 2 := ZMod.val_lt (s N)
    have hle : (s N).val * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right (2 ^ N) (by omega)
    omega

/-- Splitting `padicSeqVal s` into its length-`N` prefix polynomial and its $2^N$-scaled tail. -/
theorem padicSeqVal_eq_sum_add_two_pow_mul (s : ℕ → ZMod 2) (N : ℕ) :
    padicSeqVal s =
      (∑ n ∈ range N, (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2])) +
        (2 : ℤ_[2]) ^ N * padicSeqVal (fun k ↦ s (k + N)) := by
  rw [padicSeqVal_def, ← (summable_padicSeqVal s).sum_add_tsum_nat_add N, padicSeqVal_def,
    ← (summable_padicSeqVal (fun k ↦ s (k + N))).tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [add_comm k N, pow_add, mul_assoc]

/-- The $N$-th $2$-adic approximation `PadicInt.appr (padicSeqVal s) N` equals the finite binary
sum $\sum_{n < N} s_n 2^n$. -/
theorem appr_padicSeqVal (s : ℕ → ZMod 2) (N : ℕ) :
    PadicInt.appr (padicSeqVal s) N = ∑ n ∈ range N, (s n).val * 2 ^ n := by
  set A : ℕ := ∑ n ∈ range N, (s n).val * 2 ^ n
  have hmem1 : padicSeqVal s - (PadicInt.appr (padicSeqVal s) N : ℤ_[2]) ∈
      Ideal.span {(2 : ℤ_[2]) ^ N} := by
    simpa using PadicInt.appr_spec N (padicSeqVal s)
  have hmem2 : padicSeqVal s - (A : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2]) ^ N} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨padicSeqVal (fun k ↦ s (k + N)), ?_⟩
    rw [padicSeqVal_eq_sum_add_two_pow_mul s N, sub_eq_iff_eq_add']
    congr 1
    simp only [A, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact sum_congr rfl fun n _ ↦ mul_comm _ _
  have hcongr : ((PadicInt.appr (padicSeqVal s) N : ℕ) : ZMod (2 ^ N)) = (A : ZMod (2 ^ N)) := by
    simpa using PadicInt.zmod_congr_of_sub_mem_span N (padicSeqVal s)
      (PadicInt.appr (padicSeqVal s) N) A hmem1 hmem2
  have hlt1 : PadicInt.appr (padicSeqVal s) N < 2 ^ N := PadicInt.appr_lt (padicSeqVal s) N
  have hlt2 : A < 2 ^ N := sum_zmod_val_mul_two_pow_lt s N
  simpa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] using
    congrArg ZMod.val hcongr

/-- Distinct binary sequences `ℕ → ZMod 2` have distinct $2$-adic evaluations in `ℤ_[2]`. -/
theorem padicSeqVal_injective : Function.Injective padicSeqVal := by
  intro s t hst
  ext n
  refine ZMod.val_injective 2 ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have happ := congrArg (fun z : ℤ_[2] ↦ PadicInt.appr z (n + 1)) hst
    rw [appr_padicSeqVal, appr_padicSeqVal, sum_range_succ, sum_range_succ] at happ
    have hpre : ∑ k ∈ range n, (s k).val * 2 ^ k = ∑ k ∈ range n, (t k).val * 2 ^ k :=
      sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.mp hk)]
    have hpow : (s n).val * 2 ^ n = (t n).val * 2 ^ n := by omega
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hpow

/-- Every $2$-adic integer `z : ℤ_[2]` is represented by a unique binary sequence
`s : ℕ → ZMod 2`. -/
theorem existsUnique_padicSeqVal (z : ℤ_[2]) : ∃! s : ℕ → ZMod 2, padicSeqVal s = z := by
  let s : ℕ → ZMod 2 := fun n ↦ ((PadicInt.appr z (n + 1) / 2 ^ n : ℕ) : ZMod 2)
  have happ : ∀ N : ℕ, PadicInt.appr z N = ∑ n ∈ range N, (s n).val * 2 ^ n := by
    intro N
    induction N with
    | zero =>
      have h0 : PadicInt.appr z 0 < 2 ^ 0 := PadicInt.appr_lt z 0
      simp only [pow_zero, Nat.lt_one_iff] at h0
      simp [h0]
    | succ N ih =>
      have hle : PadicInt.appr z N ≤ PadicInt.appr z (N + 1) :=
        PadicInt.appr_mono z (Nat.le_succ N)
      obtain ⟨q, hq⟩ := PadicInt.dvd_appr_sub_appr z N (N + 1) (Nat.le_succ N)
      have happN1 : PadicInt.appr z (N + 1) = PadicInt.appr z N + 2 ^ N * q := by omega
      have hltN : PadicInt.appr z N < 2 ^ N := PadicInt.appr_lt z N
      have hltN1 : PadicInt.appr z (N + 1) < 2 ^ (N + 1) := PadicInt.appr_lt z (N + 1)
      have hqlt : q < 2 := by
        have hmul : 2 ^ N * q < 2 ^ N * 2 := by
          rw [← pow_succ]
          omega
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hdiv : PadicInt.appr z (N + 1) / 2 ^ N = q := by
        rw [happN1, add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hltN, add_zero]
      have hsN : (s N).val = q := by
        simp only [s, hdiv, ZMod.val_natCast_of_lt hqlt]
      rw [sum_range_succ, ← ih, hsN, happN1, mul_comm q (2 ^ N)]
  have hs_eq : padicSeqVal s = z := by
    apply PadicInt.ext_of_toZModPow.mp
    intro N
    change ((PadicInt.appr (padicSeqVal s) N : ℕ) : ZMod (2 ^ N)) =
      ((PadicInt.appr z N : ℕ) : ZMod (2 ^ N))
    rw [appr_padicSeqVal, happ N]
  exact ⟨s, hs_eq, fun t ht ↦ padicSeqVal_injective (ht.trans hs_eq.symm)⟩

/-- The all-one binary sequence evaluates to `-1 : ℤ_[2]`. -/
@[simp, grind =]
theorem padicSeqVal_one : padicSeqVal (fun _ ↦ (1 : ZMod 2)) = -1 := by
  have h := padicSeqVal_eq_sum_add_two_pow_mul (fun _ ↦ (1 : ZMod 2)) 1
  simp only [range_one, sum_singleton, pow_zero, ZMod.val_one, Nat.cast_one, mul_one,
    pow_one] at h
  have h0 : padicSeqVal (fun _ ↦ (1 : ZMod 2)) -
      (1 + 2 * padicSeqVal (fun _ ↦ (1 : ZMod 2))) = 0 := sub_eq_zero.mpr h
  linear_combination -h0

/-- Reindexed $2$-adic series of a left-shifted binary sequence `fun i ↦ s (i + τ)`. -/
theorem padicSeqVal_shift_eq (s : ℕ → ZMod 2) (τ : ℕ) :
    padicSeqVal (fun i ↦ s (i + τ)) =
      ∑' i : ℕ, if τ ≤ i then (2 : ℤ_[2]) ^ (i - τ) * ((s i).val : ℤ_[2]) else 0 := by
  let g : ℕ → ℤ_[2] := fun i ↦ if τ ≤ i then (2 : ℤ_[2]) ^ (i - τ) * ((s i).val : ℤ_[2]) else 0
  have hcomp : (g ∘ fun x ↦ x + τ) = fun n ↦ (2 : ℤ_[2]) ^ n * ((s (n + τ)).val : ℤ_[2]) := by
    ext n
    simp [g]
  have hsum : HasSum g (padicSeqVal (fun i ↦ s (i + τ))) := by
    refine (Function.Injective.hasSum_iff (add_left_injective τ) ?_).mp ?_
    · intro i hi
      have hnot : ¬ (τ ≤ i) := fun hle ↦ hi ⟨i - τ, Nat.sub_add_cancel hle⟩
      simp [g, hnot]
    · rw [hcomp]
      exact hasSum_padicSeqVal (fun i ↦ s (i + τ))
  simpa [g] using hsum.tsum_eq.symm

/-- Periodicity relation in `ℤ_[2]`: if `Function.Periodic s T`, then
`(1 - 2 ^ T) * padicSeqVal s` equals the integer $\sum_{i=0}^{T-1} s_i 2^i$. -/
theorem one_sub_two_pow_mul_padicSeqVal_of_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) :
    (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal s =
      ((∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i : ℤ) : ℤ_[2]) := by
  have hshift : (fun k ↦ s (k + T)) = s := funext hs
  have hdecomp := padicSeqVal_eq_sum_add_two_pow_mul s T
  rw [hshift] at hdecomp
  have hsub : (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal s =
      ∑ n ∈ range T, (2 : ℤ_[2]) ^ n * ((s n).val : ℤ_[2]) := by
    linear_combination hdecomp
  rw [hsub]
  push_cast
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

end PadicRepresentation

/-! ### Binary Digit Expansion and Periodic Sequence Lifting -/

section BinaryDigits

/-- The `T`-bit binary expansion `i ↦ (n / 2^i) mod 2` of a natural number `n`. -/
def binaryDigits (n T : ℕ) : Fin T → ZMod 2 :=
  fun i ↦ ((n / 2 ^ (i : ℕ) : ℕ) : ZMod 2)

/-- Defining equation for `binaryDigits`. -/
theorem binaryDigits_def (n T : ℕ) :
    binaryDigits n T = fun i : Fin T ↦ ((n / 2 ^ (i : ℕ) : ℕ) : ZMod 2) := by
  rfl

/-- Evaluation of `binaryDigits n T` at coordinate `i : Fin T`. -/
@[grind =]
theorem binaryDigits_apply (n T : ℕ) (i : Fin T) :
    binaryDigits n T i = ((n / 2 ^ (i : ℕ) : ℕ) : ZMod 2) := by
  rfl

/-- Natural-number value `(binaryDigits n T i).val` of the `i`-th bit of `n`. -/
@[grind =]
theorem val_binaryDigits (n T : ℕ) (i : Fin T) :
    (binaryDigits n T i).val = (n / 2 ^ (i : ℕ)) % 2 :=
  ZMod.val_natCast 2 (n / 2 ^ (i : ℕ))

private lemma div_pow_mod_two_mod_pow {n T k : ℕ} (hk : k < T) :
    ((n % 2 ^ T) / 2 ^ k) % 2 = (n / 2 ^ k) % 2 := by
  have hpow : 2 ^ T = 2 ^ k * 2 ^ (T - k) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
  obtain ⟨m, hm⟩ : 2 ∣ 2 ^ (T - k) := dvd_pow_self 2 (by omega)
  have hdiv : n / 2 ^ k = (n % 2 ^ T) / 2 ^ k + 2 * m * (n / 2 ^ T) := by
    conv_lhs => rw [← Nat.mod_add_div n (2 ^ T), hpow, hm, mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity)]
    rw [← hm, ← hpow]
  rw [hdiv, mul_assoc 2 m, Nat.add_mul_mod_self_left]

/-- Binary reconstruction identity: for `n < 2 ^ T`, summing `(binaryDigits n T i).val * 2 ^ i`
over `i : Fin T` recovers `n`. -/
theorem sum_binaryDigits_mul_two_pow {n T : ℕ} (hn : n < 2 ^ T) :
    ∑ i : Fin T, (binaryDigits n T i).val * 2 ^ (i : ℕ) = n := by
  induction T generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt_mod : n % 2 ^ T < 2 ^ T := Nat.mod_lt n (by positivity)
    have hlow : ∑ i : Fin T, (binaryDigits n (T + 1) i.castSucc).val * 2 ^ (i.castSucc : ℕ) =
        n % 2 ^ T := by
      rw [← ih hlt_mod]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_castSucc, val_binaryDigits, div_pow_mod_two_mod_pow i.isLt]
    have hhigh_lt : n / 2 ^ T < 2 := by
      rw [pow_succ] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hhigh : (binaryDigits n (T + 1) (Fin.last T)).val * 2 ^ ((Fin.last T : Fin (T + 1)) : ℕ) =
        (n / 2 ^ T) * 2 ^ T := by
      simp only [Fin.val_last, val_binaryDigits, Nat.mod_eq_of_lt hhigh_lt]
    rw [hlow, hhigh, add_comm, Nat.mul_comm (n / 2 ^ T) (2 ^ T), Nat.div_add_mod]

/-- Integer-valued binary reconstruction identity for `n < 2 ^ T`. -/
theorem intCast_sum_binaryDigits_mul_two_pow {n T : ℕ} (hn : n < 2 ^ T) :
    ∑ i : Fin T, ((binaryDigits n T i).val : ℤ) * 2 ^ (i : ℕ) = (n : ℤ) := by
  exact_mod_cast sum_binaryDigits_mul_two_pow hn

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma equivBitIndices_sum_zmod_two {T : ℕ} (w : Fin T → ZMod 2) :
    Finset.equivBitIndices (∑ i : Fin T, (w i).val * 2 ^ (i : ℕ)) =
      (Finset.univ.filter fun i : Fin T ↦ w i ≠ 0).image Fin.val := by
  rw [← Equiv.eq_symm_apply]
  change ∑ i : Fin T, (w i).val * 2 ^ (i : ℕ) =
    ∑ k ∈ (Finset.univ.filter fun i : Fin T ↦ w i ≠ 0).image Fin.val, 2 ^ k
  rw [Finset.sum_image (fun i _ j _ hij ↦ Fin.val_injective hij), Finset.sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases zmod_two_cases (w i) with h | h <;> rw [h] <;> simp [ZMod.val_one]

/-- The binary population count of $\sum_{i : \mathrm{Fin}\,T} w_i 2^i$ equals the Hamming weight
`#{i : Fin T | w i ≠ 0}`. -/
theorem popcount_sum_zmod_two_mul_pow {T : ℕ} (w : Fin T → ZMod 2) :
    (∑ i : Fin T, (w i).val * 2 ^ (i : ℕ)).popcount = #{i : Fin T | w i ≠ 0} := by
  rw [Nat.popcount_def, equivBitIndices_sum_zmod_two w,
    Finset.card_image_of_injective _ Fin.val_injective]

/-- For `n < 2 ^ T`, `n.popcount` equals the number of nonzero coordinates in `binaryDigits n T`. -/
theorem card_filter_binaryDigits_ne_zero {n T : ℕ} (hn : n < 2 ^ T) :
    #{i : Fin T | binaryDigits n T i ≠ 0} = n.popcount := by
  rw [← popcount_sum_zmod_two_mul_pow (binaryDigits n T), sum_binaryDigits_mul_two_pow hn]

private lemma sum_zmod_two_mul_pow_lt {T : ℕ} (w : Fin T → ZMod 2) :
    ∑ i : Fin T, (w i).val * 2 ^ (i : ℕ) < 2 ^ T := by
  let s : ℕ → ZMod 2 := fun i ↦ if hi : i < T then w ⟨i, hi⟩ else 0
  have hsum : ∑ i : Fin T, (w i).val * 2 ^ (i : ℕ) = ∑ i ∈ range T, (s i).val * 2 ^ i := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [s, i.isLt]
  rw [hsum]
  exact sum_zmod_val_mul_two_pow_lt s T

private lemma popcount_eq_card_filter_of_int_sum {n T : ℕ} {w : Fin T → ZMod 2}
    (hw : ∑ i : Fin T, ((w i).val : ℤ) * 2 ^ (i : ℕ) = (n : ℤ)) :
    n.popcount = #{i : Fin T | w i ≠ 0} := by
  have hn : n = ∑ i : Fin T, (w i).val * 2 ^ (i : ℕ) := by
    exact_mod_cast hw.symm
  rw [hn, popcount_sum_zmod_two_mul_pow]

end BinaryDigits

/-! ### 2-Adic Difference Sequence and Arithmetic Autocorrelation -/

section ArithmeticAutocorrelation

/-- The $2$-adic difference sequence `diffSeq s τ : ℕ → ZMod 2`, uniquely characterized by
`padicSeqVal (diffSeq s τ) = padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ))`. -/
noncomputable def diffSeq (s : ℕ → ZMod 2) (τ : ℕ) : ℕ → ZMod 2 :=
  Classical.choose
    (existsUnique_padicSeqVal (padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ)))).exists

/-- Defining equation for `diffSeq`. -/
theorem diffSeq_def (s : ℕ → ZMod 2) (τ : ℕ) :
    diffSeq s τ = Classical.choose
      (existsUnique_padicSeqVal (padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ)))).exists := by
  rfl

/-- Characteristic $2$-adic identity for the difference sequence:
`padicSeqVal (diffSeq s τ) = padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ))`. -/
@[simp, grind =]
theorem padicSeqVal_diffSeq (s : ℕ → ZMod 2) (τ : ℕ) :
    padicSeqVal (diffSeq s τ) = padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ)) :=
  Classical.choose_spec
    (existsUnique_padicSeqVal (padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ)))).exists

/-- Uniqueness criterion for `diffSeq s τ`. -/
theorem eq_diffSeq_of_padicSeqVal_eq {s d : ℕ → ZMod 2} {τ : ℕ}
    (h : padicSeqVal d = padicSeqVal s - padicSeqVal (fun i ↦ s (i + τ))) :
    d = diffSeq s τ :=
  padicSeqVal_injective (h.trans (padicSeqVal_diffSeq s τ).symm)

/-- At shift `τ = 0`, the $2$-adic difference sequence `diffSeq s 0` is identically zero. -/
@[simp, grind =]
theorem diffSeq_zero_shift (s : ℕ → ZMod 2) : diffSeq s 0 = 0 := by
  symm
  apply eq_diffSeq_of_padicSeqVal_eq
  simp

private def periodicSeqOfNat {T : ℕ} (hT : 1 ≤ T) (k : ℕ) : ℕ → ZMod 2 :=
  fun i ↦ binaryDigits k T ⟨i % T, Nat.mod_lt i hT⟩

private lemma periodicSeqOfNat_periodic {T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    Function.Periodic (periodicSeqOfNat hT k) T := by
  intro i
  simp [periodicSeqOfNat, Nat.add_mod_right]

private lemma periodicSeqOfNat_of_lt {T : ℕ} (hT : 1 ≤ T) (k : ℕ) {i : ℕ} (hi : i < T) :
    periodicSeqOfNat hT k i = binaryDigits k T ⟨i, hi⟩ := by
  simp [periodicSeqOfNat, Nat.mod_eq_of_lt hi]

private lemma one_sub_two_pow_mul_padicSeqVal_periodicSeqOfNat {T : ℕ} (hT : 1 ≤ T) {k : ℕ}
    (hk : k < 2 ^ T) :
    (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal (periodicSeqOfNat hT k) = (k : ℤ_[2]) := by
  rw [one_sub_two_pow_mul_padicSeqVal_of_periodic (periodicSeqOfNat_periodic hT k)]
  have hsum : (∑ i ∈ range T, ((periodicSeqOfNat hT k i).val : ℤ) * 2 ^ i) =
      ∑ i : Fin T, ((binaryDigits k T i).val : ℤ) * 2 ^ (i : ℕ) := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [periodicSeqOfNat_of_lt hT k i.isLt]
  have hcoe1 : ((∑ i ∈ range T, ((periodicSeqOfNat hT k i).val : ℤ) * 2 ^ i : ℤ) : ℤ_[2]) =
      ∑ i : Fin T, ((binaryDigits k T i).val : ℤ_[2]) * (2 : ℤ_[2]) ^ (i : ℕ) := by
    exact_mod_cast hsum
  have hcoe2 : (∑ i : Fin T, ((binaryDigits k T i).val : ℤ_[2]) * (2 : ℤ_[2]) ^ (i : ℕ)) =
      (k : ℤ_[2]) := by
    exact_mod_cast intCast_sum_binaryDigits_mul_two_pow hk
  exact hcoe1.trans hcoe2

private lemma one_sub_two_pow_ne_zero {T : ℕ} (hT : 1 ≤ T) :
    (1 : ℤ_[2]) - (2 : ℤ_[2]) ^ T ≠ 0 := by
  have hne : (1 : ℤ) - (2 : ℤ) ^ T ≠ 0 := by
    have hpow : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ T :=
      pow_le_pow_right₀ (by norm_num) hT
    linarith
  exact_mod_cast hne

private lemma intCast_sum_zmod_val_mul_two_pow_nonneg (s : ℕ → ZMod 2) (T : ℕ) :
    0 ≤ ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i :=
  sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (by positivity)

private lemma intCast_sum_zmod_val_mul_two_pow_lt (s : ℕ → ZMod 2) (T : ℕ) :
    (∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) < (2 : ℤ) ^ T := by
  exact_mod_cast sum_zmod_val_mul_two_pow_lt s T

private lemma diffSeq_eq_of_ge {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hge : (∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) ≤
      ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) :
    diffSeq s τ =
      periodicSeqOfNat hT
        ((∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
          ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i).toNat := by
  set S₂ : ℤ := ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i
  set Sτ₂ : ℤ := ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i
  set m : ℕ := (S₂ - Sτ₂).toNat
  have hm_coe : (m : ℤ) = S₂ - Sτ₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
  have hS₂_lt : S₂ < (2 : ℤ) ^ T := intCast_sum_zmod_val_mul_two_pow_lt s T
  have hSτ₂_nonneg : 0 ≤ Sτ₂ :=
    intCast_sum_zmod_val_mul_two_pow_nonneg (fun i ↦ s (i + τ)) T
  have hm_lt : m < 2 ^ T := by zify; linarith
  have hsτ : Function.Periodic (fun i ↦ s (i + τ)) T := fun i ↦ by
    dsimp only
    rw [add_right_comm]
    exact hs (i + τ)
  have hmul : (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal (periodicSeqOfNat hT m) =
      (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal (diffSeq s τ) := by
    rw [one_sub_two_pow_mul_padicSeqVal_periodicSeqOfNat hT hm_lt,
      padicSeqVal_diffSeq, mul_sub, one_sub_two_pow_mul_padicSeqVal_of_periodic hs,
      one_sub_two_pow_mul_padicSeqVal_of_periodic hsτ]
    have hm_coe' := congrArg (Int.cast (R := ℤ_[2])) hm_coe
    simpa [S₂, Sτ₂] using hm_coe'
  exact (padicSeqVal_injective (mul_left_cancel₀ (one_sub_two_pow_ne_zero hT) hmul)).symm

private lemma diffSeq_eq_of_lt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hlt : (∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) <
      ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) :
    let m := ((∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) -
      ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i).toNat
    diffSeq s τ = fun i ↦
      if hi : i < T then binaryDigits (2 ^ T - m) T ⟨i, hi⟩
      else periodicSeqOfNat hT (2 ^ T - 1 - m) (i - T) := by
  set S₂ : ℤ := ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i
  set Sτ₂ : ℤ := ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i
  set m : ℕ := (Sτ₂ - S₂).toNat
  have hm_coe : (m : ℤ) = Sτ₂ - S₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)
  have hS₂_nonneg : 0 ≤ S₂ := intCast_sum_zmod_val_mul_two_pow_nonneg s T
  have hSτ₂_lt : Sτ₂ < (2 : ℤ) ^ T :=
    intCast_sum_zmod_val_mul_two_pow_lt (fun i ↦ s (i + τ)) T
  have _hm_pos : 1 ≤ m := by zify; linarith
  have hm_lt : m < 2 ^ T := by zify; linarith
  set u : ℕ := 2 ^ T - m
  set c : ℕ := 2 ^ T - 1 - m
  have hu_lt : u < 2 ^ T := by omega
  have hc_lt : c < 2 ^ T := by omega
  let d : ℕ → ZMod 2 := fun i ↦
    if hi : i < T then binaryDigits u T ⟨i, hi⟩ else periodicSeqOfNat hT c (i - T)
  have hd_val :
      padicSeqVal d = (u : ℤ_[2]) + (2 : ℤ_[2]) ^ T * padicSeqVal (periodicSeqOfNat hT c) := by
    rw [padicSeqVal_eq_sum_add_two_pow_mul d T]
    have hpre : (∑ n ∈ range T, (2 : ℤ_[2]) ^ n * ((d n).val : ℤ_[2])) = (u : ℤ_[2]) := by
      have h1 : (∑ n ∈ range T, (2 : ℤ_[2]) ^ n * ((d n).val : ℤ_[2])) =
          ∑ i : Fin T, ((binaryDigits u T i).val : ℤ_[2]) * (2 : ℤ_[2]) ^ (i : ℕ) := by
        rw [Finset.sum_range]
        refine sum_congr rfl fun i _ ↦ ?_
        simp [d, i.isLt, mul_comm]
      have h2 : (∑ i : Fin T, ((binaryDigits u T i).val : ℤ_[2]) * (2 : ℤ_[2]) ^ (i : ℕ)) =
          (u : ℤ_[2]) := by
        exact_mod_cast intCast_sum_binaryDigits_mul_two_pow hu_lt
      exact h1.trans h2
    have htail : (fun k ↦ d (k + T)) = periodicSeqOfNat hT c := by
      ext k
      have hnot : ¬ (k + T < T) := by omega
      simp [d, hnot]
    rw [hpre, htail]
  have hsτ : Function.Periodic (fun i ↦ s (i + τ)) T := fun i ↦ by
    dsimp only
    rw [add_right_comm]
    exact hs (i + τ)
  have hmul : (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal d =
      (1 - (2 : ℤ_[2]) ^ T) * padicSeqVal (diffSeq s τ) := by
    rw [hd_val, mul_add, mul_left_comm, one_sub_two_pow_mul_padicSeqVal_periodicSeqOfNat hT hc_lt,
      padicSeqVal_diffSeq, mul_sub, one_sub_two_pow_mul_padicSeqVal_of_periodic hs,
      one_sub_two_pow_mul_padicSeqVal_of_periodic hsτ]
    have hu_coe : (u : ℤ) = (2 : ℤ) ^ T - m := by
      dsimp only [u]
      zify [hm_lt.le]
    have hc_coe : (c : ℤ) = (2 : ℤ) ^ T - 1 - m := by
      dsimp only [c]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow T 2 (by positivity))]
      simp
    have hid : (1 - (2 : ℤ) ^ T) * (u : ℤ) + (2 : ℤ) ^ T * (c : ℤ) = S₂ - Sτ₂ := by
      rw [hu_coe, hc_coe]
      linarith [show (1 - (2 : ℤ) ^ T) * ((2 : ℤ) ^ T - m) +
        (2 : ℤ) ^ T * ((2 : ℤ) ^ T - 1 - m) = -(m : ℤ) by ring]
    have hid' := congrArg (Int.cast (R := ℤ_[2])) hid
    simpa [S₂, Sτ₂] using hid'
  exact (padicSeqVal_injective (mul_left_cancel₀ (one_sub_two_pow_ne_zero hT) hmul)).symm

/-- For a $T$-periodic sequence `s` with `1 ≤ T`, the $2$-adic difference sequence `diffSeq s τ`
is $T$-periodic from index `T` onward: `∀ i ≥ T, diffSeq s τ (i + T) = diffSeq s τ i`. -/
theorem periodic_diffSeq_from {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    ∀ i ≥ T, diffSeq s τ (i + T) = diffSeq s τ i := by
  intro i hi
  by_cases hge : (∑ k ∈ range T, ((s (k + τ)).val : ℤ) * 2 ^ k) ≤
      ∑ k ∈ range T, ((s k).val : ℤ) * 2 ^ k
  · rw [diffSeq_eq_of_ge hT hs τ hge]
    exact periodicSeqOfNat_periodic hT _ i
  · have hlt := lt_of_not_ge hge
    rw [diffSeq_eq_of_lt hT hs τ hlt]
    have hnot1 : ¬ (i + T < T) := by omega
    have hnot2 : ¬ (i < T) := by omega
    dsimp only
    rw [dite_eq_right (fun h ↦ absurd h hnot1), dite_eq_right (fun h ↦ absurd h hnot2),
      Nat.add_sub_cancel, ← Nat.sub_add_cancel hi, periodicSeqOfNat_periodic hT _ (i - T),
      Nat.sub_add_cancel hi]

/-- For any $T$-periodic binary sequence `s`, the $2$-adic difference sequence `diffSeq s τ` is
eventually $T$-periodic. -/
theorem eventuallyPeriodic_diffSeq {s : ℕ → ZMod 2} {T : ℕ} (hs : Function.Periodic s T)
    (τ : ℕ) : ∃ j : ℕ, ∀ i ≥ j, diffSeq s τ (i + T) = diffSeq s τ i := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact ⟨0, fun i _ ↦ by simp⟩
  · exact ⟨T, periodic_diffSeq_from hT hs τ⟩

/-- The $2$-adic arithmetic autocorrelation of a $T$-periodic binary sequence `s` at shift `τ`:
for `1 ≤ T` and `Function.Periodic s T`, let `j` be the least index from which `diffSeq s τ` is
$T$-periodic, and sum `if diffSeq s τ i = 0 then (1 : ℤ) else -1` over `Finset.Ico j (j + T)`
(totalized to `0` when `¬ (1 ≤ T ∧ Function.Periodic s T)`). -/
noncomputable def arithmeticAutocorrelation (s : ℕ → ZMod 2) (T τ : ℕ) : ℤ :=
  let _ := Classical.propDecidable
  if h : 1 ≤ T ∧ Function.Periodic s T then
    let j := Nat.find (eventuallyPeriodic_diffSeq h.2 τ)
    ∑ i ∈ Ico j (j + T), if diffSeq s τ i = 0 then (1 : ℤ) else -1
  else
    0

/-- Defining equation for `arithmeticAutocorrelation`. -/
theorem arithmeticAutocorrelation_def (s : ℕ → ZMod 2) (T τ : ℕ) :
    arithmeticAutocorrelation s T τ =
      let _ := Classical.propDecidable
      if h : 1 ≤ T ∧ Function.Periodic s T then
        let j := Nat.find (eventuallyPeriodic_diffSeq h.2 τ)
        ∑ i ∈ Ico j (j + T), if diffSeq s τ i = 0 then (1 : ℤ) else -1
      else
        0 := by
  rfl

/-- Totalized value of `arithmeticAutocorrelation` when `¬ (1 ≤ T ∧ Function.Periodic s T)`. -/
theorem arithmeticAutocorrelation_of_not_periodic {s : ℕ → ZMod 2} {T : ℕ}
    (h : ¬ (1 ≤ T ∧ Function.Periodic s T)) (τ : ℕ) :
    arithmeticAutocorrelation s T τ = 0 := by
  rw [arithmeticAutocorrelation_def]
  dsimp only
  split_ifs
  rfl

/-- Arithmetic autocorrelation at period `T = 0` is `0`. -/
@[simp, grind =]
theorem arithmeticAutocorrelation_zero_period (s : ℕ → ZMod 2) (τ : ℕ) :
    arithmeticAutocorrelation s 0 τ = 0 :=
  arithmeticAutocorrelation_of_not_periodic (by simp) τ

private lemma sum_Ico_shift_of_periodic_from {α : Type*} [AddCancelCommMonoid α] (f : ℕ → α)
    {T j : ℕ} (hf : ∀ i ≥ j, f (i + T) = f i) :
    ∀ k : ℕ, ∑ i ∈ Ico (j + k) (j + k + T), f i = ∑ i ∈ Ico j (j + T), f i
  | 0 => by simp
  | k + 1 => by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · set m := j + k
      have hm_ge : j ≤ m := Nat.le_add_right j k
      have h1 : ∑ i ∈ Ico m (m + T + 1), f i = (∑ i ∈ Ico m (m + T), f i) + f (m + T) :=
        Finset.sum_Ico_succ_top (by omega) f
      have h2 : ∑ i ∈ Ico m (m + T + 1), f i = f m + ∑ i ∈ Ico (m + 1) (m + T + 1), f i :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) f
      have hstep : ∑ i ∈ Ico (m + 1) (m + 1 + T), f i = ∑ i ∈ Ico m (m + T), f i := by
        rw [show m + 1 + T = m + T + 1 by omega]
        rw [hf m hm_ge] at h1
        rw [add_comm (f m)] at h2
        exact add_right_cancel (h2.symm.trans h1)
      rw [show j + (k + 1) = m + 1 by omega, hstep, sum_Ico_shift_of_periodic_from f hf k]

/-- Window-invariance of `arithmeticAutocorrelation`: for EVERY index `j'` from which `diffSeq s τ`
is $T$-periodic, `arithmeticAutocorrelation s T τ` equals the sum over `Finset.Ico j' (j' + T)`. -/
theorem arithmeticAutocorrelation_eq_sum_of_periodic_from {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) (τ j' : ℕ)
    (hj' : ∀ i ≥ j', diffSeq s τ (i + T) = diffSeq s τ i) :
    arithmeticAutocorrelation s T τ =
      ∑ i ∈ Ico j' (j' + T), if diffSeq s τ i = 0 then (1 : ℤ) else -1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [arithmeticAutocorrelation_def]
    dsimp only
    split_ifs with h
    · let j := @Nat.find _ (Classical.decPred _) (eventuallyPeriodic_diffSeq h.2 τ)
      have hj_spec : ∀ i ≥ j, diffSeq s τ (i + T) = diffSeq s τ i :=
        @Nat.find_spec _ (Classical.decPred _) (eventuallyPeriodic_diffSeq h.2 τ)
      have hj_le : j ≤ j' :=
        @Nat.find_min' _ (Classical.decPred _) (eventuallyPeriodic_diffSeq h.2 τ) j' hj'
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj_le
      convert (sum_Ico_shift_of_periodic_from
        (fun i ↦ if diffSeq s τ i = 0 then (1 : ℤ) else -1) (fun i hi ↦ ?_) k).symm
      by_cases h0 : diffSeq s τ i = 0
      · have h0' : diffSeq s τ (i + T) = 0 := (hj_spec i hi).trans h0
        simp [h0, h0']
      · have h0' : diffSeq s τ (i + T) ≠ 0 := fun hne ↦ h0 ((hj_spec i hi).symm.trans hne)
        simp [h0, h0']
    · exact absurd ⟨hT, hs⟩ h

/-- Zero-shift arithmetic autocorrelation equals `T` for any $T$-periodic sequence. -/
@[grind =]
theorem arithmeticAutocorrelation_zero_shift {s : ℕ → ZMod 2} {T : ℕ}
    (hs : Function.Periodic s T) :
    arithmeticAutocorrelation s T 0 = T := by
  rw [arithmeticAutocorrelation_eq_sum_of_periodic_from hs 0 0 (fun i _ ↦ by simp)]
  have h0 : ∀ i : ℕ, diffSeq s 0 i = 0 := fun i ↦ by rw [diffSeq_zero_shift]; rfl
  simp [h0, Nat.Ico_zero_eq_range]

private lemma sum_zmod_two_indicator_eq {T : ℕ} (w : Fin T → ZMod 2) :
    (∑ i : Fin T, if w i = 0 then (1 : ℤ) else -1) =
      (T : ℤ) - 2 * (#{i : Fin T | w i ≠ 0} : ℤ) := by
  have hterm : ∀ i : Fin T,
      (if w i = 0 then (1 : ℤ) else -1) = 1 - 2 * (if w i ≠ 0 then (1 : ℤ) else 0) := by
    intro i
    by_cases h : w i = 0 <;> simp [h]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum, Finset.sum_boole]

/-- **Hofer--Winterhof / Goresky--Klapper binary evaluation (`S₂ ≥ Sτ₂` case)**: when `1 ≤ T`,
`Function.Periodic s T`, and `Sτ₂ ≤ S₂`, the arithmetic autocorrelation equals `T - 2 * N₁`, where
`N₁ = (S₂ - Sτ₂).toNat.popcount`. -/
theorem arithmeticAutocorrelation_eq_of_ge {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hge : (∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) ≤
      ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) :
    arithmeticAutocorrelation s T τ =
      (T : ℤ) - 2 * (((∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i).toNat.popcount : ℤ) := by
  set S₂ : ℤ := ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i
  set Sτ₂ : ℤ := ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i
  set m : ℕ := (S₂ - Sτ₂).toNat
  have hS₂_lt : S₂ < (2 : ℤ) ^ T := intCast_sum_zmod_val_mul_two_pow_lt s T
  have hSτ₂_nonneg : 0 ≤ Sτ₂ :=
    intCast_sum_zmod_val_mul_two_pow_nonneg (fun i ↦ s (i + τ)) T
  have hm_lt : m < 2 ^ T := by
    have hm_coe : (m : ℤ) = S₂ - Sτ₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    zify; linarith
  have hper : ∀ i ≥ 0, diffSeq s τ (i + T) = diffSeq s τ i := by
    intro i _
    rw [diffSeq_eq_of_ge hT hs τ hge]
    exact periodicSeqOfNat_periodic hT m i
  rw [arithmeticAutocorrelation_eq_sum_of_periodic_from hs τ 0 hper, zero_add,
    Nat.Ico_zero_eq_range, Finset.sum_range]
  have hrew : (∑ i : Fin T, if diffSeq s τ (i : ℕ) = 0 then (1 : ℤ) else -1) =
      ∑ i : Fin T, if binaryDigits m T i = 0 then (1 : ℤ) else -1 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diffSeq_eq_of_ge hT hs τ hge, periodicSeqOfNat_of_lt hT m i.isLt]
  rw [hrew, sum_zmod_two_indicator_eq, card_filter_binaryDigits_ne_zero hm_lt]

/-- Digit-form evaluation of `arithmeticAutocorrelation` when `Sτ₂ ≤ S₂` in terms of any binary
digit vector `w : Fin T → ZMod 2` representing `|S₂ - Sτ₂|`. -/
theorem arithmeticAutocorrelation_eq_of_ge_digits {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hge : (∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) ≤
      ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i)
    {w : Fin T → ZMod 2}
    (hw : ∑ i : Fin T, ((w i).val : ℤ) * 2 ^ (i : ℕ) =
      |(∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i|) :
    arithmeticAutocorrelation s T τ = (T : ℤ) - 2 * (#{i : Fin T | w i ≠ 0} : ℤ) := by
  rw [arithmeticAutocorrelation_eq_of_ge hT hs τ hge]
  have habs : |(∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
      ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i| =
      (((∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i).toNat : ℤ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hge), Int.toNat_of_nonneg (sub_nonneg.mpr hge)]
  rw [habs] at hw
  rw [popcount_eq_card_filter_of_int_sum hw]

/-- **Hofer--Winterhof / Goresky--Klapper binary evaluation (`S₂ < Sτ₂` case)**: when `1 ≤ T`,
`Function.Periodic s T`, and `S₂ < Sτ₂`, the arithmetic autocorrelation equals `2 * N₁ - T`, where
`N₁ = (Sτ₂ - S₂).toNat.popcount`. -/
theorem arithmeticAutocorrelation_eq_of_lt {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hlt : (∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) <
      ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) :
    arithmeticAutocorrelation s T τ =
      2 * (((∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i).toNat.popcount : ℤ) - (T : ℤ) := by
  set S₂ : ℤ := ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i
  set Sτ₂ : ℤ := ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i
  set m : ℕ := (Sτ₂ - S₂).toNat
  have hS₂_nonneg : 0 ≤ S₂ := intCast_sum_zmod_val_mul_two_pow_nonneg s T
  have hSτ₂_lt : Sτ₂ < (2 : ℤ) ^ T :=
    intCast_sum_zmod_val_mul_two_pow_lt (fun i ↦ s (i + τ)) T
  have hm_pos : 1 ≤ m := by
    have hm_coe : (m : ℤ) = Sτ₂ - S₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)
    zify; linarith
  have hm_lt : m < 2 ^ T := by
    have hm_coe : (m : ℤ) = Sτ₂ - S₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)
    zify; linarith
  set c : ℕ := 2 ^ T - 1 - m
  have hc_lt : c < 2 ^ T := by omega
  rw [arithmeticAutocorrelation_eq_sum_of_periodic_from hs τ T (periodic_diffSeq_from hT hs τ),
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range]
  have hrew : (∑ i : Fin T, if diffSeq s τ (T + (i : ℕ)) = 0 then (1 : ℤ) else -1) =
      ∑ i : Fin T, if binaryDigits c T i = 0 then (1 : ℤ) else -1 := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [diffSeq_eq_of_lt hT hs τ hlt]
    have hnot : ¬ (T + (i : ℕ) < T) := by omega
    dsimp only
    simp only [dite_eq_right hnot, Nat.add_sub_cancel_left]
    rw [periodicSeqOfNat_of_lt hT _ i.isLt]
  rw [hrew, sum_zmod_two_indicator_eq, card_filter_binaryDigits_ne_zero hc_lt]
  have hcomp := Nat.popcount_two_pow_sub_one_sub hm_lt
  have hcomp_int : (c.popcount : ℤ) = (T : ℤ) - (m.popcount : ℤ) := by
    change ((2 ^ T - 1 - m).popcount : ℤ) = (T : ℤ) - (m.popcount : ℤ)
    omega
  rw [hcomp_int]
  ring

/-- Digit-form evaluation of `arithmeticAutocorrelation` when `S₂ < Sτ₂` in terms of any binary
digit vector `w : Fin T → ZMod 2` representing `|S₂ - Sτ₂|`. -/
theorem arithmeticAutocorrelation_eq_of_lt_digits {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ)
    (hlt : (∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) <
      ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i)
    {w : Fin T → ZMod 2}
    (hw : ∑ i : Fin T, ((w i).val : ℤ) * 2 ^ (i : ℕ) =
      |(∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i|) :
    arithmeticAutocorrelation s T τ = 2 * (#{i : Fin T | w i ≠ 0} : ℤ) - (T : ℤ) := by
  rw [arithmeticAutocorrelation_eq_of_lt hT hs τ hlt]
  have habs : |(∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
      ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i| =
      (((∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i).toNat : ℤ) := by
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)]
  rw [habs] at hw
  rw [popcount_eq_card_filter_of_int_sum hw]

/-- Unified magnitude evaluation of `arithmeticAutocorrelation` in terms of any binary digit
vector `w : Fin T → ZMod 2` representing `|S₂ - Sτ₂|`. -/
theorem abs_arithmeticAutocorrelation_eq_digits {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) {w : Fin T → ZMod 2}
    (hw : ∑ i : Fin T, ((w i).val : ℤ) * 2 ^ (i : ℕ) =
      |(∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) -
        ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i|) :
    |arithmeticAutocorrelation s T τ| = |(T : ℤ) - 2 * (#{i : Fin T | w i ≠ 0} : ℤ)| := by
  rcases le_or_gt (∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i)
      (∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i) with hge | hlt
  · rw [arithmeticAutocorrelation_eq_of_ge_digits hT hs τ hge hw]
  · rw [arithmeticAutocorrelation_eq_of_lt_digits hT hs τ hlt hw, ← abs_neg, neg_sub]

end ArithmeticAutocorrelation

/-! ### Classical Autocorrelation, Signed Subtraction, and Weight Transfer -/

section WeightTransfer

/-- Classical periodic autocorrelation $\sum_{i=0}^{T-1} (-1)^{s_i + s_{i+\tau}}$ of a binary
sequence `s : ℕ → ZMod 2` over window `T` at shift `τ`. -/
def classicalAutocorrelation (s : ℕ → ZMod 2) (T τ : ℕ) : ℤ :=
  ∑ i ∈ range T, if s i + s (i + τ) = 0 then (1 : ℤ) else -1

/-- Defining equation for `classicalAutocorrelation`. -/
theorem classicalAutocorrelation_def (s : ℕ → ZMod 2) (T τ : ℕ) :
    classicalAutocorrelation s T τ =
      ∑ i ∈ range T, if s i + s (i + τ) = 0 then (1 : ℤ) else -1 := by
  rfl

/-- Classical autocorrelation at period `T = 0` is `0`. -/
@[simp, grind =]
theorem classicalAutocorrelation_zero_period (s : ℕ → ZMod 2) (τ : ℕ) :
    classicalAutocorrelation s 0 τ = 0 := by
  simp [classicalAutocorrelation_def]

/-- Classical autocorrelation at shift `τ = 0` equals `T`. -/
@[simp, grind =]
theorem classicalAutocorrelation_zero_shift (s : ℕ → ZMod 2) (T : ℕ) :
    classicalAutocorrelation s T 0 = T := by
  have h0 : ∀ i : ℕ, s i + s i = 0 := fun i ↦ by
    rcases zmod_two_cases (s i) with h | h <;> rw [h] <;> decide
  simp [classicalAutocorrelation_def, add_zero, h0]

/-- Classical autocorrelation expressed via the Hamming weight of `i ↦ s i + s (i + τ)` on
`Fin T`. -/
theorem classicalAutocorrelation_eq_sub_two_mul_weight (s : ℕ → ZMod 2) (T τ : ℕ) :
    classicalAutocorrelation s T τ =
      (T : ℤ) - 2 * (#{i : Fin T | s i + s (i + τ) ≠ 0} : ℤ) := by
  rw [classicalAutocorrelation_def, Finset.sum_range]
  exact sum_zmod_two_indicator_eq (fun i : Fin T ↦ s i + s (i + τ))

/-- Classical autocorrelation expressed via the Hamming weight on `Finset.range T`. -/
theorem classicalAutocorrelation_eq_sub_two_mul_weight_range (s : ℕ → ZMod 2) (T τ : ℕ) :
    classicalAutocorrelation s T τ =
      (T : ℤ) - 2 * (#{i ∈ range T | s i + s (i + τ) ≠ 0} : ℤ) := by
  rw [classicalAutocorrelation_eq_sub_two_mul_weight]
  congr 2
  refine Nat.cast_inj.mpr (Finset.card_bij
    (s := Finset.univ.filter fun i : Fin T ↦ s i + s (i + τ) ≠ 0)
    (t := (range T).filter fun i ↦ s i + s (i + τ) ≠ 0)
    (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_)
    (fun i _ j _ hij ↦ Fin.ext hij) (fun n hn ↦ ?_))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [i.isLt, hi]
  · simp only [Finset.mem_filter, Finset.mem_range] at hn
    exact ⟨⟨n, hn.1⟩, by simp [hn.2], rfl⟩

/-- Coordinatewise signed integer subtraction `(α i).val - (β i).val` of two binary words
`α β : Fin T → ZMod 2`. -/
def signedSub {T : ℕ} (α β : Fin T → ZMod 2) : Fin T → ℤ :=
  fun i ↦ ((α i).val : ℤ) - ((β i).val : ℤ)

/-- Defining equation for `signedSub`. -/
theorem signedSub_def {T : ℕ} (α β : Fin T → ZMod 2) :
    signedSub α β = fun i ↦ ((α i).val : ℤ) - ((β i).val : ℤ) := by
  rfl

/-- Evaluation of `signedSub α β` at index `i : Fin T`. -/
@[grind =]
theorem signedSub_apply {T : ℕ} (α β : Fin T → ZMod 2) (i : Fin T) :
    signedSub α β i = ((α i).val : ℤ) - ((β i).val : ℤ) := by
  rfl

/-- Every entry of `signedSub α β` lies in `{-1, 0, 1}`. -/
theorem signedSub_mem {T : ℕ} (α β : Fin T → ZMod 2) (i : Fin T) :
    signedSub α β i ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [signedSub_apply]
  rcases zmod_two_cases (α i) with h1 | h1 <;>
    rcases zmod_two_cases (β i) with h2 | h2 <;>
    rw [h1, h2] <;>
    decide

/-- Number of nonzero coordinates of a signed-digit vector `γ : Fin T → ℤ`. -/
def signedWeight {T : ℕ} (γ : Fin T → ℤ) : ℕ :=
  #{i : Fin T | γ i ≠ 0}

/-- Defining equation for `signedWeight`. -/
theorem signedWeight_def {T : ℕ} (γ : Fin T → ℤ) :
    signedWeight γ = #{i : Fin T | γ i ≠ 0} := by
  rfl

/-- Negating a signed-digit vector preserves its `signedWeight`. -/
@[simp, grind =]
theorem signedWeight_neg {T : ℕ} (γ : Fin T → ℤ) :
    signedWeight (-γ) = signedWeight γ := by
  simp [signedWeight_def]

/-- Multiplicity of the digit `x : ℤ` in a signed-digit vector `γ : Fin T → ℤ`. -/
def signedCount {T : ℕ} (γ : Fin T → ℤ) (x : ℤ) : ℕ :=
  #{i : Fin T | γ i = x}

/-- Defining equation for `signedCount`. -/
theorem signedCount_def {T : ℕ} (γ : Fin T → ℤ) (x : ℤ) :
    signedCount γ x = #{i : Fin T | γ i = x} := by
  rfl

/-- Multiplicity of `x` in `-γ` equals the multiplicity of `-x` in `γ`. -/
@[simp, grind =]
theorem signedCount_neg {T : ℕ} (γ : Fin T → ℤ) (x : ℤ) :
    signedCount (-γ) x = signedCount γ (-x) := by
  simp only [signedCount_def, Pi.neg_apply, neg_eq_iff_eq_neg]

/-- Multiplicity of `-1` in `-γ` equals the multiplicity of `1` in `γ`. -/
@[grind =]
theorem signedCount_neg_one_neg {T : ℕ} (γ : Fin T → ℤ) :
    signedCount (-γ) (-1) = signedCount γ 1 := by
  rw [signedCount_neg, neg_neg]

/-- Multiplicity of `1` in `-γ` equals the multiplicity of `-1` in `γ`. -/
@[grind =]
theorem signedCount_one_neg {T : ℕ} (γ : Fin T → ℤ) :
    signedCount (-γ) 1 = signedCount γ (-1) :=
  signedCount_neg γ 1

/-- For a ternary vector `γ : Fin T → {-1, 0, 1}`, `signedWeight γ` splits as
`signedCount γ 1 + signedCount γ (-1)`. -/
theorem signedWeight_eq_signedCount_one_add_neg_one {T : ℕ} (γ : Fin T → ℤ)
    (hγ : ∀ i, γ i ∈ ({-1, 0, 1} : Set ℤ)) :
    signedWeight γ = signedCount γ 1 + signedCount γ (-1) := by
  rw [signedWeight_def, signedCount_def, signedCount_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    have hi := hγ i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    omega
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

/-- The signed weight of `signedSub α β` equals the binary XOR Hamming weight
`#{i : Fin T | α i + β i ≠ 0}`. -/
theorem signedWeight_signedSub_eq_xor_weight {T : ℕ} (α β : Fin T → ZMod 2) :
    signedWeight (signedSub α β) = #{i : Fin T | α i + β i ≠ 0} := by
  rw [signedWeight_def]
  congr 2
  funext i
  simp only [signedSub_apply]
  rcases zmod_two_cases (α i) with h1 | h1 <;>
    rcases zmod_two_cases (β i) with h2 | h2 <;>
    rw [h1, h2] <;>
    decide

private lemma signedCount_one_sub_neg_one_signedSub {T : ℕ} (α β : Fin T → ZMod 2) :
    (signedCount (signedSub α β) 1 : ℤ) - (signedCount (signedSub α β) (-1) : ℤ) =
      (#{i : Fin T | α i ≠ 0} : ℤ) - (#{i : Fin T | β i ≠ 0} : ℤ) := by
  have h1 : (signedCount (signedSub α β) 1 : ℤ) - (signedCount (signedSub α β) (-1) : ℤ) =
      ∑ i : Fin T, signedSub α β i := by
    simp only [signedCount_def, Finset.card_filter, Nat.cast_sum]
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases zmod_two_cases (α i) with h1 | h1 <;>
      rcases zmod_two_cases (β i) with h2 | h2 <;>
      rw [signedSub_apply, h1, h2] <;>
      decide
  have h2 : (∑ i : Fin T, signedSub α β i) =
      (#{i : Fin T | α i ≠ 0} : ℤ) - (#{i : Fin T | β i ≠ 0} : ℤ) := by
    rw [signedSub_def]
    simp_rw [Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum]
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rcases zmod_two_cases (α i) with h | h <;> rw [h] <;> decide
    · refine sum_congr rfl fun i _ ↦ ?_
      rcases zmod_two_cases (β i) with h | h <;> rw [h] <;> decide
  exact h1.trans h2

/-- Twice the multiplicity of `1` in `signedSub α β` in terms of `signedWeight (signedSub α β)`
and the individual Hamming weights of `α` and `β`. -/
theorem two_mul_signedCount_one_signedSub {T : ℕ} (α β : Fin T → ZMod 2) :
    2 * (signedCount (signedSub α β) 1 : ℤ) =
      (signedWeight (signedSub α β) : ℤ) +
        (#{i : Fin T | α i ≠ 0} : ℤ) - (#{i : Fin T | β i ≠ 0} : ℤ) := by
  have hsum : (signedWeight (signedSub α β) : ℤ) =
      (signedCount (signedSub α β) 1 : ℤ) + (signedCount (signedSub α β) (-1) : ℤ) := by
    exact_mod_cast signedWeight_eq_signedCount_one_add_neg_one (signedSub α β)
      (signedSub_mem α β)
  have hdiff := signedCount_one_sub_neg_one_signedSub α β
  linarith

/-- Twice the multiplicity of `-1` in `signedSub α β` in terms of `signedWeight (signedSub α β)`
and the individual Hamming weights of `α` and `β`. -/
theorem two_mul_signedCount_neg_one_signedSub {T : ℕ} (α β : Fin T → ZMod 2) :
    2 * (signedCount (signedSub α β) (-1) : ℤ) =
      (signedWeight (signedSub α β) : ℤ) +
        (#{i : Fin T | β i ≠ 0} : ℤ) - (#{i : Fin T | α i ≠ 0} : ℤ) := by
  have hsum : (signedWeight (signedSub α β) : ℤ) =
      (signedCount (signedSub α β) 1 : ℤ) + (signedCount (signedSub α β) (-1) : ℤ) := by
    exact_mod_cast signedWeight_eq_signedCount_one_add_neg_one (signedSub α β)
      (signedSub_mem α β)
  have hdiff := signedCount_one_sub_neg_one_signedSub α β
  linarith

/-- When `α` and `β` have equal Hamming weight, `2 * signedCount (signedSub α β) 1` equals
`signedWeight (signedSub α β)`. -/
theorem two_mul_signedCount_one_signedSub_of_card_eq {T : ℕ} {α β : Fin T → ZMod 2}
    (hcard : #{i : Fin T | α i ≠ 0} = #{i : Fin T | β i ≠ 0}) :
    2 * signedCount (signedSub α β) 1 = signedWeight (signedSub α β) := by
  have h := two_mul_signedCount_one_signedSub α β
  rw [hcard] at h
  omega

/-- When `α` and `β` have equal Hamming weight, `2 * signedCount (signedSub α β) (-1)` equals
`signedWeight (signedSub α β)`. -/
theorem two_mul_signedCount_neg_one_signedSub_of_card_eq {T : ℕ} {α β : Fin T → ZMod 2}
    (hcard : #{i : Fin T | α i ≠ 0} = #{i : Fin T | β i ≠ 0}) :
    2 * signedCount (signedSub α β) (-1) = signedWeight (signedSub α β) := by
  have h := two_mul_signedCount_neg_one_signedSub α β
  rw [hcard] at h
  omega

private lemma bit_false_eq (x : ℕ) : Nat.bit false x = 2 * x :=
  congrFun Nat.bit_false x

private lemma bit_true_eq (x : ℕ) : Nat.bit true x = 2 * x + 1 :=
  congrFun Nat.bit_true x

private lemma land_two_mul_two_mul {x y : ℕ} (h : (2 * x) &&& (2 * y) = 0) : x &&& y = 0 := by
  rw [← bit_false_eq x, ← bit_false_eq y, Nat.land_bit] at h
  simpa using h

private lemma land_two_mul_two_mul_add_one {x y : ℕ} (h : (2 * x) &&& (2 * y + 1) = 0) :
    x &&& y = 0 := by
  rw [← bit_false_eq x, ← bit_true_eq y, Nat.land_bit] at h
  simpa using h

private lemma land_two_mul_add_one_two_mul {x y : ℕ} (h : (2 * x + 1) &&& (2 * y) = 0) :
    x &&& y = 0 := by
  rw [← bit_true_eq x, ← bit_false_eq y, Nat.land_bit] at h
  simpa using h

private lemma land_two_mul_add_one_two_mul_add_one {x y : ℕ}
    (h : (2 * x + 1) &&& (2 * y + 1) = 0) : False := by
  rw [← bit_true_eq x, ← bit_true_eq y, Nat.land_bit] at h
  simp at h

private lemma land_two_mul_add_one {x y : ℕ} (h : x &&& y = 0) :
    (2 * x) &&& (2 * y + 1) = 0 := by
  rw [← bit_false_eq x, ← bit_true_eq y, Nat.land_bit, h]
  rfl

private lemma popcount_add_two_mul_ge_of_land_eq_zero :
    ∀ B C : ℕ, C &&& B = 0 → B.popcount ≤ (C + 2 * B).popcount
  | B, C, hCB => by
    rcases Nat.eq_zero_or_pos B with rfl | hB_pos
    · simp
    · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ : (∃ c, C = 2 * c) ∨ (∃ c, C = 2 * c + 1) := by
        rcases Nat.mod_two_eq_zero_or_one C with h | h
        · exact Or.inl ⟨C / 2, by omega⟩
        · exact Or.inr ⟨C / 2, by omega⟩
      all_goals
        obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ : (∃ b, B = 2 * b) ∨ (∃ b, B = 2 * b + 1) := by
          rcases Nat.mod_two_eq_zero_or_one B with h | h
          · exact Or.inl ⟨B / 2, by omega⟩
          · exact Or.inr ⟨B / 2, by omega⟩
      · have hcb : c &&& b = 0 := land_two_mul_two_mul hCB
        have _hb_lt : b < 2 * b := by omega
        have ih := popcount_add_two_mul_ge_of_land_eq_zero b c hcb
        rw [Nat.popcount_two_mul, show 2 * c + 2 * (2 * b) = 2 * (c + 2 * b) by omega,
          Nat.popcount_two_mul]
        exact ih
      · have hcb : c &&& b = 0 := land_two_mul_two_mul_add_one hCB
        obtain ⟨c', rfl⟩ | ⟨c', rfl⟩ : (∃ c', c = 2 * c') ∨ (∃ c', c = 2 * c' + 1) := by
          rcases Nat.mod_two_eq_zero_or_one c with h | h
          · exact Or.inl ⟨c / 2, by omega⟩
          · exact Or.inr ⟨c / 2, by omega⟩
        all_goals
          obtain ⟨b', rfl⟩ | ⟨b', rfl⟩ : (∃ b', b = 2 * b') ∨ (∃ b', b = 2 * b' + 1) := by
            rcases Nat.mod_two_eq_zero_or_one b with h | h
            · exact Or.inl ⟨b / 2, by omega⟩
            · exact Or.inr ⟨b / 2, by omega⟩
        · have hc'b' : c' &&& b' = 0 := land_two_mul_two_mul hcb
          have _hb'_lt : b' < 2 * (2 * b') + 1 := by omega
          have ih := popcount_add_two_mul_ge_of_land_eq_zero b' c' hc'b'
          rw [Nat.popcount_two_mul_add_one, Nat.popcount_two_mul,
            show 2 * (2 * c') + 2 * (2 * (2 * b') + 1) =
              2 * (2 * (c' + 2 * b') + 1) by omega,
            Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]
          omega
        · have hc'b' : c' &&& b' = 0 := land_two_mul_two_mul_add_one hcb
          have hC'B' : (2 * c') &&& (2 * b' + 1) = 0 := land_two_mul_add_one hc'b'
          have _hB'_lt : 2 * b' + 1 < 2 * (2 * b' + 1) + 1 := by omega
          have ih := popcount_add_two_mul_ge_of_land_eq_zero (2 * b' + 1) (2 * c') hC'B'
          rw [Nat.popcount_two_mul_add_one,
            show 2 * c' + 2 * (2 * b' + 1) = 2 * (c' + (2 * b' + 1)) by omega,
            Nat.popcount_two_mul] at ih
          rw [Nat.popcount_two_mul_add_one, Nat.popcount_two_mul_add_one,
            show 2 * (2 * c') + 2 * (2 * (2 * b' + 1) + 1) =
              2 * (2 * (c' + (2 * b' + 1)) + 1) by omega,
            Nat.popcount_two_mul, Nat.popcount_two_mul_add_one]
          omega
        · have hc'b' : c' &&& b' = 0 := land_two_mul_add_one_two_mul hcb
          rcases Nat.eq_zero_or_pos b' with rfl | hb'_pos
          · rw [show 2 * (2 * 0) + 1 = 1 by rfl, Nat.popcount_one]
            exact Nat.popcount_pos_iff.mpr (by omega)
          · have hC'B' : (2 * c') &&& (2 * b' + 1) = 0 := land_two_mul_add_one hc'b'
            have _hB'_lt : 2 * b' + 1 < 2 * (2 * b') + 1 := by omega
            have ih := popcount_add_two_mul_ge_of_land_eq_zero (2 * b' + 1) (2 * c') hC'B'
            rw [Nat.popcount_two_mul_add_one] at ih
            rw [Nat.popcount_two_mul_add_one, Nat.popcount_two_mul,
              show 2 * (2 * c' + 1) + 2 * (2 * (2 * b') + 1) =
                2 * (2 * c' + 2 * (2 * b' + 1)) by omega,
              Nat.popcount_two_mul]
            exact ih
        · exact False.elim (land_two_mul_add_one_two_mul_add_one hcb)
      · have hcb : c &&& b = 0 := land_two_mul_add_one_two_mul hCB
        have _hb_lt : b < 2 * b := by omega
        have ih := popcount_add_two_mul_ge_of_land_eq_zero b c hcb
        rw [Nat.popcount_two_mul,
          show (2 * c + 1) + 2 * (2 * b) = 2 * (c + 2 * b) + 1 by omega,
          Nat.popcount_two_mul_add_one]
        omega
      · exact False.elim (land_two_mul_add_one_two_mul_add_one hCB)
termination_by B => B

private lemma equivBitIndices_sum_filter_pow {T : ℕ} (P : Finset (Fin T)) :
    Finset.equivBitIndices (∑ i ∈ P, 2 ^ (i : ℕ)) = P.image Fin.val := by
  rw [← Equiv.eq_symm_apply]
  change ∑ i ∈ P, 2 ^ (i : ℕ) = ∑ k ∈ P.image Fin.val, 2 ^ k
  exact (Finset.sum_image (fun i _ j _ hij ↦ Fin.val_injective hij)).symm

private lemma popcount_sum_filter_pow {T : ℕ} (P : Finset (Fin T)) :
    (∑ i ∈ P, 2 ^ (i : ℕ)).popcount = P.card := by
  rw [Nat.popcount_def, equivBitIndices_sum_filter_pow P,
    Finset.card_image_of_injective _ Fin.val_injective]

private lemma sum_fin_two_pow (T : ℕ) :
    ∑ i : Fin T, 2 ^ (i : ℕ) = 2 ^ T - 1 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hpow : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by positivity)
    rw [pow_succ']
    omega

/-- **Signed-digit binary subtraction weight-transfer bound**: if a ternary vector
`γ : Fin T → {-1, 0, 1}` and a binary vector `δ : Fin T → ZMod 2` represent the same integer
$\sum_{i=0}^{T-1} \gamma_i 2^i = \sum_{i=0}^{T-1} \delta_i 2^i$, then the Hamming weight of `δ`
satisfies `signedWeight γ - signedCount γ (-1) ≤ #{i : Fin T | δ i ≠ 0} ≤ T - signedCount γ (-1)`.
-/
theorem weight_transfer_bound {T : ℕ} (γ : Fin T → ℤ)
    (hγ : ∀ i, γ i ∈ ({-1, 0, 1} : Set ℤ)) (δ : Fin T → ZMod 2)
    (hsum : ∑ i : Fin T, γ i * 2 ^ (i : ℕ) = ∑ i : Fin T, ((δ i).val : ℤ) * 2 ^ (i : ℕ)) :
    signedWeight γ - signedCount γ (-1) ≤ #{i : Fin T | δ i ≠ 0} ∧
      #{i : Fin T | δ i ≠ 0} ≤ T - signedCount γ (-1) := by
  let P₁ : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ γ i = 1
  let Pₙ : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ γ i = -1
  let P₀ : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ γ i = 0
  set A : ℕ := ∑ i ∈ P₁, 2 ^ (i : ℕ)
  set B : ℕ := ∑ i ∈ Pₙ, 2 ^ (i : ℕ)
  set Z : ℕ := ∑ i ∈ P₀, 2 ^ (i : ℕ)
  set D : ℕ := ∑ i : Fin T, (δ i).val * 2 ^ (i : ℕ)
  have hdisj1n : Disjoint P₁ Pₙ := by
    rw [Finset.disjoint_left]
    intro i hi1 hin
    simp only [P₁, Pₙ, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hin
    omega
  have hdisj1n0 : Disjoint (P₁ ∪ Pₙ) P₀ := by
    rw [Finset.disjoint_left]
    intro i hi1n hi0
    simp only [P₁, Pₙ, P₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi1n hi0
    rcases hi1n with h | h <;> rw [h] at hi0 <;> contradiction
  have hunion : P₁ ∪ Pₙ ∪ P₀ = Finset.univ := by
    ext i
    have hi := hγ i
    simp only [P₁, Pₙ, P₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    tauto
  have hABZ : A + B + Z = 2 ^ T - 1 := by
    have hsum_part : A + B + Z = ∑ i : Fin T, 2 ^ (i : ℕ) := by
      change (∑ i ∈ P₁, 2 ^ (i : ℕ)) + (∑ i ∈ Pₙ, 2 ^ (i : ℕ)) + (∑ i ∈ P₀, 2 ^ (i : ℕ)) = _
      rw [← Finset.sum_union hdisj1n, ← Finset.sum_union hdisj1n0, hunion]
    rw [hsum_part, sum_fin_two_pow T]
  have hADB : A = D + B := by
    have hγ_int : ∑ i : Fin T, γ i * 2 ^ (i : ℕ) = (A : ℤ) - (B : ℤ) := by
      have h1 : (A : ℤ) = ∑ i : Fin T, if γ i = 1 then (2 : ℤ) ^ (i : ℕ) else 0 := by
        simp only [A, Nat.cast_sum, P₁, Finset.sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      have h2 : (B : ℤ) = ∑ i : Fin T, if γ i = -1 then (2 : ℤ) ^ (i : ℕ) else 0 := by
        simp only [B, Nat.cast_sum, Pₙ, Finset.sum_filter]
        refine sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      have hi := hγ i
      rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with hi | hi | hi <;> simp [hi]
    have hδ_int : ∑ i : Fin T, ((δ i).val : ℤ) * 2 ^ (i : ℕ) = (D : ℤ) := by
      dsimp only [D]
      rw [Nat.cast_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_pow]
      rfl
    have _hint : (A : ℤ) - (B : ℤ) = (D : ℤ) := hγ_int.symm.trans (hsum.trans hδ_int)
    zify
    linarith
  have hpow_pos : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by positivity)
  have hA_lt : A < 2 ^ T := by omega
  have hD_lt : D < 2 ^ T := sum_zmod_two_mul_pow_lt δ
  have hcomp_A : 2 ^ T - 1 - A = Z + B := by omega
  have hcomp_D : 2 ^ T - 1 - D = Z + 2 * B := by omega
  have hZB_land : Z &&& B = 0 := by
    rw [← Nat.disjoint_equivBitIndices_iff, equivBitIndices_sum_filter_pow P₀,
      equivBitIndices_sum_filter_pow Pₙ, Finset.disjoint_left]
    rintro k hk0 hkn
    obtain ⟨i, hi0, rfl⟩ := Finset.mem_image.mp hk0
    obtain ⟨j, hjn, hij⟩ := Finset.mem_image.mp hkn
    have hij' : i = j := Fin.val_injective hij.symm
    subst hij'
    simp only [P₀, Pₙ, Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hjn
    omega
  have hZB_pop : (Z + B).popcount = Z.popcount + B.popcount :=
    Nat.popcount_add_eq_iff_land_eq_zero.mpr hZB_land
  have hle_comp : (2 ^ T - 1 - D).popcount ≤ (2 ^ T - 1 - A).popcount := by
    rw [hcomp_D, hcomp_A, hZB_pop]
    calc
      (Z + 2 * B).popcount ≤ Z.popcount + (2 * B).popcount := Nat.popcount_add_le Z (2 * B)
      _ = Z.popcount + B.popcount := by rw [Nat.popcount_two_mul]
  have hge_comp : B.popcount ≤ (2 ^ T - 1 - D).popcount := by
    rw [hcomp_D]
    exact popcount_add_two_mul_ge_of_land_eq_zero B Z hZB_land
  have hpop_D_comp := Nat.popcount_two_pow_sub_one_sub hD_lt
  have hpop_A_comp := Nat.popcount_two_pow_sub_one_sub hA_lt
  have hA_pop : A.popcount = signedCount γ 1 := popcount_sum_filter_pow P₁
  have hB_pop : B.popcount = signedCount γ (-1) := popcount_sum_filter_pow Pₙ
  have hD_pop : D.popcount = #{i : Fin T | δ i ≠ 0} := popcount_sum_zmod_two_mul_pow δ
  have hw_eq := signedWeight_eq_signedCount_one_add_neg_one γ hγ
  omega

private lemma card_filter_shift_ne_zero {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (τ : ℕ) :
    #{i : Fin T | s ((i : ℕ) + τ) ≠ 0} = #{i : Fin T | s (i : ℕ) ≠ 0} := by
  refine Finset.card_bij (fun i _ ↦ ⟨((i : ℕ) + τ) % T, Nat.mod_lt _ hT⟩)
    (fun i hi ↦ ?_) (fun i _ j _ hij ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [Function.Periodic.map_mod_nat hs]
  · have hmod : ((i : ℕ) + τ) % T = ((j : ℕ) + τ) % T := congrArg Fin.val hij
    have hi_lt : (i : ℕ) < T := i.isLt
    have hj_lt : (j : ℕ) < T := j.isLt
    have hcongr : (i : ℕ) + τ ≡ (j : ℕ) + τ [MOD T] := hmod
    have hcongr' : (i : ℕ) ≡ (j : ℕ) [MOD T] := Nat.ModEq.add_right_cancel' τ hcongr
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hcongr'
    exact Fin.val_injective hcongr'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let r := τ % T
    have hr_lt : r < T := Nat.mod_lt τ hT
    let i₀ := ((j : ℕ) + (T - r)) % T
    have hi₀_lt : i₀ < T := Nat.mod_lt _ hT
    have hmod_eq : (i₀ + τ) % T = (j : ℕ) := by
      have h1 : i₀ + τ ≡ ((j : ℕ) + (T - r)) + r [MOD T] :=
        (Nat.mod_modEq _ T).add (Nat.mod_modEq τ T).symm
      have h2 : ((j : ℕ) + (T - r)) + r = (j : ℕ) + T := by omega
      rw [h2] at h1
      rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at h1
      exact h1
    refine ⟨⟨i₀, hi₀_lt⟩, ?_, Fin.ext hmod_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← Function.Periodic.map_mod_nat hs, hmod_eq]

private lemma two_mul_abs_sub_le_of_bounds {T p m : ℕ} (h1 : p ≤ m) (h2 : m ≤ T - p) :
    2 * |(T : ℤ) - 2 * (m : ℤ)| ≤ (T : ℤ) + ((T : ℤ) - 4 * (p : ℤ)) := by
  have habs : |(T : ℤ) - 2 * (m : ℤ)| ≤ (T : ℤ) - 2 * (p : ℤ) := by
    rw [abs_le]
    omega
  linarith

/-- **Universal arithmetic-vs-classical correlation inequality (integer form)**: for every
$T$-periodic binary sequence `s` (`1 ≤ T`) and every shift `τ : ℕ`,
`2 * |arithmeticAutocorrelation s T τ| ≤ T + classicalAutocorrelation s T τ`. -/
theorem two_mul_abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (τ : ℕ) :
    2 * |arithmeticAutocorrelation s T τ| ≤ (T : ℤ) + classicalAutocorrelation s T τ := by
  let α : Fin T → ZMod 2 := fun i ↦ s i
  let β : Fin T → ZMod 2 := fun i ↦ s (i + τ)
  let γ : Fin T → ℤ := signedSub α β
  have hcard_eq : #{i : Fin T | α i ≠ 0} = #{i : Fin T | β i ≠ 0} :=
    (card_filter_shift_ne_zero hT hs τ).symm
  have hp1 : 2 * signedCount γ 1 = signedWeight γ :=
    two_mul_signedCount_one_signedSub_of_card_eq hcard_eq
  have hpn : 2 * signedCount γ (-1) = signedWeight γ :=
    two_mul_signedCount_neg_one_signedSub_of_card_eq hcard_eq
  set p : ℕ := signedCount γ (-1)
  have hp_def : p = signedCount γ (-1) := rfl
  have hp_one : signedCount γ 1 = p := by omega
  have hw_eq : signedWeight γ = 2 * p := hpn.symm
  have hclass : classicalAutocorrelation s T τ = (T : ℤ) - 4 * (p : ℤ) := by
    rw [classicalAutocorrelation_eq_sub_two_mul_weight]
    have hxor : #{i : Fin T | s (i : ℕ) + s ((i : ℕ) + τ) ≠ 0} = signedWeight γ :=
      (signedWeight_signedSub_eq_xor_weight α β).symm
    rw [hxor, hw_eq]
    push_cast
    ring
  set S₂ : ℤ := ∑ i ∈ range T, ((s i).val : ℤ) * 2 ^ i
  set Sτ₂ : ℤ := ∑ i ∈ range T, ((s (i + τ)).val : ℤ) * 2 ^ i
  have hS₂_nonneg : 0 ≤ S₂ := intCast_sum_zmod_val_mul_two_pow_nonneg s T
  have hS₂_lt : S₂ < (2 : ℤ) ^ T := intCast_sum_zmod_val_mul_two_pow_lt s T
  have hSτ₂_nonneg : 0 ≤ Sτ₂ :=
    intCast_sum_zmod_val_mul_two_pow_nonneg (fun i ↦ s (i + τ)) T
  have hSτ₂_lt : Sτ₂ < (2 : ℤ) ^ T :=
    intCast_sum_zmod_val_mul_two_pow_lt (fun i ↦ s (i + τ)) T
  have hγ_sum : ∑ i : Fin T, γ i * 2 ^ (i : ℕ) = S₂ - Sτ₂ := by
    dsimp only [γ, S₂, Sτ₂]
    simp only [signedSub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_range, Finset.sum_range]
  rcases le_or_gt Sτ₂ S₂ with hge | hlt
  · set m : ℕ := (S₂ - Sτ₂).toNat
    have hm_coe : (m : ℤ) = S₂ - Sτ₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hge)
    have hm_lt : m < 2 ^ T := by zify; linarith
    let δ : Fin T → ZMod 2 := binaryDigits m T
    have hsum_δ : ∑ i : Fin T, γ i * 2 ^ (i : ℕ) =
        ∑ i : Fin T, ((δ i).val : ℤ) * 2 ^ (i : ℕ) := by
      rw [hγ_sum, intCast_sum_binaryDigits_mul_two_pow hm_lt, hm_coe]
    obtain ⟨hlo, hhi⟩ := weight_transfer_bound γ (signedSub_mem α β) δ hsum_δ
    have hpop_eq : #{i : Fin T | δ i ≠ 0} = m.popcount :=
      card_filter_binaryDigits_ne_zero hm_lt
    rw [hw_eq, ← hp_def] at hlo
    rw [← hp_def] at hhi
    have hp_le : p ≤ m.popcount := by
      simpa [hpop_eq] using (by omega : p ≤ #{i : Fin T | δ i ≠ 0})
    have hpop_le : m.popcount ≤ T - p := by
      simpa [hpop_eq] using hhi
    rw [arithmeticAutocorrelation_eq_of_ge hT hs τ hge, hclass]
    exact two_mul_abs_sub_le_of_bounds hp_le hpop_le
  · set m : ℕ := (Sτ₂ - S₂).toNat
    have hm_coe : (m : ℤ) = Sτ₂ - S₂ := Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le)
    have hm_lt : m < 2 ^ T := by zify; linarith
    let δ : Fin T → ZMod 2 := binaryDigits m T
    have hneg_γ_mem : ∀ i, (-γ) i ∈ ({-1, 0, 1} : Set ℤ) := by
      intro i
      rcases zmod_two_cases (α i) with h1 | h1 <;>
        rcases zmod_two_cases (β i) with h2 | h2 <;>
        simp [γ, signedSub_apply, h1, h2, ZMod.val_one]
    have hsum_δ : ∑ i : Fin T, (-γ) i * 2 ^ (i : ℕ) =
        ∑ i : Fin T, ((δ i).val : ℤ) * 2 ^ (i : ℕ) := by
      have hneg : (∑ i : Fin T, (-γ) i * 2 ^ (i : ℕ)) = -(∑ i : Fin T, γ i * 2 ^ (i : ℕ)) := by
        simp [← Finset.sum_neg_distrib]
      rw [hneg, hγ_sum, neg_sub, intCast_sum_binaryDigits_mul_two_pow hm_lt, hm_coe]
    obtain ⟨hlo, hhi⟩ := weight_transfer_bound (-γ) hneg_γ_mem δ hsum_δ
    rw [signedWeight_neg, hw_eq] at hlo
    rw [signedCount_neg_one_neg, hp_one] at hlo hhi
    have hpop_eq : #{i : Fin T | δ i ≠ 0} = m.popcount :=
      card_filter_binaryDigits_ne_zero hm_lt
    have hp_le : p ≤ m.popcount := by
      simpa [hpop_eq] using (by omega : p ≤ #{i : Fin T | δ i ≠ 0})
    have hpop_le : m.popcount ≤ T - p := by
      simpa [hpop_eq] using hhi
    rw [arithmeticAutocorrelation_eq_of_lt hT hs τ hlt, hclass, ← abs_neg, neg_sub]
    exact two_mul_abs_sub_le_of_bounds hp_le hpop_le

/-- **Universal arithmetic-vs-classical correlation inequality (real form)**: for every
$T$-periodic binary sequence `s` (`1 ≤ T`) and every shift `τ : ℕ`,
`|(arithmeticAutocorrelation s T τ : ℝ)| ≤ ((T : ℝ) + classicalAutocorrelation s T τ) / 2`. -/
theorem abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (τ : ℕ) :
    |(arithmeticAutocorrelation s T τ : ℝ)| ≤
      ((T : ℝ) + classicalAutocorrelation s T τ) / 2 := by
  have h := two_mul_abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation hT hs τ
  have hR : 2 * |(arithmeticAutocorrelation s T τ : ℝ)| ≤
      (T : ℝ) + (classicalAutocorrelation s T τ : ℝ) := by
    exact_mod_cast h
  linarith

/-- **Universal arithmetic-vs-classical correlation inequality (rational form)**: for every
$T$-periodic binary sequence `s` (`1 ≤ T`) and every shift `τ : ℕ`,
`|(arithmeticAutocorrelation s T τ : ℚ)| ≤ ((T : ℚ) + classicalAutocorrelation s T τ) / 2`. -/
theorem abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation_rat
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (τ : ℕ) :
    |(arithmeticAutocorrelation s T τ : ℚ)| ≤
      ((T : ℚ) + classicalAutocorrelation s T τ) / 2 := by
  have h := two_mul_abs_arithmeticAutocorrelation_le_add_classicalAutocorrelation hT hs τ
  have hQ : 2 * |(arithmeticAutocorrelation s T τ : ℚ)| ≤
      (T : ℚ) + (classicalAutocorrelation s T τ : ℚ) := by
    exact_mod_cast h
  linarith

end WeightTransfer

end PaperLib.InformationTheory
