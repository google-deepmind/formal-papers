module

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.InformationTheory.Coding.Additive.Equivalence

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Generalized Hamming Weights and Double Transitivity of Reed–Muller Codes

This module proves Victor K. Wei's theorem (IEEE Trans. Inform. Theory 37(5):1412–1418, 1991) on
the generalized Hamming weights of binary Reed–Muller codes
$\mathcal{R}_2(d, n) = \mathrm{TauCeti.reedMullerCode}\ (\mathrm{ZMod}\ 2)\ (d : \mathbb{Z})\ n$,
together with the exact binary dimension formula
$\dim_{\mathbb{F}_2} \mathcal{R}_2(d, n) = \sum_{k = 0}^d \binom{n}{k}$ and double transitivity of
the permutation automorphism group of generalized $q$-ary Reed–Muller codes $\mathcal{R}_q(r, n)$
over an arbitrary finite field $F$ (MacWilliams–Sloane, *The Theory of Error-Correcting Codes*,
1977, Chapter 13).

## Main declarations

* `ReedMuller.finrank_reedMullerCode_zmod_two`: exact dimension
  $\sum_{k = 0}^d \binom{n}{k}$ of binary Reed–Muller codes $\mathcal{R}_2(d, n)$.
* `ReedMuller.weiMaxDim`, `ReedMuller.weiMaxDim_zero_left`, `ReedMuller.weiMaxDim_zero_right`,
  `ReedMuller.weiMaxDim_succ`, `ReedMuller.weiMaxDim_succ_of_le`,
  `ReedMuller.weiMaxDim_succ_of_ge`, `ReedMuller.weiMaxDim_of_neg`, `ReedMuller.weiMaxDim_mono_s`,
  `ReedMuller.weiMaxDim_mono_d`, `ReedMuller.weiMaxDim_eq_of_ge`, `ReedMuller.weiMaxDim_le_self`,
  `ReedMuller.weiMaxDim_two_pow`, `ReedMuller.weiMaxDim_two_pow_sub`,
  `ReedMuller.weiMaxDim_two_pow_sub_one`, `ReedMuller.weiMaxDim_add_complement`,
  `ReedMuller.weiMaxDim_complement_duality`, `ReedMuller.weiMaxDim_plotkin_le`,
  `ReedMuller.weiMaxDim_superadd`: Wei's recursive dimension-support upper bound, complement
  duality, Plotkin inequality, and superadditivity.
* `ReedMuller.finrank_le_weiMaxDim_ncard_subcodeSupport`: Wei's dimension-support bound
  $\dim_{\mathbb{F}_2} S \le W(n, d, |\mathrm{Supp}(S)|)$ for every subcode
  $S \le \mathcal{R}_2(d, n)$.
* `ReedMuller.reedMullerPrefixSubcode`, `ReedMuller.reedMullerPrefixSubcode_def`,
  `ReedMuller.reedMullerPrefixSubcode_le_reedMullerCode`,
  `ReedMuller.mem_reedMullerPrefixSubcode_iff_exists_mvPolynomial`,
  `ReedMuller.finrank_reedMullerPrefixSubcode`,
  `ReedMuller.subcodeSupport_reedMullerPrefixSubcode`,
  `ReedMuller.ncard_subcodeSupport_reedMullerPrefixSubcode`,
  `ReedMuller.generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode`,
  `ReedMuller.pow_le_generalizedHammingWeight_reedMullerCode_of_finrank_le`: canonical
  minimal-support prefix subcodes $S_t$ and Wei's optimality theorem
  $d_{\dim S_t}(\mathcal{R}_2(d, n)) = 2^{n - t}$.
* `ReedMuller.aglActVec_equiv_mem_permutationAut_reedMullerCode`,
  `ReedMuller.isMultiplyPretransitive_permutationAut_reedMullerCode`: realization of
  $\mathrm{AGL}(n, F)$ inside the permutation automorphism group of $\mathcal{R}_q(r, n)$ and its
  $2$-transitivity on $F^n$.
* `ReedMuller.exists_reedMuller_ghw_witness`: concrete non-degenerate witness on
  $\mathcal{R}_2(2, 4)$ ($n = 4, d = 2, t = 1$).

## References

* Henry D. Pfister, Oscar Sprumont, Gilles Zémor, *From Bit to Block: Decoding on Erasure
  Channels*, arXiv:2501.05748 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

namespace ReedMuller

/-! ### 1. Binary Reed–Muller dimension formula -/

section BinaryDimension

private lemma card_powerset_filter_le {α : Type*} (T : Finset α) (m : ℕ) :
    #(T.powerset.filter fun A ↦ #A ≤ m) = ∑ k ∈ Finset.range (m + 1), (#T).choose k := by
  classical
  have hbi : T.powerset.filter (fun A ↦ #A ≤ m) =
      (Finset.range (m + 1)).biUnion fun k ↦ T.powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hAT, hcard⟩ ↦ ⟨#A, by omega, hAT, rfl⟩,
      fun ⟨k, hk, hAT, hcard⟩ ↦ ⟨hAT, by omega⟩⟩
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.card_powersetCard k T
  · intro k₁ _ k₂ _ hne
    change Disjoint (T.powersetCard k₁) (T.powersetCard k₂)
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    exact hne ((Finset.mem_powersetCard.mp hA₁).2.symm.trans (Finset.mem_powersetCard.mp hA₂).2)

/-- Exact dimension formula for binary Reed–Muller codes: for all `n d : ℕ`,
`Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) = ∑ k ∈ Finset.range (d + 1),
n.choose k`. -/
theorem finrank_reedMullerCode_zmod_two (n d : ℕ) :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) =
      ∑ k ∈ Finset.range (d + 1), n.choose k := by
  rw [TauCeti.finrank_reedMullerCode, ZMod.card]
  have hcard :
      #((TauCeti.reducedExponents 2 n).filter fun i ↦ (∑ j, i j : ℤ) ≤ d) =
        #((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ #S ≤ d) := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j : Fin n ↦ i j = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun S hS ↦ ?_)
    · rcases Finset.mem_filter.mp hi with ⟨hred, hsum⟩
      have hlt := TauCeti.mem_reducedExponents_iff.mp hred
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hsum_eq : ∑ j : Fin n, i j = #(Finset.univ.filter fun j : Fin n ↦ i j = 1) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := hlt j
        by_cases h1 : i j = 1
        · simp [h1]
        · simp [h1]; omega
      rw [← Nat.cast_sum] at hsum
      omega
    · have hlt₁ := TauCeti.mem_reducedExponents_iff.mp (Finset.mem_filter.mp hi₁).1
      have hlt₂ := TauCeti.mem_reducedExponents_iff.mp (Finset.mem_filter.mp hi₂).1
      ext j
      have hj : j ∈ Finset.univ.filter (fun k : Fin n ↦ i₁ k = 1) ↔
          j ∈ Finset.univ.filter (fun k : Fin n ↦ i₂ k = 1) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have h1 := hlt₁ j
      have h2 := hlt₂ j
      omega
    · rcases Finset.mem_filter.mp hS with ⟨_, hScard⟩
      refine ⟨fun j ↦ if j ∈ S then 1 else 0, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · refine TauCeti.mem_reducedExponents_iff.mpr fun j ↦ ?_
        split_ifs <;> omega
      · rw [← Nat.cast_sum]
        have hsum_eq : (∑ j : Fin n, if j ∈ S then (1 : ℕ) else 0) = #S := by
          simp
        rw [hsum_eq]
        exact Int.ofNat_le.mpr hScard
      · ext j
        simp
  rw [hcard, card_powerset_filter_le, Finset.card_univ, Fintype.card_fin]

end BinaryDimension

/-! ### 2. Wei's combinatorial bound `weiMaxDim`, duality, and Plotkin recursion -/

section WeiBound

/-- Wei's recursive upper bound $W(n, d, s)$ on the dimension of any subcode of the binary
Reed–Muller code $\mathcal{R}_2(d, n)$ whose coordinate support has cardinality at most $s$. -/
def weiMaxDim : ℕ → ℤ → ℕ → ℕ
  | 0, d, s => if 0 ≤ d ∧ 1 ≤ s then 1 else 0
  | n + 1, d, s =>
    if s ≤ 2 ^ n then weiMaxDim n (d - 1) s
    else weiMaxDim n (d - 1) (2 ^ n) + weiMaxDim n d (min (s - 2 ^ n) (2 ^ n))

/-- Base-case formula for `ReedMuller.weiMaxDim` at $n = 0$. -/
@[simp]
theorem weiMaxDim_zero_left (d : ℤ) (s : ℕ) :
    weiMaxDim 0 d s = if 0 ≤ d ∧ 1 ≤ s then 1 else 0 :=
  (rfl)

/-- Recursive step equation for `ReedMuller.weiMaxDim` at $n + 1$. -/
theorem weiMaxDim_succ (n : ℕ) (d : ℤ) (s : ℕ) :
    weiMaxDim (n + 1) d s =
      if s ≤ 2 ^ n then weiMaxDim n (d - 1) s
      else weiMaxDim n (d - 1) (2 ^ n) + weiMaxDim n d (min (s - 2 ^ n) (2 ^ n)) :=
  (rfl)

/-- For support bound $s = 0$, `weiMaxDim n d 0 = 0`. -/
@[simp]
theorem weiMaxDim_zero_right (n : ℕ) (d : ℤ) : weiMaxDim n d 0 = 0 := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [weiMaxDim_succ, ite_eq_left (Nat.zero_le _)]
    exact ih (d - 1)

/-- Recursive step of `weiMaxDim` in the lower half $s \le 2^n$. -/
theorem weiMaxDim_succ_of_le (n : ℕ) (d : ℤ) {s : ℕ} (hs : s ≤ 2 ^ n) :
    weiMaxDim (n + 1) d s = weiMaxDim n (d - 1) s := by
  rw [weiMaxDim_succ, ite_eq_left hs]

/-- Recursive step of `weiMaxDim` in the upper half $2^n \le s$. -/
theorem weiMaxDim_succ_of_ge (n : ℕ) (d : ℤ) {s : ℕ} (hs : 2 ^ n ≤ s) :
    weiMaxDim (n + 1) d s =
      weiMaxDim n (d - 1) (2 ^ n) + weiMaxDim n d (min (s - 2 ^ n) (2 ^ n)) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · rw [weiMaxDim_succ_of_le n d le_rfl, Nat.sub_self, Nat.zero_min, weiMaxDim_zero_right, add_zero]
  · rw [weiMaxDim_succ, ite_eq_right (Nat.not_le.mpr hlt)]

/-- When `d < 0`, `weiMaxDim n d s = 0`. -/
theorem weiMaxDim_of_neg (n : ℕ) {d : ℤ} (hd : d < 0) (s : ℕ) : weiMaxDim n d s = 0 := by
  induction n generalizing d s with
  | zero =>
    rw [weiMaxDim_zero_left]
    exact ite_eq_right fun h ↦ by omega
  | succ n ih =>
    rw [weiMaxDim_succ]
    split_ifs
    · exact ih (by omega) s
    · rw [ih (by omega) (2 ^ n), ih hd (min (s - 2 ^ n) (2 ^ n))]

/-- `weiMaxDim n d s` saturates at $s = 2^n$: for $2^n \le s$, `weiMaxDim n d s = weiMaxDim n d
(2 ^ n)`. -/
theorem weiMaxDim_eq_of_ge (n : ℕ) (d : ℤ) {s : ℕ} (hs : 2 ^ n ≤ s) :
    weiMaxDim n d s = weiMaxDim n d (2 ^ n) := by
  induction n generalizing d s with
  | zero =>
    have h1 : 1 ≤ s := by simpa using hs
    simp [h1]
  | succ n _ =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    have hge_pow : 2 ^ n ≤ 2 ^ (n + 1) := hpow ▸ Nat.le_add_right (2 ^ n) (2 ^ n)
    have hge : 2 ^ n ≤ s := hge_pow.trans hs
    rw [weiMaxDim_succ_of_ge n d hge, weiMaxDim_succ_of_ge n d hge_pow]
    have hmin₁ : min (s - 2 ^ n) (2 ^ n) = 2 ^ n := Nat.min_eq_right (by omega)
    have hmin₂ : min (2 ^ (n + 1) - 2 ^ n) (2 ^ n) = 2 ^ n := by
      rw [hpow, Nat.add_sub_cancel, min_self]
    rw [hmin₁, hmin₂]

/-- `weiMaxDim n d s` is monotone in the support bound `s`. -/
theorem weiMaxDim_mono_s (n : ℕ) (d : ℤ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    weiMaxDim n d s₁ ≤ weiMaxDim n d s₂ := by
  induction n generalizing d s₁ s₂ with
  | zero =>
    simp only [weiMaxDim_zero_left]
    split_ifs <;> omega
  | succ n ih =>
    by_cases h2 : s₂ ≤ 2 ^ n
    · rw [weiMaxDim_succ_of_le n d (hs.trans h2), weiMaxDim_succ_of_le n d h2]
      exact ih (d - 1) hs
    · have h2ge : 2 ^ n ≤ s₂ := by omega
      rw [weiMaxDim_succ_of_ge n d h2ge]
      by_cases h1 : s₁ ≤ 2 ^ n
      · rw [weiMaxDim_succ_of_le n d h1]
        exact (ih (d - 1) h1).trans (Nat.le_add_right _ _)
      · rw [weiMaxDim_succ_of_ge n d (by omega)]
        exact Nat.add_le_add_left (ih d (min_le_min_right _ (Nat.sub_le_sub_right hs _))) _

/-- `weiMaxDim n d s` is monotone in the degree order `d`. -/
theorem weiMaxDim_mono_d (n : ℕ) {d₁ d₂ : ℤ} (hd : d₁ ≤ d₂) (s : ℕ) :
    weiMaxDim n d₁ s ≤ weiMaxDim n d₂ s := by
  induction n generalizing d₁ d₂ s with
  | zero =>
    simp only [weiMaxDim_zero_left]
    split_ifs <;> omega
  | succ n ih =>
    rw [weiMaxDim_succ, weiMaxDim_succ]
    split_ifs
    · exact ih (by omega) s
    · exact Nat.add_le_add (ih (by omega) (2 ^ n)) (ih hd _)

/-- `weiMaxDim n d s` never exceeds the support bound `s`. -/
theorem weiMaxDim_le_self (n : ℕ) (d : ℤ) (s : ℕ) : weiMaxDim n d s ≤ s := by
  induction n generalizing d s with
  | zero =>
    simp only [weiMaxDim_zero_left]
    split_ifs <;> omega
  | succ n ih =>
    rw [weiMaxDim_succ]
    split_ifs with h
    · exact ih (d - 1) s
    · have h1 := ih (d - 1) (2 ^ n)
      have h2 := ih d (min (s - 2 ^ n) (2 ^ n))
      have hmin : min (s - 2 ^ n) (2 ^ n) ≤ s - 2 ^ n := Nat.min_le_left _ _
      omega

/-- At full support $s = 2^n$, `weiMaxDim n (d : ℤ) (2 ^ n)` equals the Reed–Muller dimension
$\sum_{k = 0}^d \binom{n}{k}$. -/
theorem weiMaxDim_two_pow (n d : ℕ) :
    weiMaxDim n (d : ℤ) (2 ^ n) = ∑ k ∈ Finset.range (d + 1), n.choose k := by
  induction n generalizing d with
  | zero =>
    rw [pow_zero, weiMaxDim_zero_left, ite_eq_left ⟨Int.natCast_nonneg d, le_rfl⟩,
      Finset.sum_range_succ']
    simp
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    have hge : 2 ^ n ≤ 2 ^ (n + 1) := hpow ▸ Nat.le_add_right (2 ^ n) (2 ^ n)
    rw [weiMaxDim_succ_of_ge n (d : ℤ) hge, hpow, Nat.add_sub_cancel, min_self]
    cases d with
    | zero =>
      rw [Nat.cast_zero, zero_sub, weiMaxDim_of_neg n (by omega), zero_add]
      simpa using ih 0
    | succ d =>
      have hsub : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
      rw [hsub, ih d, ih (d + 1)]
      rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k) (d + 1)]
      rw [Finset.sum_range_succ' (fun k ↦ n.choose k) (d + 1)]
      simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Nat.succ_eq_add_one,
        Finset.sum_add_distrib]
      omega

private lemma weiMaxDim_two_pow_eq_sub_one_add_one (m k : ℕ) :
    weiMaxDim m (k : ℤ) (2 ^ m) = weiMaxDim m (k : ℤ) (2 ^ m - 1) + 1 := by
  induction m generalizing k with
  | zero =>
    simp [weiMaxDim_zero_left]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [weiMaxDim_succ_of_ge m (k : ℤ) (by omega), hpow, Nat.add_sub_cancel, min_self]
    rw [weiMaxDim_succ_of_ge m (k : ℤ) (by omega)]
    have hsub : 2 ^ m + 2 ^ m - 1 - 2 ^ m = 2 ^ m - 1 := by omega
    rw [hsub, Nat.min_eq_left (Nat.sub_le _ _), ih k]
    omega

private lemma weiMaxDim_peel_le (n : ℕ) (d : ℤ) (t s : ℕ) (ht : t ≤ n) (hs : s ≤ 2 ^ (n - t)) :
    weiMaxDim n d s = weiMaxDim (n - t) (d - (t : ℤ)) s := by
  induction t generalizing n d with
  | zero => simp
  | succ t ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsub : m + 1 - (t + 1) = m - t := by omega
    rw [hsub] at hs ⊢
    have hs_le : s ≤ 2 ^ m := hs.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le m t))
    rw [weiMaxDim_succ_of_le m d hs_le, ih m (d - 1) (by omega) hs]
    congr 1
    omega

/-- At dyadic support size $s = 2^{n - t}$ with $t \le d$, `weiMaxDim n (d : ℤ) (2 ^ (n - t))`
equals $\sum_{k = 0}^{d - t} \binom{n - t}{k}$. -/
theorem weiMaxDim_two_pow_sub {n d t : ℕ} (htd : t ≤ d) :
    weiMaxDim n (d : ℤ) (2 ^ (n - t)) = ∑ k ∈ Finset.range (d - t + 1), (n - t).choose k := by
  by_cases htn : t ≤ n
  · rw [weiMaxDim_peel_le n (d : ℤ) t (2 ^ (n - t)) htn le_rfl]
    have hcast : (d : ℤ) - (t : ℤ) = ((d - t : ℕ) : ℤ) := by omega
    rw [hcast, weiMaxDim_two_pow]
  · have hnt0 : n - t = 0 := by omega
    rw [hnt0, pow_zero]
    rw [weiMaxDim_peel_le n (d : ℤ) n 1 le_rfl (by simp)]
    have hsub : n - n = 0 := Nat.sub_self n
    rw [hsub, weiMaxDim_zero_left, ite_eq_left ⟨by omega, le_rfl⟩, Finset.sum_range_succ']
    simp

/-- At support size $s = 2^{n - t} - 1$ with $t \le d$, `weiMaxDim n (d : ℤ) (2 ^ (n - t) - 1)`
drops by exactly $1$ below `weiMaxDim n (d : ℤ) (2 ^ (n - t))`. -/
theorem weiMaxDim_two_pow_sub_one {n d t : ℕ} (htd : t ≤ d) :
    weiMaxDim n (d : ℤ) (2 ^ (n - t) - 1) =
      (∑ k ∈ Finset.range (d - t + 1), (n - t).choose k) - 1 := by
  by_cases htn : t ≤ n
  · rw [weiMaxDim_peel_le n (d : ℤ) t (2 ^ (n - t) - 1) htn (Nat.sub_le _ 1)]
    have hcast : (d : ℤ) - (t : ℤ) = ((d - t : ℕ) : ℤ) := by omega
    rw [hcast]
    have hstep := weiMaxDim_two_pow_eq_sub_one_add_one (n - t) (d - t)
    rw [weiMaxDim_two_pow] at hstep
    omega
  · have hnt0 : n - t = 0 := by omega
    rw [hnt0, pow_zero, Nat.sub_self, weiMaxDim_zero_right, Finset.sum_range_succ']
    simp

/-- Additive complement duality for `weiMaxDim`: for all $n \in \mathbb{N}$, $d \in \mathbb{Z}$,
and $s \le 2^n$,
$W(n, d, 2^n) + W(n, n - d - 1, 2^n - s) = W(n, d, s) + (2^n - s)$. -/
theorem weiMaxDim_add_complement (n : ℕ) (d : ℤ) {s : ℕ} (hs : s ≤ 2 ^ n) :
    weiMaxDim n d (2 ^ n) + weiMaxDim n ((n : ℤ) - d - 1) (2 ^ n - s) =
      weiMaxDim n d s + (2 ^ n - s) := by
  induction n generalizing d s with
  | zero =>
    rw [pow_zero] at hs ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
    · simp only [weiMaxDim_zero_left, Nat.sub_zero, Nat.cast_zero, zero_sub]
      split_ifs <;> omega
    · simp only [weiMaxDim_zero_left, Nat.sub_self, Nat.cast_zero, zero_sub]
      split_ifs <;> omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    have hfull : weiMaxDim (n + 1) d (2 ^ (n + 1)) =
        weiMaxDim n (d - 1) (2 ^ n) + weiMaxDim n d (2 ^ n) := by
      rw [weiMaxDim_succ_of_ge n d (by omega), hpow, Nat.add_sub_cancel, min_self]
    have hdual_d : ((n + 1 : ℕ) : ℤ) - d - 1 = (n : ℤ) - d := by omega
    rw [hfull, hdual_d]
    by_cases hle : s ≤ 2 ^ n
    · rw [weiMaxDim_succ_of_le n d hle]
      rw [weiMaxDim_succ_of_ge n ((n : ℤ) - d) (by omega)]
      have hmin : min (2 ^ (n + 1) - s - 2 ^ n) (2 ^ n) = 2 ^ n - s := by
        have h1 : 2 ^ (n + 1) - s - 2 ^ n = 2 ^ n - s := by omega
        rw [h1]
        exact Nat.min_eq_left (Nat.sub_le _ _)
      rw [hmin]
      have h0 := ih d (s := 0) (Nat.zero_le _)
      simp only [weiMaxDim_zero_right, Nat.sub_zero, zero_add] at h0
      have h1 := ih (d - 1) hle
      have harg : (n : ℤ) - (d - 1) - 1 = (n : ℤ) - d := by omega
      rw [harg] at h1
      omega
    · have hge : 2 ^ n ≤ s := by omega
      have hs' : s - 2 ^ n ≤ 2 ^ n := by omega
      rw [weiMaxDim_succ_of_ge n d hge]
      rw [weiMaxDim_succ_of_le n ((n : ℤ) - d) (by omega)]
      have hmin : min (s - 2 ^ n) (2 ^ n) = s - 2 ^ n := Nat.min_eq_left hs'
      have hrem : 2 ^ (n + 1) - s = 2 ^ n - (s - 2 ^ n) := by omega
      rw [hmin, hrem]
      have h1 := ih d hs'
      omega

/-- **Complement duality for `weiMaxDim`**: for all $n \in \mathbb{N}$, $d \in \mathbb{Z}$, and
$s \le 2^n$,
$W(n, d, 2^n) - W(n, d, s) = (2^n - s) - W(n, n - d - 1, 2^n - s)$. -/
theorem weiMaxDim_complement_duality (n : ℕ) (d : ℤ) {s : ℕ} (hs : s ≤ 2 ^ n) :
    weiMaxDim n d (2 ^ n) - weiMaxDim n d s =
      (2 ^ n - s) - weiMaxDim n ((n : ℤ) - d - 1) (2 ^ n - s) := by
  have hadd := weiMaxDim_add_complement n d hs
  have hle₁ := weiMaxDim_mono_s n d hs
  have hle₂ := weiMaxDim_le_self n ((n : ℤ) - d - 1) (2 ^ n - s)
  omega

private lemma weiMaxDim_plotkin_and_superadd (n : ℕ) :
    (∀ (d : ℤ) {u v : ℕ}, v ≤ u → u ≤ 2 ^ n →
      weiMaxDim n (d - 1) u + weiMaxDim n d v ≤ weiMaxDim (n + 1) d (u + v)) ∧
    (∀ (d : ℤ) {a b : ℕ}, a + b ≤ 2 ^ n →
      weiMaxDim n d a + weiMaxDim n d b ≤ weiMaxDim n d (a + b)) := by
  induction n with
  | zero =>
    constructor
    · intro d u v hvu hu
      rw [pow_zero] at hu
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with rfl | rfl
      · have hv0 : v = 0 := by omega
        subst hv0; simp
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvu with rfl | rfl
        · rw [weiMaxDim_zero_right, add_zero, weiMaxDim_succ_of_le 0 d (by norm_num)]
        · rw [weiMaxDim_succ_of_ge 0 d (by norm_num)]
          simp
    · intro d a b hab
      rw [pow_zero] at hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have hb : b = 0 := by omega
        subst hb; simp
  | succ n ih =>
    rcases ih with ⟨hplot, hsup⟩
    have hsup_succ : ∀ (d : ℤ) {a b : ℕ}, a + b ≤ 2 ^ (n + 1) →
        weiMaxDim (n + 1) d a + weiMaxDim (n + 1) d b ≤ weiMaxDim (n + 1) d (a + b) := by
      have hsup_ordered : ∀ (d : ℤ) {a b : ℕ}, b ≤ a → a + b ≤ 2 ^ (n + 1) →
          weiMaxDim (n + 1) d a + weiMaxDim (n + 1) d b ≤ weiMaxDim (n + 1) d (a + b) := by
        intro d a b hba hab
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
        by_cases hsum_le : a + b ≤ 2 ^ n
        · rw [weiMaxDim_succ_of_le n d (by omega), weiMaxDim_succ_of_le n d (by omega),
            weiMaxDim_succ_of_le n d hsum_le]
          exact hsup (d - 1) hsum_le
        · by_cases ha_le : a ≤ 2 ^ n
          · rw [weiMaxDim_succ_of_le n d ha_le, weiMaxDim_succ_of_le n d (hba.trans ha_le)]
            have hmono := weiMaxDim_mono_d n (by omega : d - 1 ≤ d) b
            exact (Nat.add_le_add_left hmono _).trans (hplot d hba ha_le)
          · have ha_ge : 2 ^ n ≤ a := by omega
            have hb_le : b ≤ 2 ^ n := by omega
            rw [weiMaxDim_succ_of_ge n d ha_ge, weiMaxDim_succ_of_le n d hb_le,
              weiMaxDim_succ_of_ge n d (by omega)]
            have hmin₁ : min (a - 2 ^ n) (2 ^ n) = a - 2 ^ n := Nat.min_eq_left (by omega)
            have hmin₂ : min (a + b - 2 ^ n) (2 ^ n) = (a - 2 ^ n) + b := by
              have h1 : a + b - 2 ^ n = (a - 2 ^ n) + b := by omega
              rw [h1]
              exact Nat.min_eq_left (by omega)
            rw [hmin₁, hmin₂]
            have hmono := weiMaxDim_mono_d n (by omega : d - 1 ≤ d) b
            have hadd := hsup d (a := a - 2 ^ n) (b := b) (by omega)
            omega
      intro d a b hab
      rcases le_total b a with hba | hab'
      · exact hsup_ordered d hba hab
      · rw [add_comm (weiMaxDim (n + 1) d a), add_comm a b]
        exact hsup_ordered d hab' (by omega)
    refine ⟨?_, hsup_succ⟩
    intro d u v hvu hu
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    by_cases hu_le : u ≤ 2 ^ n
    · rw [weiMaxDim_succ_of_le n (d - 1) hu_le, weiMaxDim_succ_of_le n d (hvu.trans hu_le),
        weiMaxDim_succ_of_le (n + 1) d (by omega)]
      exact hplot (d - 1) hvu hu_le
    · by_cases hv_ge : 2 ^ n ≤ v
      · have hu_ge : 2 ^ n ≤ u := hv_ge.trans hvu
        rw [weiMaxDim_succ_of_ge n (d - 1) hu_ge, weiMaxDim_succ_of_ge n d hv_ge,
          weiMaxDim_succ_of_ge (n + 1) d (by omega)]
        have hmin_u : min (u - 2 ^ n) (2 ^ n) = u - 2 ^ n := Nat.min_eq_left (by omega)
        have hmin_v : min (v - 2 ^ n) (2 ^ n) = v - 2 ^ n := Nat.min_eq_left (by omega)
        have hmin_uv : min (u + v - 2 ^ (n + 1)) (2 ^ (n + 1)) = (u - 2 ^ n) + (v - 2 ^ n) := by
          have h1 : u + v - 2 ^ (n + 1) = (u - 2 ^ n) + (v - 2 ^ n) := by omega
          rw [h1]
          exact Nat.min_eq_left (by omega)
        have hfull : weiMaxDim (n + 1) (d - 1) (2 ^ (n + 1)) =
            weiMaxDim n (d - 1 - 1) (2 ^ n) + weiMaxDim n (d - 1) (2 ^ n) := by
          rw [weiMaxDim_succ_of_ge n (d - 1) (by omega), hpow, Nat.add_sub_cancel, min_self]
        rw [hmin_u, hmin_v, hmin_uv, hfull]
        have hstep := hplot d (u := u - 2 ^ n) (v := v - 2 ^ n) (by omega) (by omega)
        omega
      · have hu_ge : 2 ^ n ≤ u := by omega
        have hv_le : v ≤ 2 ^ n := by omega
        rw [weiMaxDim_succ_of_ge n (d - 1) hu_ge, weiMaxDim_succ_of_le n d hv_le]
        have hmin_u : min (u - 2 ^ n) (2 ^ n) = u - 2 ^ n := Nat.min_eq_left (by omega)
        rw [hmin_u]
        by_cases hmid : (u - 2 ^ n) + v ≤ 2 ^ n
        · rw [weiMaxDim_succ_of_le (n + 1) d (by omega),
            weiMaxDim_succ_of_ge n (d - 1) (by omega)]
          have hmin_sum : min (u + v - 2 ^ n) (2 ^ n) = (u - 2 ^ n) + v := by
            have h1 : u + v - 2 ^ n = (u - 2 ^ n) + v := by omega
            rw [h1]
            exact Nat.min_eq_left hmid
          rw [hmin_sum]
          have hstep := hsup (d - 1) hmid
          omega
        · rw [weiMaxDim_succ_of_ge (n + 1) d (by omega)]
          have hrem : u + v - 2 ^ (n + 1) ≤ 2 ^ n := by omega
          have hmin_uv : min (u + v - 2 ^ (n + 1)) (2 ^ (n + 1)) = u + v - 2 ^ (n + 1) :=
            Nat.min_eq_left (by omega)
          have hfull : weiMaxDim (n + 1) (d - 1) (2 ^ (n + 1)) =
              weiMaxDim n (d - 1 - 1) (2 ^ n) + weiMaxDim n (d - 1) (2 ^ n) := by
            rw [weiMaxDim_succ_of_ge n (d - 1) (by omega), hpow, Nat.add_sub_cancel, min_self]
          rw [hmin_uv, hfull, weiMaxDim_succ_of_le n d hrem]
          have h1 := weiMaxDim_add_complement n (d - 1) (s := u - 2 ^ n) (by omega)
          have h2 := weiMaxDim_add_complement n (d - 1) (s := v) hv_le
          have h3 := weiMaxDim_add_complement n (d - 1) (s := u + v - 2 ^ (n + 1)) hrem
          have hcomp_sum : 2 ^ n - (u + v - 2 ^ (n + 1)) =
              (2 ^ n - (u - 2 ^ n)) + (2 ^ n - v) := by omega
          rw [hcomp_sum] at h3
          have hsup_comp := hsup ((n : ℤ) - (d - 1) - 1)
            (a := 2 ^ n - (u - 2 ^ n)) (b := 2 ^ n - v) (by omega)
          omega

/-- **Plotkin inequality for `weiMaxDim`**: for $v \le u \le 2^n$,
$W(n, d - 1, u) + W(n, d, v) \le W(n + 1, d, u + v)$. -/
theorem weiMaxDim_plotkin_le (n : ℕ) (d : ℤ) {u v : ℕ} (hvu : v ≤ u) (hu : u ≤ 2 ^ n) :
    weiMaxDim n (d - 1) u + weiMaxDim n d v ≤ weiMaxDim (n + 1) d (u + v) :=
  (weiMaxDim_plotkin_and_superadd n).1 d hvu hu

/-- **Superadditivity of `weiMaxDim`**: for $a + b \le 2^n$,
$W(n, d, a) + W(n, d, b) \le W(n, d, a + b)$. -/
theorem weiMaxDim_superadd (n : ℕ) (d : ℤ) {a b : ℕ} (hab : a + b ≤ 2 ^ n) :
    weiMaxDim n d a + weiMaxDim n d b ≤ weiMaxDim n d (a + b) :=
  (weiMaxDim_plotkin_and_superadd n).2 d hab

end WeiBound

/-! ### 3. Wei's dimension-support bound and prefix-subcode optimality -/

section WeiTheorem

private def rmSplit₀LinearMap (n : ℕ) :
    ((Fin (n + 1) → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) where
  toFun := TauCeti.rmSplit₀
  map_add' := TauCeti.rmSplit₀_add
  map_smul' c f := by ext x; rfl

private def rmSplit₁LinearMap (n : ℕ) :
    ((Fin (n + 1) → ZMod 2) → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) where
  toFun := TauCeti.rmSplit₁
  map_add' := TauCeti.rmSplit₁_add
  map_smul' c f := by ext x; rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin_cons_injective {n : ℕ} (b : ZMod 2) :
    Function.Injective (fun y : Fin n → ZMod 2 ↦ (Fin.cons b y : Fin (n + 1) → ZMod 2)) := by
  intro y₁ y₂ h
  ext j
  simpa using congrFun h j.succ

/-- **Wei's dimension-support bound** for binary Reed–Muller codes: every linear subcode
$S \le \mathcal{R}_2(d, n)$ satisfies
$\dim_{\mathbb{F}_2} S \le W(n, d, |\mathrm{Supp}(S)|)$. -/
theorem finrank_le_weiMaxDim_ncard_subcodeSupport (n : ℕ) (d : ℤ)
    (S : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2))
    (hS : S ≤ TauCeti.reedMullerCode (ZMod 2) d n) :
    Module.finrank (ZMod 2) S ≤ weiMaxDim n d (TauCeti.subcodeSupport S).ncard := by
  induction n generalizing d with
  | zero =>
    by_cases hd : d < 0
    · rw [TauCeti.reedMullerCode_of_neg (ZMod 2) hd 0, le_bot_iff] at hS
      subst hS
      simp
    · by_cases hbot : S = ⊥
      · subst hbot; simp
      · have hdim_le : Module.finrank (ZMod 2) S ≤ 1 := by
          simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le S
        have hne : (TauCeti.subcodeSupport S).Nonempty := by
          obtain ⟨f, hfS, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
          exact ⟨x, TauCeti.mem_subcodeSupport.mpr ⟨f, hfS, hx⟩⟩
        have hpos : 1 ≤ (TauCeti.subcodeSupport S).ncard :=
          (Set.ncard_pos (s := TauCeti.subcodeSupport S)).mpr hne
        rw [weiMaxDim_zero_left, ite_eq_left ⟨by omega, hpos⟩]
        exact hdim_le
  | succ n ih =>
    let A₀ : Set (Fin n → ZMod 2) := TauCeti.subcodeSupport (S.map (rmSplit₀LinearMap n))
    let A₁ : Set (Fin n → ZMod 2) := TauCeti.subcodeSupport (S.map (rmSplit₁LinearMap n))
    let f₀ : (Fin n → ZMod 2) → (Fin (n + 1) → ZMod 2) := fun y ↦ Fin.cons 0 y
    let f₁ : (Fin n → ZMod 2) → (Fin (n + 1) → ZMod 2) := fun y ↦ Fin.cons 1 y
    have hsupp_eq : TauCeti.subcodeSupport S = (f₀ '' A₀) ∪ (f₁ '' A₁) := by
      ext x
      simp only [TauCeti.mem_subcodeSupport, Set.mem_union, Set.mem_image, A₀, A₁, f₀, f₁]
      constructor
      · rintro ⟨f, hfS, hfx⟩
        have hx := Fin.cons_self_tail x
        rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
        · refine Or.inl ⟨Fin.tail x, ⟨TauCeti.rmSplit₀ f, ⟨f, hfS, rfl⟩, ?_⟩, ?_⟩
          · rw [TauCeti.rmSplit₀_apply]
            have hxeq : Fin.cons (0 : ZMod 2) (Fin.tail x) = x := by rw [← h0, hx]
            rwa [hxeq]
          · rw [← h0, hx]
        · refine Or.inr ⟨Fin.tail x, ⟨TauCeti.rmSplit₁ f, ⟨f, hfS, rfl⟩, ?_⟩, ?_⟩
          · rw [TauCeti.rmSplit₁_apply]
            have hxeq : Fin.cons (1 : ZMod 2) (Fin.tail x) = x := by rw [← h1, hx]
            rwa [hxeq]
          · rw [← h1, hx]
      · rintro (⟨y, ⟨_, ⟨f, hfS, rfl⟩, hfy⟩, rfl⟩ | ⟨y, ⟨_, ⟨f, hfS, rfl⟩, hfy⟩, rfl⟩)
        · exact ⟨f, hfS, hfy⟩
        · exact ⟨f, hfS, hfy⟩
    have hdisj : Disjoint (f₀ '' A₀) (f₁ '' A₁) := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, _, rfl⟩ ⟨z, _, h⟩
      have h0 : (0 : ZMod 2) = 1 := by simpa [f₀, f₁] using congrFun h 0
      exact zero_ne_one h0
    have hncard_split :
        (TauCeti.subcodeSupport S).ncard = (A₀ ∪ A₁).ncard + (A₀ ∩ A₁).ncard := by
      rw [hsupp_eq, Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective A₀ (fin_cons_injective 0),
        Set.ncard_image_of_injective A₁ (fin_cons_injective 1),
        ← Set.ncard_union_add_ncard_inter A₀ A₁]
    let Φ : S →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) :=
      (rmSplit₀LinearMap n + rmSplit₁LinearMap n).comp S.subtype
    let D : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) := LinearMap.range Φ
    have hD_le : D ≤ TauCeti.reedMullerCode (ZMod 2) (d - 1) n := by
      rintro _ ⟨f, rfl⟩
      exact ((TauCeti.mem_reedMullerCode_succ_iff d f.val).mp (hS f.property)).2
    have hD_supp : TauCeti.subcodeSupport D ⊆ A₀ ∪ A₁ := by
      intro y hy
      rcases TauCeti.mem_subcodeSupport.mp hy with ⟨_, ⟨f, rfl⟩, hfy⟩
      by_cases h0 : TauCeti.rmSplit₀ f.val y = 0
      · refine Or.inr (TauCeti.mem_subcodeSupport.mpr ⟨TauCeti.rmSplit₁ f.val, ⟨f.val, f.property,
          rfl⟩, ?_⟩)
        intro h1
        apply hfy
        change TauCeti.rmSplit₀ f.val y + TauCeti.rmSplit₁ f.val y = 0
        rw [h0, h1, add_zero]
      · exact Or.inl (TauCeti.mem_subcodeSupport.mpr ⟨TauCeti.rmSplit₀ f.val, ⟨f.val, f.property,
          rfl⟩, h0⟩)
    let ψ : S →ₗ[ZMod 2] ((Fin n → ZMod 2) → ZMod 2) := (rmSplit₀LinearMap n).comp S.subtype
    let K : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker Φ).map ψ
    have hK_le : K ≤ TauCeti.reedMullerCode (ZMod 2) d n := by
      rintro _ ⟨f, _, rfl⟩
      exact ((TauCeti.mem_reedMullerCode_succ_iff d f.val).mp (hS f.property)).1
    have hK_supp : TauCeti.subcodeSupport K ⊆ A₀ ∩ A₁ := by
      intro y hy
      rcases TauCeti.mem_subcodeSupport.mp hy with ⟨_, ⟨f, hfker, rfl⟩, hfy⟩
      have hsum : TauCeti.rmSplit₀ f.val y + TauCeti.rmSplit₁ f.val y = 0 :=
        congrFun (LinearMap.mem_ker.mp hfker) y
      refine ⟨TauCeti.mem_subcodeSupport.mpr ⟨TauCeti.rmSplit₀ f.val, ⟨f.val, f.property, rfl⟩,
          hfy⟩,
        TauCeti.mem_subcodeSupport.mpr ⟨TauCeti.rmSplit₁ f.val, ⟨f.val, f.property, rfl⟩, fun h1 ↦
            hfy ?_⟩⟩
      change TauCeti.rmSplit₀ f.val y = 0
      rw [h1, add_zero] at hsum
      exact hsum
    have hK_dim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
      have hinj : Function.Injective (ψ.domRestrict (LinearMap.ker Φ)) := by
        intro f₁ f₂ heq
        apply Subtype.ext
        apply Subtype.ext
        ext x
        have h0eq : TauCeti.rmSplit₀ f₁.val.val = TauCeti.rmSplit₀ f₂.val.val := heq
        have h1eq : TauCeti.rmSplit₁ f₁.val.val = TauCeti.rmSplit₁ f₂.val.val := by
          have hk₁ : TauCeti.rmSplit₀ f₁.val.val + TauCeti.rmSplit₁ f₁.val.val = 0 :=
            LinearMap.mem_ker.mp f₁.property
          have hk₂ : TauCeti.rmSplit₀ f₂.val.val + TauCeti.rmSplit₁ f₂.val.val = 0 :=
            LinearMap.mem_ker.mp f₂.property
          have hneg : TauCeti.rmSplit₁ f₁.val.val = -TauCeti.rmSplit₀ f₁.val.val :=
            eq_neg_of_add_eq_zero_right hk₁
          have hneg₂ : TauCeti.rmSplit₁ f₂.val.val = -TauCeti.rmSplit₀ f₂.val.val :=
            eq_neg_of_add_eq_zero_right hk₂
          rw [hneg, hneg₂, h0eq]
        have hx := Fin.cons_self_tail x
        rcases zmod_two_eq_zero_or_one (x 0) with h0 | h1
        · rw [← hx, h0]
          exact congrFun h0eq (Fin.tail x)
        · rw [← hx, h1]
          exact congrFun h1eq (Fin.tail x)
      have hrange : LinearMap.range (ψ.domRestrict (LinearMap.ker Φ)) = K := by
        ext g
        simp [K, Submodule.mem_map]
      rw [← hrange, LinearMap.finrank_range_of_inj hinj]
    have hD_bound : Module.finrank (ZMod 2) D ≤ weiMaxDim n (d - 1) (A₀ ∪ A₁).ncard :=
      (ih (d - 1) D hD_le).trans (weiMaxDim_mono_s n (d - 1) (Set.ncard_le_ncard hD_supp))
    have hK_bound : Module.finrank (ZMod 2) K ≤ weiMaxDim n d (A₀ ∩ A₁).ncard :=
      (ih d K hK_le).trans (weiMaxDim_mono_s n d (Set.ncard_le_ncard hK_supp))
    have hinter_le : (A₀ ∩ A₁).ncard ≤ (A₀ ∪ A₁).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_left.trans Set.subset_union_left)
    have hunion_le : (A₀ ∪ A₁).ncard ≤ 2 ^ n := by
      have hle := Set.ncard_le_ncard (Set.subset_univ (A₀ ∪ A₁))
      simpa [ZMod.card] using hle
    have hrn := Φ.finrank_range_add_finrank_ker
    rw [← hK_dim] at hrn
    calc
      Module.finrank (ZMod 2) S
        = Module.finrank (ZMod 2) D + Module.finrank (ZMod 2) K := hrn.symm
      _ ≤ weiMaxDim n (d - 1) (A₀ ∪ A₁).ncard + weiMaxDim n d (A₀ ∩ A₁).ncard :=
        Nat.add_le_add hD_bound hK_bound
      _ ≤ weiMaxDim (n + 1) d ((A₀ ∪ A₁).ncard + (A₀ ∩ A₁).ncard) :=
        weiMaxDim_plotkin_le n d hinter_le hunion_le
      _ = weiMaxDim (n + 1) d (TauCeti.subcodeSupport S).ncard := by rw [hncard_split]

/-- The canonical minimal-support prefix subcode $S_t \le \mathcal{R}_2(d, n)$, spanned by all
reduced binary monomials of total degree at most $d$ divisible by $\prod_{j < t} x_j$. -/
def reedMullerPrefixSubcode (n d t : ℕ) : TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2)
    ((TauCeti.monomialFun (ZMod 2)) ''
      {e : Fin n → ℕ |
        e ∈ TauCeti.reducedExponentsLE 2 (d : ℤ) n ∧ ∀ j : Fin n, j.val < t → e j = 1})

/-- Definitional formula for `ReedMuller.reedMullerPrefixSubcode`. -/
theorem reedMullerPrefixSubcode_def (n d t : ℕ) :
    reedMullerPrefixSubcode n d t =
      Submodule.span (ZMod 2)
        ((TauCeti.monomialFun (ZMod 2)) ''
          {e : Fin n → ℕ |
            e ∈ TauCeti.reducedExponentsLE 2 (d : ℤ) n ∧ ∀ j : Fin n, j.val < t → e j = 1}) :=
  (rfl)

/-- Every prefix subcode `reedMullerPrefixSubcode n d t` is a subcode of
`TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n`. -/
theorem reedMullerPrefixSubcode_le_reedMullerCode (n d t : ℕ) :
    reedMullerPrefixSubcode n d t ≤ TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n := by
  rw [reedMullerPrefixSubcode_def, TauCeti.reedMullerCode_def, ZMod.card]
  exact Submodule.span_mono (Set.image_mono fun _ he ↦ he.1)

private lemma card_prefix_finset (n t : ℕ) :
    #(Finset.univ.filter fun j : Fin n ↦ j.val < t) = min t n := by
  rw [← Finset.card_range (min t n)]
  refine Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_)
  · have hlt := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (lt_min hlt j.isLt)
  · have hk' := Finset.mem_range.mp hk
    exact ⟨⟨k, (lt_min_iff.mp hk').2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_min_iff.mp hk').1⟩, rfl⟩

private lemma zmod_two_pow_eq_ite (a : ZMod 2) (k : ℕ) :
    a ^ k = a ^ (if k = 0 then 0 else 1) := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl
  · by_cases hk : k = 0 <;> simp [hk]
  · simp

/-- Polynomial characterization of `reedMullerPrefixSubcode n d t` for `t ≤ d`: a binary word lies
in `reedMullerPrefixSubcode n d t` if and only if it is the evaluation of
$p \cdot \prod_{j < t} X_j$ for some polynomial $p$ of total degree at most $d - t$ that does not
involve the first $t$ variables. -/
theorem mem_reedMullerPrefixSubcode_iff_exists_mvPolynomial {n d t : ℕ} (htd : t ≤ d)
    {f : (Fin n → ZMod 2) → ZMod 2} :
    f ∈ reedMullerPrefixSubcode n d t ↔
      ∃ p : MvPolynomial (Fin n) (ZMod 2),
        p.totalDegree ≤ d - t ∧
        (∀ m ∈ p.support, ∀ j : Fin n, j.val < t → m j = 0) ∧
        f = TauCeti.evalFuncLinearMap (ZMod 2) n
          (p * ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), MvPolynomial.X j) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < t
  let P : MvPolynomial (Fin n) (ZMod 2) := ∏ j ∈ S, MvPolynomial.X j
  constructor
  · intro hf
    rw [reedMullerPrefixSubcode_def] at hf
    refine Submodule.span_induction ?_
      ⟨0, by simp, by simp, by simp⟩
      (fun _ _ _ _ ⟨p₁, hd₁, hs₁, he₁⟩ ⟨p₂, hd₂, hs₂, he₂⟩ ↦
        ⟨p₁ + p₂, (MvPolynomial.totalDegree_add _ _).trans (max_le hd₁ hd₂),
          fun m hm j hj ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
            (fun h ↦ hs₁ m h j hj) (fun h ↦ hs₂ m h j hj),
          by rw [add_mul, map_add, he₁, he₂]⟩)
      (fun c _ _ ⟨p, hdp, hsp, hep⟩ ↦
        ⟨c • p, (MvPolynomial.totalDegree_smul_le c p).trans hdp,
          fun m hm j hj ↦ hsp m (MvPolynomial.support_smul hm) j hj,
          by rw [smul_mul_assoc, map_smul, hep]⟩) hf
    rintro _ ⟨e, ⟨he_le, he_pref⟩, rfl⟩
    rcases TauCeti.mem_reducedExponentsLE_iff.mp he_le with ⟨_, he_sum⟩
    rw [← Nat.cast_sum] at he_sum
    have he_sum_nat : ∑ j : Fin n, e j ≤ d := Int.ofNat_le.mp he_sum
    let e' : Fin n → ℕ := fun j ↦ if j.val < t then 0 else e j
    let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm e'
    refine ⟨MvPolynomial.monomial m 1, ?_, ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_monomial_le m 1).trans ?_
      rw [Finsupp.sum_fintype m (fun _ ↦ id) (fun _ ↦ rfl)]
      have hm_eq : (∑ j : Fin n, m j) = ∑ j ∈ Sᶜ, e j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < t)]
        have hleft : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < t), m j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp [m, e', (Finset.mem_filter.mp hj).2]
        have hfilt : Finset.univ.filter (fun j : Fin n ↦ ¬j.val < t) = Sᶜ := by
          ext j; simp [S]
        rw [hleft, zero_add, hfilt]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hnj : ¬j.val < t := by simpa [S] using hj
        simp [m, e', hnj]
      simp only [id_eq]
      rw [hm_eq]
      by_cases htn : t ≤ n
      · have hsplit : ∑ j : Fin n, e j = #S + ∑ j ∈ Sᶜ, e j := by
          rw [← Finset.sum_add_sum_compl S e]
          congr 1
          calc
            ∑ j ∈ S, e j = ∑ _j ∈ S, 1 :=
              Finset.sum_congr rfl fun j hj ↦ he_pref j (Finset.mem_filter.mp hj).2
            _ = #S := by simp
        have hScard : #S = t := by rw [card_prefix_finset, min_eq_left htn]
        omega
      · have hSc_empty : Sᶜ = ∅ := by
          ext j; simp only [Finset.mem_compl, Finset.notMem_empty, iff_false, not_not, S,
            Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hSc_empty, Finset.sum_empty]
        exact Nat.zero_le _
    · intro m' hm' j hj
      have hmeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
      subst hmeq
      simp [m, e', hj]
    · ext x
      rw [TauCeti.monomialFun_apply, TauCeti.evalFuncLinearMap_apply, map_mul,
        MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_fintype m (fun j k ↦ x j ^ k) (fun _ ↦ pow_zero _)]
      simp only [MvPolynomial.eval_prod, MvPolynomial.eval_X]
      rw [← Finset.prod_mul_prod_compl S (fun j : Fin n ↦ x j ^ e j)]
      rw [← Finset.prod_mul_prod_compl S (fun j : Fin n ↦ x j ^ m j)]
      have h1 : (∏ j ∈ S, x j ^ m j) = 1 := Finset.prod_eq_one fun j hj ↦ by
        simp [m, e', (Finset.mem_filter.mp hj).2]
      have h2 : (∏ j ∈ Sᶜ, x j ^ m j) = ∏ j ∈ Sᶜ, x j ^ e j :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hnj : ¬j.val < t := by simpa [S] using hj
          simp [m, e', hnj]
      have h3 : (∏ j ∈ S, x j ^ e j) = ∏ j ∈ S, x j :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [he_pref j (Finset.mem_filter.mp hj).2, pow_one]
      rw [h1, one_mul, h2, h3, mul_comm]
  · rintro ⟨p, hp_deg, hp_supp, rfl⟩
    rw [p.as_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hmon : MvPolynomial.monomial m (p.coeff m) * P =
        p.coeff m • (MvPolynomial.monomial m 1 * P) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    refine Submodule.smul_mem _ _ ?_
    let e : Fin n → ℕ := fun j ↦ if j.val < t then 1 else if m j = 0 then 0 else 1
    have he_eq : TauCeti.evalFuncLinearMap (ZMod 2) n (MvPolynomial.monomial m 1 * P) =
        TauCeti.monomialFun (ZMod 2) e := by
      ext x
      rw [TauCeti.evalFuncLinearMap_apply, map_mul, MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_fintype m (fun j k ↦ x j ^ k) (fun _ ↦ pow_zero _),
        TauCeti.monomialFun_apply]
      simp only [P, MvPolynomial.eval_prod, MvPolynomial.eval_X]
      rw [← Finset.prod_mul_prod_compl S (fun j : Fin n ↦ x j ^ m j)]
      rw [← Finset.prod_mul_prod_compl S (fun j : Fin n ↦ x j ^ e j)]
      have h1 : (∏ j ∈ S, x j ^ m j) = 1 := Finset.prod_eq_one fun j hj ↦ by
        rw [hp_supp m hm j (Finset.mem_filter.mp hj).2, pow_zero]
      have h2 : (∏ j ∈ Sᶜ, x j ^ m j) = ∏ j ∈ Sᶜ, x j ^ e j :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hnj : ¬j.val < t := by simpa [S] using hj
          simpa [e, hnj] using zmod_two_pow_eq_ite (x j) (m j)
      have h3 : (∏ j ∈ S, x j ^ e j) = ∏ j ∈ S, x j :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [e, (Finset.mem_filter.mp hj).2]
      rw [h1, one_mul, h2, h3, mul_comm]
    rw [he_eq, reedMullerPrefixSubcode_def]
    refine Submodule.subset_span ⟨e, ⟨?_, fun j hj ↦ by simp [e, hj]⟩, rfl⟩
    refine TauCeti.mem_reducedExponentsLE_iff.mpr ⟨fun j ↦ ?_, ?_⟩
    · simp only [e]; split_ifs <;> omega
    · rw [← Nat.cast_sum]
      refine Int.ofNat_le.mpr ?_
      rw [← Finset.sum_add_sum_compl S e]
      have hS_sum : ∑ j ∈ S, e j ≤ t := by
        have h1 : ∑ j ∈ S, e j = #S := by
          calc
            ∑ j ∈ S, e j = ∑ _j ∈ S, 1 :=
              Finset.sum_congr rfl fun j hj ↦ by simp [e, (Finset.mem_filter.mp hj).2]
            _ = #S := by simp
        rw [h1, card_prefix_finset]
        exact min_le_left t n
      have hSc_sum : ∑ j ∈ Sᶜ, e j ≤ d - t := by
        have hle₁ : ∑ j ∈ Sᶜ, e j ≤ ∑ j ∈ Sᶜ, m j :=
          Finset.sum_le_sum fun j hj ↦ by
            have hnj : ¬j.val < t := by simpa [S] using hj
            simp only [e, hnj, ↓reduceIte]
            split_ifs <;> omega
        have hle₂ : ∑ j ∈ Sᶜ, m j ≤ ∑ j : Fin n, m j :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have hle₃ : (∑ j : Fin n, m j) ≤ p.totalDegree := by
          rw [← Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)]
          exact MvPolynomial.le_totalDegree hm
        exact (hle₁.trans hle₂).trans (hle₃.trans hp_deg)
      omega

/-- Exact dimension of `reedMullerPrefixSubcode n d t` for `t ≤ d`:
$\dim_{\mathbb{F}_2} S_t = \sum_{k = 0}^{d - t} \binom{n - t}{k}$. -/
theorem finrank_reedMullerPrefixSubcode {n d t : ℕ} (htd : t ≤ d) :
    Module.finrank (ZMod 2) (reedMullerPrefixSubcode n d t) =
      ∑ k ∈ Finset.range (d - t + 1), (n - t).choose k := by
  let E : Finset (Fin n → ℕ) :=
    (TauCeti.reducedExponentsLE 2 (d : ℤ) n).filter fun e ↦ ∀ j : Fin n, j.val < t → e j = 1
  let emb : {e // e ∈ E} → {e // e ∈ TauCeti.reducedExponents (Fintype.card (ZMod 2)) n} :=
    fun e ↦ ⟨e.val, TauCeti.mem_reducedExponents_iff.mpr (by
      rw [ZMod.card]
      exact (TauCeti.mem_reducedExponentsLE_iff.mp (Finset.mem_filter.mp e.property).1).1)⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : {i // i ∈ TauCeti.reducedExponents _ n} → _) hab)
  have hli : LinearIndependent (ZMod 2)
      (fun e : {e // e ∈ E} ↦ TauCeti.monomialFun (ZMod 2) e.val) := by
    have hcomp : (fun e : {e // e ∈ E} ↦ TauCeti.monomialFun (ZMod 2) e.val) =
        (TauCeti.monomialFunBasis (ZMod 2) n) ∘ emb := by
      ext e x; simp [emb]
    exact hcomp ▸ (TauCeti.monomialFunBasis (ZMod 2) n).linearIndependent.comp emb hemb_inj
  have hspan : Submodule.span (ZMod 2)
      (Set.range fun e : {e // e ∈ E} ↦ TauCeti.monomialFun (ZMod 2) e.val) =
      reedMullerPrefixSubcode n d t := by
    rw [reedMullerPrefixSubcode_def]
    congr 1
    ext f
    simp [E]
  have hdim_eq : Module.finrank (ZMod 2) (reedMullerPrefixSubcode n d t) = #E := by
    have hfin := Module.finrank_eq_card_basis ((Module.Basis.span hli).map
      (LinearEquiv.ofEq _ _ hspan))
    simpa using hfin
  rw [hdim_eq]
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < t
  have hcard_E : #E = #(Sᶜ.powerset.filter fun A ↦ #A ≤ d - t) := by
    refine Finset.card_bij (fun e _ ↦ (Finset.univ.filter fun j : Fin n ↦ e j = 1) \ S)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_) (fun A hA ↦ ?_)
    · rcases Finset.mem_filter.mp he with ⟨he_le, he_pref⟩
      rcases TauCeti.mem_reducedExponentsLE_iff.mp he_le with ⟨he_lt, he_sum⟩
      rw [← Nat.cast_sum] at he_sum
      have he_sum_nat : ∑ j : Fin n, e j ≤ d := Int.ofNat_le.mp he_sum
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro j hj
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
      · by_cases htn : t ≤ n
        · have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ e j = 1 := fun j hj ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_pref j (Finset.mem_filter.mp hj).2⟩
          have hcard_all : #(Finset.univ.filter fun j : Fin n ↦ e j = 1) = ∑ j : Fin n, e j := by
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj := he_lt j
            by_cases h1 : e j = 1
            · simp [h1]
            · simp [h1]; omega
          rw [Finset.card_sdiff_of_subset hsub, hcard_all, card_prefix_finset, min_eq_left htn]
          omega
        · have hS_univ : S = Finset.univ := by
            ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
          rw [hS_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _),
            Finset.card_empty]
          exact Nat.zero_le _
    · rcases Finset.mem_filter.mp he₁ with ⟨he₁_le, he₁_pref⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂_le, he₂_pref⟩
      have hlt₁ := (TauCeti.mem_reducedExponentsLE_iff.mp he₁_le).1
      have hlt₂ := (TauCeti.mem_reducedExponentsLE_iff.mp he₂_le).1
      ext j
      by_cases hjS : j ∈ S
      · rw [he₁_pref j (Finset.mem_filter.mp hjS).2, he₂_pref j (Finset.mem_filter.mp hjS).2]
      · have hiff : j ∈ (Finset.univ.filter fun k : Fin n ↦ e₁ k = 1) \ S ↔
            j ∈ (Finset.univ.filter fun k : Fin n ↦ e₂ k = 1) \ S := by rw [heq]
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hjS,
          not_false_eq_true, and_true] at hiff
        have h1 := hlt₁ j
        have h2 := hlt₂ j
        omega
    · rcases Finset.mem_filter.mp hA with ⟨hA_sub, hA_card⟩
      have hA_compl : A ⊆ Sᶜ := Finset.mem_powerset.mp hA_sub
      have hdisj : Disjoint S A := Finset.disjoint_left.mpr fun j hjS hjA ↦
        (Finset.mem_compl.mp (hA_compl hjA)) hjS
      refine ⟨fun j ↦ if j ∈ S ∪ A then 1 else 0, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · refine TauCeti.mem_reducedExponentsLE_iff.mpr ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
        rw [← Nat.cast_sum]
        have hsum_eq : (∑ j : Fin n, if j ∈ S ∪ A then (1 : ℕ) else 0) = #S + #A := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ∈ S ∪ A) = S ∪ A := by
            ext j; simp
          rw [hfilt, Finset.card_union_of_disjoint hdisj]
        rw [hsum_eq, card_prefix_finset]
        have hmin : min t n ≤ t := min_le_left t n
        omega
      · intro j hj
        simp [Finset.mem_union, S, hj]
      · ext j
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        by_cases hjS : j ∈ S
        · simp [hjS, Finset.disjoint_left.mp hdisj hjS]
        · by_cases hjA : j ∈ A <;> simp [hjS, hjA]
  rw [hcard_E, card_powerset_filter_le, Finset.card_compl, Fintype.card_fin, card_prefix_finset]
  have hsub : n - min t n = n - t := by omega
  rw [hsub]

/-- The coordinate support of `reedMullerPrefixSubcode n d t` (for `t ≤ d`) is the coordinate flat
`TauCeti.coordOneFlat (Finset.univ.filter fun j : Fin n ↦ j.val < t)`. -/
theorem subcodeSupport_reedMullerPrefixSubcode {n d t : ℕ} (htd : t ≤ d) :
    TauCeti.subcodeSupport (reedMullerPrefixSubcode n d t) =
      (TauCeti.coordOneFlat (Finset.univ.filter fun j : Fin n ↦ j.val < t) :
        Set (Fin n → ZMod 2)) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < t
  refine Set.Subset.antisymm ?_ ?_
  · rw [TauCeti.subcodeSupport_subset_iff]
    intro f hf x hx
    rw [reedMullerPrefixSubcode_def] at hf
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun c _ _ ha ↦ by simp [ha]) hf
    rintro _ ⟨e, ⟨_, he_pref⟩, rfl⟩
    rw [SetLike.mem_coe, TauCeti.mem_coordOneFlat_iff] at hx
    push Not at hx
    rcases hx with ⟨j₀, hj₀S, hxj₀⟩
    have hx0 : x j₀ = 0 := by
      rcases zmod_two_eq_zero_or_one (x j₀) with h0 | h1
      · exact h0
      · exact False.elim (hxj₀ h1)
    rw [TauCeti.monomialFun_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [he_pref j₀ (Finset.mem_filter.mp hj₀S).2, pow_one, hx0]
  · intro x hx
    let e₀ : Fin n → ℕ := fun j ↦ if j ∈ S then 1 else 0
    have he₀_mem : TauCeti.monomialFun (ZMod 2) e₀ ∈ reedMullerPrefixSubcode n d t := by
      rw [reedMullerPrefixSubcode_def]
      refine Submodule.subset_span ⟨e₀, ⟨?_, fun j hj ↦ by simp [e₀, S, hj]⟩, rfl⟩
      refine TauCeti.mem_reducedExponentsLE_iff.mpr ⟨fun j ↦ by simp only [e₀]; split_ifs <;> omega,
        ?_⟩
      rw [← Nat.cast_sum]
      have hsum : ∑ j : Fin n, e₀ j = #S := by simp [e₀]
      rw [hsum, card_prefix_finset]
      have hmin : min t n ≤ t := min_le_left t n
      omega
    rw [TauCeti.mem_subcodeSupport]
    refine ⟨TauCeti.monomialFun (ZMod 2) e₀, he₀_mem, ?_⟩
    rw [TauCeti.monomialFun_indicator_eq_flatIndicator_coordOneFlat S,
      TauCeti.flatIndicator_of_mem hx]
    exact one_ne_zero

/-- The coordinate support of `reedMullerPrefixSubcode n d t` (for `t ≤ d`) has cardinality
$2^{n - t}$. -/
theorem ncard_subcodeSupport_reedMullerPrefixSubcode {n d t : ℕ} (htd : t ≤ d) :
    (TauCeti.subcodeSupport (reedMullerPrefixSubcode n d t)).ncard = 2 ^ (n - t) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < t
  rw [subcodeSupport_reedMullerPrefixSubcode htd, TauCeti.coordOneFlat_def,
    TauCeti.ncard_affineSubspace_eq_pow_finrank_direction
      (TauCeti.coordAffineSubspace_nonempty S 1),
    TauCeti.finrank_direction_coordAffineSubspace, card_prefix_finset]
  congr 1
  omega

/-- **Wei's Optimality Theorem** for binary Reed–Muller codes: for all `t ≤ d`, the generalized
Hamming weight of `TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n` at dimension
$r = \dim_{\mathbb{F}_2} S_t$ equals $2^{n - t}$. -/
theorem generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode {n d t : ℕ} (htd : t ≤ d) :
    TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)
        (Module.finrank (ZMod 2) (reedMullerPrefixSubcode n d t)) =
      2 ^ (n - t) := by
  have hle_code := reedMullerPrefixSubcode_le_reedMullerCode n d t
  have hdim_le : Module.finrank (ZMod 2) (reedMullerPrefixSubcode n d t) ≤
      Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) :=
    Submodule.finrank_mono hle_code
  refine le_antisymm ?_ ?_
  · rw [← ncard_subcodeSupport_reedMullerPrefixSubcode (n := n) htd]
    exact TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hle_code rfl
  · rw [TauCeti.le_generalizedHammingWeight_iff hdim_le]
    intro D hDC hD_dim
    by_contra hlt
    have hsupp_le : (TauCeti.subcodeSupport D).ncard ≤ 2 ^ (n - t) - 1 := by omega
    have hbound : Module.finrank (ZMod 2) D ≤
        weiMaxDim n (d : ℤ) (2 ^ (n - t) - 1) :=
      (finrank_le_weiMaxDim_ncard_subcodeSupport n (d : ℤ) D hDC).trans
        (weiMaxDim_mono_s n (d : ℤ) hsupp_le)
    rw [weiMaxDim_two_pow_sub_one htd, hD_dim, finrank_reedMullerPrefixSubcode htd] at hbound
    have hpos : 1 ≤ ∑ k ∈ Finset.range (d - t + 1), (n - t).choose k := by
      have h0 : 0 ∈ Finset.range (d - t + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hle := Finset.single_le_sum (f := fun k ↦ (n - t).choose k)
        (fun _ _ ↦ Nat.zero_le _) h0
      simpa using hle
    omega

/-- Monotonicity consequence of Wei's theorem: for `t ≤ d` and every dimension `r` satisfying
$\dim_{\mathbb{F}_2} S_t \le r \le \dim_{\mathbb{F}_2} \mathcal{R}_2(d, n)$,
$2^{n - t} \le d_r(\mathcal{R}_2(d, n))$. -/
theorem pow_le_generalizedHammingWeight_reedMullerCode_of_finrank_le {n d t r : ℕ}
    (htd : t ≤ d)
    (hr1 : Module.finrank (ZMod 2) (reedMullerPrefixSubcode n d t) ≤ r)
    (hr2 : r ≤ Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n)) :
    2 ^ (n - t) ≤
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) (d : ℤ) n) r := by
  rw [← generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode (n := n) htd]
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · exact le_rfl
  · exact (TauCeti.generalizedHammingWeight_strictMonoOn _ hlt hr2).le

end WeiTheorem

/-! ### 4. Double transitivity of generalized Reed–Muller codes -/

section DoubleTransitivity

private lemma exists_gl_vecMul_eq {F : Type*} [Field F] {n : ℕ} {u v : Fin n → F}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ A : GL (Fin n) F, u ᵥ* A.val = v := by
  classical
  have mk_li : ∀ w : Fin n → F, w ≠ 0 → LinearIndepOn F id ({w} : Set (Fin n → F)) := by
    intro w hw
    rw [LinearIndepOn, linearIndependent_iff]
    intro l hl
    refine Finsupp.ext fun y ↦ ?_
    rcases y with ⟨x, hx⟩
    have hxw : x = w := Set.mem_singleton_iff.mp hx
    subst hxw
    rw [Finsupp.linearCombination_apply] at hl
    have hsub : l.support ⊆ {⟨x, hx⟩} := fun z _ ↦
      Finset.mem_singleton.mpr (Subtype.ext (Set.mem_singleton_iff.mp z.property))
    rw [Finsupp.sum_of_support_subset l hsub (fun i a ↦ a • id (i : Fin n → F))
      (fun _ _ ↦ zero_smul F _), Finset.sum_singleton, id_eq, smul_eq_zero] at hl
    exact hl.resolve_right hw
  have hiu : LinearIndepOn F id ({u} : Set (Fin n → F)) := mk_li u hu
  have hiv : LinearIndepOn F id ({v} : Set (Fin n → F)) := mk_li v hv
  let bu := Module.Basis.extend hiu
  let bv := Module.Basis.extend hiv
  let su := hiu.extend (Set.subset_univ {u})
  let sv := hiv.extend (Set.subset_univ {v})
  have hu_mem : u ∈ su := Module.Basis.subset_extend hiu (Set.mem_singleton u)
  have hv_mem : v ∈ sv := Module.Basis.subset_extend hiv (Set.mem_singleton v)
  have hfin_su : Finite su := Module.Finite.finite_basis bu
  have hfin_sv : Finite sv := Module.Finite.finite_basis bv
  let _ : Fintype su := Fintype.ofFinite su
  let _ : Fintype sv := Fintype.ofFinite sv
  have hcard_eq : Fintype.card su = Fintype.card sv := by
    rw [← Module.finrank_eq_card_basis bu, ← Module.finrank_eq_card_basis bv]
  let u₀ : su := ⟨u, hu_mem⟩
  let v₀ : sv := ⟨v, hv_mem⟩
  have hcard_rest : Fintype.card {x : su // x ≠ u₀} = Fintype.card {y : sv // y ≠ v₀} := by
    simp [Fintype.card_subtype_compl, hcard_eq]
  let τ : {x : su // x ≠ u₀} ≃ {y : sv // y ≠ v₀} := Fintype.equivOfCardEq hcard_rest
  let σ : su ≃ sv :=
    { toFun := fun x ↦ if hx : x = u₀ then v₀ else (τ ⟨x, hx⟩).val
      invFun := fun y ↦ if hy : y = v₀ then u₀ else (τ.symm ⟨y, hy⟩).val
      left_inv := fun x ↦ by
        by_cases hx : x = u₀
        · simp [hx]
        · have hne : (τ ⟨x, hx⟩).val ≠ v₀ := (τ ⟨x, hx⟩).property
          simp [hx, hne]
      right_inv := fun y ↦ by
        by_cases hy : y = v₀
        · simp [hy]
        · have hne : (τ.symm ⟨y, hy⟩).val ≠ u₀ := (τ.symm ⟨y, hy⟩).property
          simp [hy, hne] }
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := bu.equiv bv σ
  have he_u : e u = v := by
    have hbu : bu u₀ = u := Module.Basis.extend_apply_self hiu u₀
    have hbv : bv v₀ = v := Module.Basis.extend_apply_self hiv v₀
    have h1 : e (bu u₀) = e u := congrArg e hbu
    rw [← h1]
    have h2 : e (bu u₀) = bv (σ u₀) := Module.Basis.equiv_apply bu u₀ bv σ
    rw [h2]
    simp [σ, hbv]
  let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ e (Pi.single i 1) j
  let M' : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ e.symm (Pi.single i 1) j
  have hvec_M : ∀ x : Fin n → F, x ᵥ* M = e x := by
    intro x
    have hx_decomp : x = ∑ i : Fin n, x i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_decomp, map_sum]
    ext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
  have hvec_M' : ∀ x : Fin n → F, x ᵥ* M' = e.symm x := by
    intro x
    have hx_decomp : x = ∑ i : Fin n, x i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_decomp, map_sum]
    ext j
    simp only [Matrix.vecMul, dotProduct, M', Matrix.of_apply, Finset.sum_apply, map_smul,
      Pi.smul_apply, smul_eq_mul]
  have hMM' : M * M' = 1 := by
    ext i j
    have h := congrFun (by
      rw [← Matrix.vecMul_vecMul, hvec_M, hvec_M', e.symm_apply_apply] :
      Pi.single i (1 : F) ᵥ* (M * M') = Pi.single i 1) j
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hM'M : M' * M = 1 := by
    ext i j
    have h := congrFun (by
      rw [← Matrix.vecMul_vecMul, hvec_M', hvec_M, e.apply_symm_apply] :
      Pi.single i (1 : F) ᵥ* (M' * M) = Pi.single i 1) j
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  exact ⟨⟨M, M', hMM', hM'M⟩, (hvec_M u).trans he_u⟩

/-- Every element $\sigma \in \mathrm{AGL}(n, F)$ acts on $F^n$ as a permutation automorphism of
the generalized Reed–Muller code `TauCeti.reedMullerCode F r n`. -/
theorem aglActVec_equiv_mem_permutationAut_reedMullerCode (F : Type*) [Field F] [Fintype F]
    (r : ℤ) {n : ℕ} (σ : TauCeti.affineGeneralLinearGroup n F) :
    Equiv.ofBijective (TauCeti.aglActVec σ) (TauCeti.aglActVec_bijective σ) ∈
      TauCeti.AdditiveCode.permutationAut (TauCeti.reedMullerCode F r n).toAddSubgroup := by
  let π : Equiv.Perm (Fin n → F) :=
    Equiv.ofBijective (TauCeti.aglActVec σ) (TauCeti.aglActVec_bijective σ)
  change π ∈ TauCeti.AdditiveCode.permutationAut (TauCeti.reedMullerCode F r n).toAddSubgroup
  rw [TauCeti.AdditiveCode.mem_permutationAut]
  ext f
  rw [TauCeti.AdditiveCode.mem_reindex, Equiv.symm_symm]
  have hcomp : f ∘ π = TauCeti.aglFuncRep F n σ f := by
    ext x
    simp [π, TauCeti.aglFuncRep_apply]
  change f ∘ π ∈ TauCeti.reedMullerCode F r n ↔ f ∈ TauCeti.reedMullerCode F r n
  rw [hcomp]
  constructor
  · intro hf
    have hinv := TauCeti.aglFuncRep_mem_reedMullerCode F σ⁻¹ hf
    have heq : TauCeti.aglFuncRep F n σ⁻¹ (TauCeti.aglFuncRep F n σ f) = f := by
      ext x
      simp [TauCeti.aglFuncRep_apply]
    rwa [heq] at hinv
  · exact TauCeti.aglFuncRep_mem_reedMullerCode F σ

/-- **Double transitivity of generalized Reed–Muller codes**: over any finite field `F`, the
permutation automorphism group of `TauCeti.reedMullerCode F r n` acts $2$-transitively on
`Fin n → F`. -/
theorem isMultiplyPretransitive_permutationAut_reedMullerCode (F : Type*) [Field F] [Fintype F]
    (r : ℤ) (n : ℕ) :
    MulAction.IsMultiplyPretransitive
      (TauCeti.AdditiveCode.permutationAut (TauCeti.reedMullerCode F r n).toAddSubgroup)
      (Fin n → F) 2 := by
  rw [MulAction.is_two_pretransitive_iff]
  intro a b c d hab hcd
  have hu : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hv : d - c ≠ 0 := sub_ne_zero.mpr hcd.symm
  obtain ⟨A, hA⟩ := exists_gl_vecMul_eq hu hv
  let t : Fin n → F := c - a ᵥ* A.val
  let σ : TauCeti.affineGeneralLinearGroup n F := TauCeti.aglOfBlock A t
  let π : Equiv.Perm (Fin n → F) :=
    Equiv.ofBijective (TauCeti.aglActVec σ) (TauCeti.aglActVec_bijective σ)
  refine ⟨⟨π, aglActVec_equiv_mem_permutationAut_reedMullerCode F r σ⟩, ?_, ?_⟩
  · change π a = c
    simp [π, σ, t]
  · change π b = d
    have hb_eq : b = a + (b - a) := by abel
    simp only [π, σ, Equiv.ofBijective_apply, TauCeti.aglActVec_ofBlock]
    rw [hb_eq, Matrix.add_vecMul, hA]
    simp only [t]
    abel

end DoubleTransitivity

/-! ### 5. Concrete non-degenerate witness -/

section ConcreteWitness

/-- Non-degenerate witness on the second-order binary Reed–Muller code $\mathcal{R}_2(2, 4)$
($n = 4, d = 2, t = 1$): $\dim \mathcal{R}_2(2, 4) = 11$, $\dim S_1 = 4$,
$d_4(\mathcal{R}_2(2, 4)) = 8$, and the permutation automorphism group acts $2$-transitively on
$\mathbb{F}_2^4$. -/
theorem exists_reedMuller_ghw_witness :
    Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 4) = 11 ∧
      Module.finrank (ZMod 2) (reedMullerPrefixSubcode 4 2 1) = 4 ∧
      TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 = 8 ∧
      MulAction.IsMultiplyPretransitive
        (TauCeti.AdditiveCode.permutationAut (TauCeti.reedMullerCode (ZMod 2) 2 4).toAddSubgroup)
        (Fin 4 → ZMod 2) 2 := by
  have hdim_rm : Module.finrank (ZMod 2) (TauCeti.reedMullerCode (ZMod 2) 2 4) = 11 := by
    simpa using (finrank_reedMullerCode_zmod_two 4 2).trans (by decide)
  have hdim_s1 : Module.finrank (ZMod 2) (reedMullerPrefixSubcode 4 2 1) = 4 := by
    exact (finrank_reedMullerPrefixSubcode (n := 4) (d := 2) (t := 1) (by omega)).trans (by decide)
  have hghw : TauCeti.generalizedHammingWeight (TauCeti.reedMullerCode (ZMod 2) 2 4) 4 = 8 := by
    have h := generalizedHammingWeight_reedMullerCode_finrank_prefixSubcode
      (n := 4) (d := 2) (t := 1) (by omega)
    rw [hdim_s1] at h
    exact h
  exact ⟨hdim_rm, hdim_s1, hghw,
    isMultiplyPretransitive_permutationAut_reedMullerCode (ZMod 2) 2 4⟩

end ConcreteWitness

end ReedMuller
