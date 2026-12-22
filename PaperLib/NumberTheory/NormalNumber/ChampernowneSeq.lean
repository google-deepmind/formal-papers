/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Base-$b$ Normality of Sequences and Champernowne's Sequence

This module develops subword occurrence counts, base-$b$ normality for infinite digit sequences
`ℕ → Fin b`, finite-shift and eventual-equality invariance, a lower-bound normality criterion,
and the base-$b$ Champernowne sequence obtained by concatenating the canonical
most-significant-digit-first base-$b$ representations of the positive integers $1, 2, 3, \dots$
(together with its $0$-prefixed variant), proving Champernowne's normality theorem unconditionally
for every integer base $b \ge 2$.

## Main definitions

- `PaperLib.Nat.subwordCount`: starting indices $i < N$ at which $w : \mathrm{Fin}\ n \to \alpha$
  appears.
- `PaperLib.Nat.IsNormalWordSeq`: base-$b$ normality for infinite digit sequences `ℕ → Fin b`.
- `PaperLib.Nat.msbDigits`, `PaperLib.Nat.champernownePrefix`, `PaperLib.Nat.champernowneSeq`,
  `PaperLib.Nat.champernowneZeroSeq`: canonical MSB-first base-$b$ digits, finite prefixes,
  Champernowne's sequence, and its $0$-prefixed variant.
- `PaperLib.Nat.champBlockLen`, `PaperLib.Nat.champBlockStart`: block length and starting offset
  of $k$-digit blocks.

## Main results

- `PaperLib.Nat.isNormalWordSeq_shift`, `PaperLib.Nat.isNormalWordSeq_of_eq_eventually`,
  `PaperLib.Nat.isNormalWordSeq_of_lower_bound`: finite-shift and eventual-equality invariance,
  and the lower-bound normality criterion.
- `PaperLib.Nat.isNormalWordSeq_champernowneSeq`,
  `PaperLib.Nat.isNormalWordSeq_champernowneZeroSeq`,
  `PaperLib.Nat.exists_ge_subword_champernowneSeq`,
  `PaperLib.Nat.exists_mem_subword_champernowneSeq`: Champernowne's theorem for every base
  $b \ge 2$, $0$-prefixed normality, and word occurrence.
- `PaperLib.Nat.isNormalWordSeq_champernowneSeq_two`,
  `PaperLib.Nat.isNormalWordSeq_champernowneSeq_ten`, `PaperLib.Nat.champernowneSeq_two_values`,
  `PaperLib.Nat.champernowneSeq_ten_values`, `PaperLib.Nat.not_isNormalWordSeq_const`,
  `PaperLib.Nat.not_isNormalWordSeq_zero`, `PaperLib.Nat.isNormalWordSeq_finOne`: concrete
  instances and base-$1$ sharpness.

## References

- D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
- G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford Univ. Press, 2008,
  doi:10.1093/oso/9780199219858.001.0001.
- M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
- M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia Math. Appl. **90**,
  Cambridge Univ. Press, 2002, doi:10.1017/cbo9781107326019.
* Michael Blank, *Are prime numbers and quadratic residues random?*, arXiv:2403.04490 (2024)
  (source licensed under CC BY 4.0).

## Tags

normal sequence, Champernowne sequence, subword count, base-b digits
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Nat

/-! ### 1. Subword occurrence counts and base-`b` normality -/

section SubwordCount

variable {α : Type*} [DecidableEq α]

/-- The number of starting indices $i < N$ at which the length-$n$ contiguous subword
$j \mapsto s(i + j)$ equals $w : \mathrm{Fin}\ n \to \alpha$. -/
def subwordCount (s : ℕ → α) {n : ℕ} (w : Fin n → α) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun i ↦ ∀ j : Fin n, s (i + j) = w j)).card

/-- Definitional unfolding of `PaperLib.Nat.subwordCount`. -/
theorem subwordCount_def (s : ℕ → α) {n : ℕ} (w : Fin n → α) (N : ℕ) :
    subwordCount s w N =
      ((Finset.range N).filter (fun i ↦ ∀ j : Fin n, s (i + j) = w j)).card := by
  rfl

/-- Every word has zero occurrences in an empty prefix of length $0$. -/
@[simp, grind =]
theorem subwordCount_zero (s : ℕ → α) {n : ℕ} (w : Fin n → α) : subwordCount s w 0 = 0 := by
  simp [subwordCount_def]

/-- Step recurrence for `PaperLib.Nat.subwordCount` when extending the prefix length from $N$ to
$N + 1$. -/
theorem subwordCount_succ (s : ℕ → α) {n : ℕ} (w : Fin n → α) (N : ℕ) :
    subwordCount s w (N + 1) =
      subwordCount s w N + if (∀ j : Fin n, s (N + j) = w j) then 1 else 0 := by
  rw [subwordCount_def, subwordCount_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- The empty word (`n = 0`) occurs at every starting position $i < N$. -/
@[simp, grind =]
theorem subwordCount_finZero (s : ℕ → α) (w : Fin 0 → α) (N : ℕ) : subwordCount s w N = N := by
  simp [subwordCount_def]

/-- The subword occurrence count in prefix length $N$ never exceeds $N$. -/
theorem subwordCount_le (s : ℕ → α) {n : ℕ} (w : Fin n → α) (N : ℕ) : subwordCount s w N ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- `PaperLib.Nat.subwordCount` is monotone in the prefix length $N$. -/
theorem subwordCount_mono (s : ℕ → α) {n : ℕ} (w : Fin n → α) {M N : ℕ} (hMN : M ≤ N) :
    subwordCount s w M ≤ subwordCount s w N :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hMN))

/-- Additivity of `PaperLib.Nat.subwordCount` under splitting a prefix of length $M + N$ at
$M$. -/
theorem subwordCount_add (s : ℕ → α) {n : ℕ} (w : Fin n → α) (M N : ℕ) :
    subwordCount s w (M + N) = subwordCount s w M + subwordCount (fun i ↦ s (i + M)) w N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc, subwordCount_succ, subwordCount_succ (fun i ↦ s (i + M)), ih]
    simp_rw [show ∀ j : Fin n, M + N + (j : ℕ) = N + (j : ℕ) + M by intro j; omega]; omega

/-- A subword occurs at least once before $N$ if and only if there exists $i < N$ matching $w$. -/
theorem one_le_subwordCount_iff (s : ℕ → α) {n : ℕ} (w : Fin n → α) (N : ℕ) :
    1 ≤ subwordCount s w N ↔ ∃ i < N, ∀ j : Fin n, s (i + j) = w j := by
  rw [subwordCount_def, Nat.succ_le_iff, Finset.card_pos]; simp [Finset.Nonempty]

/-- Over a finite alphabet, the subword counts of all length-$n$ words sum to the prefix length. -/
theorem sum_subwordCount_eq [Fintype α] (s : ℕ → α) (n N : ℕ) :
    ∑ w : Fin n → α, subwordCount s w N = N := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range N) (t := Finset.univ)
    (f := fun i (j : Fin n) ↦ s (i + j)) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_range] at h; conv_rhs => rw [h]
  refine (Finset.sum_congr rfl fun w _ ↦ ?_).symm
  rw [subwordCount_def]; congr 1; ext i; simp [funext_iff]

end SubwordCount

section NormalWordSeq

/-- A sequence $s : \mathbb{N} \to \mathrm{Fin}\ b$ is normal in base $b$ if every nonempty finite
word $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ b$ ($n \ge 1$) appears in $s$ with asymptotic density
$b^{-n}$. -/
def IsNormalWordSeq {b : ℕ} (s : ℕ → Fin b) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → Fin b,
    Filter.Tendsto (fun N : ℕ ↦ (subwordCount s w N : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 ((b : ℝ)⁻¹ ^ n))

/-- Definitional unfolding of `PaperLib.Nat.IsNormalWordSeq`. -/
theorem isNormalWordSeq_def {b : ℕ} (s : ℕ → Fin b) :
    IsNormalWordSeq s =
      (∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → Fin b,
        Filter.Tendsto (fun N : ℕ ↦ (subwordCount s w N : ℝ) / (N : ℝ))
          Filter.atTop (𝓝 ((b : ℝ)⁻¹ ^ n))) := by
  rfl

/-- Characterization of `PaperLib.Nat.IsNormalWordSeq`. -/
@[grind =]
theorem isNormalWordSeq_iff {b : ℕ} (s : ℕ → Fin b) :
    IsNormalWordSeq s ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → Fin b,
        Filter.Tendsto (fun N : ℕ ↦ (subwordCount s w N : ℝ) / (N : ℝ))
          Filter.atTop (𝓝 ((b : ℝ)⁻¹ ^ n)) := by
  exact Iff.rfl

private lemma tendsto_iff_of_abs_sub_le_div_nat {f g : ℕ → ℝ} {C L : ℝ}
    (hfg : ∀ N : ℕ, 1 ≤ N → |f N - g N| ≤ C / (N : ℝ)) :
    Tendsto f atTop (𝓝 L) ↔ Tendsto g atTop (𝓝 L) := by
  have hzero : Tendsto (fun N : ℕ ↦ f N - g N) atTop (𝓝 0) := by
    have hC : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hC.neg) hC ?_ ?_ <;>
      · filter_upwards [eventually_ge_atTop 1] with N hN
        first | exact (abs_le.mp (hfg N hN)).1 | exact (abs_le.mp (hfg N hN)).2
  exact ⟨fun hf ↦ by simpa only [sub_zero, sub_sub_cancel] using hf.sub hzero,
    fun hg ↦ by simpa only [add_zero, add_sub_cancel] using hg.add hzero⟩

private lemma abs_subwordCount_sub_shift_div_le {b : ℕ} (s : ℕ → Fin b) {n : ℕ}
    (w : Fin n → Fin b) (k N : ℕ) (hN : 1 ≤ N) :
    |(subwordCount s w N : ℝ) / (N : ℝ) -
        (subwordCount (fun i ↦ s (i + k)) w N : ℝ) / (N : ℝ)| ≤ (k : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := subwordCount_add s w N k
  have h2 := subwordCount_add s w k N
  have hle1 := subwordCount_le s w k
  have hle2 := subwordCount_le (fun i ↦ s (i + N)) w k
  have heq : subwordCount s w (N + k) = subwordCount s w (k + N) := by rw [Nat.add_comm]
  have hdiff : |(subwordCount s w N : ℝ) - (subwordCount (fun i ↦ s (i + k)) w N : ℝ)| ≤ k := by
    rw [abs_le]
    exact ⟨by linarith [show (subwordCount (fun i ↦ s (i + k)) w N : ℝ) ≤
        (subwordCount s w N : ℝ) + k by exact_mod_cast (by omega : subwordCount
          (fun i ↦ s (i + k)) w N ≤ subwordCount s w N + k)],
      by linarith [show (subwordCount s w N : ℝ) ≤ (subwordCount (fun i ↦ s (i + k)) w N : ℝ) + k
        by exact_mod_cast (by omega : subwordCount s w N ≤
          subwordCount (fun i ↦ s (i + k)) w N + k)]⟩
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right hdiff hNpos.le

/-- Finite-shift invariance of base-$b$ normality. -/
theorem isNormalWordSeq_shift_iff {b : ℕ} (s : ℕ → Fin b) (k : ℕ) :
    IsNormalWordSeq (fun i ↦ s (i + k)) ↔ IsNormalWordSeq s := by
  simp only [isNormalWordSeq_iff]
  exact forall₃_congr fun n _ w ↦ (tendsto_iff_of_abs_sub_le_div_nat (C := k)
    fun N hN ↦ abs_subwordCount_sub_shift_div_le s w k N hN).symm

/-- Shifting a normal sequence by $k$ positions preserves base-$b$ normality. -/
theorem isNormalWordSeq_shift {b : ℕ} {s : ℕ → Fin b} (hs : IsNormalWordSeq s) (k : ℕ) :
    IsNormalWordSeq (fun i ↦ s (i + k)) := (isNormalWordSeq_shift_iff s k).mpr hs

/-- If a shifted sequence $i \mapsto s(i + k)$ is normal in base $b$, then $s$ is normal. -/
theorem isNormalWordSeq_of_shift {b : ℕ} {s : ℕ → Fin b} {k : ℕ}
    (hs : IsNormalWordSeq (fun i ↦ s (i + k))) : IsNormalWordSeq s :=
  (isNormalWordSeq_shift_iff s k).mp hs

/-- Modifying finitely many terms preserves base-$b$ normality. -/
theorem isNormalWordSeq_of_eq_eventually {b : ℕ} {s₁ s₂ : ℕ → Fin b}
    (heq : s₁ =ᶠ[Filter.atTop] s₂) (hs₁ : IsNormalWordSeq s₁) : IsNormalWordSeq s₂ := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp heq
  have hfun : (fun i ↦ s₁ (i + K)) = (fun i ↦ s₂ (i + K)) :=
    funext fun i ↦ hK (i + K) (Nat.le_add_left K i)
  exact isNormalWordSeq_of_shift (k := K) (hfun ▸ isNormalWordSeq_shift hs₁ K)

/-- Base-$b$ normality is invariant under eventual equality of sequences. -/
theorem isNormalWordSeq_iff_of_eq_eventually {b : ℕ} {s₁ s₂ : ℕ → Fin b}
    (heq : s₁ =ᶠ[Filter.atTop] s₂) : IsNormalWordSeq s₁ ↔ IsNormalWordSeq s₂ :=
  ⟨isNormalWordSeq_of_eq_eventually heq, isNormalWordSeq_of_eq_eventually heq.symm⟩

/-- Every sequence over the singleton alphabet `Fin 1` is trivially normal in base $1$. -/
theorem isNormalWordSeq_finOne (s : ℕ → Fin 1) : IsNormalWordSeq s := by
  rw [isNormalWordSeq_iff]; intro n _ w
  have hev : (fun N : ℕ ↦ (subwordCount s w N : ℝ) / (N : ℝ)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hcnt : subwordCount s w N = N := by
      simp [subwordCount_def, show ∀ i (j : Fin n), s (i + j) = w j from
        fun _ _ ↦ Subsingleton.elim _ _]
    dsimp only; rw [hcnt, div_self (Nat.cast_ne_zero.mpr (by omega))]
  simpa using tendsto_const_nhds.congr' hev.symm

/-- A sequence that eventually avoids some digit $d \in \mathrm{Fin}\ b$ ($b \ge 1$) cannot be
normal in base $b$. -/
theorem not_isNormalWordSeq_of_eventually_ne {b : ℕ} (hb : 1 ≤ b) {s : ℕ → Fin b}
    (hd : ∃ d : Fin b, ∀ᶠ i in Filter.atTop, s i ≠ d) : ¬ IsNormalWordSeq s := by
  rw [isNormalWordSeq_iff]; intro hs
  obtain ⟨d, hK⟩ := hd; obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hK
  let w : Fin 1 → Fin b := fun _ ↦ d
  have hle : ∀ N : ℕ, subwordCount s w N ≤ K := fun N ↦ by
    refine (Finset.card_le_card (t := Finset.range K) fun i hi ↦ ?_).trans (by simp)
    rw [Finset.mem_filter, Finset.mem_range] at hi; rw [Finset.mem_range]; by_contra hiK
    exact hK i (Nat.le_of_not_lt hiK) (by simpa [w] using hi.2 0)
  have hzero : Tendsto (fun N : ℕ ↦ (subwordCount s w N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun N ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle N)) (Nat.cast_nonneg _))
  have heq := tendsto_nhds_unique (hs 1 le_rfl w) hzero
  have hbpos : (0 : ℝ) < (b : ℝ)⁻¹ ^ 1 := by
    rw [pow_one, inv_pos]; exact Nat.cast_pos.mpr (by omega)
  linarith

/-- No constant sequence is normal in base $b \ge 2$. -/
theorem not_isNormalWordSeq_const {b : ℕ} (hb : 2 ≤ b) (c : Fin b) :
    ¬ IsNormalWordSeq (fun _ ↦ c) := by
  refine not_isNormalWordSeq_of_eventually_ne (by omega)
    ⟨⟨(c.val + 1) % b, Nat.mod_lt _ (by omega)⟩, Eventually.of_forall fun _ h ↦ ?_⟩
  have hval := congrArg Fin.val h; dsimp at hval; have hc := c.isLt
  by_cases hlt : c.val + 1 < b
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show c.val + 1 = b by omega, Nat.mod_self] at hval; omega

/-- The all-zero sequence is not normal in any base $b \ge 2$. -/
theorem not_isNormalWordSeq_zero {b : ℕ} [NeZero b] (hb : 2 ≤ b) :
    ¬ IsNormalWordSeq (fun _ ↦ (0 : Fin b)) := not_isNormalWordSeq_const hb 0

/-- Lower-bound normality criterion: if $b \ge 1$ and every nonempty word $w$ of length $n \ge 1$
has asymptotic lower density at least $b^{-n}$, then $s$ is normal in base $b$. -/
theorem isNormalWordSeq_of_lower_bound {b : ℕ} (hb : 1 ≤ b) {s : ℕ → Fin b}
    (h : ∀ (n : ℕ), 1 ≤ n → ∀ w : Fin n → Fin b, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop, (b : ℝ)⁻¹ ^ n - ε ≤ (subwordCount s w N : ℝ) / (N : ℝ)) :
    IsNormalWordSeq s := by
  rw [isNormalWordSeq_iff]; intro n hn w₀; rw [Metric.tendsto_atTop]; intro ε hε
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  let δ : ℝ := ε / ((b : ℝ) ^ n + 1)
  have hδ_pos : 0 < δ := _root_.div_pos hε (add_pos hbn_pos zero_lt_one)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_all.mpr fun w ↦ h n hn w δ hδ_pos).and (eventually_ge_atTop 1))
  refine ⟨M, fun N hNM ↦ ?_⟩
  obtain ⟨hN_lb, hN_ge⟩ := hM N hNM
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_s : ∑ w : Fin n → Fin b, (subwordCount s w N : ℝ) / (N : ℝ) = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [show (∑ w : Fin n → Fin b, (subwordCount s w N : ℝ)) = (N : ℝ) from by
      exact_mod_cast sum_subwordCount_eq s n N, mul_inv_cancel₀ hN_pos.ne']
  have hsum_const : ∑ _w : Fin n → Fin b, ((b : ℝ)⁻¹ ^ n) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_pow, mul_inv_cancel₀ hbn_pos.ne']
  have hsplit_s := Finset.add_sum_erase Finset.univ (fun w ↦ (subwordCount s w N : ℝ) / (N : ℝ))
    (Finset.mem_univ w₀)
  have hsplit_const := Finset.add_sum_erase Finset.univ (fun _ : Fin n → Fin b ↦ (b : ℝ)⁻¹ ^ n)
    (Finset.mem_univ w₀)
  have hupper : (subwordCount s w₀ N : ℝ) / (N : ℝ) - (b : ℝ)⁻¹ ^ n ≤ (b : ℝ) ^ n * δ := by
    have heq : (subwordCount s w₀ N : ℝ) / (N : ℝ) - (b : ℝ)⁻¹ ^ n =
        ∑ w ∈ Finset.univ.erase w₀, ((b : ℝ)⁻¹ ^ n - (subwordCount s w N : ℝ) / (N : ℝ)) := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [heq]
    have hsum_le : ∑ w ∈ Finset.univ.erase w₀,
        ((b : ℝ)⁻¹ ^ n - (subwordCount s w N : ℝ) / (N : ℝ)) ≤
        ∑ _w ∈ Finset.univ.erase w₀, δ :=
      Finset.sum_le_sum fun w _ ↦ by linarith [hN_lb w]
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (b ^ n) 1) hδ_pos.le
  have hmul_lt : (b : ℝ) ^ n * δ < ε := by
    dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hδ_lt : δ < ε := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hN_lb w₀], by linarith⟩

end NormalWordSeq

/-! ### 2. Champernowne's sequence and block decomposition -/

section ChampernowneDef

/-- The canonical most-significant-digit-first base-$b$ digit list of $m \in \mathbb{N}$
(`[]` for $m = 0$). -/
@[expose]
def msbDigits (b : ℕ) (hb : 2 ≤ b) (m : ℕ) : List (Fin b) :=
  (Nat.digits b m).reverse.map fun d ↦ ⟨d % b, Nat.mod_lt d (by omega)⟩

/-- Definitional unfolding of `PaperLib.Nat.msbDigits`. -/
theorem msbDigits_def (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    msbDigits b hb m = (Nat.digits b m).reverse.map fun d ↦ ⟨d % b, Nat.mod_lt d (by omega)⟩ :=
  rfl

/-- At $m = 0$, `PaperLib.Nat.msbDigits` is empty. -/
@[simp, grind =]
theorem msbDigits_zero (b : ℕ) (hb : 2 ≤ b) : msbDigits b hb 0 = [] := by simp [msbDigits_def]

/-- Length of `PaperLib.Nat.msbDigits b hb m` equals `(Nat.digits b m).length`. -/
@[simp, grind =]
theorem length_msbDigits (b : ℕ) (hb : 2 ≤ b) (m : ℕ) :
    (msbDigits b hb m).length = (Nat.digits b m).length := by simp [msbDigits_def]

/-- Every integer $m \in [b^{k-1}, b^k)$ ($k \ge 1$) has exactly $k$ base-$b$ digits. -/
theorem length_msbDigits_eq_of_mem_Ico {b k m : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hlo : b ^ (k - 1) ≤ m) (hhi : m < b ^ k) : (msbDigits b hb m).length = k := by
  rw [length_msbDigits]
  have hle := (Nat.digits_length_le_iff (by omega) m).mpr hhi
  have hgt := (Nat.lt_digits_length_iff (by omega) m).mpr hlo
  omega

/-- Exact positional formula for the $j$-th MSB-first digit of $m \in [b^{k-1}, b^k)$. -/
theorem msbDigits_getElem_val {b k m j : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hlo : b ^ (k - 1) ≤ m) (hhi : m < b ^ k) (hj : j < k)
    (hj' : j < (msbDigits b hb m).length) :
    ((msbDigits b hb m)[j]'hj').val = (m / b ^ (k - 1 - j)) % b := by
  have hlen : (Nat.digits b m).length = k := by
    simpa [length_msbDigits] using length_msbDigits_eq_of_mem_Ico hb hk hlo hhi
  have hk_idx : k - 1 - j < (Nat.digits b m).length := by omega
  have hget : (Nat.digits b m).reverse[j]'(by simpa [List.length_reverse, hlen]) =
      (Nat.digits b m)[k - 1 - j]'hk_idx := by rw [List.getElem_reverse]; simp [hlen]
  have hlt := Nat.digits_lt_base (by omega) (List.getElem_mem hk_idx)
  have hgetD : (Nat.digits b m)[k - 1 - j]'hk_idx = (Nat.digits b m).getD (k - 1 - j) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_idx]; rfl
  simp only [msbDigits_def, List.getElem_map]
  rw [hget, Nat.mod_eq_of_lt hlt, hgetD, Nat.getD_digits m (k - 1 - j) hb]

/-- Concatenation of the canonical MSB-first base-$b$ representations of $1, 2, \dots, M$. -/
@[expose]
def champernownePrefix (b : ℕ) (hb : 2 ≤ b) (M : ℕ) : List (Fin b) :=
  (List.range M).flatMap fun m ↦ msbDigits b hb (m + 1)

/-- Definitional unfolding of `PaperLib.Nat.champernownePrefix`. -/
theorem champernownePrefix_def (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    champernownePrefix b hb M = (List.range M).flatMap fun m ↦ msbDigits b hb (m + 1) := rfl

/-- At $M = 0$, `PaperLib.Nat.champernownePrefix` is empty. -/
@[simp, grind =]
theorem champernownePrefix_zero (b : ℕ) (hb : 2 ≤ b) : champernownePrefix b hb 0 = [] := by
  simp [champernownePrefix_def]

/-- Appending the $(M + 1)$-th integer to `PaperLib.Nat.champernownePrefix`. -/
theorem champernownePrefix_succ (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    champernownePrefix b hb (M + 1) = champernownePrefix b hb M ++ msbDigits b hb (M + 1) := by
  simp [champernownePrefix_def, List.range_succ, List.flatMap_append]

/-- Length of `PaperLib.Nat.champernownePrefix b hb M`. -/
theorem length_champernownePrefix (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    (champernownePrefix b hb M).length = ∑ m ∈ Finset.range M, (Nat.digits b (m + 1)).length := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [champernownePrefix_succ, List.length_append, ih, Finset.sum_range_succ, length_msbDigits]

/-- Every positive integer contributes at least one digit, so
$M \le |\mathrm{champernownePrefix}\ b\ M|$. -/
theorem le_length_champernownePrefix (b : ℕ) (hb : 2 ≤ b) (M : ℕ) :
    M ≤ (champernownePrefix b hb M).length := by
  rw [length_champernownePrefix]
  calc M = ∑ _m ∈ Finset.range M, 1 := by simp
    _ ≤ ∑ m ∈ Finset.range M, (Nat.digits b (m + 1)).length := Finset.sum_le_sum fun m _ ↦ by
      rw [Nat.length_digits b (m + 1) (by omega) (Nat.succ_ne_zero m)]; omega

private lemma length_champernownePrefix_mono (b : ℕ) (hb : 2 ≤ b) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    (champernownePrefix b hb M₁).length ≤ (champernownePrefix b hb M₂).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, champernownePrefix_succ, List.length_append]; omega

private lemma champernownePrefix_getElem_of_le (b : ℕ) (hb : 2 ≤ b) {M₁ M₂ t : ℕ}
    (hM : M₁ ≤ M₂) (ht : t < (champernownePrefix b hb M₁).length) :
    (champernownePrefix b hb M₁)[t]'ht =
      (champernownePrefix b hb M₂)[t]'(lt_of_lt_of_le ht
        (length_champernownePrefix_mono b hb hM)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => simp
  | succ d ih =>
    have ht_d : t < (champernownePrefix b hb (M₁ + d)).length :=
      lt_of_lt_of_le ht (length_champernownePrefix_mono b hb (Nat.le_add_right M₁ d))
    rw [ih (Nat.le_add_right M₁ d)]
    have heq : champernownePrefix b hb (M₁ + (d + 1)) =
        champernownePrefix b hb (M₁ + d) ++ msbDigits b hb (M₁ + d + 1) := by
      rw [← Nat.add_assoc, champernownePrefix_succ]
    simp_rw [heq]; exact (List.getElem_append_left ht_d).symm

/-- The base-$b$ Champernowne sequence obtained by concatenating the canonical MSB-first
base-$b$ digit expansions of $1, 2, 3, \dots$. -/
@[expose]
def champernowneSeq (b : ℕ) (hb : 2 ≤ b) (t : ℕ) : Fin b :=
  (champernownePrefix b hb (t + 1))[t]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
    (le_length_champernownePrefix b hb (t + 1)))

/-- Definitional unfolding of `PaperLib.Nat.champernowneSeq`. -/
theorem champernowneSeq_def (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    champernowneSeq b hb t =
      (champernownePrefix b hb (t + 1))[t]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
        (le_length_champernownePrefix b hb (t + 1))) := rfl

/-- Prefix stabilization: for any $M$ with $t < |\mathrm{champernownePrefix}\ b\ M|$, the $t$-th
entry of `PaperLib.Nat.champernowneSeq` agrees with the $t$-th entry of
`PaperLib.Nat.champernownePrefix b hb M`. -/
theorem champernowneSeq_eq_getElem_champernownePrefix (b : ℕ) (hb : 2 ≤ b) {M t : ℕ}
    (ht : t < (champernownePrefix b hb M).length) :
    champernowneSeq b hb t = (champernownePrefix b hb M)[t]'ht := by
  rw [champernowneSeq_def]
  rcases le_or_gt M (t + 1) with hle | hgt
  · exact (champernownePrefix_getElem_of_le b hb hle ht).symm
  · exact champernownePrefix_getElem_of_le b hb hgt.le _

/-- Indexing directly into the digits of $(m + 1)$ inside `PaperLib.Nat.champernowneSeq`. -/
theorem champernowneSeq_add_length_eq_msbDigits_getElem (b : ℕ) (hb : 2 ≤ b) (m j : ℕ)
    (hj : j < (msbDigits b hb (m + 1)).length) :
    champernowneSeq b hb ((champernownePrefix b hb m).length + j) =
      (msbDigits b hb (m + 1))[j]'hj := by
  have hlt : (champernownePrefix b hb m).length + j <
      (champernownePrefix b hb (m + 1)).length := by
    rw [champernownePrefix_succ, List.length_append]; omega
  rw [champernowneSeq_eq_getElem_champernownePrefix b hb hlt]
  simp_rw [champernownePrefix_succ]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp

/-- The $0$-prefixed base-$b$ Champernowne sequence concatenating $0, 1, 2, 3, \dots$. -/
@[expose]
def champernowneZeroSeq (b : ℕ) (hb : 2 ≤ b) : ℕ → Fin b
  | 0 => ⟨0, by omega⟩
  | t + 1 => champernowneSeq b hb t

/-- Definitional characterization of `PaperLib.Nat.champernowneZeroSeq`. -/
theorem champernowneZeroSeq_def (b : ℕ) (hb : 2 ≤ b) :
    champernowneZeroSeq b hb = fun t ↦ match t with
      | 0 => ⟨0, by omega⟩
      | t + 1 => champernowneSeq b hb t := by ext t; cases t <;> rfl

/-- At index $0$, the $0$-prefixed Champernowne sequence evaluates to $0$. -/
@[simp, grind =]
theorem champernowneZeroSeq_zero (b : ℕ) (hb : 2 ≤ b) :
    champernowneZeroSeq b hb 0 = ⟨0, by omega⟩ := rfl

/-- When `[NeZero b]` is available, `PaperLib.Nat.champernowneZeroSeq b hb 0` is `0 : Fin b`. -/
theorem champernowneZeroSeq_zero_eq (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    champernowneZeroSeq b hb 0 = 0 :=
  Fin.ext rfl

/-- For positive indices $t + 1$, `PaperLib.Nat.champernowneZeroSeq` shifts
`PaperLib.Nat.champernowneSeq` by $1$. -/
@[simp, grind =]
theorem champernowneZeroSeq_succ (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    champernowneZeroSeq b hb (t + 1) = champernowneSeq b hb t := rfl

/-- Total digit length of the $k$-digit block $[b^{k-1}, b^k)$ in base $b$
(with `champBlockLen b 0 = 0`). -/
def champBlockLen (b k : ℕ) : ℕ := k * (b - 1) * b ^ (k - 1)

/-- Definitional unfolding of `PaperLib.Nat.champBlockLen`. -/
theorem champBlockLen_def (b k : ℕ) : champBlockLen b k = k * (b - 1) * b ^ (k - 1) := by rfl

/-- At $k = 0$, the block length vanishes. -/
@[simp, grind =]
theorem champBlockLen_zero (b : ℕ) : champBlockLen b 0 = 0 := by simp [champBlockLen_def]

/-- Cumulative starting index of the $K$-digit block in `PaperLib.Nat.champernowneSeq`. -/
def champBlockStart (b K : ℕ) : ℕ := ∑ k ∈ Finset.range K, champBlockLen b k

/-- Definitional unfolding of `PaperLib.Nat.champBlockStart`. -/
theorem champBlockStart_def (b K : ℕ) :
    champBlockStart b K = ∑ k ∈ Finset.range K, champBlockLen b k := by rfl

/-- At $K = 0$, the cumulative block start is $0$. -/
@[simp, grind =]
theorem champBlockStart_zero (b : ℕ) : champBlockStart b 0 = 0 := by simp [champBlockStart_def]

/-- At $K = 1$, the cumulative block start is $0$. -/
@[simp, grind =]
theorem champBlockStart_one (b : ℕ) : champBlockStart b 1 = 0 := by simp [champBlockStart_def]

/-- Step recurrence for `PaperLib.Nat.champBlockStart`. -/
theorem champBlockStart_succ (b K : ℕ) :
    champBlockStart b (K + 1) = champBlockStart b K + champBlockLen b K := by
  rw [champBlockStart_def, champBlockStart_def, Finset.sum_range_succ]

private lemma champBlockStart_mono (b : ℕ) {a c : ℕ} (hac : a ≤ c) :
    champBlockStart b a ≤ champBlockStart b c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
  induction d with
  | zero => simp
  | succ d ih => rw [← Nat.add_assoc, champBlockStart_succ]; omega

private lemma length_digits_eq_of_mem_Ico {b k m : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hlo : b ^ (k - 1) ≤ m) (hhi : m < b ^ k) : (Nat.digits b m).length = k := by
  simpa [length_msbDigits] using length_msbDigits_eq_of_mem_Ico hb hk hlo hhi

private lemma pow_add_sub_one_mul_pow {b t : ℕ} (hb : 2 ≤ b) :
    b ^ t + (b - 1) * b ^ t = b ^ (t + 1) := by
  calc b ^ t + (b - 1) * b ^ t = (1 + (b - 1)) * b ^ t := by ring
    _ = b * b ^ t := by rw [Nat.add_sub_cancel' (by omega)]
    _ = b ^ (t + 1) := by rw [pow_succ']

/-- Prefix length of `PaperLib.Nat.champernownePrefix` at $b^{k-1} - 1 + q$ for
$0 \le q \le (b - 1) b^{k-1}$. -/
theorem length_champernownePrefix_pow_add {b k q : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hq : q ≤ (b - 1) * b ^ (k - 1)) :
    (champernownePrefix b hb (b ^ (k - 1) - 1 + q)).length = champBlockStart b k + q * k := by
  induction k, hk using Nat.le_induction generalizing q with
  | base =>
    simp only [Nat.sub_self, pow_zero, Nat.mul_one] at hq
    rw [Nat.sub_self, pow_zero, Nat.sub_self, Nat.zero_add, champBlockStart_one, Nat.zero_add,
      Nat.mul_one, length_champernownePrefix]
    calc ∑ m ∈ Finset.range q, (Nat.digits b (m + 1)).length = ∑ _m ∈ Finset.range q, 1 :=
        Finset.sum_congr rfl fun m hm ↦ length_digits_eq_of_mem_Ico hb le_rfl (by simp)
          (by rw [Finset.mem_range] at hm; rw [pow_one]; omega)
      _ = q := by simp
  | succ k hk ih =>
    have hpow_pos : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow_eq : b ^ (k - 1) + (b - 1) * b ^ (k - 1) = b ^ k := by
      simpa [Nat.sub_add_cancel hk] using pow_add_sub_one_mul_pow (b := b) (t := k - 1) hb
    have ih_full := ih (q := (b - 1) * b ^ (k - 1)) le_rfl
    rw [show b ^ (k - 1) - 1 + (b - 1) * b ^ (k - 1) = b ^ k - 1 by omega,
      show champBlockStart b k + (b - 1) * b ^ (k - 1) * k = champBlockStart b (k + 1) by
        rw [champBlockStart_succ, champBlockLen_def]; ring] at ih_full
    rw [Nat.add_sub_cancel, length_champernownePrefix,
      ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (b ^ k - 1) q),
      ← length_champernownePrefix b hb (b ^ k - 1), ih_full]
    have hpow_succ_eq := pow_add_sub_one_mul_pow (t := k) hb
    have hpow_k_pos : 1 ≤ b ^ k := Nat.one_le_pow _ _ (by omega)
    simp only [Nat.add_sub_cancel] at hq
    have htail : ∑ m ∈ Finset.Ico (b ^ k - 1) (b ^ k - 1 + q), (Nat.digits b (m + 1)).length =
        q * (k + 1) := by
      calc ∑ m ∈ Finset.Ico (b ^ k - 1) (b ^ k - 1 + q), (Nat.digits b (m + 1)).length =
            ∑ _m ∈ Finset.Ico (b ^ k - 1) (b ^ k - 1 + q), (k + 1) :=
          Finset.sum_congr rfl fun m hm ↦ by
            rw [Finset.mem_Ico] at hm
            exact length_digits_eq_of_mem_Ico hb (by omega) (by simp; omega) (by omega)
        _ = q * (k + 1) := by simp
    rw [htail]

/-- Exact base-$b$ digit formula inside the $k$-th block of `PaperLib.Nat.champernowneSeq`. -/
theorem champernowneSeq_block_digit {b k q j : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hq : q < (b - 1) * b ^ (k - 1)) (hj : j < k) :
    (champernowneSeq b hb (champBlockStart b k + q * k + j)).val =
      ((b ^ (k - 1) + q) / b ^ (k - 1 - j)) % b := by
  let m : ℕ := b ^ (k - 1) - 1 + q
  have hpow_pos : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hm1 : m + 1 = b ^ (k - 1) + q := by dsimp [m]; omega
  have hpow_eq : b ^ (k - 1) + (b - 1) * b ^ (k - 1) = b ^ k := by
    simpa [Nat.sub_add_cancel hk] using pow_add_sub_one_mul_pow (b := b) (t := k - 1) hb
  have hm_hi : m + 1 < b ^ k := by omega
  have hm_lo : b ^ (k - 1) ≤ m + 1 := by omega
  have hlen_prefix := length_champernownePrefix_pow_add hb hk hq.le
  have hj_msb : j < (msbDigits b hb (m + 1)).length := by
    rw [length_msbDigits_eq_of_mem_Ico hb hk hm_lo hm_hi]; exact hj
  rw [← hlen_prefix, champernowneSeq_add_length_eq_msbDigits_getElem b hb m j hj_msb]
  simpa [hm1] using msbDigits_getElem_val hb hk hm_lo hm_hi hj hj_msb

/-- Every $N \in \mathbb{N}$ lies in a unique block $[S_b(k), S_b(k + 1))$ with $k \ge 1$. -/
theorem exists_champBlockStart_le_lt {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ champBlockStart b k ≤ N ∧ N < champBlockStart b (k + 1) := by
  induction N with
  | zero =>
    refine ⟨1, le_rfl, by simp, ?_⟩
    rw [champBlockStart_succ, champBlockStart_one, champBlockLen_def]
    simp only [Nat.zero_add, Nat.one_mul, Nat.sub_self, pow_zero, Nat.mul_one]; omega
  | succ N ih =>
    obtain ⟨k, hk1, hlo, hhi⟩ := ih
    by_cases hlt : N + 1 < champBlockStart b (k + 1)
    · exact ⟨k, hk1, Nat.le_trans hlo (Nat.le_succ N), hlt⟩
    · have hlen_pos : 1 ≤ champBlockLen b (k + 1) := by
        rw [champBlockLen_def, Nat.add_sub_cancel]
        have := Nat.one_le_pow k b (by omega)
        have := Nat.mul_pos (Nat.succ_pos k) (by omega : 0 < b - 1)
        nlinarith
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [champBlockStart_succ]; omega

end ChampernowneDef

/-! ### 3. Periodicity of digit windows and Champernowne's normality theorem -/

section ChampernowneProof

private lemma eq_of_div_pow_mod_eq {b n x y : ℕ} (hx : x < b ^ n) (hy : y < b ^ n)
    (h : ∀ i < n, (x / b ^ i) % b = (y / b ^ i) % b) : x = y := by
  induction n generalizing x y with
  | zero => rw [pow_zero] at hx hy; omega
  | succ n ih =>
    have h0 : x % b = y % b := by simpa using h 0 (Nat.succ_pos n)
    have hdiv : x / b = y / b := ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx))
      (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hy)) fun i hi ↦ by
        have h' := h (i + 1) (Nat.succ_lt_succ hi)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h'
    rw [← Nat.div_add_mod x b, ← Nat.div_add_mod y b, hdiv, h0]

private lemma head!_drop_eq {α : Type*} [Inhabited α] (L : List α) {i : ℕ} (hi : i < L.length) :
    (L.drop i).head! = L[i]'hi := by
  induction i generalizing L with
  | zero => cases L with | nil => simp at hi | cons a t => simp
  | succ i ih => cases L with | nil => simp at hi | cons a t => exact ih t (by simp at hi; omega)

private lemma exists_unique_word_code {b n : ℕ} (hb : 2 ≤ b) (w : Fin n → Fin b) :
    ∃ A₀ < b ^ n, ∀ u : Fin n, (A₀ / b ^ (n - 1 - u.val)) % b = (w u).val := by
  let L : List ℕ := (List.ofFn w).reverse.map Fin.val
  have hlen : L.length = n := by simp [L]
  have hlt : ∀ d ∈ L, d < b := fun d hd ↦ by
    rw [List.mem_map] at hd; obtain ⟨c, _, rfl⟩ := hd; exact c.isLt
  have hlt_pow : Nat.ofDigits b L < b ^ n := by
    simpa [hlen] using Nat.ofDigits_lt_base_pow_length (by omega : 1 < b) hlt
  refine ⟨Nat.ofDigits b L, hlt_pow, fun u ↦ ?_⟩
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (by omega : 0 < b) L hlt,
    Nat.ofDigits_mod_eq_head!, head!_drop_eq L (by rw [hlen]; omega)]
  have hu'' : n - 1 - (n - 1 - u.val) = u.val := by omega
  simp [L, List.getElem_reverse, hu'', Nat.mod_eq_of_lt (w u).isLt]

/-- Exact match count in the canonical residue period `[0, b ^ (k - j))`. -/
theorem card_filter_period_range {b k j n : ℕ} (hb : 2 ≤ b) (hjn : j + n ≤ k)
    (w : Fin n → Fin b) :
    ((Finset.range (b ^ (k - j))).filter
      (fun m ↦ ∀ u : Fin n, (m / b ^ (k - 1 - j - u.val)) % b = (w u).val)).card =
      b ^ (k - j - n) := by
  obtain ⟨A₀, hA₀_lt, hA₀_dig⟩ := exists_unique_word_code hb w
  let T : ℕ := b ^ (k - j - n)
  have hT_pos : 0 < T := Nat.pow_pos (by omega)
  have hP_eq : b ^ (k - j) = b ^ n * T := by
    rw [← pow_add, show n + (k - j - n) = k - j by omega]
  have hsub : (Finset.range (b ^ (k - j))).filter
      (fun m ↦ ∀ u : Fin n, (m / b ^ (k - 1 - j - u.val)) % b = (w u).val) =
      Finset.Ico (A₀ * T) ((A₀ + 1) * T) := by
    ext m; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; constructor
    · rintro ⟨hm, hdig⟩
      have hdiv_lt : m / T < b ^ n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hP_eq ▸ hm)
      have hdiv_eq : m / T = A₀ := eq_of_div_pow_mod_eq hdiv_lt hA₀_lt fun i hi ↦ by
        let u : Fin n := ⟨n - 1 - i, by omega⟩
        have h1 := hdig u
        rw [show k - 1 - j - u.val = (k - j - n) + i by dsimp [u]; omega, pow_add,
          ← Nat.div_div_eq_div_mul] at h1
        have h2 := hA₀_dig u
        rw [show n - 1 - u.val = i by dsimp [u]; omega] at h2
        exact h1.trans h2.symm
      have hdm := Nat.div_add_mod m T; have hmod := Nat.mod_lt m hT_pos
      rw [hdiv_eq, Nat.mul_comm T A₀] at hdm; rw [Nat.add_mul, Nat.one_mul]; omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨lt_of_lt_of_le hhi (hP_eq ▸ Nat.mul_le_mul_right T hA₀_lt), fun u ↦ ?_⟩
      rw [show k - 1 - j - u.val = (k - j - n) + (n - 1 - u.val) by omega, pow_add,
        ← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt_le hlo hhi]
      exact hA₀_dig u
  rw [hsub, Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private lemma matchMod_mod_period {b k j n m : ℕ} (hb : 2 ≤ b) (hjn : j + n ≤ k)
    (w : Fin n → Fin b) :
    (∀ u : Fin n, (m / b ^ (k - 1 - j - u.val)) % b = (w u).val) ↔
      (∀ u : Fin n, ((m % b ^ (k - j)) / b ^ (k - 1 - j - u.val)) % b = (w u).val) := by
  let P : ℕ := b ^ (k - j)
  refine forall_congr' fun u ↦ ?_
  have hP_fact : P = b ^ (k - 1 - j - u.val) * b ^ (u.val + 1) := by
    dsimp [P]; rw [show k - j = (k - 1 - j - u.val) + (u.val + 1) by omega, pow_add]
  obtain ⟨t, ht⟩ := dvd_pow_self b (Nat.succ_ne_zero u.val)
  have hdiv_pos : 0 < b ^ (k - 1 - j - u.val) := Nat.pow_pos (by omega)
  have hm_eq : m = (m / P * b ^ (u.val + 1)) * b ^ (k - 1 - j - u.val) + m % P := by
    calc m = P * (m / P) + m % P := (Nat.div_add_mod m P).symm
      _ = (m / P * b ^ (u.val + 1)) * b ^ (k - 1 - j - u.val) + m % P := by rw [hP_fact]; ring
  conv_lhs =>
    rw [hm_eq, Nat.mul_comm (m / P * b ^ (u.val + 1)), Nat.mul_add_div hdiv_pos, ht,
      show m / P * (b * t) = b * (m / P * t) by ring, Nat.mul_add_mod_self_left]

/-- Exact match count over any full period `[M, M + b ^ (k - j))`. -/
theorem card_filter_period_Ico {b k j n : ℕ} (hb : 2 ≤ b) (hjn : j + n ≤ k)
    (w : Fin n → Fin b) (M : ℕ) :
    ((Finset.Ico M (M + b ^ (k - j))).filter
      (fun m ↦ ∀ u : Fin n, (m / b ^ (k - 1 - j - u.val)) % b = (w u).val)).card =
      b ^ (k - j - n) := by
  let P : ℕ := b ^ (k - j); have hP_pos : 0 < P := Nat.pow_pos (by omega)
  rw [← card_filter_period_range hb hjn w]
  refine Finset.card_bij (fun m _ ↦ m % P)
    (fun m hm ↦ by
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hP_pos),
        (matchMod_mod_period hb hjn w).mp hm.2⟩)
    (fun m₁ hm₁ m₂ hm₂ h ↦ ?_) (fun r hr ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
    have hq : m₁ / P = m₂ / P := by
      have hm₁_eq := (Nat.div_add_mod m₁ P).symm; have hm₂_eq := (Nat.div_add_mod m₂ P).symm
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_left P hlt; rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left P hgt; rw [Nat.mul_succ] at this; omega
    rw [← Nat.div_add_mod m₁ P, ← Nat.div_add_mod m₂ P, hq, h]
  · rw [Finset.mem_filter, Finset.mem_range] at hr
    let d : ℕ := (r + P - M % P) % P; have hd_lt : d < P := Nat.mod_lt _ hP_pos
    have hmod : (M + d) % P = r := by
      have hdm := Nat.div_add_mod M P; have hle : M % P ≤ P := (Nat.mod_lt M hP_pos).le
      have heq : M + (r + P - M % P) = P * (M / P + 1) + r := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      calc (M + d) % P = (M + (r + P - M % P)) % P := Nat.add_mod_mod _ _ _
        _ = (P * (M / P + 1) + r) % P := by rw [heq]
        _ = r % P := Nat.mul_add_mod_self_left _ _ _
        _ = r := Nat.mod_eq_of_lt hr.1
    exact ⟨M + d, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right M d,
      Nat.add_lt_add_left hd_lt M⟩, (matchMod_mod_period hb hjn w).mpr (hmod ▸ hr.2)⟩, hmod⟩

/-- Lower bound on matches at offset `j` across the first `r` integers of block `k`. -/
theorem card_filter_block_offset {b k j n r : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hjn : j + n ≤ k)
    (hr : r ≤ (b - 1) * b ^ (k - 1)) (w : Fin n → Fin b) :
    (r / b ^ (k - j)) * b ^ (k - j - n) ≤
      ((Finset.range r).filter (fun q ↦
        ∀ u : Fin n,
          champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)).card := by
  let P : ℕ := b ^ (k - j); let Q : ℕ := r / P; have hQ_le : Q * P ≤ r := Nat.div_mul_le_self r P
  have hdisj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ)
      (fun a ↦ (Finset.Ico (a * P) ((a + 1) * P)).filter (fun q ↦
        ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)) := by
    intro a₁ _ a₂ _ hne S hS₁ hS₂ q hq
    have h₁ := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS₁ hq)).1
    have h₂ := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS₂ hq)).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right P hlt; rw [Nat.succ_eq_add_one] at this; omega
    · have := Nat.mul_le_mul_right P hgt; rw [Nat.succ_eq_add_one] at this; omega
  have hsub : (Finset.range Q).biUnion (fun a ↦ (Finset.Ico (a * P) ((a + 1) * P)).filter (fun q ↦
      ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)) ⊆
      (Finset.range r).filter (fun q ↦
        ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u) := by
    intro q hq; rw [Finset.mem_biUnion] at hq; obtain ⟨a, ha, hqa⟩ := hq
    rw [Finset.mem_range] at ha; rw [Finset.mem_filter, Finset.mem_Ico] at hqa
    have haQ : (a + 1) * P ≤ Q * P := Nat.mul_le_mul_right P (by omega : a + 1 ≤ Q)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hqa.1.2 (haQ.trans hQ_le)),
      hqa.2⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne ↦ hdisj ha₁ ha₂ hne)]
  have hcard : ∀ a ∈ Finset.range Q,
      ((Finset.Ico (a * P) ((a + 1) * P)).filter (fun q ↦
        ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)).card =
        b ^ (k - j - n) := fun a ha ↦ by
    rw [Finset.mem_range] at ha
    have haQ : (a + 1) * P ≤ Q * P := Nat.mul_le_mul_right P (by omega : a + 1 ≤ Q)
    let M : ℕ := b ^ (k - 1) + a * P
    have hshift : ((Finset.Ico (a * P) ((a + 1) * P)).filter (fun q ↦
        ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)).card =
        ((Finset.Ico M (M + P)).filter
          (fun m ↦ ∀ u : Fin n, (m / b ^ (k - 1 - j - u.val)) % b = (w u).val)).card := by
      refine Finset.card_bij (fun q _ ↦ b ^ (k - 1) + q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_Ico] at hq
        have hq_lt := lt_of_lt_of_le (lt_of_lt_of_le hq.1.2 (haQ.trans hQ_le)) hr
        have hq_hi : q < a * P + P := by rw [Nat.add_mul, Nat.one_mul] at hq; exact hq.1.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [M]; omega, by dsimp [M]; omega⟩,
          fun u ↦ ?_⟩
        have hdig := champernowneSeq_block_digit hb hk hq_lt (j := j + u.val) (by omega)
        rw [show champBlockStart b k + q * k + (j + u.val) =
          champBlockStart b k + q * k + j + u.val by omega,
          show k - 1 - (j + u.val) = k - 1 - j - u.val by omega] at hdig
        rw [← hdig, hq.2 u]
      · rw [Finset.mem_filter, Finset.mem_Ico] at hm
        have hm_lo : b ^ (k - 1) ≤ m := by dsimp [M] at hm; omega
        refine ⟨m - b ^ (k - 1), ?_, by omega⟩
        have h1 : m - b ^ (k - 1) < (a + 1) * P := by dsimp [M] at hm; rw [Nat.succ_mul]; omega
        have hq_lt := lt_of_lt_of_le h1 (haQ.trans hQ_le |>.trans hr)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [M] at hm; omega, by
          dsimp [M] at hm; rw [Nat.succ_mul]; omega⟩, fun u ↦ Fin.ext ?_⟩
        have hdig := champernowneSeq_block_digit hb hk hq_lt (j := j + u.val) (by omega)
        rw [show champBlockStart b k + (m - b ^ (k - 1)) * k + (j + u.val) =
          champBlockStart b k + (m - b ^ (k - 1)) * k + j + u.val by omega,
          show k - 1 - (j + u.val) = k - 1 - j - u.val by omega] at hdig
        rw [hdig, Nat.add_sub_cancel' hm_lo]; exact hm.2 u
    rw [hshift]; exact card_filter_period_Ico hb hjn w M
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma card_filter_block_subset {b k n r : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hr : r ≤ (b - 1) * b ^ (k - 1)) (w : Fin n → Fin b) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, j + n ≤ k) :
    ∑ j ∈ J, (r / b ^ (k - j)) * b ^ (k - j - n) ≤
      ((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card := by
  let S := (Finset.range r ×ˢ J).filter fun qj ↦
    ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + qj.1 * k + qj.2 + u.val) = w u
  have hS_inj : ∀ x ∈ S, ∀ y ∈ S,
      champBlockStart b k + x.1 * k + x.2 = champBlockStart b k + y.1 * k + y.2 → x = y := by
    intro x hx y hy heq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    have hx_j : x.2 < k := by have := hJ x.2 hx.1.2; omega
    have hy_j : y.2 < k := by have := hJ y.2 hy.1.2; omega
    have hxy : x.1 * k + x.2 = y.1 * k + y.2 := by omega
    have h2 : x.2 = y.2 := by
      have := congrArg (· % k) hxy
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hx_j, Nat.mod_eq_of_lt hy_j] using this
    exact Prod.ext (by nlinarith) h2
  have hS_le : S.card ≤ ((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
      (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card := by
    refine Finset.card_le_card_of_injOn (fun qj ↦ champBlockStart b k + qj.1 * k + qj.2)
      (fun qj hqj ↦ ?_) hS_inj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqj
    have hj_lt : qj.2 < k := by have := hJ qj.2 hqj.1.2; omega
    have hbound : qj.1 * k + qj.2 < r * k := by nlinarith
    dsimp only; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hqj.2⟩)
  refine le_trans ?_ hS_le
  have hsum_eq : ∑ j ∈ J, ((Finset.range r).filter (fun q ↦
      ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)).card =
      S.card := by
    have h_bij : ∀ j ∈ J, ((Finset.range r).filter (fun q ↦
        ∀ u : Fin n, champernowneSeq b hb (champBlockStart b k + q * k + j + u.val) = w u)).card =
        (S.filter (fun qj ↦ qj.2 = j)).card := fun j hj ↦
      Finset.card_bij (fun q _ ↦ (q, j))
        (fun q hq ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hq.1, hj⟩, hq.2⟩, rfl⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
        (fun qj hqj ↦ by
          rw [Finset.mem_filter] at hqj; obtain ⟨hqjS, rfl⟩ := hqj
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqjS
          exact ⟨qj.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqjS.1.1, hqjS.2⟩, rfl⟩)
    rw [Finset.sum_congr rfl h_bij]
    exact (Finset.card_eq_sum_card_fiberwise (s := S) (t := J) (f := Prod.snd)
      (fun qj hqj ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hqj).1).2)).symm
  rw [← hsum_eq]; exact Finset.sum_le_sum fun j hj ↦ card_filter_block_offset hb hk (hJ j hj) hr w

/-- Lower bound on matches of `w` inside the full $k$-th block ($k \ge n + 1$). -/
theorem card_filter_fullBlock {b k n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (hk : n + 1 ≤ k)
    (w : Fin n → Fin b) :
    (k - n) * (b - 1) * b ^ (k - 1 - n) ≤
      ((Finset.Ico (champBlockStart b k) (champBlockStart b (k + 1))).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card := by
  have hsub := card_filter_block_subset (b := b) (k := k) (n := n)
    (r := (b - 1) * b ^ (k - 1)) hb (by omega) hn le_rfl w (Finset.Ico 1 (k - n + 1))
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; omega)
  rw [show champBlockStart b k + (b - 1) * b ^ (k - 1) * k = champBlockStart b (k + 1) by
    rw [champBlockStart_succ, champBlockLen_def]; ring] at hsub
  refine le_trans ?_ hsub
  have hterm : ∀ j ∈ Finset.Ico 1 (k - n + 1),
      ((b - 1) * b ^ (k - 1) / b ^ (k - j)) * b ^ (k - j - n) = (b - 1) * b ^ (k - 1 - n) := by
    intro j hj; rw [Finset.mem_Ico] at hj
    have hpow : b ^ (k - 1) = b ^ (j - 1) * b ^ (k - j) := by
      rw [← pow_add, show j - 1 + (k - j) = k - 1 by omega]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by omega)),
      Nat.mul_assoc, ← pow_add, show j - 1 + (k - j - n) = k - 1 - n by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
    show k - n + 1 - 1 = k - n by omega, Nat.mul_assoc]

/-- Lower bound on matches of `w` summed across full blocks $K_0 \le m < k$. -/
theorem card_filter_blocks_Ico {b K₀ k n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n) (hK₀ : n + 1 ≤ K₀)
    (hk : K₀ ≤ k) (w : Fin n → Fin b) :
    (K₀ - n) * (champBlockStart b k - champBlockStart b K₀) ≤
      K₀ * ((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card * b ^ n := by
  have hdisj : Set.PairwiseDisjoint (Finset.Ico K₀ k : Set ℕ)
      (fun m ↦ (Finset.Ico (champBlockStart b m) (champBlockStart b (m + 1))).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)) := by
    intro m₁ _ m₂ _ hne S hS₁ hS₂ i hi
    have h₁ := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS₁ hi)).1
    have h₂ := Finset.mem_Ico.mp (Finset.mem_filter.mp (hS₂ hi)).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := champBlockStart_mono b hlt; rw [Nat.succ_eq_add_one] at this; omega
    · have := champBlockStart_mono b hgt; rw [Nat.succ_eq_add_one] at this; omega
  have hsub : (Finset.Ico K₀ k).biUnion (fun m ↦
      (Finset.Ico (champBlockStart b m) (champBlockStart b (m + 1))).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)) ⊆
      (Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u) := by
    intro i hi; rw [Finset.mem_biUnion] at hi; obtain ⟨m, hm, him⟩ := hi
    rw [Finset.mem_Ico] at hm; rw [Finset.mem_filter, Finset.mem_Ico] at him
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le him.1.2 (champBlockStart_mono b hm.2)), him.2⟩
  have hsum_le : ∑ m ∈ Finset.Ico K₀ k, (m - n) * (b - 1) * b ^ (m - 1 - n) ≤
      ((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card := by
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_biUnion (fun m₁ hm₁ m₂ hm₂ hne ↦ hdisj hm₁ hm₂ hne)]
    exact Finset.sum_le_sum fun m hm ↦ card_filter_fullBlock hb hn
      (by rw [Finset.mem_Ico] at hm; omega) w
  have hdiff_eq : champBlockStart b k - champBlockStart b K₀ =
      ∑ m ∈ Finset.Ico K₀ k, champBlockLen b m := by
    rw [champBlockStart_def, champBlockStart_def, ← Finset.sum_range_add_sum_Ico _ hk]; omega
  rw [hdiff_eq, Finset.mul_sum]
  refine le_trans ?_ (Nat.mul_le_mul_right (b ^ n) (Nat.mul_le_mul_left K₀ hsum_le))
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  have hpow : b ^ (m - 1 - n) * b ^ n = b ^ (m - 1) := by
    rw [← pow_add, show m - 1 - n + n = m - 1 by omega]
  have hkm : (K₀ - n) * m ≤ K₀ * (m - n) := by
    zify [show n ≤ K₀ by omega, show n ≤ m by omega]
    nlinarith [show (K₀ : ℤ) ≤ m by exact_mod_cast hm.1]
  rw [champBlockLen_def]
  calc (K₀ - n) * (m * (b - 1) * b ^ (m - 1)) = ((K₀ - n) * m) * ((b - 1) * b ^ (m - 1)) := by ring
    _ ≤ (K₀ * (m - n)) * ((b - 1) * b ^ (m - 1)) := Nat.mul_le_mul_right _ hkm
    _ = K₀ * ((m - n) * (b - 1) * (b ^ (m - 1 - n) * b ^ n)) := by rw [hpow]; ring
    _ = K₀ * ((m - n) * (b - 1) * b ^ (m - 1 - n)) * b ^ n := by ring

private lemma geom_sum_le_pow {b M : ℕ} (hb : 2 ≤ b) : ∑ t ∈ Finset.range M, b ^ t ≤ b ^ M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, pow_succ]; have := Nat.mul_le_mul_left (b ^ M) hb; omega

private lemma blockStart_ge_of_three_le {b k : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) :
    k * 2 ^ (k - 3) ≤ champBlockStart b k := by
  have hlen : champBlockLen b (k - 1) ≤ champBlockStart b k := by
    nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ k)]; rw [champBlockStart_succ]; omega
  refine le_trans ?_ hlen; rw [champBlockLen_def, show k - 1 - 1 = k - 2 by omega]
  have hpow2 := Nat.mul_le_mul (Nat.le_mul_of_pos_right (k - 1) (by omega : 0 < b - 1))
    (Nat.pow_le_pow_left hb (k - 2))
  calc k * 2 ^ (k - 3) ≤ 2 * (k - 1) * 2 ^ (k - 3) := Nat.mul_le_mul_right _ (by omega)
    _ = (k - 1) * (2 * 2 ^ (k - 3)) := by ring
    _ = (k - 1) * 2 ^ (k - 2) := by rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
    _ ≤ (k - 1) * (b - 1) * b ^ (k - 2) := hpow2

private lemma champBlockStart_strictMono_one {b : ℕ} (hb : 2 ≤ b) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) : champBlockStart b k₁ < champBlockStart b k₂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt
  have hmono : champBlockStart b (k₁ + 1) ≤ champBlockStart b k₂ := by
    rw [hd, Nat.succ_eq_add_one]; exact champBlockStart_mono b (Nat.le_add_right (k₁ + 1) d)
  rw [champBlockStart_succ] at hmono
  have hlen : 1 ≤ champBlockLen b k₁ := by
    rw [champBlockLen_def]
    have := Nat.mul_pos hk₁ (by omega : 0 < b - 1); have := Nat.one_le_pow (k₁ - 1) b (by omega)
    nlinarith
  omega

private lemma eventually_div_nat_le (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, C / (k : ℝ) ≤ η :=
  eventually_atTop.mp ((tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hη))

private lemma eventually_inv_pow_sub_le {b : ℕ} (hb : 2 ≤ b) (a : ℕ) (c : ℝ) {η : ℝ}
    (hη : 0 < η) : ∃ K : ℕ, ∀ k ≥ K, c / (b : ℝ) ^ (k - a) ≤ η := by
  have hb_inv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hpow : Tendsto (fun t : ℕ ↦ (b : ℝ)⁻¹ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb_inv_lt
  have hlim : Tendsto (fun k : ℕ ↦ c * (b : ℝ)⁻¹ ^ (k - a)) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (hpow.comp (tendsto_sub_atTop_nat a))
  rw [mul_zero] at hlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hη))
  exact ⟨K, fun k hk ↦ by simpa [div_eq_mul_inv, inv_pow] using hK k hk⟩

private lemma full_blocks_real_bound {b K₀ k n : ℕ} {δ : ℝ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hK₀_ge : n + 1 ≤ K₀) (hk_ge : K₀ ≤ k) (hK₀_bound : (n : ℝ) / (K₀ : ℝ) ≤ δ)
    (w : Fin n → Fin b) :
    (1 - δ) * ((champBlockStart b k - champBlockStart b K₀ : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤
      (((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ) := by
  let fullCnt := ((Finset.range (champBlockStart b k)).filter
    (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card
  have hcast : ((K₀ - n : ℕ) : ℝ) * ((champBlockStart b k - champBlockStart b K₀ : ℕ) : ℝ) ≤
      (K₀ : ℝ) * (fullCnt : ℝ) * (b : ℝ) ^ n := by
    exact_mod_cast card_filter_blocks_Ico hb hn hK₀_ge hk_ge w
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hcoef : 1 - δ ≤ ((K₀ - n : ℕ) : ℝ) / (K₀ : ℝ) := by
    rw [Nat.cast_sub (by omega : n ≤ K₀), sub_div, div_self hK₀_pos.ne']; linarith
  have hdiv : ((K₀ - n : ℕ) : ℝ) / (K₀ : ℝ) *
      ((champBlockStart b k - champBlockStart b K₀ : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤ (fullCnt : ℝ) := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hbn_pos, div_mul_eq_mul_div, div_le_iff₀ hK₀_pos]
    exact hcast.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) (by positivity)).trans hdiv

private lemma champ_small_tail_real_bound {b B k n N s : ℕ} {δ : ℝ} (hb : 2 ≤ b) (hk_ge2 : 2 ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k - 1) (hB_le : B ≤ champBlockStart b k)
    (hk_lo : champBlockStart b k ≤ N) (hN_pos : 0 < N)
    (hr_small : (N - champBlockStart b k) / k < b ^ (k - 1 - s))
    (hS₁ : (2 : ℝ) / (b : ℝ) ^ (s - 1) ≤ δ / 2) (hN_B : (B : ℝ) / (N : ℝ) ≤ δ / 2)
    (hδ1 : δ ≤ 1) (w : Fin n → Fin b)
    (hfull_real : (1 - δ) * ((champBlockStart b k - B : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤
      (((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ)) :
    (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n ≤
      (subwordCount (champernowneSeq b hb) w N : ℝ) / (N : ℝ) := by
  let r := (N - champBlockStart b k) / k; let rem := (N - champBlockStart b k) % k
  have hdm : r * k + rem = N - champBlockStart b k := by
    dsimp [r, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hrem_lt : rem < k := Nat.mod_lt _ (by omega)
  have htail_bound : N - champBlockStart b k < k * b ^ (k - 1 - s) := by
    have h1 : r * k + rem < (r + 1) * k := by nlinarith
    have h2 : (r + 1) * k ≤ b ^ (k - 1 - s) * k := Nat.mul_le_mul_right k hr_small
    rw [Nat.mul_comm (b ^ (k - 1 - s)) k] at h2; omega
  have hpow_sum : b ^ (k - 1 - s) * b ^ (s - 1) = b ^ (k - 2) := by
    rw [← pow_add, show k - 1 - s + (s - 1) = k - 2 by omega]
  have hlen_le : k * b ^ (k - 2) ≤ 2 * champBlockLen b (k - 1) := by
    rw [champBlockLen_def, show k - 1 - 1 = k - 2 by omega]
    have h1b := Nat.mul_le_mul_right (b ^ (k - 2)) (Nat.le_mul_of_pos_right (k - 1)
      (by omega : 0 < b - 1))
    calc k * b ^ (k - 2) ≤ 2 * (k - 1) * b ^ (k - 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((k - 1) * b ^ (k - 2)) := by ring
      _ ≤ 2 * ((k - 1) * (b - 1) * b ^ (k - 2)) := Nat.mul_le_mul_left 2 h1b
  have hlen_start : champBlockLen b (k - 1) ≤ champBlockStart b k := by
    nth_rw 2 [← Nat.sub_add_cancel (by omega : 1 ≤ k)]; rw [champBlockStart_succ]; omega
  have htail_nat : (N - champBlockStart b k) * b ^ (s - 1) ≤ 2 * N := calc
    (N - champBlockStart b k) * b ^ (s - 1) ≤ (k * b ^ (k - 1 - s)) * b ^ (s - 1) :=
      Nat.mul_le_mul_right _ htail_bound.le
    _ = k * b ^ (k - 2) := by rw [mul_assoc, hpow_sum]
    _ ≤ 2 * champBlockLen b (k - 1) := hlen_le
    _ ≤ 2 * champBlockStart b k := Nat.mul_le_mul_left 2 hlen_start
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 hk_lo
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have htail_div : ((N - champBlockStart b k : ℕ) : ℝ) / (N : ℝ) ≤ δ / 2 := by
    have hbs_pos : (0 : ℝ) < (b : ℝ) ^ (s - 1) := by positivity
    have hcast : ((N - champBlockStart b k : ℕ) : ℝ) * (b : ℝ) ^ (s - 1) ≤ 2 * (N : ℝ) := by
      exact_mod_cast htail_nat
    exact ((div_le_div_iff₀ hNpos hbs_pos).mpr (by linarith)).trans hS₁
  have hblock_ratio : 1 - δ ≤ ((champBlockStart b k - B : ℕ) : ℝ) / (N : ℝ) := by
    have hcast_eq : ((champBlockStart b k - B : ℕ) : ℝ) +
        ((N - champBlockStart b k : ℕ) : ℝ) + (B : ℝ) = (N : ℝ) := by
      exact_mod_cast (show champBlockStart b k - B + (N - champBlockStart b k) + B = N by omega)
    have hdiv_eq : ((champBlockStart b k - B : ℕ) : ℝ) / (N : ℝ) +
        ((N - champBlockStart b k : ℕ) : ℝ) / (N : ℝ) + (B : ℝ) / (N : ℝ) = 1 := by
      rw [← add_div, ← add_div, hcast_eq, div_self hNpos.ne']
    linarith
  have hfull_le : ((Finset.range (champBlockStart b k)).filter
      (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card ≤
      subwordCount (champernowneSeq b hb) w N := by
    rw [subwordCount_def]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk_lo))
  rw [le_div_iff₀ hNpos]
  have h1 : (1 - δ) * (N : ℝ) ≤ ((champBlockStart b k - B : ℕ) : ℝ) :=
    (le_div_iff₀ hNpos).mp hblock_ratio
  have h2 : 0 ≤ (1 - δ) * (b : ℝ)⁻¹ ^ n := mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
  calc (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n * (N : ℝ) =
        ((1 - δ) * (N : ℝ)) * ((1 - δ) * (b : ℝ)⁻¹ ^ n) := by ring
    _ ≤ ((champBlockStart b k - B : ℕ) : ℝ) * ((1 - δ) * (b : ℝ)⁻¹ ^ n) :=
      mul_le_mul_of_nonneg_right h1 h2
    _ = (1 - δ) * ((champBlockStart b k - B : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n := by ring
    _ ≤ _ := hfull_real
    _ ≤ (subwordCount (champernowneSeq b hb) w N : ℝ) := Nat.cast_le.mpr hfull_le

private lemma champ_large_tail_real_bound {b k n r s : ℕ} {δ : ℝ} (hb : 2 ≤ b) (hk1 : 1 ≤ k)
    (hn : 1 ≤ n) (hs2 : 2 ≤ s) (h2s : 2 * s ≤ k - n)
    (hr_le : r ≤ (b - 1) * b ^ (k - 1)) (hr_ge : b ^ (k - 1 - s) ≤ r)
    (hdiv_bound : (n : ℝ) / (k : ℝ) + 2 * (s : ℝ) / (k : ℝ) + 1 / (b : ℝ) ^ (s - 2) ≤ δ)
    (w : Fin n → Fin b) :
    (1 - δ) * ((r * k : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤
      (((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ) := by
  let J : Finset ℕ := Finset.Icc (2 * s) (k - n)
  have hJ : ∀ j ∈ J, j + n ≤ k := fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
  let partCnt := ((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
    (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card
  let err : ℕ := ∑ j ∈ J, b ^ (k - j)
  have hpart_sum := card_filter_block_subset hb hk1 hn hr_le w J hJ
  have hpart_nat : (k - n - 2 * s) * r ≤ partCnt * b ^ n + err := by
    have hcard_J : k - n - 2 * s ≤ J.card := by dsimp [J]; rw [Nat.card_Icc]; omega
    have hstep : ∀ j ∈ J, r ≤ ((r / b ^ (k - j)) * b ^ (k - j - n)) * b ^ n + b ^ (k - j) := by
      intro j hj; have hjn := hJ j hj
      have hpow : b ^ (k - j - n) * b ^ n = b ^ (k - j) := by
        rw [← pow_add, show k - j - n + n = k - j by omega]
      rw [mul_assoc, hpow]
      have hrem_lt_P := Nat.mod_lt r (Nat.pow_pos (by omega) : 0 < b ^ (k - j))
      have hdm := Nat.div_add_mod r (b ^ (k - j)); rw [Nat.mul_comm] at hdm; omega
    calc (k - n - 2 * s) * r ≤ J.card * r := Nat.mul_le_mul_right r hcard_J
      _ = ∑ _j ∈ J, r := by simp
      _ ≤ ∑ j ∈ J, (((r / b ^ (k - j)) * b ^ (k - j - n)) * b ^ n + b ^ (k - j)) :=
        Finset.sum_le_sum hstep
      _ = (∑ j ∈ J, (r / b ^ (k - j)) * b ^ (k - j - n)) * b ^ n + err := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ partCnt * b ^ n + err := Nat.add_le_add_right (Nat.mul_le_mul_right _ hpart_sum) err
  have herr_nat : err * b ^ (s - 2) ≤ r := by
    have hinj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, k - j₁ = k - j₂ → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [Finset.mem_Icc] at hj₁ hj₂; omega
    have himg : err ≤ ∑ t ∈ Finset.range (k - 2 * s + 1), b ^ t := by
      dsimp [err]; rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset fun t ht ↦ ?_
      rw [Finset.mem_image] at ht; obtain ⟨j, hj, rfl⟩ := ht
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    have hpow_eq : b ^ (k - 2 * s + 1) * b ^ (s - 2) = b ^ (k - 1 - s) := by
      rw [← pow_add, show k - 2 * s + 1 + (s - 2) = k - 1 - s by omega]
    exact (Nat.mul_le_mul_right _ (himg.trans (geom_sum_le_pow hb))).trans (hpow_eq ▸ hr_ge)
  have hcast1 : ((k - n - 2 * s : ℕ) : ℝ) * (r : ℝ) ≤ (partCnt : ℝ) * (b : ℝ) ^ n + (err : ℝ) := by
    exact_mod_cast hpart_nat
  have hcast2 : (err : ℝ) * (b : ℝ) ^ (s - 2) ≤ (r : ℝ) := by exact_mod_cast herr_nat
  have hbs2_pos : (0 : ℝ) < (b : ℝ) ^ (s - 2) := by positivity
  have herr_le : (err : ℝ) ≤ (r : ℝ) / (b : ℝ) ^ (s - 2) := (le_div_iff₀ hbs2_pos).mpr hcast2
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hk_div : 1 - δ ≤ ((k - n - 2 * s : ℕ) : ℝ) / (k : ℝ) - 1 / (b : ℝ) ^ (s - 2) := by
    rw [Nat.cast_sub (by omega : 2 * s ≤ k - n), Nat.cast_sub (by omega : n ≤ k),
      Nat.cast_mul, show ((2 : ℕ) : ℝ) = 2 by norm_num, sub_div, sub_div, div_self hkR_pos.ne']
    linarith
  have hrk : ((k - n - 2 * s : ℕ) : ℝ) / (k : ℝ) * ((r : ℝ) * (k : ℝ)) =
      ((k - n - 2 * s : ℕ) : ℝ) * (r : ℝ) := by field_simp [hkR_pos.ne']
  have hdiv_le : (r : ℝ) / (b : ℝ) ^ (s - 2) ≤ (1 / (b : ℝ) ^ (s - 2)) * ((r : ℝ) * (k : ℝ)) := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg r) (by exact_mod_cast hk1)) hbs2_pos.le
  have hmul : (1 - δ) * ((r : ℝ) * (k : ℝ)) ≤
      (((k - n - 2 * s : ℕ) : ℝ) / (k : ℝ) - 1 / (b : ℝ) ^ (s - 2)) * ((r : ℝ) * (k : ℝ)) :=
    mul_le_mul_of_nonneg_right hk_div (mul_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg k))
  conv_rhs at hmul => rw [sub_mul, hrk]
  have hmain : (1 - δ) * ((r * k : ℕ) : ℝ) ≤ (partCnt : ℝ) * (b : ℝ) ^ n := by
    rw [Nat.cast_mul]; linarith
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hbn_pos]; exact hmain

private lemma champ_large_tail_combine {b B k n N r rem : ℕ} {δ : ℝ} (hb : 2 ≤ b)
    (hB_le : B ≤ champBlockStart b k) (hk_lo : champBlockStart b k ≤ N) (hN_pos : 0 < N)
    (hdm : r * k + rem = N - champBlockStart b k) (hrem_lt : rem < k)
    (hk_div_N : (k : ℝ) / (N : ℝ) ≤ δ / 2) (hN_B : (B : ℝ) / (N : ℝ) ≤ δ / 2) (hδ1 : δ ≤ 1)
    (w : Fin n → Fin b)
    (hfull_real : (1 - δ) * ((champBlockStart b k - B : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤
      (((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ))
    (hpart_real : (1 - δ) * ((r * k : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n ≤
      (((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ)) :
    (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n ≤
      (subwordCount (champernowneSeq b hb) w N : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsplit_cnt :
      ((Finset.range (champBlockStart b k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card +
      ((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
        (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card ≤
      subwordCount (champernowneSeq b hb) w N := by
    have hdisj : Disjoint
        ((Finset.range (champBlockStart b k)).filter
          (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u))
        ((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
          (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)) := by
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      rw [Finset.mem_filter, Finset.mem_range] at hi₁
      rw [Finset.mem_filter, Finset.mem_Ico] at hi₂; omega
    rw [← Finset.card_union_of_disjoint hdisj, subwordCount_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    rcases Finset.mem_union.mp hi with hi | hi
    · rw [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact ⟨lt_of_lt_of_le hi.1 hk_lo, hi.2⟩
    · rw [Finset.mem_filter, Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi.2⟩
  have hrem_ratio : 1 - δ ≤
      (((champBlockStart b k - B : ℕ) : ℝ) + ((r * k : ℕ) : ℝ)) / (N : ℝ) := by
    have hcast_eq : ((champBlockStart b k - B : ℕ) : ℝ) + ((r * k : ℕ) : ℝ) +
        (rem : ℝ) + (B : ℝ) = (N : ℝ) := by
      exact_mod_cast (show (champBlockStart b k - B) + r * k + rem + B = N by omega)
    have hrem_le : (rem : ℝ) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrem_lt.le) hNpos.le
    have hdiv_eq : (((champBlockStart b k - B : ℕ) : ℝ) + ((r * k : ℕ) : ℝ)) / (N : ℝ) +
        (rem : ℝ) / (N : ℝ) + (B : ℝ) / (N : ℝ) = 1 := by
      rw [← add_div, ← add_div, hcast_eq, div_self hNpos.ne']
    linarith
  rw [le_div_iff₀ hNpos]
  have hsum_ge := (le_div_iff₀ hNpos).mp hrem_ratio
  have h12 : 0 ≤ (1 - δ) * (b : ℝ)⁻¹ ^ n := mul_nonneg (sub_nonneg.mpr hδ1) (by positivity)
  have hadd_real := _root_.add_le_add hfull_real hpart_real
  calc (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n * (N : ℝ) =
        ((1 - δ) * (N : ℝ)) * ((1 - δ) * (b : ℝ)⁻¹ ^ n) := by ring
    _ ≤ (((champBlockStart b k - B : ℕ) : ℝ) + ((r * k : ℕ) : ℝ)) *
          ((1 - δ) * (b : ℝ)⁻¹ ^ n) := mul_le_mul_of_nonneg_right hsum_ge h12
    _ = (1 - δ) * ((champBlockStart b k - B : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n +
          (1 - δ) * ((r * k : ℕ) : ℝ) * (b : ℝ)⁻¹ ^ n := by ring
    _ ≤ (((Finset.range (champBlockStart b k)).filter
          (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ) +
          (((Finset.Ico (champBlockStart b k) (champBlockStart b k + r * k)).filter
            (fun i ↦ ∀ u : Fin n, champernowneSeq b hb (i + u) = w u)).card : ℝ) := hadd_real
    _ ≤ (subwordCount (champernowneSeq b hb) w N : ℝ) := by exact_mod_cast hsplit_cnt

/-- **Champernowne's theorem**: for every base $b \ge 2$, the base-$b$ Champernowne sequence is
normal in base $b$. -/
theorem isNormalWordSeq_champernowneSeq {b : ℕ} (hb : 2 ≤ b) :
    IsNormalWordSeq (champernowneSeq b hb) := by
  refine isNormalWordSeq_of_lower_bound (by omega) fun n hn w ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htwo_δ_le : 2 * δ ≤ ε := by linarith [min_le_right (1 / 2) (ε / 2)]
  obtain ⟨K₁, hK₁⟩ := eventually_div_nat_le (n : ℝ) hδ_pos
  let K₀ : ℕ := max (n + 1) K₁
  have hK₀_ge : n + 1 ≤ K₀ := le_max_left _ _
  have hK₀_bound : (n : ℝ) / (K₀ : ℝ) ≤ δ := hK₁ K₀ (le_max_right _ _)
  let B : ℕ := champBlockStart b K₀
  obtain ⟨S₁, hS₁⟩ := eventually_inv_pow_sub_le hb 1 (2 : ℝ) (by positivity : 0 < δ / 2)
  obtain ⟨S₂, hS₂⟩ := eventually_div_nat_le (2 : ℝ) (by positivity : 0 < δ / 3)
  obtain ⟨S₃, hS₃⟩ := eventually_inv_pow_sub_le hb 2 (1 : ℝ) (by positivity : 0 < δ / 3)
  obtain ⟨Ka, hKa⟩ := eventually_div_nat_le (n : ℝ) (by positivity : 0 < δ / 3)
  obtain ⟨Kb, hKb⟩ := eventually_inv_pow_sub_le (b := 2) le_rfl 3 (1 : ℝ)
    (by positivity : 0 < δ / 2)
  obtain ⟨NB, hNB⟩ := eventually_div_nat_le (B : ℝ) (by positivity : 0 < δ / 2)
  let S₀ : ℕ := max (n + 3) (max S₁ (max (max 1 S₂) S₃))
  let K₂ : ℕ := max K₀ (max 3 (max (S₀ * S₀) (max Ka Kb)))
  refine eventually_atTop.mpr ⟨max 1 (max (champBlockStart b K₂) NB), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_start : champBlockStart b K₂ ≤ N :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hN
  have hN_B : (B : ℝ) / (N : ℝ) ≤ δ / 2 :=
    hNB N (le_trans ((le_max_right _ _).trans (le_max_right _ _)) hN)
  obtain ⟨k, hk1, hk_lo, hk_hi⟩ := exists_champBlockStart_le_lt hb N
  have hk_ge_K₂ : K₂ ≤ k := by
    by_contra hk_lt; have hlt : k + 1 ≤ K₂ := by omega
    rcases eq_or_lt_of_le hlt with heq | hlt'
    · rw [← heq] at hN_start; omega
    · have := champBlockStart_strictMono_one hb (by omega) hlt'; omega
  have hk_ge_K₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk_ge_K₂
  have hk_ge_3 : 3 ≤ k := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hk_ge_K₂
  have hk_ge_S₀ : S₀ * S₀ ≤ k :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hk_ge_K₂
  have hk_ge_Ka : Ka ≤ k := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))) hk_ge_K₂
  have hk_ge_Kb : Kb ≤ k := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))) hk_ge_K₂
  let s : ℕ := Nat.sqrt k
  have hs_ge_S₀ : S₀ ≤ s := Nat.le_sqrt.mpr hk_ge_S₀
  have hs_ge_n3 : n + 3 ≤ s := le_trans (le_max_left _ _) hs_ge_S₀
  have hs_ge_S₁ : S₁ ≤ s := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hs_ge_S₀
  have hs_ge_S₂ : max 1 S₂ ≤ s :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs_ge_S₀
  have hs_ge_S₃ : S₃ ≤ s :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hs_ge_S₀
  have h2s_le_kn : 2 * s ≤ k - n := by
    have h3s := Nat.mul_le_mul_right s (by omega : 3 ≤ s)
    have hsq : s * s ≤ k := Nat.sqrt_le k
    omega
  have hB_le_start : B ≤ champBlockStart b k := champBlockStart_mono b hk_ge_K₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hk_div_N : (k : ℝ) / (N : ℝ) ≤ δ / 2 := by
    have h1 : (k : ℝ) * (2 : ℝ) ^ (k - 3) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (blockStart_ge_of_three_le hb hk_ge_3) hk_lo
    have h2 : (k : ℝ) / (N : ℝ) ≤ 1 / (2 : ℝ) ^ (k - 3) := by
      rw [div_le_div_iff₀ hNpos (by positivity)]; linarith
    exact h2.trans (by simpa using hKb k hk_ge_Kb)
  have hfull_real := full_blocks_real_bound hb hn hK₀_ge hk_ge_K₀ hK₀_bound w
  let r : ℕ := (N - champBlockStart b k) / k; let rem : ℕ := (N - champBlockStart b k) % k
  have hdm : r * k + rem = N - champBlockStart b k := by
    dsimp [r, rem]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hrem_lt : rem < k := Nat.mod_lt _ (by omega)
  have hr_le : r ≤ (b - 1) * b ^ (k - 1) := by
    rw [champBlockStart_succ, champBlockLen_def] at hk_hi
    have hlen_lt : N - champBlockStart b k < k * ((b - 1) * b ^ (k - 1)) := by
      rw [← Nat.mul_assoc]; omega
    exact (Nat.lt_of_mul_lt_mul_left (by
      rw [Nat.mul_comm k]; exact (Nat.div_mul_le_self _ _).trans_lt hlen_lt)).le
  have hfin :
      (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n ≤ (subwordCount (champernowneSeq b hb) w N : ℝ) / (N : ℝ) →
      (b : ℝ)⁻¹ ^ n - ε ≤ (subwordCount (champernowneSeq b hb) w N : ℝ) / (N : ℝ) := by
    intro hbase
    have hb_inv_le : (b : ℝ)⁻¹ ≤ 1 :=
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))).le
    have hbn_le_one : (b : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) hb_inv_le
    have h1 : (1 - 2 * δ) * (b : ℝ)⁻¹ ^ n ≤ (1 - δ) * (1 - δ) * (b : ℝ)⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : 2 * δ * (b : ℝ)⁻¹ ^ n ≤ 2 * δ := mul_le_of_le_one_right (by positivity) hbn_le_one
    linarith
  refine hfin ?_
  by_cases hr_small : r < b ^ (k - 1 - s)
  · exact champ_small_tail_real_bound hb (by omega) (by omega) (by omega) hB_le_start hk_lo hN1
      hr_small (hS₁ s hs_ge_S₁) hN_B hδ1 w hfull_real
  · have hr_ge : b ^ (k - 1 - s) ≤ r := Nat.le_of_not_lt hr_small
    have h2s_div : 2 * (s : ℝ) / (k : ℝ) ≤ δ / 3 := by
      have hsq : (s : ℝ) * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sqrt_le k
      have hsR_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      exact ((div_le_div_iff₀ hkR_pos hsR_pos).mpr (by linarith)).trans
        (hS₂ s (le_trans (le_max_right _ _) hs_ge_S₂))
    have hdiv_bound : (n : ℝ) / (k : ℝ) + 2 * (s : ℝ) / (k : ℝ) + 1 / (b : ℝ) ^ (s - 2) ≤ δ := by
      linarith [hKa k hk_ge_Ka, h2s_div, hS₃ s hs_ge_S₃]
    exact champ_large_tail_combine hb hB_le_start hk_lo hN1 hdm hrem_lt hk_div_N hN_B hδ1 w
      hfull_real (champ_large_tail_real_bound hb hk1 hn (by omega) h2s_le_kn hr_le hr_ge
        hdiv_bound w)

/-- The $0$-prefixed base-$b$ Champernowne sequence is normal in base $b$ for every $b \ge 2$. -/
theorem isNormalWordSeq_champernowneZeroSeq {b : ℕ} (hb : 2 ≤ b) :
    IsNormalWordSeq (champernowneZeroSeq b hb) :=
  isNormalWordSeq_of_shift (k := 1) (by
    simpa [champernowneZeroSeq_succ] using isNormalWordSeq_champernowneSeq hb)

/-- Every finite word $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ b$ occurs at arbitrarily large
starting indices in `PaperLib.Nat.champernowneSeq b hb`. -/
theorem exists_ge_subword_champernowneSeq {b : ℕ} (hb : 2 ≤ b) {n : ℕ}
    (w : Fin n → Fin b) (M : ℕ) :
    ∃ i ≥ M, ∀ j : Fin n, champernowneSeq b hb (i + j) = w j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨M, le_rfl, fun j ↦ j.elim0⟩
  · have hlim := (isNormalWordSeq_iff _).mp (isNormalWordSeq_champernowneSeq hb) n hn w
    have hpos : (0 : ℝ) < (b : ℝ)⁻¹ ^ n := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds (half_lt_self hpos)))
    obtain ⟨N₂, hN₂⟩ := eventually_div_nat_le (M : ℝ) (half_pos hpos)
    let N : ℕ := max 1 (max N₁ N₂)
    have hNpos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    have hlt_real : (M : ℝ) < (subwordCount (champernowneSeq b hb) w N : ℝ) :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt
        (hN₂ N (le_trans (le_max_right _ _) (le_max_right _ _)))
        (hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hlt_nat : M < subwordCount (champernowneSeq b hb) w N := by exact_mod_cast hlt_real
    by_contra hnone; push Not at hnone
    have hsub : (Finset.range N).filter (fun i ↦ ∀ j : Fin n, champernowneSeq b hb (i + j) = w j) ⊆
        (Finset.range M).filter (fun i ↦ ∀ j : Fin n, champernowneSeq b hb (i + j) = w j) := by
      intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
      refine ⟨?_, hi.2⟩; by_contra hiM
      obtain ⟨j, hj⟩ := hnone i (Nat.le_of_not_lt hiM); exact hj (hi.2 j)
    have hle := (Finset.card_le_card hsub).trans (subwordCount_le _ _ M)
    rw [← subwordCount_def] at hle; omega

/-- Every finite word $w : \mathrm{Fin}\ n \to \mathrm{Fin}\ b$ occurs in
`PaperLib.Nat.champernowneSeq b hb`. -/
theorem exists_mem_subword_champernowneSeq {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (w : Fin n → Fin b) :
    ∃ i : ℕ, ∀ j : Fin n, champernowneSeq b hb (i + j) = w j := by
  obtain ⟨i, _, hi⟩ := exists_ge_subword_champernowneSeq hb w 0; exact ⟨i, hi⟩

end ChampernowneProof

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Initial eight binary digits of `PaperLib.Nat.champernowneSeq 2`, corresponding to `1, 2, 3, 4`
(`1, 1, 0, 1, 1, 1, 0, 0`). -/
theorem champernowneSeq_two_values :
    (List.range 8).map (champernowneSeq 2 (by omega)) = [1, 1, 0, 1, 1, 1, 0, 0] := by decide

/-- Initial thirteen decimal digits of `PaperLib.Nat.champernowneSeq 10`, corresponding to
`1, ..., 11` (`1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1`). -/
theorem champernowneSeq_ten_values :
    (List.range 13).map (champernowneSeq 10 (by omega)) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1] := by decide

/-- Initial fourteen decimal digits of `PaperLib.Nat.champernowneZeroSeq 10`, corresponding to
`0, 1, ..., 11` (`0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1`). -/
theorem champernowneZeroSeq_ten_values :
    (List.range 14).map (champernowneZeroSeq 10 (by omega)) =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1] := by decide

/-- The binary Champernowne sequence is normal in base $2$. -/
theorem isNormalWordSeq_champernowneSeq_two : IsNormalWordSeq (champernowneSeq 2 (by omega)) :=
  isNormalWordSeq_champernowneSeq (by omega)

/-- The decimal Champernowne sequence is normal in base $10$. -/
theorem isNormalWordSeq_champernowneSeq_ten : IsNormalWordSeq (champernowneSeq 10 (by omega)) :=
  isNormalWordSeq_champernowneSeq (by omega)

/-- The all-zero binary sequence is not normal in base $2$. -/
theorem not_isNormalWordSeq_zero_two : ¬ IsNormalWordSeq (fun _ ↦ (0 : Fin 2)) :=
  not_isNormalWordSeq_zero (by omega)

/-- The all-zero decimal sequence is not normal in base $10$. -/
theorem not_isNormalWordSeq_zero_ten : ¬ IsNormalWordSeq (fun _ ↦ (0 : Fin 10)) :=
  not_isNormalWordSeq_zero (by omega)

end Witnesses

end PaperLib.Nat
