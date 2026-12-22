/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.Normal
public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.NumberTheory.NormalNumber.ChampernowneSeq

/-!
# Pillai's Equivalence and Base-`b` Champernowne Constants

This module proves Pillai's word-frequency equivalence between Borel normality on `ℕ → Fin b`
(`InfiniteWord.IsNormal`, `PaperLib.Nat.IsNormalWordSeq`) and real base-`b` normality
(`Real.IsNormalInBase` applied to greedy fractional digits), and constructs Champernowne's real
constant `PaperLib.Real.champernowneConst b hb` for every integer base `b ≥ 2` from the canonical
digit stream `PaperLib.Nat.champernowneSeq b hb`
(`PaperLib.NumberTheory.NormalNumber.ChampernowneSeq`), proving that
`PaperLib.Real.champernowneConst b hb` is normal in base `b` and irrational.

## Main definitions

* `PaperLib.Real.champernowneConst`: the base-`b` Champernowne real constant for `b ≥ 2`.

## Main results

* `PaperLib.InfiniteWord.subwordCount_eq_wordOccurrenceCount_infPrefix`,
  `PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq`: equivalence of `InfiniteWord.IsNormal`
  and `PaperLib.Nat.IsNormalWordSeq` on `ℕ → Fin b`.
* `PaperLib.Real.IsNormalInBase.isNormal_digits_fract`,
  `PaperLib.Real.IsNormalInBase.isNormalWordSeq_digits_fract`,
  `PaperLib.Real.isNormalInBase_of_isNormalWordSeq`,
  `PaperLib.Real.isNormalInBase_iff_isNormalWordSeq`,
  `PaperLib.Real.isNormalInBase_iff_isNormal_digits_fract`: Pillai's characterization of
  `Real.IsNormalInBase` by finite-word asymptotic frequencies of `Real.digits (Int.fract α) b`.
* `PaperLib.Real.champernowneConst_def`, `PaperLib.Real.isProperDigits_champernowneSeq`,
  `PaperLib.Real.champernowneConst_pos`, `PaperLib.Real.champernowneConst_lt_one`,
  `PaperLib.Real.champernowneConst_mem_Ico`, `PaperLib.Real.champernowneConst_mem_Ioo`,
  `PaperLib.Real.digits_champernowneConst`, `PaperLib.Real.digits_fract_champernowneConst`:
  properness of `PaperLib.Nat.champernowneSeq`, `(0, 1)` bounds, and greedy digit recovery.
* `PaperLib.InfiniteWord.isNormal_champernowneSeq`,
  `PaperLib.Real.isNormalInBase_champernowneConst`,
  `PaperLib.Real.isNormalInBase_champernowneConst_ten`,
  `PaperLib.Real.isNormalInBase_champernowneConst_two`,
  `PaperLib.Real.irrational_champernowneConst`,
  `PaperLib.Real.champernowneSeq_ten_prefix_thirteen`,
  `PaperLib.Real.champernowneSeq_two_prefix_eight`: normality and irrationality of
  `PaperLib.Real.champernowneConst` for all `b ≥ 2` and concrete prefix checks.

## References

* É. Borel, *Les probabilités dénombrables et leurs applications arithmétiques*,
  Rend. Circ. Mat. Palermo **27** (1909), 247–271, doi:10.1007/bf03019651.
* D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
* S. S. Pillai, *On normal numbers*,
  Proc. Indian Acad. Sci. Sect. A **12** (1940), doi:10.1007/bf03173913.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman,
  *An Introduction to the Theory of Numbers*, 6th ed., Oxford Univ. Press, 2008,
  doi:10.1093/oso/9780199219858.001.0001.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia Math. Appl. **90**,
  Cambridge Univ. Press, 2002, doi:10.1017/cbo9781107326019.
* John M. Campbell, *Abelian-normal decimal expansions*, arXiv:2603.04396 (2026) (source
  licensed under CC BY 4.0).

## Tags

normal number, Pillai's criterion, Champernowne constant, Borel normality, irrationality
-/

public section

open InfiniteWord Real

/-!
### 1. Equivalence of `InfiniteWord.IsNormal`, `PaperLib.Nat.IsNormalWordSeq`, and
`Real.IsNormalInBase`
-/

namespace PaperLib.InfiniteWord

open Filter
open scoped Topology

/-- For a nonempty word `w : Fin n → α` (`1 ≤ n`), `PaperLib.Nat.subwordCount s w (N + 1 - n)`
agrees with `InfiniteWord.wordOccurrenceCount (List.ofFn w) (List.infPrefix s N)`. -/
theorem subwordCount_eq_wordOccurrenceCount_infPrefix {α : Type*} [DecidableEq α] {n : ℕ}
    (hn : 1 ≤ n) (s : ℕ → α) (w : Fin n → α) (N : ℕ) :
    PaperLib.Nat.subwordCount s w (N + 1 - n) =
      wordOccurrenceCount (List.ofFn w) (List.infPrefix s N) := by
  have hlen : (List.ofFn w).length = n := List.length_ofFn
  have hu : 1 ≤ (List.ofFn w).length := by omega
  rw [wordOccurrenceCount_infPrefix_eq_card_filter s N hu, hlen, PaperLib.Nat.subwordCount_def]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rw [List.infSlice_eq_ofFn, List.ofFn_inj, funext_iff]

private lemma tendsto_add_sub_nat_div_nat (n : ℕ) (f : ℕ → ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (f (N + 1 - n) : ℝ) / ((N + 1 - n : ℕ) : ℝ)) atTop (𝓝 L) :=
  h.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B + n, fun _ hN ↦ by omega⟩)

private lemma tendsto_div_nat_of_add_sub {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℕ) {L : ℝ}
    (h : Tendsto (fun N : ℕ ↦ (f (N + 1 - n) : ℝ) / ((N + 1 - n : ℕ) : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (f N : ℝ) / (N : ℝ)) atTop (𝓝 L) := by
  have hshift := h.comp (tendsto_add_atTop_nat (n - 1))
  refine hshift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hsub : N + (n - 1) + 1 - n = N := by omega
  dsimp only [Function.comp_def]
  rw [hsub]

/-- Borel normality `InfiniteWord.IsNormal` for `s : ℕ → Fin b` is equivalent to
`PaperLib.Nat.IsNormalWordSeq s`. -/
theorem isNormal_iff_isNormalWordSeq {b : ℕ} (s : ℕ → Fin b) :
    IsNormal s ↔ PaperLib.Nat.IsNormalWordSeq s := by
  rw [isNormal_iff_windowDenominator, PaperLib.Nat.isNormalWordSeq_iff]
  constructor
  · intro hs n hn w
    have hw := hs (List.ofFn w) (by simp [hn])
    simp only [List.length_ofFn, Fintype.card_fin, one_div, ← inv_pow] at hw
    refine tendsto_div_nat_of_add_sub hn (PaperLib.Nat.subwordCount s w) ?_
    refine hw.congr fun N ↦ ?_
    rw [subwordCount_eq_wordOccurrenceCount_infPrefix hn s w N]
  · intro hs u hu
    have hw := tendsto_add_sub_nat_div_nat u.length
      (PaperLib.Nat.subwordCount s fun t : Fin u.length ↦ u[t.val])
      (hs u.length hu fun t ↦ u[t.val])
    simp only [Fintype.card_fin, one_div, ← inv_pow]
    refine hw.congr fun N ↦ ?_
    rw [subwordCount_eq_wordOccurrenceCount_infPrefix hu, List.ofFn_getElem]

end PaperLib.InfiniteWord

namespace PaperLib.Real

open Filter
open scoped Topology

/-- If `α` is normal in base `b`, then its greedy base-`b` fractional digit sequence is a normal
infinite word in the sense of `InfiniteWord.IsNormal`. -/
theorem IsNormalInBase.isNormal_digits_fract {b : ℕ} [NeZero b] {α : ℝ} (hα : IsNormalInBase b α) :
    _root_.InfiniteWord.IsNormal (digits (Int.fract α) b) := by
  rw [_root_.InfiniteWord.isNormal_iff_windowDenominator]
  intro u hu
  let w : Fin u.length → Fin b := fun t ↦ u[t.val]
  have hwc := hα.tendsto_wordCount_div w
  have hsub_top : Tendsto (fun N : ℕ ↦ N + 1 - u.length) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B + u.length, fun _ hN ↦ by omega⟩
  have hshift := hwc.comp hsub_top
  simp only [Fintype.card_fin]
  refine hshift.congr fun N ↦ ?_
  have hwc_eq :
      _root_.InfiniteWord.wordOccurrenceCount u (List.infPrefix (digits (Int.fract α) b) N) =
        wordCount b α w (N + 1 - u.length) := by
    have h1 := PaperLib.InfiniteWord.subwordCount_eq_wordOccurrenceCount_infPrefix hu
      (digits (Int.fract α) b) w N
    have h2 : List.ofFn w = u := List.ofFn_getElem
    rw [h2] at h1
    rw [← h1, wordCount_eq_card_digits, PaperLib.Nat.subwordCount_def]
  dsimp only [Function.comp_def]
  rw [hwc_eq]

/-- If `α` is normal in base `b`, then its greedy base-`b` fractional digit sequence satisfies
`PaperLib.Nat.IsNormalWordSeq`. -/
theorem IsNormalInBase.isNormalWordSeq_digits_fract {b : ℕ} [NeZero b] {α : ℝ}
    (hα : IsNormalInBase b α) : PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b) :=
  (PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq (digits (Int.fract α) b)).mp
    (IsNormalInBase.isNormal_digits_fract hα)

/-- Pillai's word-frequency criterion for normality in base `b`: if `1 < b` (`[NeZero b]`) and
the greedy fractional digit sequence `Real.digits (Int.fract α) b` is normal as a sequence
(`PaperLib.Nat.IsNormalWordSeq`), then `α` is normal in base `b` (`Real.IsNormalInBase b α`). -/
theorem isNormalInBase_of_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ}
    (h : PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b)) : IsNormalInBase b α := by
  refine piatetskiShapiro_isNormalInBase hb (by positivity : (0 : ℝ) < 2) fun k hk w ↦ ?_
  have hlim : Tendsto (fun N : ℕ ↦ (wordCount b α w N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (b : ℝ) ^ k)) := by
    simpa only [wordCount_eq_card_digits, ← PaperLib.Nat.subwordCount_def, one_div, inv_pow] using
      (PaperLib.Nat.isNormalWordSeq_iff (digits (Int.fract α) b)).mp h k hk w
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / (b : ℝ) ^ k) (by positivity)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hdist := hN₀ N hN; rw [_root_.Real.dist_eq, abs_lt] at hdist
  have h2 : (1 : ℝ) / (b : ℝ) ^ k + 1 / (b : ℝ) ^ k = 2 / (b : ℝ) ^ k := by ring
  linarith

/-- Pillai's word-frequency characterization of normality in base `b` (`1 < b`, `[NeZero b]`):
`Real.IsNormalInBase b α` holds iff `PaperLib.Nat.IsNormalWordSeq (Real.digits (Int.fract α) b)`.
-/
theorem isNormalInBase_iff_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ} :
    IsNormalInBase b α ↔ PaperLib.Nat.IsNormalWordSeq (digits (Int.fract α) b) :=
  ⟨fun h ↦ IsNormalInBase.isNormalWordSeq_digits_fract h, isNormalInBase_of_isNormalWordSeq hb⟩

/-- Pillai's infinite-word characterization of normality in base `b` (`1 < b`, `[NeZero b]`):
`Real.IsNormalInBase b α` holds iff `InfiniteWord.IsNormal (Real.digits (Int.fract α) b)`. -/
theorem isNormalInBase_iff_isNormal_digits_fract {b : ℕ} [NeZero b] (hb : 1 < b) {α : ℝ} :
    IsNormalInBase b α ↔ _root_.InfiniteWord.IsNormal (digits (Int.fract α) b) :=
  (isNormalInBase_iff_isNormalWordSeq hb).trans
    (PaperLib.InfiniteWord.isNormal_iff_isNormalWordSeq _).symm

/-!
### 2. Base-`b` Champernowne Real Constants `PaperLib.Real.champernowneConst`
-/

/-- The base-`b` Champernowne real constant `PaperLib.Real.champernowneConst b hb ∈ (0, 1)` for
`b ≥ 2`, formed as the base-`b` radix expansion of `PaperLib.Nat.champernowneSeq b hb`. -/
@[expose]
noncomputable def champernowneConst (b : ℕ) (hb : 2 ≤ b) : ℝ :=
  ofDigits (PaperLib.Nat.champernowneSeq b hb)

/-- Definitional expansion of `PaperLib.Real.champernowneConst`. -/
theorem champernowneConst_def (b : ℕ) (hb : 2 ≤ b) :
    champernowneConst b hb = ofDigits (PaperLib.Nat.champernowneSeq b hb) := rfl

/-- The base-`b` Champernowne digit stream `PaperLib.Nat.champernowneSeq b hb` is proper (contains
infinitely many digits strictly less than `b - 1`). -/
theorem isProperDigits_champernowneSeq (b : ℕ) (hb : 2 ≤ b) :
    IsProperDigits (PaperLib.Nat.champernowneSeq b hb) := by
  rw [isProperDigits_iff]
  intro N
  obtain ⟨n, hn, h0⟩ :=
    PaperLib.Nat.exists_ge_subword_champernowneSeq hb (fun _ : Fin 1 ↦ (⟨0, by omega⟩ : Fin b)) N
  refine ⟨n, hn, ?_⟩
  have hval : (PaperLib.Nat.champernowneSeq b hb n : ℕ) = 0 := congrArg Fin.val (h0 0)
  omega

private lemma champernowneSeq_zero_val (b : ℕ) (hb : 2 ≤ b) :
    (PaperLib.Nat.champernowneSeq b hb 0 : ℕ) = 1 := by
  have hlen : (PaperLib.Nat.msbDigits b hb 1).length = 1 :=
    PaperLib.Nat.length_msbDigits_eq_of_mem_Ico hb le_rfl (by simp) (by simp; omega)
  have hdig :=
    PaperLib.Nat.champernowneSeq_add_length_eq_msbDigits_getElem b hb 0 0
      (by rw [hlen]; exact zero_lt_one)
  rw [PaperLib.Nat.champernownePrefix_zero, List.length_nil, zero_add] at hdig
  have hval :=
    PaperLib.Nat.msbDigits_getElem_val (b := b) (k := 1) (m := 1) (j := 0) hb le_rfl (by simp)
      (by simp; omega) zero_lt_one (by rw [hlen]; exact zero_lt_one)
  rw [← hdig] at hval
  simpa [Nat.mod_eq_of_lt (by omega : 1 < b)] using hval

/-- The base-`b` Champernowne constant is strictly positive. -/
theorem champernowneConst_pos (b : ℕ) (hb : 2 ≤ b) : 0 < champernowneConst b hb := by
  rw [champernowneConst_def]
  refine lt_of_le_of_ne (ofDigits_nonneg (PaperLib.Nat.champernowneSeq b hb)) fun h ↦ ?_
  have h0 := (ofDigits_eq_zero_iff.mp h.symm) 0
  have hc0 := champernowneSeq_zero_val b hb
  omega

/-- The base-`b` Champernowne constant is strictly less than `1`. -/
theorem champernowneConst_lt_one (b : ℕ) (hb : 2 ≤ b) : champernowneConst b hb < 1 :=
  ((isProperDigits_champernowneSeq b hb).ofDigits_mem_Ico (by omega)).2

/-- The base-`b` Champernowne constant lies in `Set.Ico 0 1`. -/
theorem champernowneConst_mem_Ico (b : ℕ) (hb : 2 ≤ b) :
    champernowneConst b hb ∈ Set.Ico (0 : ℝ) 1 :=
  (isProperDigits_champernowneSeq b hb).ofDigits_mem_Ico (by omega)

/-- The base-`b` Champernowne constant lies strictly in `Set.Ioo 0 1`. -/
theorem champernowneConst_mem_Ioo (b : ℕ) (hb : 2 ≤ b) :
    champernowneConst b hb ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨champernowneConst_pos b hb, champernowneConst_lt_one b hb⟩

/-- Greedy base-`b` digits of `PaperLib.Real.champernowneConst b hb` recover
`PaperLib.Nat.champernowneSeq b hb`. -/
theorem digits_champernowneConst (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    digits (champernowneConst b hb) b = PaperLib.Nat.champernowneSeq b hb :=
  digits_ofDigits_of_isProperDigits (by omega) (isProperDigits_champernowneSeq b hb)

/-- Greedy base-`b` digits of `Int.fract (PaperLib.Real.champernowneConst b hb)` recover
`PaperLib.Nat.champernowneSeq b hb`. -/
@[simp]
theorem digits_fract_champernowneConst (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    digits (Int.fract (champernowneConst b hb)) b = PaperLib.Nat.champernowneSeq b hb := by
  rw [Int.fract_eq_self.mpr (champernowneConst_mem_Ico b hb), digits_champernowneConst b hb]

end PaperLib.Real

namespace PaperLib.InfiniteWord

/-- For every integer base `b ≥ 2`, `PaperLib.Nat.champernowneSeq b hb` is a Borel-normal infinite
word. -/
theorem isNormal_champernowneSeq (b : ℕ) (hb : 2 ≤ b) :
    _root_.InfiniteWord.IsNormal (PaperLib.Nat.champernowneSeq b hb) :=
  (isNormal_iff_isNormalWordSeq _).mpr (PaperLib.Nat.isNormalWordSeq_champernowneSeq hb)

end PaperLib.InfiniteWord

namespace PaperLib.Real

/-- Champernowne's theorem (1933) for every integer base `b ≥ 2`:
`PaperLib.Real.champernowneConst b hb` is normal in base `b`. -/
theorem isNormalInBase_champernowneConst (b : ℕ) (hb : 2 ≤ b) :
    IsNormalInBase b (champernowneConst b hb) := by
  have : NeZero b := ⟨by omega⟩
  refine isNormalInBase_of_isNormalWordSeq (by omega) ?_
  rw [digits_fract_champernowneConst b hb]
  exact PaperLib.Nat.isNormalWordSeq_champernowneSeq hb

/-- Base-`10` Champernowne constant `C₁₀` is normal in base `10`. -/
theorem isNormalInBase_champernowneConst_ten :
    IsNormalInBase 10 (champernowneConst 10 (by decide)) :=
  isNormalInBase_champernowneConst 10 (by decide)

/-- Base-`2` Champernowne constant `C₂` is normal in base `2`. -/
theorem isNormalInBase_champernowneConst_two :
    IsNormalInBase 2 (champernowneConst 2 (by decide)) :=
  isNormalInBase_champernowneConst 2 (by decide)

/-- For every integer base `b ≥ 2`, `PaperLib.Real.champernowneConst b hb` is irrational. -/
theorem irrational_champernowneConst (b : ℕ) (hb : 2 ≤ b) :
    Irrational (champernowneConst b hb) := by
  intro hrat
  rcases hrat with ⟨q, hq⟩
  exact _root_.Rat.not_isNormalInBase b q (hq ▸ isNormalInBase_champernowneConst b hb)

/-- The first `13` post-decimal digits of `C₁₀` match `[1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1]`.
-/
theorem champernowneSeq_ten_prefix_thirteen :
    List.infPrefix (PaperLib.Nat.champernowneSeq 10 (by decide)) 13 =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1] := by
  decide

/-- The first `8` post-decimal binary digits of `C₂` match `[1, 1, 0, 1, 1, 1, 0, 0]`. -/
theorem champernowneSeq_two_prefix_eight :
    List.infPrefix (PaperLib.Nat.champernowneSeq 2 (by decide)) 8 =
      [1, 1, 0, 1, 1, 1, 0, 0] := by
  decide

end PaperLib.Real
