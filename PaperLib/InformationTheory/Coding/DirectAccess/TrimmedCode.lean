module

public import PaperLib.InformationTheory.Coding.DirectAccess.BinaryWord
public import PaperLib.InformationTheory.Entropy.SourceCoding

import Mathlib.Data.Finset.Max
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Trimmed Prefix-Free Codes and Optimal Prefix-Free Codes

Fixed-width binary index codes, Ryabko's length-bounded trimmed prefix-free codes
`PaperLib.InformationTheory.trimmedCode`, computable prefix decoders
(`PaperLib.InformationTheory.decodePrefixCode`, `PaperLib.InformationTheory.decodeTrimmedCode`),
existence of optimal prefix-free binary codes `PaperLib.InformationTheory.IsOptimalPrefixFreeCode`
on finite alphabets, and expected codeword length bounds.

## Main definitions

* `PaperLib.InformationTheory.fixedWidthCode`: fixed-width $\lceil \log_2 L \rceil$-bit binary
  index code on `Fin L`.
* `PaperLib.InformationTheory.trimmedCode`: Ryabko's length-bounded trimmed prefix-free code
  capping codeword lengths at $\lceil \log_2 L \rceil + 1$.
* `PaperLib.InformationTheory.decodePrefixCode`: computable streaming prefix decoder scanning
  `List.finRange L`.
* `PaperLib.InformationTheory.decodeTrimmedCode`: computable streaming decoder for trimmed codes.
* `PaperLib.InformationTheory.IsOptimalPrefixFreeCode`: minimum expected codeword length predicate
  for injective prefix-free binary codes on `Fin L`.
* `PaperLib.InformationTheory.encodeSeq`: concatenated codeword sequence encoding.

## Main results

* `PaperLib.InformationTheory.isPrefixFreeCode_fixedWidthCode`,
  `PaperLib.InformationTheory.expectedCodeLength_fixedWidthCode`: prefix-freeness and expected
  length of `fixedWidthCode`.
* `PaperLib.InformationTheory.IsPrefixFreeCode.trimmedCode`,
  `PaperLib.InformationTheory.length_trimmedCode_le_min`,
  `PaperLib.InformationTheory.length_trimmedCode_lt_of_gt`: prefix-freeness preservation and
  pointwise codeword length bounds for trimmed codes.
* `PaperLib.InformationTheory.decodePrefixCode_append`,
  `PaperLib.InformationTheory.decodeTrimmedCode_append`: computable streaming decoder round-trip
  theorems.
* `PaperLib.InformationTheory.expectedCodeLength_trimmedCode_le`,
  `PaperLib.InformationTheory.expectedCodeLength_trimmedCode_lt_iff`: non-strict expected-length
  overhead bound and exact strict-inequality characterization.
* `PaperLib.InformationTheory.exists_isPrefixFreeCode_shannon_bounds_fin`,
  `PaperLib.InformationTheory.exists_isPrefixFreeCode_shannon_le_fin`,
  `PaperLib.InformationTheory.exists_isOptimalPrefixFreeCode`,
  `PaperLib.InformationTheory.IsOptimalPrefixFreeCode.entropy_le_expectedCodeLength`,
  `PaperLib.InformationTheory.IsOptimalPrefixFreeCode.expectedCodeLength_le_entropy_add_one`,
  `PaperLib.InformationTheory.IsOptimalPrefixFreeCode.expectedCodeLength_lt_entropy_add_one`,
  `PaperLib.InformationTheory.IsOptimalPrefixFreeCode.trimmedCode_expectedCodeLength_le`,
  `PaperLib.InformationTheory.IsOptimalPrefixFreeCode.trimmedCode_expectedCodeLength_lt`: Shannon
  source-coding bounds, existence of optimal prefix-free codes on `Fin L`, and strict
  $< H_2(p) + 2$ trimmed expected-length bound.
* `PaperLib.InformationTheory.expectedCodeLength_pi_sum`,
  `PaperLib.InformationTheory.length_encodeSeq`, `PaperLib.InformationTheory.drop_encodeSeq`,
  `PaperLib.InformationTheory.decodePrefixCode_drop_encodeSeq`,
  `PaperLib.InformationTheory.decodeTrimmedCode_drop_encodeSeq`: product expectation additivity and
  streaming sequence concatenation/slicing round-trips.

## References

* B. Ya. Ryabko, *A fast on-line adaptive code*, IEEE Transactions on Information Theory **38**(4)
  (1992), 1400–1404, `doi:10.1109/18.144725`.
* C. E. Shannon, *A Mathematical Theory of Communication*, The Bell System Technical Journal
  **27**(3) (1948), 379–423, `doi:10.1002/j.1538-7305.1948.tb01338.x`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, `ISBN 978-0-521-19681-9`.
* Boris Ryabko, *Fast direct access to variable length codes*, arXiv:2107.14577 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Fixed-width index code -/

/-- Fixed-width $\lceil \log_2 L \rceil$-bit binary index code on `Fin L`. -/
def fixedWidthCode (L : ℕ) (i : Fin L) : List Bool :=
  PaperLib.Nat.binWord (Nat.clog 2 L) i.val

/-- Definitional unfolding of `fixedWidthCode`. -/
lemma fixedWidthCode_def (L : ℕ) (i : Fin L) :
    fixedWidthCode L i = PaperLib.Nat.binWord (Nat.clog 2 L) i.val := by rfl

/-- Every codeword of `fixedWidthCode L` has length `Nat.clog 2 L`. -/
@[simp, grind =] lemma length_fixedWidthCode (L : ℕ) (i : Fin L) :
    (fixedWidthCode L i).length = Nat.clog 2 L := by
  rw [fixedWidthCode_def, PaperLib.Nat.length_binWord]

private lemma fin_val_lt_two_pow_clog {L : ℕ} (i : Fin L) : i.val < 2 ^ Nat.clog 2 L :=
  lt_of_lt_of_le i.isLt (Nat.le_pow_clog Nat.one_lt_two L)

/-- `fixedWidthCode L` is an injective prefix-free binary code on `Fin L`. -/
theorem isPrefixFreeCode_fixedWidthCode (L : ℕ) : IsPrefixFreeCode (fixedWidthCode L) :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun i j hpref ↦ by
    by_contra hne
    rw [fixedWidthCode_def, fixedWidthCode_def] at hpref
    exact PaperLib.Nat.not_binWord_prefix (fin_val_lt_two_pow_clog i) (fin_val_lt_two_pow_clog j)
      (Fin.val_ne_iff.mpr hne) hpref

/-- Expected codeword length of `fixedWidthCode L` equals `Nat.clog 2 L`. -/
theorem expectedCodeLength_fixedWidthCode {L : ℕ} (p : PMF (Fin L)) :
    expectedCodeLength p (fun i ↦ (fixedWidthCode L i).length) = Nat.clog 2 L := by
  simp_rw [length_fixedWidthCode]
  exact expectedCodeLength_const p (Nat.clog 2 L)

/-! ### Trimmed prefix-free codes -/

/-- Ryabko's length-bounded trimmed code $C^{\mathrm{tr}}$: prefixes short codewords
($|c(i)| \le \lceil \log_2 L \rceil$) with `false` and replaces long codewords with
`true :: PaperLib.Nat.binWord (Nat.clog 2 L) i`. -/
def trimmedCode {L : ℕ} (c : Fin L → List Bool) (i : Fin L) : List Bool :=
  if (c i).length ≤ Nat.clog 2 L then
    false :: c i
  else
    true :: PaperLib.Nat.binWord (Nat.clog 2 L) i.val

/-- Definitional unfolding of `trimmedCode`. -/
lemma trimmedCode_def {L : ℕ} (c : Fin L → List Bool) (i : Fin L) :
    trimmedCode c i =
      if (c i).length ≤ Nat.clog 2 L then false :: c i
      else true :: PaperLib.Nat.binWord (Nat.clog 2 L) i.val := by rfl

/-- Unfolding `trimmedCode` on short codewords $|c(i)| \le \lceil \log_2 L \rceil$. -/
@[simp] lemma trimmedCode_of_le {L : ℕ} (c : Fin L → List Bool) {i : Fin L}
    (h : (c i).length ≤ Nat.clog 2 L) :
    trimmedCode c i = false :: c i := by
  simp [trimmedCode_def, h]

/-- Unfolding `trimmedCode` on long codewords $|c(i)| > \lceil \log_2 L \rceil$. -/
@[simp] lemma trimmedCode_of_gt {L : ℕ} (c : Fin L → List Bool) {i : Fin L}
    (h : Nat.clog 2 L < (c i).length) :
    trimmedCode c i = true :: PaperLib.Nat.binWord (Nat.clog 2 L) i.val := by
  simp [trimmedCode_def, not_le.mpr h]

/-- Every codeword of `trimmedCode c` is nonempty. -/
@[simp] lemma trimmedCode_ne_nil {L : ℕ} (c : Fin L → List Bool) (i : Fin L) :
    trimmedCode c i ≠ [] := by
  by_cases h : (c i).length ≤ Nat.clog 2 L
  · simp [h]
  · simp [Nat.lt_of_not_ge h]

/-- Every codeword of `trimmedCode c` has length at most `Nat.clog 2 L + 1`. -/
theorem length_trimmedCode_le_clog_add_one {L : ℕ} (c : Fin L → List Bool) (i : Fin L) :
    (trimmedCode c i).length ≤ Nat.clog 2 L + 1 := by
  by_cases h : (c i).length ≤ Nat.clog 2 L
  · simp [h]
  · simp [Nat.lt_of_not_ge h]

/-- Every codeword of `trimmedCode c` has length at most `(c i).length + 1`. -/
theorem length_trimmedCode_le_length_add_one {L : ℕ} (c : Fin L → List Bool) (i : Fin L) :
    (trimmedCode c i).length ≤ (c i).length + 1 := by
  by_cases h : (c i).length ≤ Nat.clog 2 L
  · simp [h]
  · have hlt : Nat.clog 2 L < (c i).length := Nat.lt_of_not_ge h
    simp [hlt]; omega

/-- Pointwise trimmed length bound:
`|(trimmedCode c i)| ≤ min (Nat.clog 2 L + 1) ((c i).length + 1)`. -/
theorem length_trimmedCode_le_min {L : ℕ} (c : Fin L → List Bool) (i : Fin L) :
    (trimmedCode c i).length ≤ min (Nat.clog 2 L + 1) ((c i).length + 1) :=
  le_min (length_trimmedCode_le_clog_add_one c i) (length_trimmedCode_le_length_add_one c i)

/-- Strict length reduction on long codewords: if `Nat.clog 2 L < (c i).length`, then
`(trimmedCode c i).length ≤ (c i).length` and `(trimmedCode c i).length < (c i).length + 1`. -/
theorem length_trimmedCode_lt_of_gt {L : ℕ} (c : Fin L → List Bool) {i : Fin L}
    (h : Nat.clog 2 L < (c i).length) :
    (trimmedCode c i).length ≤ (c i).length ∧
      (trimmedCode c i).length < (c i).length + 1 := by
  simp [h]

/-- Trimming an injective prefix-free code preserves `IsPrefixFreeCode`. -/
theorem IsPrefixFreeCode.trimmedCode {L : ℕ} {c : Fin L → List Bool} (hc : IsPrefixFreeCode c) :
    IsPrefixFreeCode (trimmedCode c) := by
  rw [isPrefixFreeCode_iff_forall_prefix] at hc ⊢
  intro i j hpref
  by_cases hi : (c i).length ≤ Nat.clog 2 L <;> by_cases hj : (c j).length ≤ Nat.clog 2 L
  · rw [trimmedCode_of_le c hi, trimmedCode_of_le c hj] at hpref
    obtain ⟨t, ht⟩ := hpref
    rw [List.cons_append] at ht
    exact hc i j ⟨t, (List.cons.inj ht).2⟩
  · have hj' : Nat.clog 2 L < (c j).length := Nat.lt_of_not_ge hj
    rw [trimmedCode_of_le c hi, trimmedCode_of_gt c hj'] at hpref
    obtain ⟨t, ht⟩ := hpref
    rw [List.cons_append] at ht
    exact False.elim (Bool.noConfusion (List.cons.inj ht).1)
  · have hi' : Nat.clog 2 L < (c i).length := Nat.lt_of_not_ge hi
    rw [trimmedCode_of_gt c hi', trimmedCode_of_le c hj] at hpref
    obtain ⟨t, ht⟩ := hpref
    rw [List.cons_append] at ht
    exact False.elim (Bool.noConfusion (List.cons.inj ht).1)
  · have hi' : Nat.clog 2 L < (c i).length := Nat.lt_of_not_ge hi
    have hj' : Nat.clog 2 L < (c j).length := Nat.lt_of_not_ge hj
    rw [trimmedCode_of_gt c hi', trimmedCode_of_gt c hj'] at hpref
    obtain ⟨t, ht⟩ := hpref
    rw [List.cons_append] at ht
    by_contra hne
    exact PaperLib.Nat.not_binWord_prefix (fin_val_lt_two_pow_clog i) (fin_val_lt_two_pow_clog j)
      (Fin.val_ne_iff.mpr hne) ⟨t, (List.cons.inj ht).2⟩

/-! ### Computable streaming prefix decoders -/

/-- Computable prefix decoder for any code `c : Fin L → List Bool`, scanning `List.finRange L`
for the unique codeword matching a prefix of `w`. -/
def decodePrefixCode {L : ℕ} (c : Fin L → List Bool) (w : List Bool) :
    Option (Fin L × List Bool) :=
  ((List.finRange L).find? (fun i ↦ decide (c i <+: w))).map fun i ↦
    (i, w.drop (c i).length)

/-- Definitional unfolding of `decodePrefixCode`. -/
lemma decodePrefixCode_def {L : ℕ} (c : Fin L → List Bool) (w : List Bool) :
    decodePrefixCode c w =
      ((List.finRange L).find? (fun i ↦ decide (c i <+: w))).map fun i ↦
        (i, w.drop (c i).length) := by rfl

private lemma prefix_or_prefix_of_prefix {α : Type*} :
    ∀ {w₁ w₂ u : List α}, w₁ <+: u → w₂ <+: u → w₁ <+: w₂ ∨ w₂ <+: w₁
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | a :: t₁, b :: t₂, u, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩ => by
    simp only [List.cons_append] at hr₁ hr₂
    obtain ⟨hab, hr⟩ := List.cons.inj (hr₁.trans hr₂.symm)
    subst hab
    rcases prefix_or_prefix_of_prefix ⟨r₁, rfl⟩ ⟨r₂, hr.symm⟩ with hp | hp
    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)

/-- Streaming round-trip for `decodePrefixCode` whenever `c` is an injective prefix-free code. -/
theorem decodePrefixCode_append {L : ℕ} {c : Fin L → List Bool} (hc : IsPrefixFreeCode c)
    (i : Fin L) (rest : List Bool) :
    decodePrefixCode c (c i ++ rest) = some (i, rest) := by
  rw [decodePrefixCode_def]
  have hmem : i ∈ List.finRange L := List.mem_finRange i
  obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
  have hfind : (List.finRange L).find? (fun j ↦ decide (c j <+: c i ++ rest)) = some i := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨decide_eq_true ⟨rest, rfl⟩, l₁, l₂, hsplit, fun b hb ↦ ?_⟩
    rw [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hpref
    have hbi : b = i := by
      rcases prefix_or_prefix_of_prefix hpref ⟨rest, rfl⟩ with hp | hp
      · exact (isPrefixFreeCode_iff_forall_prefix.mp hc) b i hp
      · exact ((isPrefixFreeCode_iff_forall_prefix.mp hc) i b hp).symm
    subst hbi
    have hnd : (List.finRange L).Nodup := List.nodup_finRange L
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 b hb b List.mem_cons_self rfl
  simp [hfind]

/-- Computable streaming decoder for `trimmedCode c`: reads the leading tag bit; on `false`,
delegates to `decodeC`; on `true`, reads `Nat.clog 2 L` big-endian bits and recovers the
alphabet index in `Fin L`. -/
def decodeTrimmedCode (L : ℕ) (decodeC : List Bool → Option (Fin L × List Bool)) :
    List Bool → Option (Fin L × List Bool)
  | [] => none
  | false :: bs => decodeC bs
  | true :: bs =>
    let l := Nat.clog 2 L
    if bs.length < l then
      none
    else
      let idx := PaperLib.Nat.ofBinWord (bs.take l)
      if h : idx < L then some (⟨idx, h⟩, bs.drop l) else none

/-- Definitional unfolding of `decodeTrimmedCode`. -/
lemma decodeTrimmedCode_def (L : ℕ) (decodeC : List Bool → Option (Fin L × List Bool))
    (w : List Bool) :
    decodeTrimmedCode L decodeC w =
      match w with
      | [] => none
      | false :: bs => decodeC bs
      | true :: bs =>
        let l := Nat.clog 2 L
        if bs.length < l then none
        else
          let idx := PaperLib.Nat.ofBinWord (bs.take l)
          if h : idx < L then some (⟨idx, h⟩, bs.drop l) else none := by
  cases w with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Streaming round-trip for `decodeTrimmedCode` on `trimmedCode c i ++ rest`. -/
theorem decodeTrimmedCode_append {L : ℕ} {c : Fin L → List Bool}
    {decodeC : List Bool → Option (Fin L × List Bool)}
    (hdec : ∀ i rest, decodeC (c i ++ rest) = some (i, rest))
    (i : Fin L) (rest : List Bool) :
    decodeTrimmedCode L decodeC (trimmedCode c i ++ rest) = some (i, rest) := by
  by_cases hi : (c i).length ≤ Nat.clog 2 L
  · rw [trimmedCode_of_le c hi, List.cons_append, decodeTrimmedCode_def]
    exact hdec i rest
  · have hi' : Nat.clog 2 L < (c i).length := Nat.lt_of_not_ge hi
    rw [trimmedCode_of_gt c hi', List.cons_append, decodeTrimmedCode_def]
    set l := Nat.clog 2 L
    have hlen : (PaperLib.Nat.binWord l i.val).length = l :=
      PaperLib.Nat.length_binWord l i.val
    have hnotlt : ¬ (PaperLib.Nat.binWord l i.val ++ rest).length < l := by
      simp [hlen]
    have htake : (PaperLib.Nat.binWord l i.val ++ rest).take l = PaperLib.Nat.binWord l i.val := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop : (PaperLib.Nat.binWord l i.val ++ rest).drop l = rest := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have hval : PaperLib.Nat.ofBinWord (PaperLib.Nat.binWord l i.val) = i.val :=
      PaperLib.Nat.ofBinWord_binWord (fin_val_lt_two_pow_clog i)
    simp only [hnotlt, ↓reduceIte, htake, hval, i.isLt, ↓reduceDIte, hdrop, Fin.eta]

/-! ### Expected codeword length bounds and optimal prefix-free codes -/

/-- Non-strict expected codeword length bound for trimmed codes:
$E(p, |c^{\mathrm{tr}}|) \le E(p, |c|) + 1$ for every `p : PMF (Fin L)` and `c`. -/
theorem expectedCodeLength_trimmedCode_le {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) :
    expectedCodeLength p (fun i ↦ (trimmedCode c i).length) ≤
      expectedCodeLength p (fun i ↦ (c i).length) + 1 := by
  rw [expectedCodeLength_def, expectedCodeLength_def, ← PMF.sum_toReal_eq_one p,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ((trimmedCode c i).length : ℝ) ≤ ((c i).length : ℝ) + 1 := by
    exact_mod_cast length_trimmedCode_le_length_add_one c i
  have hmul := mul_le_mul_of_nonneg_left hle (ENNReal.toReal_nonneg (a := p i))
  linarith

/-- Exact strict-inequality characterization for trimmed expected codeword length:
$E(p, |c^{\mathrm{tr}}|) < E(p, |c|) + 1$ holds if and only if some positive-probability letter
`i` has `(c i).length > Nat.clog 2 L`. -/
theorem expectedCodeLength_trimmedCode_lt_iff {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) :
    expectedCodeLength p (fun i ↦ (trimmedCode c i).length) <
      expectedCodeLength p (fun i ↦ (c i).length) + 1 ↔
        ∃ i : Fin L, p i ≠ 0 ∧ Nat.clog 2 L < (c i).length := by
  let f : Fin L → ℝ := fun i ↦ (p i).toReal * ((trimmedCode c i).length : ℝ)
  let g : Fin L → ℝ := fun i ↦ (p i).toReal * ((c i).length + 1 : ℝ)
  have hf_sum : expectedCodeLength p (fun i ↦ (trimmedCode c i).length) = ∑ i : Fin L, f i := by
    rw [expectedCodeLength_def]
  have hg_sum : expectedCodeLength p (fun i ↦ (c i).length) + 1 = ∑ i : Fin L, g i := by
    rw [expectedCodeLength_def, ← PMF.sum_toReal_eq_one p, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [g]; ring
  have hle : ∀ i : Fin L, f i ≤ g i := fun i ↦ by
    have h1 : ((trimmedCode c i).length : ℝ) ≤ ((c i).length + 1 : ℝ) := by
      exact_mod_cast length_trimmedCode_le_length_add_one c i
    exact mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
  have hdiff_nn : ∀ i ∈ (Finset.univ : Finset (Fin L)), 0 ≤ g i - f i := fun i _ ↦
    sub_nonneg.mpr (hle i)
  have hsum_eq : ∑ i : Fin L, g i - ∑ i : Fin L, f i = ∑ i : Fin L, (g i - f i) :=
    (Finset.sum_sub_distrib g f).symm
  rw [hf_sum, hg_sum, ← sub_pos, hsum_eq]
  have hne0 : (0 < ∑ i : Fin L, (g i - f i)) ↔ ∑ i : Fin L, (g i - f i) ≠ 0 :=
    ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (Finset.sum_nonneg hdiff_nn) (Ne.symm h)⟩
  rw [hne0, ne_eq, Finset.sum_eq_zero_iff_of_nonneg hdiff_nn]
  push Not
  refine exists_congr fun i ↦ ?_
  simp only [Finset.mem_univ, true_and, sub_ne_zero]
  constructor
  · intro hne
    have hlt : f i < g i := lt_of_le_of_ne (hle i) hne.symm
    by_cases hpi : p i = 0
    · simp [f, g, hpi] at hlt
    · refine ⟨hpi, ?_⟩
      by_contra hle_clog
      have hle' : (c i).length ≤ Nat.clog 2 L := Nat.le_of_not_lt hle_clog
      have hlen_eq : (trimmedCode c i).length = (c i).length + 1 := by
        simp [trimmedCode_of_le c hle']
      simp [f, g, hlen_eq] at hlt
  · rintro ⟨hpi, hgt⟩
    have hpi_pos : 0 < (p i).toReal := ENNReal.toReal_pos hpi (p.apply_ne_top i)
    have hlen_lt : ((trimmedCode c i).length : ℝ) < ((c i).length + 1 : ℝ) := by
      exact_mod_cast (length_trimmedCode_lt_of_gt c hgt).2
    exact ne_of_gt (mul_lt_mul_of_pos_left hlen_lt hpi_pos)

/-- Predicate asserting that `c : Fin L → List Bool` is an optimal injective prefix-free binary
code for `p : PMF (Fin L)` (i.e., achieves minimum expected codeword length, as realized by
Huffman coding). -/
def IsOptimalPrefixFreeCode {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) : Prop :=
  IsPrefixFreeCode c ∧
    ∀ c' : Fin L → List Bool, IsPrefixFreeCode c' →
      expectedCodeLength p (fun i ↦ (c i).length) ≤
        expectedCodeLength p (fun i ↦ (c' i).length)

/-- Definitional unfolding of `IsOptimalPrefixFreeCode`. -/
lemma isOptimalPrefixFreeCode_def {L : ℕ} (p : PMF (Fin L)) (c : Fin L → List Bool) :
    IsOptimalPrefixFreeCode p c =
      (IsPrefixFreeCode c ∧
        ∀ c' : Fin L → List Bool, IsPrefixFreeCode c' →
          expectedCodeLength p (fun i ↦ (c i).length) ≤
            expectedCodeLength p (fun i ↦ (c' i).length)) := by rfl

/-- Equivalence characterization of `IsOptimalPrefixFreeCode`. -/
@[grind =] lemma isOptimalPrefixFreeCode_iff {L : ℕ} {p : PMF (Fin L)}
    {c : Fin L → List Bool} :
    IsOptimalPrefixFreeCode p c ↔
      IsPrefixFreeCode c ∧
        ∀ c' : Fin L → List Bool, IsPrefixFreeCode c' →
          expectedCodeLength p (fun i ↦ (c i).length) ≤
            expectedCodeLength p (fun i ↦ (c' i).length) := by exact Iff.rfl

private lemma one_div_two_pow_shannon_le {L : ℕ} (p : PMF (Fin L)) {i : Fin L} (hi : p i ≠ 0) :
    (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i ≤ (p i).toReal := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpx_pos : 0 < (p i).toReal := ENNReal.toReal_pos hi (p.apply_ne_top i)
  rw [shannonCodeLength_of_ne_zero 2 hi]
  set k := ⌈-Real.log (p i).toReal / Real.log 2⌉₊
  have hmul : -Real.log (p i).toReal ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
  have hexp := Real.exp_le_exp.mpr (show -(k : ℝ) * Real.log 2 ≤ Real.log (p i).toReal by linarith)
  rw [Real.exp_log hpx_pos] at hexp
  have hexp_lhs : Real.exp (-(k : ℝ) * Real.log 2) = (1 / (2 : ℝ)) ^ k := by
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k), Real.log_pow, one_div,
      Real.log_inv]
    congr 1; ring
  rwa [hexp_lhs] at hexp

/-- For any non-point-mass `p : PMF (Fin L)` (having at least two positive-mass symbols),
there exists an injective prefix-free binary code `c : Fin L → List Bool` satisfying
$H_2(p) \le E(p, |c|) < H_2(p) + 1$. -/
theorem exists_isPrefixFreeCode_shannon_bounds_fin {L : ℕ} (p : PMF (Fin L))
    (hsupp : ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ p i₁ ≠ 0 ∧ p i₂ ≠ 0) :
    ∃ c : Fin L → List Bool, IsPrefixFreeCode c ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun i ↦ (c i).length) ∧
      expectedCodeLength p (fun i ↦ (c i).length) < pmfEntropyBase 2 p + 1 := by
  classical
  by_cases hp : ∀ i : Fin L, p i ≠ 0
  · obtain ⟨c, hpf, _, hlo, hhi⟩ :=
      exists_isPrefixFreeCode_shannon_bounds (X := Fin L) (by simp : 2 ≤ Fintype.card Bool) hp
    exact ⟨c, hpf, by simpa [Fintype.card_bool] using hlo, by simpa [Fintype.card_bool] using hhi⟩
  · push Not at hp
    obtain ⟨z₀, hz₀⟩ := hp
    let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ p i ≠ 0)
    let Z : Finset (Fin L) := Finset.univ.filter (fun i ↦ p i = 0)
    have hz₀Z : z₀ ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hz₀⟩
    have hZ_pos : 0 < Z.card := Finset.card_pos.mpr ⟨z₀, hz₀Z⟩
    obtain ⟨i₀, hi₀_supp⟩ := p.support_nonempty
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_supp⟩
    have hSZ_disj : Disjoint S Z := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1 h2
    have hSZ_union : S ∪ Z = Finset.univ := by
      ext i; simp only [S, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum_split : ∀ g : Fin L → ℝ, (∀ i ∈ Z, g i = 0) →
        ∑ i : Fin L, g i = ∑ i ∈ S, g i := fun g hgZ ↦ by
      rw [← hSZ_union, Finset.sum_union hSZ_disj, Finset.sum_eq_zero hgZ, add_zero]
    have hpS_sum : ∑ i ∈ S, (p i).toReal = 1 := by
      rw [← hsum_split (fun i ↦ (p i).toReal) fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]]
      exact PMF.sum_toReal_eq_one p
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hentS : pmfEntropyBase 2 p = (∑ i ∈ S, Real.negMulLog (p i).toReal) / Real.log 2 := by
      rw [pmfEntropyBase_def, hsum_split (fun i ↦ Real.negMulLog (p i).toReal) fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]]
      norm_num
    have hfrom_ell : ∀ ℓ : Fin L → ℕ,
        ∑ i : Fin L, (1 / (2 : ℝ)) ^ ℓ i ≤ 1 →
        expectedCodeLength p ℓ < pmfEntropyBase 2 p + 1 →
        ∃ c : Fin L → List Bool, IsPrefixFreeCode c ∧
          pmfEntropyBase 2 p ≤ expectedCodeLength p (fun i ↦ (c i).length) ∧
          expectedCodeLength p (fun i ↦ (c i).length) < pmfEntropyBase 2 p + 1 := by
      intro ℓ hKraft hlt
      obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one
        (A := Bool) ℓ (by simpa [Fintype.card_bool] using hKraft)
      have hlen_eq : (fun i ↦ (c i).length) = ℓ := funext hlen
      rw [← hlen_eq] at hlt
      exact ⟨c, hpf, by simpa [Fintype.card_bool] using
        hpf.pmfEntropyBase_le_expectedCodeLength (by simp : 2 ≤ Fintype.card Bool) p, hlt⟩
    obtain ⟨i₁, i₂, hi_ne, hi₁_ne0, hi₂_ne0⟩ := hsupp
    have hi₁S : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁_ne0⟩
    have hi₂S : i₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, hi₂_ne0⟩
    by_cases hall_dyadic : ∀ i ∈ S, (p i).toReal = (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i
    · have hi₁_pos : 0 < (p i₁).toReal := ENNReal.toReal_pos hi₁_ne0 (p.apply_ne_top i₁)
      have hi₂_pos : 0 < (p i₂).toReal := ENNReal.toReal_pos hi₂_ne0 (p.apply_ne_top i₂)
      have hsum12 : (p i₁).toReal + (p i₂).toReal ≤ 1 := by
        rw [← hpS_sum]
        have hsub : ({i₁, i₂} : Finset (Fin L)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle_sub : ∑ x ∈ ({i₁, i₂} : Finset (Fin L)), (p x).toReal ≤ ∑ x ∈ S, (p x).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
        rwa [Finset.sum_pair hi_ne] at hle_sub
      have hi₁_lt1 : (p i₁).toReal < 1 := by linarith
      let k₀ := shannonCodeLength 2 p i₁ + 1
      let mZ := Nat.clog 2 Z.card
      let ℓ : Fin L → ℕ := fun i ↦
        if i = i₁ then k₀ else if i ∈ S then shannonCodeLength 2 p i else k₀ + mZ
      refine hfrom_ell ℓ ?_ ?_
      · have hsum_S : ∑ i ∈ S, (1 / (2 : ℝ)) ^ ℓ i = 1 - (1 / (2 : ℝ)) * (p i₁).toReal := by
          rw [← Finset.add_sum_erase S (fun i ↦ (1 / (2 : ℝ)) ^ ℓ i) hi₁S]
          have h1 : (1 / (2 : ℝ)) ^ ℓ i₁ = (1 / (2 : ℝ)) * (p i₁).toReal := by
            simp only [ℓ, ↓reduceIte, k₀, pow_succ', hall_dyadic i₁ hi₁S]
          have h2 : ∑ i ∈ S.erase i₁, (1 / (2 : ℝ)) ^ ℓ i = 1 - (p i₁).toReal := by
            have hcongr : ∑ i ∈ S.erase i₁, (1 / (2 : ℝ)) ^ ℓ i =
                ∑ i ∈ S.erase i₁, (p i).toReal :=
              Finset.sum_congr rfl fun i hi ↦ by
                obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
                simp [ℓ, hne, hiS, hall_dyadic i hiS]
            rw [hcongr]
            have hadd := Finset.add_sum_erase S (fun i ↦ (p i).toReal) hi₁S
            linarith
          linarith
        have hsum_Z : ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i ≤ (1 / (2 : ℝ)) * (p i₁).toReal := by
          have hcongr : ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i =
              (Z.card : ℝ) * (1 / (2 : ℝ)) ^ (k₀ + mZ) := by
            rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, nsmul_eq_mul]
            have hi_not_S : i ∉ S := Finset.disjoint_right.mp hSZ_disj hi
            have hi_ne' : i ≠ i₁ := fun h ↦ hi_not_S (h ▸ hi₁S)
            simp [ℓ, hi_ne', hi_not_S]
          rw [hcongr]
          have hZmZ : (Z.card : ℝ) * (1 / (2 : ℝ)) ^ mZ ≤ 1 := by
            have hle : Z.card ≤ 2 ^ mZ := Nat.le_pow_clog Nat.one_lt_two Z.card
            have hle_r : (Z.card : ℝ) ≤ (2 : ℝ) ^ mZ := by exact_mod_cast hle
            rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
            exact hle_r
          have hk₀ : (1 / (2 : ℝ)) ^ k₀ = (1 / (2 : ℝ)) * (p i₁).toReal := by
            simp [k₀, pow_succ', hall_dyadic i₁ hi₁S]
          calc
            (Z.card : ℝ) * (1 / (2 : ℝ)) ^ (k₀ + mZ)
              = (1 / (2 : ℝ)) ^ k₀ * ((Z.card : ℝ) * (1 / (2 : ℝ)) ^ mZ) := by
                rw [pow_add]; ring
            _ ≤ (1 / (2 : ℝ)) ^ k₀ * 1 :=
                mul_le_mul_of_nonneg_left hZmZ (by positivity)
            _ = (1 / (2 : ℝ)) * (p i₁).toReal := by rw [mul_one, hk₀]
        rw [← hSZ_union, Finset.sum_union hSZ_disj]
        linarith
      · have hexp_eq : expectedCodeLength p ℓ = pmfEntropyBase 2 p + (p i₁).toReal := by
          rw [expectedCodeLength_def, hsum_split (fun i ↦ (p i).toReal * (ℓ i : ℝ)) fun i hi ↦ by
            simp [(Finset.mem_filter.mp hi).2]]
          have hterm : ∀ i ∈ S, (p i).toReal * (shannonCodeLength 2 p i : ℝ) =
              Real.negMulLog (p i).toReal / Real.log 2 := fun i hiS ↦ by
            have hi_ne0 : p i ≠ 0 := (Finset.mem_filter.mp hiS).2
            have hpi_pos : 0 < (p i).toReal := ENNReal.toReal_pos hi_ne0 (p.apply_ne_top i)
            have hdy := hall_dyadic i hiS
            have hlog_eq := congrArg Real.log hdy
            rw [Real.log_pow, one_div, Real.log_inv] at hlog_eq
            have hsh : (shannonCodeLength 2 p i : ℝ) =
                -Real.log (p i).toReal / Real.log 2 := by
              field_simp [hlog2_pos.ne']
              linarith
            rw [hsh, Real.negMulLog_def]
            ring
          rw [← Finset.add_sum_erase S (fun i ↦ (p i).toReal * (ℓ i : ℝ)) hi₁S]
          have h1 : (p i₁).toReal * (ℓ i₁ : ℝ) =
              (p i₁).toReal * (shannonCodeLength 2 p i₁ : ℝ) + (p i₁).toReal := by
            simp only [ℓ, ↓reduceIte, k₀, Nat.cast_add, Nat.cast_one]
            ring
          have h2 : ∑ i ∈ S.erase i₁, (p i).toReal * (ℓ i : ℝ) =
              ∑ i ∈ S.erase i₁, (p i).toReal * (shannonCodeLength 2 p i : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
              simp [ℓ, hne, hiS]
          rw [h1, h2, add_right_comm, Finset.add_sum_erase S
            (fun i ↦ (p i).toReal * (shannonCodeLength 2 p i : ℝ)) hi₁S,
            Finset.sum_congr rfl hterm, ← Finset.sum_div, ← hentS]
        linarith
    · push Not at hall_dyadic
      obtain ⟨j₁, hj₁S, hj₁_ne⟩ := hall_dyadic
      have hle_S : ∀ i ∈ S, (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i ≤ (p i).toReal :=
        fun i hi ↦ one_div_two_pow_shannon_le p (Finset.mem_filter.mp hi).2
      have hlt_j₁ : (1 / (2 : ℝ)) ^ shannonCodeLength 2 p j₁ < (p j₁).toReal :=
        lt_of_le_of_ne (hle_S j₁ hj₁S) hj₁_ne.symm
      have hsum_lt : ∑ i ∈ S, (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i < 1 := by
        calc
          ∑ i ∈ S, (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i < ∑ i ∈ S, (p i).toReal :=
            Finset.sum_lt_sum hle_S ⟨j₁, hj₁S, hlt_j₁⟩
          _ = 1 := hpS_sum
      set Δ : ℝ := 1 - ∑ i ∈ S, (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i
      have hΔ_pos : 0 < Δ := sub_pos.mpr hsum_lt
      have hZ_card_pos : (0 : ℝ) < Z.card := Nat.cast_pos.mpr hZ_pos
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hΔ_pos hZ_card_pos)
        (by norm_num : (1 / (2 : ℝ)) < 1)
      have hZM : (Z.card : ℝ) * (1 / (2 : ℝ)) ^ M ≤ Δ := by
        rw [lt_div_iff₀' hZ_card_pos] at hM
        exact hM.le
      let ℓ : Fin L → ℕ := fun i ↦ if i ∈ S then shannonCodeLength 2 p i else M
      refine hfrom_ell ℓ ?_ ?_
      · have h1 : ∑ i ∈ S, (1 / (2 : ℝ)) ^ ℓ i = 1 - Δ := by
          calc
            ∑ i ∈ S, (1 / (2 : ℝ)) ^ ℓ i
              = ∑ i ∈ S, (1 / (2 : ℝ)) ^ shannonCodeLength 2 p i :=
                Finset.sum_congr rfl fun i hi ↦ by
                  dsimp [ℓ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
            _ = 1 - Δ := by dsimp [Δ]; ring
        have h2 : ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i = (Z.card : ℝ) * (1 / (2 : ℝ)) ^ M := by
          calc
            ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i
              = ∑ _i ∈ Z, (1 / (2 : ℝ)) ^ M :=
                Finset.sum_congr rfl fun i hi ↦ by
                  dsimp [ℓ]
                  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.disjoint_right.mp hSZ_disj hi)]
            _ = (Z.card : ℝ) * (1 / (2 : ℝ)) ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [← hSZ_union, Finset.sum_union hSZ_disj]
        linarith
      · have hexp_S : expectedCodeLength p ℓ =
            ∑ i ∈ S, (p i).toReal * (shannonCodeLength 2 p i : ℝ) := by
          rw [expectedCodeLength_def, hsum_split (fun i ↦ (p i).toReal * (ℓ i : ℝ)) fun i hi ↦ by
            simp [(Finset.mem_filter.mp hi).2]]
          exact Finset.sum_congr rfl fun i hi ↦ by
            dsimp [ℓ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        have hlt_sum : ∑ i ∈ S, (p i).toReal * (shannonCodeLength 2 p i : ℝ) <
            ∑ i ∈ S, (p i).toReal * (-Real.log (p i).toReal / Real.log 2 + 1) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨i₀, hi₀S⟩ fun i hi ↦ ?_
          have hi_ne0 : p i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hpx_pos : 0 < (p i).toReal := ENNReal.toReal_pos hi_ne0 (p.apply_ne_top i)
          have hpx_le1 : (p i).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i)
          have hratio_nn : 0 ≤ -Real.log (p i).toReal / Real.log 2 :=
            div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hpx_le1)) hlog2_pos.le
          rw [shannonCodeLength_of_ne_zero 2 hi_ne0]
          exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one hratio_nn) hpx_pos
        have hrhs : ∑ i ∈ S, (p i).toReal * (-Real.log (p i).toReal / Real.log 2 + 1) =
            pmfEntropyBase 2 p + 1 := by
          have hcongr : ∀ i : Fin L,
              (p i).toReal * (-Real.log (p i).toReal / Real.log 2 + 1) =
                Real.negMulLog (p i).toReal / Real.log 2 + (p i).toReal := fun i ↦ by
            rw [Real.negMulLog_def]; ring
          simp_rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_div, hpS_sum, ← hentS]
        linarith

/-- Non-strict Shannon code upper bound for arbitrary `p : PMF (Fin L)` (`2 ≤ L`), including
point-mass distributions: $H_2(p) \le E(p, |c|) \le H_2(p) + 1$. -/
theorem exists_isPrefixFreeCode_shannon_le_fin {L : ℕ} (hL : 2 ≤ L) (p : PMF (Fin L)) :
    ∃ c : Fin L → List Bool, IsPrefixFreeCode c ∧
      pmfEntropyBase 2 p ≤ expectedCodeLength p (fun i ↦ (c i).length) ∧
      expectedCodeLength p (fun i ↦ (c i).length) ≤ pmfEntropyBase 2 p + 1 := by
  classical
  by_cases hsupp : ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ p i₁ ≠ 0 ∧ p i₂ ≠ 0
  · obtain ⟨c, hpf, hlo, hhi⟩ := exists_isPrefixFreeCode_shannon_bounds_fin p hsupp
    exact ⟨c, hpf, hlo, hhi.le⟩
  · push Not at hsupp
    obtain ⟨a, ha⟩ := p.support_nonempty
    have ha_ne0 : p a ≠ 0 := (p.mem_support_iff a).mp ha
    have huniq : ∀ i : Fin L, i ≠ a → p i = 0 := fun i hne ↦ by
      by_contra hpi
      exact ha_ne0 (hsupp i a hne hpi)
    have hsum_a : (p a).toReal = 1 := by
      have h1 := PMF.sum_toReal_eq_one p
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (p i).toReal) (Finset.mem_univ a),
        Finset.sum_eq_zero fun i hi ↦ by simp [huniq i (Finset.mem_erase.mp hi).1],
        add_zero] at h1
      exact h1
    have hent0 : pmfEntropyBase 2 p = 0 := by
      rw [pmfEntropyBase_def, ← Finset.add_sum_erase Finset.univ
        (fun i ↦ Real.negMulLog (p i).toReal) (Finset.mem_univ a),
        Finset.sum_eq_zero (fun i hi ↦ by simp [huniq i (Finset.mem_erase.mp hi).1]),
        add_zero, hsum_a, Real.negMulLog_one, zero_div]
    let ℓ : Fin L → ℕ := fun i ↦ if i = a then 1 else L
    have hKraft : ∑ i : Fin L, (1 / (Fintype.card Bool : ℝ)) ^ ℓ i ≤ 1 := by
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (1 / (2 : ℝ)) ^ ℓ i) (Finset.mem_univ a)]
      have h1 : (1 / (2 : ℝ)) ^ ℓ a = 1 / 2 := by simp [ℓ]
      have h2 : ∑ i ∈ Finset.univ.erase a, (1 / (2 : ℝ)) ^ ℓ i =
          ((L - 1 : ℕ) : ℝ) * (1 / (2 : ℝ)) ^ L := by
        calc
          ∑ i ∈ Finset.univ.erase a, (1 / (2 : ℝ)) ^ ℓ i
            = ∑ _i ∈ Finset.univ.erase a, (1 / (2 : ℝ)) ^ L :=
              Finset.sum_congr rfl fun i hi ↦ by
                dsimp [ℓ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1]
          _ = ((L - 1 : ℕ) : ℝ) * (1 / (2 : ℝ)) ^ L := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin,
                nsmul_eq_mul]
      have hpow_le : ((L - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := L - 1)).le
      have hpow_split : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hterm2 : ((L - 1 : ℕ) : ℝ) * (1 / (2 : ℝ)) ^ L ≤ 1 / 2 := by
        calc
          ((L - 1 : ℕ) : ℝ) * (1 / (2 : ℝ)) ^ L
            = ((L - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L - 1) * (1 / 2) := by
              rw [one_div_pow, hpow_split]; ring
          _ ≤ 1 * (1 / 2) :=
              mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hpow_le) (by norm_num)
          _ = 1 / 2 := one_mul _
      linarith
    obtain ⟨c, hpf, hlen⟩ := exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft
    have hexp1 : expectedCodeLength p (fun i ↦ (c i).length) = 1 := by
      rw [expectedCodeLength_def, ← Finset.add_sum_erase Finset.univ
        (fun i ↦ (p i).toReal * ((c i).length : ℝ)) (Finset.mem_univ a),
        Finset.sum_eq_zero (fun i hi ↦ by simp [huniq i (Finset.mem_erase.mp hi).1]),
        add_zero, hsum_a, hlen a]
      simp [ℓ]
    refine ⟨c, hpf, ?_, ?_⟩ <;> linarith

/-- Existence of an optimal injective prefix-free binary code on `Fin L` for any `p : PMF (Fin L)`.
-/
theorem exists_isOptimalPrefixFreeCode {L : ℕ} (p : PMF (Fin L)) :
    ∃ c : Fin L → List Bool, IsOptimalPrefixFreeCode p c := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · exact ⟨Fin.elim0, isPrefixFreeCode_iff_forall_prefix.mpr fun i ↦ Fin.elim0 i, fun c' _ ↦ by
      simp [expectedCodeLength_def]⟩
  · let c₀ := fixedWidthCode L
    have hc₀_pf : IsPrefixFreeCode c₀ := isPrefixFreeCode_fixedWidthCode L
    have hc₀_exp : expectedCodeLength p (fun i ↦ (c₀ i).length) = Nat.clog 2 L :=
      expectedCodeLength_fixedWidthCode p
    let S : Finset (Fin L) := Finset.univ.filter (fun i ↦ p i ≠ 0)
    let Z : Finset (Fin L) := Finset.univ.filter (fun i ↦ p i = 0)
    have hSZ_disj : Disjoint S Z := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1 h2
    have hSZ_union : S ∪ Z = Finset.univ := by
      ext i; simp only [S, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    obtain ⟨i₀, hi₀_supp⟩ := p.support_nonempty
    have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_supp⟩
    let M₀ : ℕ := S.sup fun i ↦ ⌈(Nat.clog 2 L : ℝ) / (p i).toReal⌉₊
    have hclog_le_M₀ : Nat.clog 2 L ≤ M₀ := by
      have hi₀_pos : 0 < (p i₀).toReal := ENNReal.toReal_pos hi₀_supp (p.apply_ne_top i₀)
      have hi₀_le1 : (p i₀).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one i₀)
      have h1 : (Nat.clog 2 L : ℝ) ≤ (Nat.clog 2 L : ℝ) / (p i₀).toReal :=
        le_div_self (Nat.cast_nonneg _) hi₀_pos hi₀_le1
      have h2 : Nat.clog 2 L ≤ ⌈(Nat.clog 2 L : ℝ) / (p i₀).toReal⌉₊ :=
        Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
      exact h2.trans (Finset.le_sup (f := fun i ↦ ⌈(Nat.clog 2 L : ℝ) / (p i).toReal⌉₊) hi₀S)
    have hbound_S : ∀ c : Fin L → List Bool,
        expectedCodeLength p (fun i ↦ (c i).length) ≤ Nat.clog 2 L →
        ∀ i ∈ S, (c i).length ≤ M₀ := by
      intro c hle i hiS
      have hi_ne0 : p i ≠ 0 := (Finset.mem_filter.mp hiS).2
      have hpi_pos : 0 < (p i).toReal := ENNReal.toReal_pos hi_ne0 (p.apply_ne_top i)
      have hterm_le : (p i).toReal * ((c i).length : ℝ) ≤ Nat.clog 2 L := by
        have hsingle : (p i).toReal * ((c i).length : ℝ) ≤
            ∑ j : Fin L, (p j).toReal * ((c j).length : ℝ) :=
          Finset.single_le_sum (f := fun j : Fin L ↦ (p j).toReal * ((c j).length : ℝ))
            (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) (Finset.mem_univ i)
        rw [← expectedCodeLength_def] at hsingle
        linarith
      have hdiv : ((c i).length : ℝ) ≤ (Nat.clog 2 L : ℝ) / (p i).toReal :=
        (le_div_iff₀' hpi_pos).mpr hterm_le
      have hceil : (c i).length ≤ ⌈(Nat.clog 2 L : ℝ) / (p i).toReal⌉₊ :=
        Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
      exact hceil.trans (Finset.le_sup (f := fun j ↦ ⌈(Nat.clog 2 L : ℝ) / (p j).toReal⌉₊) hiS)
    have hex_bounded_profile : ∃ Mmax : ℕ, Nat.clog 2 L ≤ Mmax ∧
        ∀ c : Fin L → List Bool, IsPrefixFreeCode c →
          expectedCodeLength p (fun i ↦ (c i).length) ≤ Nat.clog 2 L →
          ∃ ℓ : Fin L → ℕ, (∀ i, ℓ i ≤ Mmax) ∧
            (∑ i : Fin L, (1 / (2 : ℝ)) ^ ℓ i ≤ 1) ∧
            expectedCodeLength p ℓ = expectedCodeLength p (fun i ↦ (c i).length) := by
      by_cases hZ_empty : Z = ∅
      · refine ⟨M₀, hclog_le_M₀, fun c hc hle ↦ ⟨fun i ↦ (c i).length, fun i ↦ ?_, ?_, rfl⟩⟩
        · have hiS : i ∈ S := by
            have := hSZ_union ▸ Finset.mem_univ i
            simpa [hZ_empty] using this
          exact hbound_S c hle i hiS
        · simpa [Fintype.card_bool] using hc.sum_one_div_card_pow_length_le_one
      · obtain ⟨z₀, hz₀⟩ := Finset.ne_empty_iff_nonempty.mp hZ_empty
        let F : Finset (Fin L → Fin (M₀ + 1)) :=
          Finset.univ.filter fun f ↦ ∑ i ∈ S, (1 / (2 : ℝ)) ^ (f i).val < 1
        have hc₀_in_F : (fun i : Fin L ↦
            ⟨min (c₀ i).length M₀, Nat.lt_succ_of_le (min_le_right _ _)⟩) ∈ F := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hKraft₀ : ∑ i : Fin L, (1 / (2 : ℝ)) ^ (c₀ i).length ≤ 1 := by
            simpa [Fintype.card_bool] using hc₀_pf.sum_one_div_card_pow_length_le_one
          have hz₀_not_S : z₀ ∉ S := Finset.disjoint_right.mp hSZ_disj hz₀
          have hz₀_pos : (0 : ℝ) < (1 / (2 : ℝ)) ^ (c₀ z₀).length := by positivity
          have hsub_le : ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c₀ i).length ≤
              ∑ i ∈ Finset.univ.erase z₀, (1 / (2 : ℝ)) ^ (c₀ i).length :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hz₀_not_S (h ▸ hi), Finset.mem_univ i⟩)
              fun _ _ _ ↦ by positivity
          have hadd_z₀ := Finset.add_sum_erase Finset.univ
            (fun i ↦ (1 / (2 : ℝ)) ^ (c₀ i).length) (Finset.mem_univ z₀)
          have hcongr : ∑ i ∈ S, (1 / (2 : ℝ)) ^ (min (c₀ i).length M₀) =
              ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c₀ i).length :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [min_eq_left (hbound_S c₀ hc₀_exp.le i hi)]
          rw [hcongr]
          linarith
        let G : Finset ℝ := F.image fun f ↦ 1 - ∑ i ∈ S, (1 / (2 : ℝ)) ^ (f i).val
        have hG_ne : G.Nonempty := ⟨_, Finset.mem_image_of_mem _ hc₀_in_F⟩
        set Δmin := G.min' hG_ne
        have hΔmin_mem := Finset.min'_mem G hG_ne
        obtain ⟨fmin, hfmin_F, hfmin_eq⟩ := Finset.mem_image.mp hΔmin_mem
        have hΔmin_pos : 0 < Δmin := by
          dsimp [Δmin]
          rw [← hfmin_eq, sub_pos]
          exact (Finset.mem_filter.mp hfmin_F).2
        have hL_pos_r : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
        obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one (div_pos hΔmin_pos hL_pos_r)
          (by norm_num : (1 / (2 : ℝ)) < 1)
        have hLM₁ : (L : ℝ) * (1 / (2 : ℝ)) ^ M₁ ≤ Δmin := by
          rw [lt_div_iff₀' hL_pos_r] at hM₁
          exact hM₁.le
        refine ⟨max M₀ M₁, hclog_le_M₀.trans (le_max_left _ _), fun c hc hle ↦ ?_⟩
        let ℓ : Fin L → ℕ := fun i ↦ if i ∈ S then (c i).length else M₁
        refine ⟨ℓ, fun i ↦ ?_, ?_, ?_⟩
        · by_cases hiS : i ∈ S
          · simp [ℓ, hiS, (hbound_S c hle i hiS).trans (le_max_left _ _)]
          · simp [ℓ, hiS]
        · let f : Fin L → Fin (M₀ + 1) :=
            fun i ↦ ⟨min (c i).length M₀, Nat.lt_succ_of_le (min_le_right _ _)⟩
          have hf_sum_eq : ∑ i ∈ S, (1 / (2 : ℝ)) ^ (f i).val =
              ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c i).length :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp [f]
              rw [min_eq_left (hbound_S c hle i hi)]
          have hf_in_F : f ∈ F := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hKraft : ∑ i : Fin L, (1 / (2 : ℝ)) ^ (c i).length ≤ 1 := by
              simpa [Fintype.card_bool] using hc.sum_one_div_card_pow_length_le_one
            have hz₀_not_S : z₀ ∉ S := Finset.disjoint_right.mp hSZ_disj hz₀
            have hz₀_pos : (0 : ℝ) < (1 / (2 : ℝ)) ^ (c z₀).length := by positivity
            have hsub_le : ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c i).length ≤
                ∑ i ∈ Finset.univ.erase z₀, (1 / (2 : ℝ)) ^ (c i).length :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ hz₀_not_S (h ▸ hi), Finset.mem_univ i⟩)
                fun _ _ _ ↦ by positivity
            have hadd_z₀ := Finset.add_sum_erase Finset.univ
              (fun i ↦ (1 / (2 : ℝ)) ^ (c i).length) (Finset.mem_univ z₀)
            rw [hf_sum_eq]
            exact lt_of_le_of_lt hsub_le (by linarith)
          have hΔ_le : Δmin ≤ 1 - ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c i).length := by
            rw [← hf_sum_eq]
            exact Finset.min'_le G _ (Finset.mem_image_of_mem _ hf_in_F)
          have h1 : ∑ i ∈ S, (1 / (2 : ℝ)) ^ ℓ i = ∑ i ∈ S, (1 / (2 : ℝ)) ^ (c i).length :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp [ℓ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          have h2 : ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i ≤ (L : ℝ) * (1 / (2 : ℝ)) ^ M₁ := by
            calc
              ∑ i ∈ Z, (1 / (2 : ℝ)) ^ ℓ i
                = ∑ _i ∈ Z, (1 / (2 : ℝ)) ^ M₁ :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    dsimp [ℓ]
                    rw [ite_eq_right_iff.mpr fun h ↦
                      absurd h (Finset.disjoint_right.mp hSZ_disj hi)]
              _ = (Z.card : ℝ) * (1 / (2 : ℝ)) ^ M₁ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (L : ℝ) * (1 / (2 : ℝ)) ^ M₁ := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast (Finset.card_le_univ Z).trans_eq (Finset.card_fin L)
          rw [← hSZ_union, Finset.sum_union hSZ_disj]
          linarith
        · rw [expectedCodeLength_def, expectedCodeLength_def, ← hSZ_union,
            Finset.sum_union hSZ_disj, Finset.sum_union hSZ_disj]
          have h1 : ∑ i ∈ S, (p i).toReal * (ℓ i : ℝ) =
              ∑ i ∈ S, (p i).toReal * ((c i).length : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp [ℓ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          have h2 : ∑ i ∈ Z, (p i).toReal * (ℓ i : ℝ) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          have h3 : ∑ i ∈ Z, (p i).toReal * ((c i).length : ℝ) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          linarith
    obtain ⟨Mmax, hclog_le, hreduce⟩ := hex_bounded_profile
    let Valid : Finset (Fin L → Fin (Mmax + 1)) :=
      Finset.univ.filter fun g ↦ ∑ i : Fin L, (1 / (2 : ℝ)) ^ (g i).val ≤ 1
    have hg₀ : (fun i : Fin L ↦ ⟨(c₀ i).length, Nat.lt_succ_of_le
        ((length_fixedWidthCode L i).le.trans hclog_le)⟩) ∈ Valid := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [Fintype.card_bool] using hc₀_pf.sum_one_div_card_pow_length_le_one
    obtain ⟨gmin, hgmin_V, hgmin_le⟩ :=
      Finset.exists_min_image Valid (fun g ↦ expectedCodeLength p (fun i ↦ (g i).val)) ⟨_, hg₀⟩
    have hKraft_min : ∑ i : Fin L, (1 / (Fintype.card Bool : ℝ)) ^ (gmin i).val ≤ 1 := by
      simpa [Fintype.card_bool] using (Finset.mem_filter.mp hgmin_V).2
    obtain ⟨copt, hcopt_pf, hcopt_len⟩ := exists_isPrefixFreeCode_of_sum_le_one
      (fun i ↦ (gmin i).val) hKraft_min
    have hcopt_exp : expectedCodeLength p (fun i ↦ (copt i).length) =
        expectedCodeLength p (fun i ↦ (gmin i).val) := by
      simp_rw [hcopt_len]
    refine ⟨copt, hcopt_pf, fun c' hc' ↦ ?_⟩
    rw [hcopt_exp]
    rcases le_total (Nat.clog 2 L : ℝ) (expectedCodeLength p (fun i ↦ (c' i).length)) with hge | hle
    · exact (hgmin_le _ hg₀).trans (by simpa [hc₀_exp] using hge)
    · obtain ⟨ℓ, hℓ_le, hℓ_Kraft, hℓ_exp⟩ := hreduce c' hc' hle
      let g' : Fin L → Fin (Mmax + 1) := fun i ↦ ⟨ℓ i, Nat.lt_succ_of_le (hℓ_le i)⟩
      have hg'_V : g' ∈ Valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_Kraft⟩
      exact (hgmin_le g' hg'_V).trans_eq (by simpa [g'] using hℓ_exp)

/-- Converse entropy lower bound for any optimal prefix-free code: $H_2(p) \le E(p, |c|)$. -/
theorem IsOptimalPrefixFreeCode.entropy_le_expectedCodeLength {L : ℕ}
    {p : PMF (Fin L)} {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    pmfEntropyBase 2 p ≤ expectedCodeLength p (fun i ↦ (c i).length) := by
  simpa [Fintype.card_bool] using
    hc.1.pmfEntropyBase_le_expectedCodeLength (by simp : 2 ≤ Fintype.card Bool) p

/-- Non-strict upper bound for any optimal prefix-free code (`2 ≤ L`):
$E(p, |c|) \le H_2(p) + 1$. -/
theorem IsOptimalPrefixFreeCode.expectedCodeLength_le_entropy_add_one {L : ℕ} (hL : 2 ≤ L)
    {p : PMF (Fin L)} {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (c i).length) ≤ pmfEntropyBase 2 p + 1 := by
  obtain ⟨cSh, hcSh_pf, _, hcSh_hi⟩ := exists_isPrefixFreeCode_shannon_le_fin hL p
  exact (hc.2 cSh hcSh_pf).trans hcSh_hi

/-- Strict upper bound for any optimal prefix-free code on non-point-mass distributions:
$E(p, |c|) < H_2(p) + 1$. -/
theorem IsOptimalPrefixFreeCode.expectedCodeLength_lt_entropy_add_one {L : ℕ}
    {p : PMF (Fin L)} (hsupp : ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ p i₁ ≠ 0 ∧ p i₂ ≠ 0)
    {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (c i).length) < pmfEntropyBase 2 p + 1 := by
  obtain ⟨cSh, hcSh_pf, _, hcSh_hi⟩ := exists_isPrefixFreeCode_shannon_bounds_fin p hsupp
  exact lt_of_le_of_lt (hc.2 cSh hcSh_pf) hcSh_hi

/-- Strict upper bound for full-support distributions (`∀ i, p i ≠ 0`, `2 ≤ L`):
$E(p, |c|) < H_2(p) + 1$. -/
theorem IsOptimalPrefixFreeCode.expectedCodeLength_lt_entropy_add_one_of_pos {L : ℕ} (hL : 2 ≤ L)
    {p : PMF (Fin L)} (hp : ∀ i : Fin L, p i ≠ 0)
    {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (c i).length) < pmfEntropyBase 2 p + 1 :=
  hc.expectedCodeLength_lt_entropy_add_one
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, hp _, hp _⟩

/-- Non-strict expected-length upper bound for trimmed optimal prefix-free codes (`2 ≤ L`):
$E(p, |c^{\mathrm{tr}}|) \le H_2(p) + 2$. -/
theorem IsOptimalPrefixFreeCode.trimmedCode_expectedCodeLength_le {L : ℕ} (hL : 2 ≤ L)
    {p : PMF (Fin L)} {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (trimmedCode c i).length) ≤ pmfEntropyBase 2 p + 2 := by
  have h1 := expectedCodeLength_trimmedCode_le p c
  have h2 := hc.expectedCodeLength_le_entropy_add_one hL
  linarith

/-- Strict expected-length upper bound for trimmed optimal prefix-free codes on
non-point-mass distributions: $E(p, |c^{\mathrm{tr}}|) < H_2(p) + 2$. -/
theorem IsOptimalPrefixFreeCode.trimmedCode_expectedCodeLength_lt {L : ℕ}
    {p : PMF (Fin L)} (hsupp : ∃ i₁ i₂ : Fin L, i₁ ≠ i₂ ∧ p i₁ ≠ 0 ∧ p i₂ ≠ 0)
    {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (trimmedCode c i).length) < pmfEntropyBase 2 p + 2 := by
  have h1 := expectedCodeLength_trimmedCode_le p c
  have h2 := hc.expectedCodeLength_lt_entropy_add_one hsupp
  linarith

/-- Strict expected-length upper bound for trimmed optimal prefix-free codes (`2 ≤ L`) under
full support `∀ i, p i ≠ 0`: $E(p, |c^{\mathrm{tr}}|) < H_2(p) + 2$. -/
theorem IsOptimalPrefixFreeCode.trimmedCode_expectedCodeLength_lt_of_pos {L : ℕ} (hL : 2 ≤ L)
    {p : PMF (Fin L)} (hp : ∀ i : Fin L, p i ≠ 0)
    {c : Fin L → List Bool} (hc : IsOptimalPrefixFreeCode p c) :
    expectedCodeLength p (fun i ↦ (trimmedCode c i).length) < pmfEntropyBase 2 p + 2 :=
  hc.trimmedCode_expectedCodeLength_lt
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, hp _, hp _⟩

/-! ### Product expectations and streaming sequence concatenation -/

/-- Linearity of expected additive length across `N` i.i.d. draws from `p : PMF X`:
$E(p^{\otimes N}, x \mapsto \sum_{i < N} f(x_i)) = N \cdot E(p, f)$. -/
theorem expectedCodeLength_pi_sum {X : Type*} [Fintype X] (N : ℕ) (p : PMF X) (f : X → ℕ) :
    expectedCodeLength (PMF.pi fun _ : Fin N ↦ p) (fun x ↦ ∑ i : Fin N, f (x i)) =
      N * expectedCodeLength p f := by
  classical
  rw [expectedCodeLength_def]
  have hterm : ∀ x : Fin N → X,
      (PMF.pi (fun _ : Fin N ↦ p) x).toReal * ((∑ i : Fin N, f (x i) : ℕ) : ℝ) =
        ∑ i : Fin N, (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (f (x i) : ℝ) := fun x ↦ by
    rw [Nat.cast_sum, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin N,
      ∑ x : Fin N → X, (PMF.pi (fun _ : Fin N ↦ p) x).toReal * (f (x i) : ℝ) =
        expectedCodeLength p f := by
    intro i
    let eqv : (X × ∀ j : {j : Fin N // j ≠ i}, X) ≃ (Fin N → X) :=
      (Equiv.piSplitAt i fun _ : Fin N ↦ X).symm
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (a : X) (g : ∀ j : {j : Fin N // j ≠ i}, X),
        (PMF.pi (fun _ : Fin N ↦ p) (eqv (a, g))).toReal * (f (eqv (a, g) i) : ℝ) =
          (PMF.pi (fun _ : {j : Fin N // j ≠ i} ↦ p) g).toReal *
            ((p a).toReal * (f a : ℝ)) := by
      intro a g
      have hi : eqv (a, g) i = a := by simp [eqv]
      rw [hi, PMF.pi_apply, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ (fun k : Fin N ↦ (p (eqv (a, g) k)).toReal)
          (Finset.mem_univ i), hi]
      have hprod : ∏ k ∈ Finset.univ.erase i, (p (eqv (a, g) k)).toReal =
          (PMF.pi (fun _ : {j : Fin N // j ≠ i} ↦ p) g).toReal := by
        rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_coe_sort (Finset.univ.erase i)]
        let esub : ↥(Finset.univ.erase i) ≃ {j : Fin N // j ≠ i} :=
          { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
            invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← esub.symm.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj_ne : j.val ≠ i := j.property
        simp [eqv, esub, hj_ne]
      rw [hprod]
      ring
    simp_rw [hsplit, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, expectedCodeLength_def]
  simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Concatenates codewords `c (x 0) ++ ... ++ c (x (N - 1))` for a finite sequence `x : Fin N → X`.
-/
def encodeSeq {X A : Type*} (c : X → List A) {N : ℕ} (x : Fin N → X) : List A :=
  (List.finRange N).flatMap fun k ↦ c (x k)

/-- Definitional unfolding of `encodeSeq`. -/
lemma encodeSeq_def {X A : Type*} (c : X → List A) {N : ℕ} (x : Fin N → X) :
    encodeSeq c x = (List.finRange N).flatMap fun k ↦ c (x k) := by rfl

/-- Exact length of `encodeSeq c x` as the sum of codeword lengths `(c (x k)).length`. -/
@[simp, grind =] theorem length_encodeSeq {X A : Type*} (c : X → List A) {N : ℕ} (x : Fin N → X) :
    (encodeSeq c x).length = ∑ k : Fin N, (c (x k)).length := by
  rw [encodeSeq_def, List.length_flatMap]
  have hmap : ((List.finRange N).map fun k : Fin N ↦ (c (x k)).length) =
      List.ofFn fun k : Fin N ↦ (c (x k)).length := by
    rw [List.ofFn_eq_map]
  rw [hmap, List.sum_ofFn]

private lemma flatMap_fin_congr {β : Type*} {n m : ℕ} (h : n = m)
    (f : Fin n → List β) (g : Fin m → List β)
    (hfg : ∀ (i : ℕ) (h1 : i < n) (h2 : i < m), f ⟨i, h1⟩ = g ⟨i, h2⟩) :
    (List.finRange n).flatMap f = (List.finRange m).flatMap g := by
  subst h
  congr 1
  funext i
  exact hfg i.val i.isLt i.isLt

/-- Dropping the prefix bit offset $\sum_{k < i} \lvert c(x_k) \rvert$ from `encodeSeq c x ++ rest`
exposes `c (x i)` at the head of the remaining stream. -/
theorem drop_encodeSeq {X A : Type*} (c : X → List A) {N : ℕ} (x : Fin N → X) (i : Fin N)
    (rest : List A) :
    (encodeSeq c x ++ rest).drop (∑ k : Fin N, if k.val < i.val then (c (x k)).length else 0) =
      c (x i) ++
        ((List.finRange (N - i.val - 1)).flatMap
          (fun r : Fin (N - i.val - 1) ↦ c (x ⟨i.val + 1 + r.val, by omega⟩)) ++ rest) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [encodeSeq_def, List.finRange_succ, List.flatMap_cons, List.append_assoc]
    refine Fin.cases ?_ ?_ i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, Fin.val_succ, zero_add,
        Finset.sum_const_zero, List.drop_zero, List.flatMap_map]
      congr 2
      refine flatMap_fin_congr (by omega) _ _ fun idx h1 h2 ↦ ?_
      congr 2
      ext
      simp [Nat.add_comm]
    · intro j
      rw [Fin.sum_univ_succ]
      have hlt0 : (0 : Fin (n + 1)).val < j.succ.val := by simp
      have hsum :
          (∑ k : Fin n, if k.succ.val < j.succ.val then (c (x k.succ)).length else 0) =
            ∑ k : Fin n, if k.val < j.val then (c (x k.succ)).length else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
      simp only [hlt0, ↓reduceIte]
      rw [hsum, ← List.drop_drop,
        List.drop_left' (rfl : (c (x 0)).length = (c (x 0)).length), List.flatMap_map]
      have ih_j := ih (fun k : Fin n ↦ x k.succ) j
      rw [encodeSeq_def] at ih_j
      have hfn : (fun a : Fin n ↦ c (x a.succ)) = fun k : Fin n ↦ c (x k.succ) := rfl
      rw [hfn, ih_j]
      congr 2
      refine flatMap_fin_congr (by simp) _ _ fun idx h1 h2 ↦ ?_
      congr 2
      ext
      simp only [Fin.val_succ]
      omega

/-- Streaming decoder recovery from `encodeSeq c x ++ rest` at exact prefix offset
$\sum_{k < i} \lvert c(x_k) \rvert$. -/
theorem decodePrefixCode_drop_encodeSeq {X A : Type*} {c : X → List A}
    {decodeC : List A → Option (X × List A)}
    (hdec : ∀ a rest, decodeC (c a ++ rest) = some (a, rest))
    {N : ℕ} (x : Fin N → X) (i : Fin N) (rest : List A) :
    (decodeC ((encodeSeq c x ++ rest).drop
      (∑ k : Fin N, if k.val < i.val then (c (x k)).length else 0))).map Prod.fst =
      some (x i) := by
  rw [drop_encodeSeq, hdec]
  rfl

/-- Streaming trimmed-code decoder recovery from `encodeSeq (trimmedCode c) x ++ rest` at exact
prefix offset $\sum_{k < i} \lvert c^{\mathrm{tr}}(x_k) \rvert$. -/
theorem decodeTrimmedCode_drop_encodeSeq {L : ℕ} {c : Fin L → List Bool}
    {decodeC : List Bool → Option (Fin L × List Bool)}
    (hdec : ∀ a rest, decodeC (c a ++ rest) = some (a, rest))
    {N : ℕ} (x : Fin N → Fin L) (i : Fin N) (rest : List Bool) :
    (decodeTrimmedCode L decodeC ((encodeSeq (trimmedCode c) x ++ rest).drop
      (∑ k : Fin N, if k.val < i.val then (trimmedCode c (x k)).length else 0))).map Prod.fst =
      some (x i) :=
  decodePrefixCode_drop_encodeSeq (decodeTrimmedCode_append hdec) x i rest

end PaperLib.InformationTheory
