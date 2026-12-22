module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dyadic Finite-Set Codes and Prefix-Free Portfolio Encodings

Bijective dyadic subset codes (`PaperLib.Computability.Complexity.MaxKCover.dyadicCode`),
trailing-`false`-free bit-vector subset encodings
(`PaperLib.Computability.Complexity.MaxKCover.encodeFinsetNat`,
`PaperLib.Computability.Complexity.MaxKCover.decodeBoolListToFinsetNat`,
`PaperLib.Computability.Complexity.MaxKCover.trimFalseBits`), prefix-free 2-bit delimiter-encoded
subset portfolios (`PaperLib.Computability.Complexity.MaxKCover.encodeFinsetPortfolio`,
`PaperLib.Computability.Complexity.MaxKCover.portfolioUnion`), and their polynomial-time
computability combinators over multi-stack Turing machines.

## Main declarations

- **Bijective dyadic subset code**: `PaperLib.Computability.Complexity.MaxKCover.dyadicCode`,
  `PaperLib.Computability.Complexity.MaxKCover.dyadicCode_injective`,
  `PaperLib.Computability.Complexity.MaxKCover.dyadicCode_surjective`,
  `PaperLib.Computability.Complexity.MaxKCover.dyadicCode_bijective`.
- **Trailing-`false`-free bit-vector subset encoding**:
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetNat`,
  `PaperLib.Computability.Complexity.MaxKCover.getElem?_getD_encodeFinsetNat`,
  `PaperLib.Computability.Complexity.MaxKCover.getD_encodeFinsetNat`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetNat_eq_encodeBinaryNat_dyadicCode`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetNat_injective`,
  `PaperLib.Computability.Complexity.MaxKCover.length_encodeFinsetNat_le`,
  `PaperLib.Computability.Complexity.MaxKCover.decodeBoolListToFinsetNat`,
  `PaperLib.Computability.Complexity.MaxKCover.decodeBoolListToFinsetNat_encodeFinsetNat`,
  `PaperLib.Computability.Complexity.MaxKCover.trimFalseBits`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_trimFalseBits`,
  `PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_empty_finsetNat`.
- **Delimiter-encoded subset portfolios & union**:
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetPortfolio`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetPortfolio_eq_encodeBinaryNatList`,
  `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetPortfolio_injective`,
  `PaperLib.Computability.Complexity.MaxKCover.portfolioUnion`,
  `PaperLib.Computability.Complexity.MaxKCover.computableInPolyTime_portfolioUnion`.

## References

* Marina Drygala, Silvio Lattanzi, Andreas Maggiori, Miltiadis Stouras, Ola Svensson, et al.,
  *Data-Driven Solution Portfolios*, arXiv:2412.00717 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability.Complexity.MaxKCover
open _root_.Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

/-- Canonical dyadic code $\nu(J) = \sum_{i \in J} 2^i \in \mathbb{N}$ of a finite set
`J : Finset ℕ`. -/
def dyadicCode (J : Finset ℕ) : ℕ := ∑ i ∈ J, 2 ^ i

lemma dyadicCode_def (J : Finset ℕ) : dyadicCode J = ∑ i ∈ J, 2 ^ i := by rfl

@[simp, grind =] lemma dyadicCode_empty : dyadicCode ∅ = 0 := by simp [dyadicCode_def]

private lemma sum_two_pow_range (r : ℕ) : (∑ i ∈ Finset.range r, 2 ^ i) + 1 = 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma dyadicCode_lt_of_max_sdiff {J₁ J₂ : Finset ℕ} {r : ℕ} (hr₁ : r ∈ J₁) (hr₂ : r ∉ J₂)
    (hgt : ∀ i, r < i → (i ∈ J₁ ↔ i ∈ J₂)) : dyadicCode J₂ < dyadicCode J₁ := by
  have hsplit : ∀ J : Finset ℕ,
      dyadicCode J = (∑ i ∈ J.filter (· ≤ r), 2 ^ i) + ∑ i ∈ J.filter (r < ·), 2 ^ i := fun J ↦ by
    rw [dyadicCode_def, ← Finset.sum_filter_add_sum_filter_not J (· ≤ r)]
    congr 2; ext i; simp only [Finset.mem_filter, not_le]
  have htail : J₁.filter (r < ·) = J₂.filter (r < ·) := by
    ext i; simp only [Finset.mem_filter]; exact and_congr_left fun hi ↦ hgt i hi
  have hle₂ : ∑ i ∈ J₂.filter (· ≤ r), 2 ^ i < 2 ^ r := by
    have hsub : J₂.filter (· ≤ r) ⊆ Finset.range r := fun i hi ↦ by
      simp only [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (lt_of_le_of_ne hi.2 fun heq ↦ hr₂ (heq ▸ hi.1))
    have hsum := Finset.sum_le_sum_of_subset (f := fun i ↦ 2 ^ i) hsub
    have hrng := sum_two_pow_range r
    omega
  have hge₁ : 2 ^ r ≤ ∑ i ∈ J₁.filter (· ≤ r), 2 ^ i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hr₁, le_rfl⟩)
  rw [hsplit J₂, hsplit J₁, htail]; omega

/-- The dyadic code `PaperLib.Computability.Complexity.MaxKCover.dyadicCode` is injective on
`Finset ℕ`. -/
theorem dyadicCode_injective : Function.Injective dyadicCode := by
  intro J₁ J₂ heq; by_contra hne
  have hne_symm : ((J₁ \ J₂) ∪ (J₂ \ J₁)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp; apply hne; ext i
    simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty,
      iff_false, not_or, not_and, not_not] at hemp
    exact ⟨(hemp i).1, (hemp i).2⟩
  let S := (J₁ \ J₂) ∪ (J₂ \ J₁)
  let r := S.max' hne_symm
  have hgt : ∀ i, r < i → (i ∈ J₁ ↔ i ∈ J₂) := fun i hi ↦ by
    have hnot : i ∉ S := fun his ↦ hi.not_ge (S.le_max' i his)
    simp only [S, Finset.mem_union, Finset.mem_sdiff, not_or, not_and, not_not] at hnot
    exact ⟨hnot.1, hnot.2⟩
  rcases Finset.mem_union.mp (S.max'_mem hne_symm) with hr₁ | hr₂
  · rw [Finset.mem_sdiff] at hr₁
    exact (dyadicCode_lt_of_max_sdiff hr₁.1 hr₁.2 hgt).ne heq.symm
  · rw [Finset.mem_sdiff] at hr₂
    exact (dyadicCode_lt_of_max_sdiff hr₂.1 hr₂.2 fun i hi ↦ (hgt i hi).symm).ne heq

/-- Trailing-`false`-free Boolean bit-vector encoding of `J : Finset ℕ`: empty list for `∅`, and
`[decide (0 ∈ J), ..., decide (max J ∈ J)]` for nonempty `J`. -/
def encodeFinsetNat (J : Finset ℕ) : List Bool :=
  if h : J.Nonempty then (List.range (J.max' h + 1)).map (fun i ↦ decide (i ∈ J)) else []

lemma encodeFinsetNat_def (J : Finset ℕ) :
    encodeFinsetNat J =
      if h : J.Nonempty then (List.range (J.max' h + 1)).map (fun i ↦ decide (i ∈ J)) else [] := by
  rfl

@[simp, grind =] lemma encodeFinsetNat_empty : encodeFinsetNat ∅ = [] := by
  simp [encodeFinsetNat_def]

/-- Entry `i` of `encodeFinsetNat J` (via `[i]?.getD false`) equals `decide (i ∈ J)`. -/
@[simp, grind =]
theorem getElem?_getD_encodeFinsetNat (J : Finset ℕ) (i : ℕ) :
    (encodeFinsetNat J)[i]?.getD false = decide (i ∈ J) := by
  rw [encodeFinsetNat_def]
  split_ifs with h
  · by_cases hi : i < J.max' h + 1
    · rw [List.getElem?_eq_getElem (by simp [hi])]; simp
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none, eq_comm]
      exact decide_eq_false fun him ↦ by have hle := J.le_max' i him; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp

/-- Entry `i` of `encodeFinsetNat J` (defaulting to `false` out of bounds) equals
`decide (i ∈ J)`. -/
@[grind =]
theorem getD_encodeFinsetNat (J : Finset ℕ) (i : ℕ) :
    (encodeFinsetNat J).getD i false = decide (i ∈ J) := by
  rw [List.getD_eq_getElem?_getD, getElem?_getD_encodeFinsetNat]

/-- Decodes any Boolean list `L : List Bool` to the finite set `{i < L.length | L[i] = true}`. -/
def decodeBoolListToFinsetNat (L : List Bool) : Finset ℕ :=
  (Finset.range L.length).filter fun i ↦ L.getD i false = true

lemma decodeBoolListToFinsetNat_def (L : List Bool) :
    decodeBoolListToFinsetNat L =
      (Finset.range L.length).filter fun i ↦ L.getD i false = true := by rfl

@[simp, grind =] lemma mem_decodeBoolListToFinsetNat_iff (L : List Bool) (i : ℕ) :
    i ∈ decodeBoolListToFinsetNat L ↔ L.getD i false = true := by
  rw [decodeBoolListToFinsetNat_def, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hge
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h

/-- Decoding `encodeFinsetNat J` recovers `J` identically. -/
@[simp, grind =] theorem decodeBoolListToFinsetNat_encodeFinsetNat (J : Finset ℕ) :
    decodeBoolListToFinsetNat (encodeFinsetNat J) = J := by
  ext i; rw [mem_decodeBoolListToFinsetNat_iff, getD_encodeFinsetNat, decide_eq_true_eq]

/-- The bit-vector encoding `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetNat` is
injective on `Finset ℕ`. -/
theorem encodeFinsetNat_injective : Function.Injective encodeFinsetNat := fun J₁ J₂ h ↦ by
  rw [← decodeBoolListToFinsetNat_encodeFinsetNat J₁,
    ← decodeBoolListToFinsetNat_encodeFinsetNat J₂, h]

/-- If every element of `J` is strictly less than `m`, then `(encodeFinsetNat J).length ≤ m`. -/
theorem length_encodeFinsetNat_le (J : Finset ℕ) (m : ℕ) (h : ∀ i ∈ J, i < m) :
    (encodeFinsetNat J).length ≤ m := by
  rw [encodeFinsetNat_def]
  split_ifs with hne
  · simp only [List.length_map, List.length_range]
    have hlt := h (J.max' hne) (J.max'_mem hne); omega
  · exact Nat.zero_le m

private lemma encodeBinaryNat_eq_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma dyadicCode_decode_encodeBinaryNat (n : ℕ) :
    dyadicCode (decodeBoolListToFinsetNat (encodeBinaryNat n)) = n := by
  have hsum : ∀ L : List Bool, dyadicCode (decodeBoolListToFinsetNat L) =
      ∑ j ∈ Finset.range L.length, if L.getD j false = true then 2 ^ j else 0 := fun L ↦ by
    rw [dyadicCode_def, decodeBoolListToFinsetNat_def, Finset.sum_filter]
  rw [hsum]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons n hn0, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_succ']
      have hmul : (∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            if (encodeBinaryNat (n / 2)).getD j false = true then 2 * 2 ^ j else 0) =
          2 * ∑ j ∈ Finset.range (encodeBinaryNat (n / 2)).length,
            if (encodeBinaryNat (n / 2)).getD j false = true then 2 ^ j else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      rw [hmul, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

/-- The dyadic code `PaperLib.Computability.Complexity.MaxKCover.dyadicCode` is surjective onto
`ℕ`. -/
theorem dyadicCode_surjective : Function.Surjective dyadicCode :=
  fun n ↦ ⟨decodeBoolListToFinsetNat (encodeBinaryNat n), dyadicCode_decode_encodeBinaryNat n⟩

/-- The dyadic code `PaperLib.Computability.Complexity.MaxKCover.dyadicCode` is a bijection between
`Finset ℕ` and `ℕ`. -/
theorem dyadicCode_bijective : Function.Bijective dyadicCode :=
  ⟨dyadicCode_injective, dyadicCode_surjective⟩

private lemma eq_of_getD_eq_of_last_true {L₁ L₂ : List Bool}
    (hget : ∀ i, L₁.getD i false = L₂.getD i false)
    (hlast₁ : L₁ ≠ [] → L₁.getD (L₁.length - 1) false = true)
    (hlast₂ : L₂ ≠ [] → L₂.getD (L₂.length - 1) false = true) : L₁ = L₂ := by
  have hlen : L₁.length = L₂.length := by
    rcases lt_trichotomy L₁.length L₂.length with hlt | heq | hgt
    · have htr := hlast₂ (List.ne_nil_of_length_pos ((Nat.zero_le _).trans_lt hlt))
      rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at htr; cases htr
    · exact heq
    · have htr := hlast₁ (List.ne_nil_of_length_pos ((Nat.zero_le _).trans_lt hgt))
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at htr; cases htr
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hi := hget i
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂] at hi

private lemma encodeBinaryNat_last_true (n : ℕ) :
    encodeBinaryNat n ≠ [] →
      (encodeBinaryNat n).getD ((encodeBinaryNat n).length - 1) false = true := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · intro h; exact (h encodeBinaryNat_zero).elim
    · intro _
      by_cases h1 : n = 1
      · subst h1; rw [encodeBinaryNat_def, Nat.one_bits]; rfl
      · have hd_ne : encodeBinaryNat (n / 2) ≠ [] := fun hemp ↦ by
          have := dyadicCode_decode_encodeBinaryNat (n / 2)
          rw [hemp] at this
          simp only [decodeBoolListToFinsetNat_def, List.length_nil, Finset.range_zero,
            Finset.filter_empty, dyadicCode_empty] at this
          omega
        have hlen_pos : 1 ≤ (encodeBinaryNat (n / 2)).length := List.length_pos_iff.mpr hd_ne
        rw [encodeBinaryNat_eq_cons n hn0, List.length_cons, Nat.add_sub_cancel,
          show (encodeBinaryNat (n / 2)).length = ((encodeBinaryNat (n / 2)).length - 1) + 1 by
            omega, List.getD_cons_succ]
        exact ih (n / 2) (Nat.div_lt_self (by omega) (by decide)) hd_ne

/-- `encodeFinsetNat J` coincides with the canonical LSB-first binary bit representation
`encodeBinaryNat (dyadicCode J)`. -/
theorem encodeFinsetNat_eq_encodeBinaryNat_dyadicCode (J : Finset ℕ) :
    encodeFinsetNat J = encodeBinaryNat (dyadicCode J) := by
  have hdec : decodeBoolListToFinsetNat (encodeBinaryNat (dyadicCode J)) = J :=
    dyadicCode_injective (dyadicCode_decode_encodeBinaryNat (dyadicCode J))
  refine eq_of_getD_eq_of_last_true (fun i ↦ ?_) (fun hne ↦ ?_) (encodeBinaryNat_last_true _)
  · rw [getD_encodeFinsetNat]
    have hmem := congrArg (i ∈ ·) hdec
    simp only [mem_decodeBoolListToFinsetNat_iff] at hmem
    cases h : (encodeBinaryNat (dyadicCode J)).getD i false <;> simp_all
  · have hJ : J.Nonempty := by
      by_contra hemp
      exact hne (by rw [Finset.not_nonempty_iff_eq_empty.mp hemp, encodeFinsetNat_empty])
    have hlen : (encodeFinsetNat J).length = J.max' hJ + 1 := by simp [encodeFinsetNat_def, hJ]
    rw [hlen, Nat.add_sub_cancel, getD_encodeFinsetNat, decide_eq_true_eq]
    exact J.max'_mem hJ

/-- Trims trailing `false` entries from a Boolean list `L : List Bool`, producing the canonical
trailing-`false`-free bit-vector `encodeFinsetNat (decodeBoolListToFinsetNat L)`. -/
def trimFalseBits (L : List Bool) : List Bool := encodeFinsetNat (decodeBoolListToFinsetNat L)

lemma trimFalseBits_def (L : List Bool) :
    trimFalseBits L = encodeFinsetNat (decodeBoolListToFinsetNat L) := by rfl

private lemma filter_range_lt_length (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by
        simp only [List.mem_range] at hi; exact decide_eq_true hi, List.length_range]

/-- Trimming trailing `false` bits (`PaperLib.Computability.Complexity.MaxKCover.trimFalseBits`)
is computable in deterministic polynomial time. -/
theorem computableInPolyTime_trimFalseBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      trimFalseBits := by
  let idB := (id : List Bool → List Bool)
  let enc1 := encodeProdList idB unaryUnit
  have hlen0 : ComputableInPolyTime idB unaryUnit List.length := computableInPolyTime_length idB
  have hhasTrueAfter : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦
        (List.range p.1.length).any (fun j ↦ decide (p.2 ≤ j) && p.1.getD j false)) :=
    (pfst.comp hlen0).exists_lt (ea := enc1)
      ((ple (pfst.comp psnd) psnd).and (pgetD ((pfst (ea := enc1)).comp pfst) psnd))
  have htrimLen : ComputableInPolyTime idB unaryUnit
      (fun L : List Bool ↦
        ((List.range L.length).filter (fun i ↦
          (List.range L.length).any (fun j ↦ decide (i ≤ j) && L.getD j false))).length) :=
    hlen0.count_lt hhasTrueAfter
  refine (htrimLen.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦ ?_
  let J := decodeBoolListToFinsetNat L
  have hcount : ((List.range L.length).filter (fun i ↦
      (List.range L.length).any (fun j ↦ decide (i ≤ j) && L.getD j false))).length =
      (trimFalseBits L).length := by
    rw [trimFalseBits_def, encodeFinsetNat_def]
    split_ifs with hJ
    · have hmax_lt : J.max' hJ < L.length :=
        Finset.mem_range.mp (Finset.mem_of_mem_filter _ (J.max'_mem hJ))
      have hmax_true : L.getD (J.max' hJ) false = true :=
        (mem_decodeBoolListToFinsetNat_iff L _).mp (J.max'_mem hJ)
      have hcongr : (List.range L.length).filter (fun i ↦
            (List.range L.length).any (fun j ↦ decide (i ≤ j) && L.getD j false)) =
          (List.range L.length).filter (fun i ↦ decide (i < J.max' hJ + 1)) := by
        refine List.filter_congr fun i _ ↦ ?_
        by_cases hi : i < J.max' hJ + 1
        · rw [decide_eq_true hi, List.any_eq_true]
          exact ⟨J.max' hJ, List.mem_range.mpr hmax_lt, by
            rw [decide_eq_true (Nat.le_of_lt_succ hi), hmax_true]; rfl⟩
        · rw [decide_eq_false hi, List.any_eq_false]
          intro j _
          by_cases hij : i ≤ j
          · rw [decide_eq_true hij, Bool.true_and]; intro htr
            have hle := J.le_max' j ((mem_decodeBoolListToFinsetNat_iff L j).mpr htr); omega
          · rw [decide_eq_false hij, Bool.false_and]; exact Bool.false_ne_true
      rw [hcongr, filter_range_lt_length L.length (J.max' hJ + 1) (by omega),
        List.length_map, List.length_range]
    · simp only [List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i _; rw [Bool.not_eq_true, List.any_eq_false]; intro j _
      have hj_not : j ∉ J := fun hjJ ↦ hJ ⟨j, hjJ⟩
      have hfalse : L.getD j false = false := by
        rw [← Bool.not_eq_true]
        exact fun h ↦ hj_not ((mem_decodeBoolListToFinsetNat_iff L j).mpr h)
      rw [hfalse, Bool.and_false]; exact Bool.false_ne_true
  rw [hcount]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hget := getD_encodeFinsetNat J i
  rw [← trimFalseBits_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂,
    Option.getD_some] at hget
  rw [hget]; dsimp only [J]
  have hmem := mem_decodeBoolListToFinsetNat_iff L i
  cases hL : L.getD i false <;> (rw [hL] at hmem; simp [hmem])

/-- Output-encoding combinator for `Finset ℕ`: if `g : X → List Bool` is computable in polynomial
time and `f x = decodeBoolListToFinsetNat (g x)` for all `x`, then `f` is computable in polynomial
time into `encodeFinsetNat`. -/
theorem ComputableInPolyTime.encodeFinsetNat_of_boolList {X : Type} {Γ : Type} {eX : X → List Γ}
    {g : X → List Bool} {f : X → Finset ℕ}
    (hg : ComputableInPolyTime eX (id : List Bool → List Bool) g)
    (hf : ∀ x, f x = decodeBoolListToFinsetNat (g x)) :
    ComputableInPolyTime eX encodeFinsetNat f :=
  of_encode_eq (hg.comp computableInPolyTime_trimFalseBits) fun x ↦ by
    dsimp only [Function.comp_apply]; rw [trimFalseBits_def, ← hf x]

/-- The constant empty-subset map `fun _ ↦ (∅ : Finset ℕ)` is computable in deterministic
polynomial time from any finite-alphabet encoding `eX`. -/
theorem computableInPolyTime_empty_finsetNat {X : Type} {Γ : Type} [Finite Γ] (eX : X → List Γ) :
    ComputableInPolyTime eX encodeFinsetNat (fun _ ↦ (∅ : Finset ℕ)) :=
  computableInPolyTime_const eX encodeFinsetNat ∅

/-- Decidability of the dyadic-code order `dyadicCode A ≤ dyadicCode B` on `Finset ℕ`. -/
instance instDecidableRelDyadicCodeLe :
    DecidableRel (fun A B : Finset ℕ ↦ dyadicCode A ≤ dyadicCode B) :=
  fun A B ↦ inferInstanceAs (Decidable (dyadicCode A ≤ dyadicCode B))

/-- Transitivity of `dyadicCode A ≤ dyadicCode B` on `Finset ℕ`. -/
instance instIsTransDyadicCodeLe :
    IsTrans (Finset ℕ) (fun A B ↦ dyadicCode A ≤ dyadicCode B) := ⟨fun _ _ _ ↦ le_trans⟩

/-- Antisymmetry of `dyadicCode A ≤ dyadicCode B` on `Finset ℕ` (via `dyadicCode_injective`). -/
instance instAntisymmDyadicCodeLe :
    Std.Antisymm (fun A B : Finset ℕ ↦ dyadicCode A ≤ dyadicCode B) :=
  ⟨fun _ _ h₁ h₂ ↦ dyadicCode_injective (le_antisymm h₁ h₂)⟩

/-- Totality of `dyadicCode A ≤ dyadicCode B` on `Finset ℕ`. -/
instance instTotalDyadicCodeLe :
    Std.Total (fun A B : Finset ℕ ↦ dyadicCode A ≤ dyadicCode B) :=
  ⟨fun A B ↦ le_total (dyadicCode A) (dyadicCode B)⟩

/-- Prefix-free 2-bit delimiter encoding of a finite portfolio `P : Finset (Finset ℕ)` of finite
subsets of `ℕ`, listing elements of `P` in increasing order of `dyadicCode`. -/
def encodeFinsetPortfolio (P : Finset (Finset ℕ)) : List Bool :=
  ((P.sort fun A B ↦ dyadicCode A ≤ dyadicCode B).map encodeFinsetNat).flatMap
    fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

lemma encodeFinsetPortfolio_def (P : Finset (Finset ℕ)) :
    encodeFinsetPortfolio P =
      ((P.sort fun A B ↦ dyadicCode A ≤ dyadicCode B).map encodeFinsetNat).flatMap
        fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := by rfl

@[simp, grind =] lemma encodeFinsetPortfolio_empty : encodeFinsetPortfolio ∅ = [] := by
  simp [encodeFinsetPortfolio_def]

/-- `encodeFinsetPortfolio P` equals `encodeBinaryNatList` applied to the sorted dyadic codes of
`P`. -/
theorem encodeFinsetPortfolio_eq_encodeBinaryNatList (P : Finset (Finset ℕ)) :
    encodeFinsetPortfolio P =
      encodeBinaryNatList ((P.sort fun A B ↦ dyadicCode A ≤ dyadicCode B).map dyadicCode) := by
  rw [encodeFinsetPortfolio_def, encodeBinaryNatList_def, List.flatMap_map, List.flatMap_map]
  exact List.flatMap_congr fun J _ ↦ by rw [encodeFinsetNat_eq_encodeBinaryNat_dyadicCode]

/-- The portfolio encoding `PaperLib.Computability.Complexity.MaxKCover.encodeFinsetPortfolio` is
injective on `Finset (Finset ℕ)`. -/
theorem encodeFinsetPortfolio_injective : Function.Injective encodeFinsetPortfolio := by
  intro P₁ P₂ h
  rw [encodeFinsetPortfolio_eq_encodeBinaryNatList,
    encodeFinsetPortfolio_eq_encodeBinaryNatList] at h
  have hsort : P₁.sort (fun A B ↦ dyadicCode A ≤ dyadicCode B) =
      P₂.sort (fun A B ↦ dyadicCode A ≤ dyadicCode B) :=
    (List.map_injective_iff.mpr dyadicCode_injective) (encodeBinaryNatList_injective h)
  simpa only [Finset.sort_toFinset] using congrArg List.toFinset hsort

/-- Union $\bigcup_{J \in P} J$ of all subsets in a finite portfolio `P : Finset (Finset ℕ)`. -/
def portfolioUnion (P : Finset (Finset ℕ)) : Finset ℕ := P.biUnion id

lemma portfolioUnion_def (P : Finset (Finset ℕ)) : portfolioUnion P = P.biUnion id := by rfl

@[grind =] lemma mem_portfolioUnion_iff (P : Finset (Finset ℕ)) (i : ℕ) :
    i ∈ portfolioUnion P ↔ ∃ J ∈ P, i ∈ J := by simp [portfolioUnion_def]

private def hasBitAtOffset (W : List Bool) (p i : ℕ) : Bool :=
  decide (i ≤ p) && W.getD (2 * p) false && W.getD (2 * p + 1) false &&
    (decide (p = i) || !(W.getD (2 * (p - i - 1)) false)) &&
    (List.range p).all (fun q ↦ !(decide (p - i ≤ q)) || W.getD (2 * q) false)

private lemma pair_block_getD (bs r : List Bool) :
    ((bs.flatMap (fun b ↦ [true, b]) ++ r).length = 2 * bs.length + r.length) ∧
    (∀ q < bs.length,
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
    (∀ q, (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false =
      r.getD q false) := by
  induction bs with
  | nil => exact ⟨by simp, fun _ h ↦ by simp at h, fun _ ↦ by simp⟩
  | cons b bs ih =>
    refine ⟨by simp [ih.1]; omega, fun q hq ↦ ?_, fun q ↦ ?_⟩
    · cases q with
      | zero => simp
      | succ q' =>
        simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
          show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using ih.2.1 q' (by simpa using hq)
    · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using ih.2.2 q

private lemma any_hasBitAtOffset_blocks (bss : List (List Bool)) :
    (bss.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]).length % 2 = 0 ∧
      ∀ i, ((List.range
          ((bss.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]).length /
            2)).any fun p ↦
          hasBitAtOffset
            (bss.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) p i) =
        bss.any (fun bs ↦ bs.getD i false) := by
  induction bss with
  | nil => exact ⟨rfl, fun _ ↦ rfl⟩
  | cons bs bss ih =>
    set rest := bss.flatMap fun cs ↦ cs.flatMap (fun b ↦ [true, b]) ++ [false, false]
    set W := bs.flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest)
    have hW_eq : ((bs :: bss).flatMap fun cs ↦ cs.flatMap (fun b ↦ [true, b]) ++ [false, false]) =
        W := by simp [W, rest, List.append_assoc]
    rw [hW_eq]
    have hpb := pair_block_getD bs ([false, false] ++ rest)
    have hlenW : W.length = 2 * bs.length + 2 + rest.length := by
      have h1 : W.length = 2 * bs.length + ([false, false] ++ rest).length := hpb.1
      simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
    have hev : W.length % 2 = 0 := by have := ih.1; omega
    have hB : W.length / 2 = bs.length + 1 + rest.length / 2 := by have := ih.1; omega
    have hdelim0 : W.getD (2 * bs.length) false = false := by
      have h0 := hpb.2.2 0; rw [Nat.add_zero] at h0; exact h0
    have hshift : ∀ k, W.getD (2 * (bs.length + 1) + k) false = rest.getD k false := fun k ↦ by
      have hk := hpb.2.2 (k + 2)
      rw [show 2 * bs.length + (k + 2) = 2 * (bs.length + 1) + k by omega] at hk; exact hk
    refine ⟨hev, fun i ↦ ?_⟩
    rw [hB, show bs.length + 1 + rest.length / 2 = (bs.length + 1) + rest.length / 2 by rfl,
      List.range_add, List.any_append, List.range_succ, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, List.any_map]
    have hmid : hasBitAtOffset W bs.length i = false := by
      dsimp only [hasBitAtOffset]; rw [hdelim0]; simp
    have hpre : ((List.range bs.length).any fun p ↦ hasBitAtOffset W p i) = bs.getD i false := by
      by_cases hi : i < bs.length
      · have hval_eq : hasBitAtOffset W i i = bs.getD i false := by
          have hall : (List.range i).all (fun q ↦ !(decide (i - i ≤ q)) || W.getD (2 * q) false) =
              true := List.all_eq_true.mpr fun q hq ↦ by
            rw [(hpb.2.1 q ((List.mem_range.mp hq).trans hi)).1, Bool.or_true]
          dsimp only [hasBitAtOffset]
          rw [decide_eq_true le_rfl, (hpb.2.1 i hi).1, (hpb.2.1 i hi).2, decide_eq_true rfl, hall]
          simp
        cases hbs : bs.getD i false
        · rw [List.any_eq_false]; intro p hp
          have hpm := List.mem_range.mp hp
          rcases lt_trichotomy p i with hlt | rfl | hgt
          · dsimp only [hasBitAtOffset]; rw [decide_eq_false (by omega : ¬ i ≤ p)]; simp
          · rw [hval_eq, hbs]; exact Bool.false_ne_true
          · have hprev : W.getD (2 * (p - i - 1)) false = true :=
              (hpb.2.1 (p - i - 1) (by omega)).1
            dsimp only [hasBitAtOffset]; rw [decide_eq_false (by omega : p ≠ i), hprev]; simp
        · exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hval_eq.trans hbs⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          List.any_eq_false]
        intro p hp; have hpm := List.mem_range.mp hp
        dsimp only [hasBitAtOffset]; rw [decide_eq_false (by omega : ¬ i ≤ p)]; simp
    have hpost : ((List.range (rest.length / 2)).any
        (Function.comp (fun p ↦ hasBitAtOffset W p i) (bs.length + 1 + ·))) =
        ((List.range (rest.length / 2)).any fun p' ↦ hasBitAtOffset rest p' i) := by
      refine List.any_congr rfl fun p' ↦ ?_
      dsimp only [Function.comp_def]
      let p := bs.length + 1 + p'
      by_cases hip' : i ≤ p'
      · have hev0 : W.getD (2 * p) false = rest.getD (2 * p') false := by
          simpa [p, Nat.mul_add] using hshift (2 * p')
        have hev1 : W.getD (2 * p + 1) false = rest.getD (2 * p' + 1) false := by
          simpa [p, show 2 * (bs.length + 1) + (2 * p' + 1) =
            2 * (bs.length + 1 + p') + 1 by omega] using hshift (2 * p' + 1)
        have hstart : (decide (p = i) || !(W.getD (2 * (p - i - 1)) false)) =
            (decide (p' = i) || !(rest.getD (2 * (p' - i - 1)) false)) := by
          rcases eq_or_lt_of_le hip' with rfl | hlt
          · rw [decide_eq_false (by omega : p ≠ i), decide_eq_true rfl,
              show p - i - 1 = bs.length by omega, hdelim0]; rfl
          · rw [decide_eq_false (by omega : p ≠ i), decide_eq_false (by omega : p' ≠ i)]
            have hsh := hshift (2 * (p' - i - 1))
            rw [show 2 * (bs.length + 1) + 2 * (p' - i - 1) = 2 * (p - i - 1) by omega] at hsh
            rw [hsh]
        have hall : (List.range p).all (fun q ↦ !(decide (p - i ≤ q)) || W.getD (2 * q) false) =
            (List.range p').all (fun q' ↦ !(decide (p' - i ≤ q')) || rest.getD (2 * q') false) := by
          rw [show p = (bs.length + 1) + p' by rfl, List.range_add, List.all_append, List.all_map]
          have hall_pre : (List.range (bs.length + 1)).all
              (fun q ↦ !(decide (p - i ≤ q)) || W.getD (2 * q) false) = true :=
            List.all_eq_true.mpr fun q hq ↦ by
              have hql := List.mem_range.mp hq
              rw [decide_eq_false (by omega : ¬ p - i ≤ q)]; rfl
          rw [hall_pre, Bool.true_and]
          refine List.all_congr rfl fun q' ↦ ?_
          dsimp only [Function.comp_def]
          have hsh := hshift (2 * q')
          rw [show 2 * (bs.length + 1) + 2 * q' = 2 * (bs.length + 1 + q') by omega] at hsh
          rw [hsh, show decide (p - i ≤ bs.length + 1 + q') = decide (p' - i ≤ q') by
            simp only [decide_eq_decide]; omega]
        dsimp only [hasBitAtOffset]
        rw [decide_eq_true (by omega : i ≤ p), decide_eq_true hip', hev0, hev1, hstart, hall]
      · have hfalse_rest : hasBitAtOffset rest p' i = false := by
          dsimp only [hasBitAtOffset]; rw [decide_eq_false hip']; simp
        rw [hfalse_rest]
        by_cases hip : i ≤ p
        · have hall_false : (List.range p).all
              (fun q ↦ !(decide (p - i ≤ q)) || W.getD (2 * q) false) = false :=
            List.all_eq_false.mpr ⟨bs.length, List.mem_range.mpr (by omega), by
              rw [decide_eq_true (by omega : p - i ≤ bs.length), hdelim0]; simp⟩
          dsimp only [hasBitAtOffset]; rw [hall_false, Bool.and_false]
        · dsimp only [hasBitAtOffset]; rw [decide_eq_false hip]; simp
    rw [hmid, Bool.or_false, hpre, hpost, ih.2 i, List.any_cons]

/-- Computing the union `portfolioUnion P` from `encodeFinsetPortfolio P` into `encodeFinsetNat`
runs in deterministic polynomial time. -/
theorem computableInPolyTime_portfolioUnion :
    ComputableInPolyTime encodeFinsetPortfolio encodeFinsetNat portfolioUnion := by
  let idB := (id : List Bool → List Bool)
  have hW : ComputableInPolyTime encodeFinsetPortfolio idB encodeFinsetPortfolio :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  let encP := encodeFinsetPortfolio
  let enc1 := encodeProdList encP unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hB : ComputableInPolyTime encP unaryUnit
      (fun P : Finset (Finset ℕ) ↦ (encodeFinsetPortfolio P).length / 2) :=
    pdiv (hW.comp (computableInPolyTime_length idB)) (pconst 2)
  have hB1 : ComputableInPolyTime enc1 unaryUnit
      (fun x : Finset (Finset ℕ) × ℕ ↦ (encodeFinsetPortfolio x.1).length / 2) :=
    pfst.comp hB
  have hW2 : ComputableInPolyTime enc2 idB
      (fun x : (Finset (Finset ℕ) × ℕ) × ℕ ↦ encodeFinsetPortfolio x.1.1) :=
    (pfst.comp pfst).comp hW
  have hi2 : ComputableInPolyTime enc2 unaryUnit
      (fun x : (Finset (Finset ℕ) × ℕ) × ℕ ↦ x.1.2) := pfst.comp psnd
  have hp2 : ComputableInPolyTime enc2 unaryUnit
      (fun x : (Finset (Finset ℕ) × ℕ) × ℕ ↦ x.2) := psnd
  have hW3 : ComputableInPolyTime enc3 idB
      (fun x : ((Finset (Finset ℕ) × ℕ) × ℕ) × ℕ ↦ encodeFinsetPortfolio x.1.1.1) :=
    pfst.comp hW2
  have hi3 : ComputableInPolyTime enc3 unaryUnit
      (fun x : ((Finset (Finset ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.1.2) := pfst.comp hi2
  have hp3 : ComputableInPolyTime enc3 unaryUnit
      (fun x : ((Finset (Finset ℕ) × ℕ) × ℕ) × ℕ ↦ x.1.2) := pfst.comp hp2
  have hq3 : ComputableInPolyTime enc3 unaryUnit
      (fun x : ((Finset (Finset ℕ) × ℕ) × ℕ) × ℕ ↦ x.2) := psnd
  have hallPred : ComputableInPolyTime enc2 encodeBool
      (fun x : (Finset (Finset ℕ) × ℕ) × ℕ ↦
        (List.range x.2).all fun q ↦
          !(decide (x.2 - x.1.2 ≤ q)) || (encodeFinsetPortfolio x.1.1).getD (2 * q) false) :=
    hp2.forall_lt ((ple (psub hp3 hi3) hq3).not.or (pgetD hW3 (pmul (pconst 2) hq3)))
  have hbitPred : ComputableInPolyTime enc2 encodeBool
      (fun x : (Finset (Finset ℕ) × ℕ) × ℕ ↦
        hasBitAtOffset (encodeFinsetPortfolio x.1.1) x.2 x.1.2) :=
    ((((ple hi2 hp2).and (pgetD hW2 (pmul (pconst 2) hp2))).and
        (pgetD hW2 (padd (pmul (pconst 2) hp2) (pconst 1)))).and
      ((peq hp2 hi2).or (pgetD hW2 (pmul (pconst 2) (psub (psub hp2 hi2) (pconst 1)))).not)).and
      hallPred
  have horMask : ComputableInPolyTime encP idB
      (fun P : Finset (Finset ℕ) ↦
        (List.range ((encodeFinsetPortfolio P).length / 2)).map fun i ↦
          (List.range ((encodeFinsetPortfolio P).length / 2)).any fun p ↦
            hasBitAtOffset (encodeFinsetPortfolio P) p i) :=
    hB.build_bool_list (hB1.exists_lt hbitPred)
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
      horMask fun P ↦ ?_
  ext i
  rw [mem_decodeBoolListToFinsetNat_iff, mem_portfolioUnion_iff]
  let L := (P.sort fun A B ↦ dyadicCode A ≤ dyadicCode B).map encodeFinsetNat
  have hany := (any_hasBitAtOffset_blocks L).2 i
  have henc_eq : (L.flatMap fun bs ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) =
      encodeFinsetPortfolio P := rfl
  rw [henc_eq] at hany
  by_cases hiB : i < (encodeFinsetPortfolio P).length / 2
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hiB])]
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, hany, L, List.any_map,
      List.any_eq_true, Function.comp_def, Finset.mem_sort]
    refine ⟨fun ⟨J, hJP, hiJ⟩ ↦ ⟨J, hJP, ?_⟩, fun ⟨J, hJP, hget⟩ ↦ ⟨J, hJP, ?_⟩⟩
    · rw [getD_encodeFinsetNat, decide_eq_true_eq]; exact hiJ
    · rw [getD_encodeFinsetNat, decide_eq_true_eq] at hget; exact hget
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    simp only [Bool.false_eq_true, iff_false]
    rintro ⟨J, hJP, hiJ⟩
    have htr : ((List.range ((encodeFinsetPortfolio P).length / 2)).any fun p ↦
        hasBitAtOffset (encodeFinsetPortfolio P) p i) = true := by
      rw [hany]; simp only [L, List.any_map, List.any_eq_true, Function.comp_def, Finset.mem_sort]
      exact ⟨J, hJP, by rw [getD_encodeFinsetNat, decide_eq_true_eq]; exact hiJ⟩
    rcases List.any_eq_true.mp htr with ⟨p, hp, hbit⟩
    have hpB : p < (encodeFinsetPortfolio P).length / 2 := List.mem_range.mp hp
    simp only [hasBitAtOffset, Bool.and_eq_true, decide_eq_true_eq] at hbit
    have hip : i ≤ p := hbit.1.1.1.1
    omega

end PaperLib.Computability.Complexity.MaxKCover
