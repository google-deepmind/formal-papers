module

public import PaperLib.InformationTheory.Coding.Enumerative.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Cover's Enumerative Coding and Constant-Weight Specialization

This module formalizes Cover's universal enumerative source coding scheme over an arbitrary
finite linearly ordered alphabet `A : Finset α`, together with its specialization to binary
constant-weight codes:

1. **Cover enumerative index (`InformationTheory.coverIndex`)**: the lexicographic rank sum
   `∑ i < x.length, ∑ a ∈ A.filter (· < x[i]), prefixCount S (x.take i ++ [a])`, proved equal
   to `(S.filter (· < x)).card` for `S ⊆ List.finsetWordsOfLength A n` and
   `x ∈ List.finsetWordsOfLength A n`, inducing a strict order-preserving bijection onto
   `Finset.range S.card`.
2. **Cumulative counts and sequential step decoder (`InformationTheory.coverCumCount`,
   `InformationTheory.coverPickAux`, `InformationTheory.coverStep`,
   `InformationTheory.coverDecodeWordsAux`, `InformationTheory.coverDecodeWords`)**: computable
   sorted-alphabet interval selection and recursive rank decoding, yielding the bundled order
   isomorphism `InformationTheory.coverRankOrderIso : S ≃o Fin S.card`.
3. **Ceiling-logarithm binary code (`InformationTheory.coverCodeLength`,
   `InformationTheory.coverEncode`, `InformationTheory.coverDecode`)**: fixed-width binary
   encoding of width `Nat.clog 2 S.card` (matching `⌈Real.logb 2 S.card⌉₊` for `S.Nonempty`)
   and exact two-sided inversion and lexicographic order preservation between `S` and
   `S.image (coverEncode A S)`.
4. **Constant-weight specialization (`InformationTheory.constWeightWords`)**: binary words of
   length `n` and Hamming weight `ν`, cardinality `Nat.choose n ν`, guarded prefix-count
   formula, and Cover's binomial rank identity.
5. **Concrete witnesses**: full encoding/decoding trace for `constWeightWords 3 2` and sharpness
   witness for the weight-overflow guard in `prefixCount_constWeightWords`.

## Main declarations

* `InformationTheory.coverIndex`, `InformationTheory.coverIndex_def`,
  `InformationTheory.coverIndex_nil`, `InformationTheory.coverIndex_empty`,
  `InformationTheory.coverIndex_append_singleton`, `InformationTheory.coverIndex_eq_card_filter_lt`,
  `InformationTheory.coverIndex_lt_card`, `InformationTheory.coverIndex_lt_iff`,
  `InformationTheory.coverIndex_injOn`, `InformationTheory.coverIndex_image`.
* `InformationTheory.coverCumCount`, `InformationTheory.coverCumCount_def`,
  `InformationTheory.coverCumCount_empty`, `InformationTheory.coverCumCount_mono_right`,
  `InformationTheory.coverCumCount_add_prefixCount_le`,
  `InformationTheory.coverCumCount_add_prefixCount_le_prefixCount`,
  `InformationTheory.coverPickAux`, `InformationTheory.coverPickAux_def`,
  `InformationTheory.coverStep`, `InformationTheory.coverStep_def`,
  `InformationTheory.coverStep_empty_alphabet`, `InformationTheory.coverStep_eq_some_iff`,
  `InformationTheory.coverStep_eq_none_iff`, `InformationTheory.exists_coverStep_eq_some`.
* `InformationTheory.coverDecodeWordsAux`, `InformationTheory.coverDecodeWordsAux_def`,
  `InformationTheory.coverDecodeWordsAux_zero`, `InformationTheory.coverDecodeWords`,
  `InformationTheory.coverDecodeWords_def`, `InformationTheory.coverDecodeWords_zero`,
  `InformationTheory.coverDecodeWords_mem`, `InformationTheory.coverIndex_coverDecodeWords`,
  `InformationTheory.coverDecodeWords_coverIndex`, `InformationTheory.coverRankOrderIso`,
  `InformationTheory.coverRankOrderIso_apply`, `InformationTheory.coverRankOrderIso_symm_apply`.
* `InformationTheory.coverCodeLength`, `InformationTheory.coverCodeLength_def`,
  `InformationTheory.coverCodeLength_empty`, `InformationTheory.coverCodeLength_singleton`,
  `InformationTheory.card_le_two_pow_coverCodeLength`,
  `InformationTheory.coverCodeLength_eq_natCeil_logb`,
  `InformationTheory.coverEncode`, `InformationTheory.coverEncode_def`,
  `InformationTheory.coverDecode`, `InformationTheory.coverDecode_def`,
  `InformationTheory.length_coverEncode`, `InformationTheory.coverEncode_mem_finsetWordsOfLength`,
  `InformationTheory.bitsToNat_coverEncode`, `InformationTheory.coverDecode_coverEncode`,
  `InformationTheory.coverDecode_mem`, `InformationTheory.coverEncode_coverDecode`,
  `InformationTheory.coverEncode_mem_image_iff`, `InformationTheory.coverEncode_lt_iff`,
  `InformationTheory.coverEncode_injOn`.
* `InformationTheory.constWeightWords`, `InformationTheory.constWeightWords_def`,
  `InformationTheory.sum_finTwo_val_eq_count_one`, `InformationTheory.mem_constWeightWords`,
  `InformationTheory.constWeightWords_subset_finsetWordsOfLength`,
  `InformationTheory.card_constWeightWords`, `InformationTheory.prefixCount_constWeightWords`,
  `InformationTheory.prefixCount_constWeightWords_of_length_gt`,
  `InformationTheory.coverIndex_constWeightWords`.
* `InformationTheory.cover_constWeight_three_two_witness`,
  `InformationTheory.constWeight_overflow_guard_witness`.

## References

* Boris Ryabko, *A general method for the development of constrained codes*, arXiv:2405.14570
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InformationTheory

private lemma prefix_take_append_singleton_iff {α : Type*} {w x : List α} {i : ℕ}
    (hiw : i < w.length) (hix : i < x.length) (a : α) :
    (x.take i ++ [a]) <+: w ↔ w.take i = x.take i ∧ w[i]'hiw = a := by
  constructor
  · rintro ⟨r, hr⟩
    have htake_lhs : (x.take i ++ [a] ++ r).take i = x.take i := by
      rw [List.append_assoc, List.take_append_of_le_length (by
        rw [List.length_take_of_le hix.le]), List.take_take, Nat.min_self]
    have htake : w.take i = x.take i := by rw [← hr, htake_lhs]
    have hget : w[i]'hiw = a := by
      have hi_len : (x.take i).length = i := List.length_take_of_le hix.le
      have hr' : x.take i ++ (a :: r) = w := by
        simpa only [List.append_assoc, List.singleton_append] using hr
      subst hr'
      simp only [List.getElem_append_right hi_len.le, hi_len, Nat.sub_self, List.getElem_cons_zero]
    exact ⟨htake, hget⟩
  · rintro ⟨htake, hget⟩
    refine ⟨w.drop (i + 1), ?_⟩
    rw [List.append_assoc, List.singleton_append, ← hget, List.getElem_cons_drop hiw,
      ← htake, List.take_append_drop]

section CoverIndex

variable {α : Type*} [LinearOrder α]

/-- Cover's enumerative lexicographic index of `x` with respect to a fixed-length codeword set
`S` over a linearly ordered finite alphabet `A`. -/
def coverIndex (A : Finset α) (S : Finset (List α)) (x : List α) : ℕ :=
  ∑ i ∈ Finset.range x.length,
    if hi : i < x.length then
      ∑ a ∈ A.filter (· < x[i]), prefixCount S (x.take i ++ [a])
    else 0

/-- Definitional unfolding of `InformationTheory.coverIndex`. -/
lemma coverIndex_def (A : Finset α) (S : Finset (List α)) (x : List α) :
    coverIndex A S x =
      ∑ i ∈ Finset.range x.length,
        if hi : i < x.length then
          ∑ a ∈ A.filter (· < x[i]), prefixCount S (x.take i ++ [a])
        else 0 := rfl

/-- The Cover enumerative index of the empty word `[]` is `0`. -/
@[simp, grind =] lemma coverIndex_nil (A : Finset α) (S : Finset (List α)) :
    coverIndex A S [] = 0 := by
  simp only [coverIndex_def, List.length_nil, Finset.range_zero, Finset.sum_empty]

/-- The Cover enumerative index relative to the empty codeword set `∅` is `0`. -/
@[simp, grind =] lemma coverIndex_empty (A : Finset α) (x : List α) :
    coverIndex A (∅ : Finset (List α)) x = 0 := by
  simp only [coverIndex_def, prefixCount_empty, Finset.sum_const_zero, dite_eq_ite, ite_self]

/-- Appending a single letter `b` to `x` adds the prefix counts of `x ++ [a]` for all
`a ∈ A` with `a < b`. -/
lemma coverIndex_append_singleton (A : Finset α) (S : Finset (List α))
    (x : List α) (b : α) :
    coverIndex A S (x ++ [b]) =
      coverIndex A S x + ∑ a ∈ A.filter (· < b), prefixCount S (x ++ [a]) := by
  have hrange : Finset.range (x ++ [b]).length = Finset.range (x.length + 1) := by
    simp only [List.length_append, List.length_singleton]
  rw [coverIndex_def, coverIndex_def, hrange, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hix : i < x.length := Finset.mem_range.mp hi
    have hixb : i < (x ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    simp only [hixb, ↓reduceDIte, hix]
    have hget : (x ++ [b])[i]'hixb = x[i]'hix := List.getElem_append_left hix
    have htake : (x ++ [b]).take i = x.take i := List.take_append_of_le_length hix.le
    rw [hget, htake]
  · have hlen : x.length < (x ++ [b]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    simp only [hlen, ↓reduceDIte]
    have hget : (x ++ [b])[x.length]'hlen = b := by
      simp only [List.getElem_append_right (le_refl x.length), Nat.sub_self, List.getElem_singleton]
    have htake : (x ++ [b]).take x.length = x := List.take_left
    rw [hget, htake]

private lemma list_lt_iff_exists_take_eq {w x : List α}
    (hlen : w.length = x.length) :
    w < x ↔ ∃ (i : ℕ) (hi : i < x.length), w.take i = x.take i ∧ w[i]'(hlen ▸ hi) < x[i] := by
  constructor
  · intro hlt
    change List.Lex (· < ·) w x at hlt
    induction w generalizing x with
    | nil =>
      have hx : x = [] := List.length_eq_zero_iff.mp hlen.symm
      subst hx
      cases hlt
    | cons b w' ih =>
      rcases x with _ | ⟨c, x'⟩
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · have hlen' : w'.length = x'.length := by simp only [List.length_cons] at hlen; omega
        cases hlt with
        | rel hbc =>
          exact ⟨0, Nat.zero_lt_succ _, rfl, hbc⟩
        | cons hw'x' =>
          obtain ⟨i, hi, htake, hget⟩ := ih (x := x') hlen' hw'x'
          exact ⟨i + 1, Nat.succ_lt_succ hi, by simp only [List.take_succ_cons, htake], hget⟩
  · rintro ⟨i, hi, htake, hget⟩
    induction i generalizing w x with
    | zero =>
      rcases w with _ | ⟨b, w'⟩
      · simp only [List.length_nil] at hlen; omega
      rcases x with _ | ⟨c, x'⟩
      · simp only [List.length_nil] at hi; omega
      exact List.Lex.rel hget
    | succ i ih =>
      rcases w with _ | ⟨b, w'⟩
      · simp only [List.length_nil] at hlen; omega
      rcases x with _ | ⟨c, x'⟩
      · simp only [List.length_nil] at hi; omega
      have hlen' : w'.length = x'.length := by simp only [List.length_cons] at hlen; omega
      have hi' : i < x'.length := by simp only [List.length_cons] at hi; omega
      simp only [List.take_succ_cons, List.cons.injEq] at htake
      rcases htake with ⟨rfl, htake'⟩
      exact List.Lex.cons (ih hlen' hi' htake' hget)

/-- For any subset `S` of length-`n` words over `A` and any word `x` of length `n` over `A`,
`coverIndex A S x` equals the number of codewords `w ∈ S` strictly preceding `x`
lexicographically. -/
theorem coverIndex_eq_card_filter_lt {A : Finset α} {n : ℕ} {S : Finset (List α)}
    {x : List α} (hS : S ⊆ List.finsetWordsOfLength A n)
    (hx : x ∈ List.finsetWordsOfLength A n) :
    coverIndex A S x = (S.filter (· < x)).card := by
  have hxlen : x.length = n := List.length_eq_of_mem_finsetWordsOfLength hx
  have hpart : S.filter (· < x) =
      (Finset.range x.length).biUnion fun i ↦
        if hi : i < x.length then
          (A.filter (· < x[i])).biUnion fun a ↦ S.filter ((x.take i ++ [a]) <+: ·)
        else ∅ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hwS, hwx⟩
      have hwlen : w.length = x.length :=
        (List.length_eq_of_mem_finsetWordsOfLength (hS hwS)).trans hxlen.symm
      obtain ⟨i, hi, htake, hget⟩ := (list_lt_iff_exists_take_eq hwlen).mp hwx
      have hwi_mem : w[i]'(hwlen ▸ hi) ∈ A :=
        List.mem_of_mem_of_mem_finsetWordsOfLength (hS hwS) (List.getElem_mem _)
      refine ⟨i, hi, ?_⟩
      simp only [hi, ↓reduceDIte, Finset.mem_biUnion]
      refine ⟨w[i]'(hwlen ▸ hi), Finset.mem_filter.mpr ⟨hwi_mem, hget⟩,
        Finset.mem_filter.mpr ⟨hwS, ?_⟩⟩
      exact (prefix_take_append_singleton_iff (hwlen ▸ hi) hi _).mpr ⟨htake, rfl⟩
    · rintro ⟨i, hi, hmem⟩
      simp only [hi, ↓reduceDIte, Finset.mem_biUnion] at hmem
      rcases hmem with ⟨a, ha, hw⟩
      rw [Finset.mem_filter] at ha hw
      have hwlen : w.length = x.length :=
        (List.length_eq_of_mem_finsetWordsOfLength (hS hw.1)).trans hxlen.symm
      obtain ⟨htake, hget⟩ :=
        (prefix_take_append_singleton_iff (hwlen ▸ hi) hi a).mp hw.2
      refine ⟨hw.1, (list_lt_iff_exists_take_eq hwlen).mpr ⟨i, hi, htake, ?_⟩⟩
      rw [hget]
      exact ha.2
  rw [hpart, Finset.card_biUnion]
  · rw [coverIndex_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hix : i < x.length := Finset.mem_range.mp hi
    simp only [hix, ↓reduceDIte]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [prefixCount_def]
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hwa hwb
      rw [Finset.mem_filter] at hwa hwb
      have hwlen : w.length = x.length :=
        (List.length_eq_of_mem_finsetWordsOfLength (hS hwa.1)).trans hxlen.symm
      have ha_eq := ((prefix_take_append_singleton_iff (hwlen ▸ hix) hix a).mp hwa.2).2
      have hb_eq := ((prefix_take_append_singleton_iff (hwlen ▸ hix) hix b).mp hwb.2).2
      exact hab (ha_eq.symm.trans hb_eq)
  · intro i₁ hi₁ i₂ hi₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hi₁' : i₁ < x.length := Finset.mem_range.mp hi₁
    have hi₂' : i₂ < x.length := Finset.mem_range.mp hi₂
    dsimp only at hw₁ hw₂
    simp only [hi₁', ↓reduceDIte, Finset.mem_biUnion] at hw₁
    simp only [hi₂', ↓reduceDIte, Finset.mem_biUnion] at hw₂
    rcases hw₁ with ⟨a₁, ha₁, hw₁'⟩
    rcases hw₂ with ⟨a₂, ha₂, hw₂'⟩
    rw [Finset.mem_filter] at ha₁ ha₂ hw₁' hw₂'
    have hwlen : w.length = x.length :=
      (List.length_eq_of_mem_finsetWordsOfLength (hS hw₁'.1)).trans hxlen.symm
    obtain ⟨htake₁, hget₁⟩ :=
      (prefix_take_append_singleton_iff (hwlen ▸ hi₁') hi₁' a₁).mp hw₁'.2
    obtain ⟨htake₂, hget₂⟩ :=
      (prefix_take_append_singleton_iff (hwlen ▸ hi₂') hi₂' a₂).mp hw₂'.2
    have hneq : ∀ {j₁ j₂ : ℕ} {a₁ : α} (hj₁ : j₁ < x.length) (hj₂ : j₂ < x.length),
        j₁ < j₂ → w.take j₂ = x.take j₂ → w[j₁]'(hwlen ▸ hj₁) = a₁ → a₁ < x[j₁]'hj₁ →
        False := by
      intro j₁ j₂ a₁ hj₁ hj₂ hlt htake hget ha₁lt
      have h1 : (w.take j₂)[j₁]'(by rw [List.length_take_of_le (hwlen ▸ hj₂.le)]; exact hlt) =
          w[j₁]'(hwlen ▸ hj₁) := List.getElem_take
      have h2 : (x.take j₂)[j₁]'(by rw [List.length_take_of_le hj₂.le]; exact hlt) =
          x[j₁]'hj₁ := List.getElem_take
      have hget_take : w[j₁]'(hwlen ▸ hj₁) = x[j₁]'hj₁ := by rw [← h1, ← h2]; congr 1
      rw [hget] at hget_take
      exact absurd hget_take (ne_of_lt ha₁lt)
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · exact hneq hi₁' hi₂' h12 htake₂ hget₁ ha₁.2
    · exact hne rfl
    · exact hneq hi₂' hi₁' h21 htake₁ hget₂ ha₂.2

/-- Every codeword `x ∈ S` has Cover enumerative index strictly less than `S.card`. -/
lemma coverIndex_lt_card {A : Finset α} {n : ℕ} {S : Finset (List α)} {x : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) :
    coverIndex A S x < S.card := by
  rw [coverIndex_eq_card_filter_lt hS (hS hx)]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
  exact ⟨x, hx, by simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]⟩

/-- On codewords `x, y ∈ S`, `coverIndex A S` strictly preserves lexicographic order. -/
lemma coverIndex_lt_iff {A : Finset α} {n : ℕ} {S : Finset (List α)} {x y : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) (hy : y ∈ S) :
    coverIndex A S x < coverIndex A S y ↔ x < y := by
  have hmono : ∀ u v : List α, u ∈ S → v ∈ S → u < v → coverIndex A S u < coverIndex A S v := by
    intro u v hu hv huv
    rw [coverIndex_eq_card_filter_lt hS (hS hu), coverIndex_eq_card_filter_lt hS (hS hv)]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩,
        by simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]⟩
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans huv⟩
  constructor
  · intro hlt
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hmono y x hy hx hyx) (lt_asymm hlt)
  · exact hmono x y hx hy

/-- `coverIndex A S` is injective on `S`. -/
lemma coverIndex_injOn {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) :
    Set.InjOn (coverIndex A S) S := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd heq (ne_of_lt ((coverIndex_lt_iff hS hx hy).mpr hxy))
  · rfl
  · exact absurd heq.symm (ne_of_lt ((coverIndex_lt_iff hS hy hx).mpr hyx))

/-- The image of `S` under `coverIndex A S` is `{0, ..., S.card - 1}`. -/
lemma coverIndex_image {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) :
    S.image (coverIndex A S) = Finset.range S.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact Finset.mem_range.mpr (coverIndex_lt_card hS hx)
  · rw [Finset.card_image_of_injOn (coverIndex_injOn hS), Finset.card_range]

end CoverIndex

section CoverDecodeWords

variable {α : Type*} [LinearOrder α]

/-- Cumulative count of codewords in `S` whose prefix strictly precedes `p ++ [a]` at the
next coordinate `b ∈ A` with `b < a`. -/
def coverCumCount (A : Finset α) (S : Finset (List α)) (p : List α) (a : α) : ℕ :=
  ∑ b ∈ A.filter (· < a), prefixCount S (p ++ [b])

/-- Definitional unfolding of `InformationTheory.coverCumCount`. -/
lemma coverCumCount_def (A : Finset α) (S : Finset (List α)) (p : List α) (a : α) :
    coverCumCount A S p a = ∑ b ∈ A.filter (· < a), prefixCount S (p ++ [b]) := rfl

/-- The cumulative prefix count over the empty codeword set `∅` is `0`. -/
@[simp, grind =] lemma coverCumCount_empty (A : Finset α) (p : List α) (a : α) :
    coverCumCount A (∅ : Finset (List α)) p a = 0 := by
  simp only [coverCumCount_def, prefixCount_empty, Finset.sum_const_zero]

/-- `coverCumCount` is monotone in its letter argument `a`. -/
lemma coverCumCount_mono_right (A : Finset α) (S : Finset (List α)) (p : List α)
    {a b : α} (hab : a ≤ b) :
    coverCumCount A S p a ≤ coverCumCount A S p b := by
  refine Finset.sum_le_sum_of_subset ?_
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, lt_of_lt_of_le hc.2 hab⟩

/-- When `a ∈ A` and `a < b`, the interval `[coverCumCount A S p a, coverCumCount A S p a +
prefixCount S (p ++ [a]))` lies below `coverCumCount A S p b`. -/
lemma coverCumCount_add_prefixCount_le (A : Finset α) (S : Finset (List α)) (p : List α)
    {a b : α} (ha : a ∈ A) (hab : a < b) :
    coverCumCount A S p a + prefixCount S (p ++ [a]) ≤ coverCumCount A S p b := by
  have hsub : insert a (A.filter (· < a)) ⊆ A.filter (· < b) := by
    intro c hc
    rw [Finset.mem_insert] at hc
    rw [Finset.mem_filter]
    rcases hc with rfl | hc
    · exact ⟨ha, hab⟩
    · rw [Finset.mem_filter] at hc
      exact ⟨hc.1, hc.2.trans hab⟩
  have hnot : a ∉ A.filter (· < a) := by
    simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  calc
    coverCumCount A S p a + prefixCount S (p ++ [a])
      = ∑ c ∈ insert a (A.filter (· < a)), prefixCount S (p ++ [c]) := by
        rw [Finset.sum_insert hnot, coverCumCount_def, Nat.add_comm]
    _ ≤ ∑ c ∈ A.filter (· < b), prefixCount S (p ++ [c]) :=
        Finset.sum_le_sum_of_subset hsub

/-- For `S ⊆ List.finsetWordsOfLength A n`, `p.length < n`, and `a ∈ A`,
`coverCumCount A S p a + prefixCount S (p ++ [a]) ≤ prefixCount S p`. -/
lemma coverCumCount_add_prefixCount_le_prefixCount {A : Finset α} {n : ℕ}
    {S : Finset (List α)} {p : List α} {a : α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hp : p.length < n) (ha : a ∈ A) :
    coverCumCount A S p a + prefixCount S (p ++ [a]) ≤ prefixCount S p := by
  have hsub : insert a (A.filter (· < a)) ⊆ A := by
    intro c hc
    rw [Finset.mem_insert] at hc
    rcases hc with rfl | hc
    · exact ha
    · exact (Finset.mem_filter.mp hc).1
  have hnot : a ∉ A.filter (· < a) := by
    simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
  calc
    coverCumCount A S p a + prefixCount S (p ++ [a])
      = ∑ c ∈ insert a (A.filter (· < a)), prefixCount S (p ++ [c]) := by
        rw [Finset.sum_insert hnot, coverCumCount_def, Nat.add_comm]
    _ ≤ ∑ c ∈ A, prefixCount S (p ++ [c]) := Finset.sum_le_sum_of_subset hsub
    _ = prefixCount S p := (prefixCount_eq_sum_append_singleton hS hp).symm

/-- Recursive helper walking a sorted alphabet list `as` to locate the subinterval containing
remainder `r`. -/
def coverPickAux (S : Finset (List α)) (p : List α) : ℕ → List α → Option (α × ℕ)
  | _, [] => none
  | r, a :: as =>
    let cnt := prefixCount S (p ++ [a])
    if r < cnt then some (a, r)
    else coverPickAux S p (r - cnt) as

/-- Definitional unfolding of `InformationTheory.coverPickAux`. -/
lemma coverPickAux_def (S : Finset (List α)) (p : List α) (r : ℕ) (as : List α) :
    coverPickAux S p r as = match as with
      | [] => none
      | a :: tl =>
        let cnt := prefixCount S (p ++ [a])
        if r < cnt then some (a, r) else coverPickAux S p (r - cnt) tl := by
  cases as <;> rfl

/-- Computes one sequential Cover decoding step over the sorted alphabet `A`, returning
`some (a, r')` when `r` falls in the cumulative interval of `a ∈ A`. -/
def coverStep (A : Finset α) (S : Finset (List α)) (p : List α) (r : ℕ) :
    Option (α × ℕ) :=
  coverPickAux S p r (A.sort (· ≤ ·))

/-- Definitional unfolding of `InformationTheory.coverStep`. -/
lemma coverStep_def (A : Finset α) (S : Finset (List α)) (p : List α) (r : ℕ) :
    coverStep A S p r = coverPickAux S p r (A.sort (· ≤ ·)) := rfl

/-- Over an empty alphabet `∅`, `coverStep` always returns `none`. -/
@[simp, grind =] lemma coverStep_empty_alphabet (S : Finset (List α)) (p : List α) (r : ℕ) :
    coverStep (∅ : Finset α) S p r = none := by
  simp only [coverStep_def, Finset.sort_empty, coverPickAux_def]

private lemma coverCumCount_toFinset_cons
    (S : Finset (List α)) (p : List α) {c : α} {cs : List α}
    (hpair : (c :: cs).Pairwise (· < ·)) {a : α} (ha : a ∈ cs) :
    coverCumCount (c :: cs).toFinset S p a =
      prefixCount S (p ++ [c]) + coverCumCount cs.toFinset S p a := by
  have hca : c < a := (List.pairwise_cons.mp hpair).1 a ha
  have hc_not_mem : c ∉ cs.toFinset := by
    intro hmem
    rw [List.mem_toFinset] at hmem
    exact lt_irrefl c ((List.pairwise_cons.mp hpair).1 c hmem)
  have hfilt : (c :: cs).toFinset.filter (· < a) = insert c (cs.toFinset.filter (· < a)) := by
    ext b
    simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hb, hba⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, hba⟩
    · rintro (rfl | ⟨hb, hba⟩)
      · exact ⟨Or.inl rfl, hca⟩
      · exact ⟨Or.inr hb, hba⟩
  have hnot_filt : c ∉ cs.toFinset.filter (· < a) := by
    intro hmem
    exact hc_not_mem (Finset.mem_filter.mp hmem).1
  rw [coverCumCount_def, hfilt, Finset.sum_insert hnot_filt, coverCumCount_def]

private lemma coverPickAux_eq_some_iff
    (S : Finset (List α)) (p : List α) :
    ∀ (l : List α), l.Pairwise (· < ·) → ∀ (r : ℕ) (a : α) (r' : ℕ),
      coverPickAux S p r l = some (a, r') ↔
        a ∈ l ∧ coverCumCount l.toFinset S p a ≤ r ∧
          r < coverCumCount l.toFinset S p a + prefixCount S (p ++ [a]) ∧
          r' = r - coverCumCount l.toFinset S p a
  | [], _, r, a, r' => by
    simp only [coverPickAux_def, List.not_mem_nil, false_and, reduceCtorEq]
  | c :: cs, hpair, r, a, r' => by
    have hcs_pair : cs.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    have hlt_cs : ∀ b ∈ cs, c < b := (List.pairwise_cons.mp hpair).1
    have hcum_c : coverCumCount (c :: cs).toFinset S p c = 0 := by
      have hempty : (c :: cs).toFinset.filter (· < c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb hbc
        rw [List.mem_toFinset, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact lt_irrefl _ hbc
        · exact lt_asymm (hlt_cs b hb) hbc
      rw [coverCumCount_def, hempty, Finset.sum_empty]
    rw [coverPickAux_def]
    dsimp only
    split_ifs with hr
    · simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨List.mem_cons_self, by rw [hcum_c]; exact Nat.zero_le _,
          by rw [hcum_c, Nat.zero_add]; exact hr, by rw [hcum_c, Nat.sub_zero]⟩
      · rintro ⟨ha, hle, hlt, rfl⟩
        rcases List.mem_cons.mp ha with rfl | hacs
        · rw [hcum_c, Nat.sub_zero]
          exact ⟨rfl, rfl⟩
        · have hcum_ge : prefixCount S (p ++ [c]) ≤ coverCumCount (c :: cs).toFinset S p a := by
            rw [coverCumCount_toFinset_cons S p hpair hacs]
            exact Nat.le_add_right _ _
          omega
    · have ih := coverPickAux_eq_some_iff S p cs hcs_pair (r - prefixCount S (p ++ [c])) a r'
      rw [ih]
      constructor
      · rintro ⟨hacs, hle, hlt, hr'⟩
        have hcum := coverCumCount_toFinset_cons S p hpair hacs
        refine ⟨List.mem_cons_of_mem c hacs, ?_, ?_, ?_⟩
        · rw [hcum]; omega
        · rw [hcum]; omega
        · rw [hr', hcum, Nat.sub_add_eq]
      · rintro ⟨ha, hle, hlt, hr'⟩
        rcases List.mem_cons.mp ha with rfl | hacs
        · rw [hcum_c, Nat.zero_add] at hlt
          exact absurd hlt hr
        · have hcum := coverCumCount_toFinset_cons S p hpair hacs
          refine ⟨hacs, ?_, ?_, ?_⟩
          · rw [hcum] at hle; omega
          · rw [hcum] at hlt; omega
          · rw [hr', hcum, Nat.sub_add_eq]

/-- `coverStep A S p r` returns `some (a, r')` if and only if `a ∈ A`, `r` lies in the
half-open cumulative interval `[coverCumCount A S p a, coverCumCount A S p a +
prefixCount S (p ++ [a]))`, and `r' = r - coverCumCount A S p a`. -/
lemma coverStep_eq_some_iff {A : Finset α} {S : Finset (List α)} {p : List α}
    {r : ℕ} {a : α} {r' : ℕ} :
    coverStep A S p r = some (a, r') ↔
      a ∈ A ∧ coverCumCount A S p a ≤ r ∧
        r < coverCumCount A S p a + prefixCount S (p ++ [a]) ∧
        r' = r - coverCumCount A S p a := by
  have hpair : (A.sort (· ≤ ·)).Pairwise (· < ·) := (A.sortedLT_sort).pairwise
  have hto : (A.sort (· ≤ ·)).toFinset = A := Finset.sort_toFinset A (· ≤ ·)
  rw [coverStep_def, coverPickAux_eq_some_iff S p (A.sort (· ≤ ·)) hpair r a r',
    Finset.mem_sort, hto]

private lemma coverPickAux_eq_none_iff
    (S : Finset (List α)) (p : List α) :
    ∀ (l : List α), l.Nodup → ∀ (r : ℕ),
      coverPickAux S p r l = none ↔ ∑ b ∈ l.toFinset, prefixCount S (p ++ [b]) ≤ r
  | [], _, r => by
    simp only [coverPickAux_def, List.toFinset_nil, Finset.sum_empty, Nat.zero_le]
  | c :: cs, hnodup, r => by
    rw [List.nodup_cons] at hnodup
    have hc_not_mem : c ∉ cs.toFinset := by
      rw [List.mem_toFinset]; exact hnodup.1
    rw [coverPickAux_def]
    dsimp only
    split_ifs with hr
    · simp only [false_iff, not_le]
      calc
        r < prefixCount S (p ++ [c]) := hr
        _ ≤ prefixCount S (p ++ [c]) + ∑ b ∈ cs.toFinset, prefixCount S (p ++ [b]) :=
            Nat.le_add_right _ _
        _ = ∑ b ∈ (c :: cs).toFinset, prefixCount S (p ++ [b]) := by
            rw [List.toFinset_cons, Finset.sum_insert hc_not_mem]
    · rw [coverPickAux_eq_none_iff S p cs hnodup.2 (r - prefixCount S (p ++ [c]))]
      rw [List.toFinset_cons, Finset.sum_insert hc_not_mem]
      omega

/-- `coverStep A S p r = none` if and only if `r` is at least the total branching count
`∑ b ∈ A, prefixCount S (p ++ [b])`. -/
lemma coverStep_eq_none_iff {A : Finset α} {S : Finset (List α)} {p : List α} {r : ℕ} :
    coverStep A S p r = none ↔ ∑ b ∈ A, prefixCount S (p ++ [b]) ≤ r := by
  have hnodup : (A.sort (· ≤ ·)).Nodup := Finset.sort_nodup A (· ≤ ·)
  have hto : (A.sort (· ≤ ·)).toFinset = A := Finset.sort_toFinset A (· ≤ ·)
  rw [coverStep_def, coverPickAux_eq_none_iff S p (A.sort (· ≤ ·)) hnodup r, hto]

/-- Whenever `S ⊆ List.finsetWordsOfLength A n`, `p.length < n`, and `r < prefixCount S p`,
`coverStep A S p r` succeeds and returns `some (a, r')`. -/
lemma exists_coverStep_eq_some {A : Finset α} {n : ℕ} {S : Finset (List α)}
    {p : List α} {r : ℕ} (hS : S ⊆ List.finsetWordsOfLength A n)
    (hp : p.length < n) (hr : r < prefixCount S p) :
    ∃ a r', coverStep A S p r = some (a, r') := by
  have hne : coverStep A S p r ≠ none := by
    rw [ne_eq, coverStep_eq_none_iff, ← prefixCount_eq_sum_append_singleton hS hp]
    omega
  cases h : coverStep A S p r with
  | none => exact absurd h hne
  | some p' => exact ⟨p'.1, p'.2, rfl⟩

/-- Auxiliary suffix-length-`m` sequential Cover rank decoder starting from prefix `p` and
relative rank `r`. -/
def coverDecodeWordsAux (A : Finset α) (S : Finset (List α)) :
    ℕ → List α → ℕ → List α
  | 0, p, _ => p
  | m + 1, p, r =>
    match coverStep A S p r with
    | some (a, r') => coverDecodeWordsAux A S m (p ++ [a]) r'
    | none => p

/-- Definitional unfolding of `InformationTheory.coverDecodeWordsAux`. -/
lemma coverDecodeWordsAux_def (A : Finset α) (S : Finset (List α))
    (m : ℕ) (p : List α) (r : ℕ) :
    coverDecodeWordsAux A S m p r = match m with
      | 0 => p
      | m' + 1 =>
        match coverStep A S p r with
        | some (a, r') => coverDecodeWordsAux A S m' (p ++ [a]) r'
        | none => p := by
  cases m <;> rfl

/-- At remaining suffix length `0`, `coverDecodeWordsAux` returns the accumulated prefix `p`. -/
@[simp, grind =] lemma coverDecodeWordsAux_zero (A : Finset α) (S : Finset (List α))
    (p : List α) (r : ℕ) :
    coverDecodeWordsAux A S 0 p r = p := rfl

/-- Cover's enumerative rank decoder mapping rank `k < S.card` to the `k`-th lexicographic
word in `S ⊆ List.finsetWordsOfLength A n`. -/
def coverDecodeWords (A : Finset α) (S : Finset (List α)) (n k : ℕ) : List α :=
  coverDecodeWordsAux A S n [] k

/-- Definitional unfolding of `InformationTheory.coverDecodeWords`. -/
lemma coverDecodeWords_def (A : Finset α) (S : Finset (List α)) (n k : ℕ) :
    coverDecodeWords A S n k = coverDecodeWordsAux A S n [] k := rfl

/-- For block length `n = 0`, `coverDecodeWords` returns the empty word `[]`. -/
@[simp, grind =] lemma coverDecodeWords_zero (A : Finset α) (S : Finset (List α)) (k : ℕ) :
    coverDecodeWords A S 0 k = [] := rfl

private lemma coverDecodeWordsAux_spec {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) :
    ∀ (m : ℕ) (p : List α) (r : ℕ), p.length + m = n → r < prefixCount S p →
      let x := coverDecodeWordsAux A S m p r
      x ∈ S ∧ p <+: x ∧ (S.filter (fun w ↦ p <+: w ∧ w < x)).card = r
  | 0, p, r, hm, hr => by
    have hp_len : p.length = n := by omega
    have hS_len : ∀ w ∈ S, w.length = n :=
      fun w hw ↦ List.length_eq_of_mem_finsetWordsOfLength (hS hw)
    rw [prefixCount_of_length_eq hS_len hp_len] at hr
    split_ifs at hr with hpS
    · have hr0 : r = 0 := by omega
      subst hr0
      refine ⟨hpS, List.prefix_rfl, ?_⟩
      rw [coverDecodeWordsAux_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro w hw ⟨⟨t, rfl⟩, hlt⟩
      have hwlen := hS_len _ hw
      simp only [List.length_append, hp_len] at hwlen
      have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [ht, List.append_nil, lt_self_iff_false] at hlt
    · omega
  | m + 1, p, r, hm, hr => by
    have hp_lt : p.length < n := by omega
    obtain ⟨a, r', hstep⟩ := exists_coverStep_eq_some hS hp_lt hr
    obtain ⟨ha, hle, hlt, hr'⟩ := coverStep_eq_some_iff.mp hstep
    have hr'_lt : r' < prefixCount S (p ++ [a]) := by omega
    have hm' : (p ++ [a]).length + m = n := by
      simp only [List.length_append, List.length_singleton]; omega
    have ih := coverDecodeWordsAux_spec hS m (p ++ [a]) r' hm' hr'_lt
    set x := coverDecodeWordsAux A S m (p ++ [a]) r'
    have haux_eq : coverDecodeWordsAux A S (m + 1) p r = x := by
      rw [coverDecodeWordsAux_def, hstep]
    rw [haux_eq]
    rcases ih with ⟨hxS, hpa_x, hcard⟩
    refine ⟨hxS, (List.prefix_append p [a]).trans hpa_x, ?_⟩
    have hxlen : x.length = n := List.length_eq_of_mem_finsetWordsOfLength (hS hxS)
    have hx_take : x.take p.length = p := by
      rcases hpa_x with ⟨t, ht⟩
      rw [← ht, List.append_assoc, List.take_left]
    have hx_get : x[p.length]'(by omega) = a := by
      rcases hpa_x with ⟨t, ht⟩
      simp only [← ht, List.append_assoc, List.singleton_append,
        List.getElem_append_right (le_refl p.length), Nat.sub_self, List.getElem_cons_zero]
    have hpart : S.filter (fun w ↦ p <+: w ∧ w < x) =
        ((A.filter (· < a)).biUnion fun b ↦ S.filter ((p ++ [b]) <+: ·)) ∪
          S.filter (fun w ↦ (p ++ [a]) <+: w ∧ w < x) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hwS, hpw, hwx⟩
        have hwlen : w.length = n := List.length_eq_of_mem_finsetWordsOfLength (hS hwS)
        have hwp_len : p.length < w.length := by omega
        have hw_take : w.take p.length = p := by
          rcases hpw with ⟨t, ht⟩
          rw [← ht, List.take_left]
        have hwb_mem : w[p.length]'hwp_len ∈ A :=
          List.mem_of_mem_of_mem_finsetWordsOfLength (hS hwS) (List.getElem_mem _)
        have hwb_pre : (p ++ [w[p.length]'hwp_len]) <+: w := by
          refine ⟨w.drop (p.length + 1), ?_⟩
          rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop hwp_len]
          nth_rw 1 [← hw_take]
          exact List.take_append_drop p.length w
        rcases lt_trichotomy (w[p.length]'hwp_len) a with hlt_ba | heq_ba | hgt_ba
        · exact Or.inl ⟨w[p.length]'hwp_len, ⟨hwb_mem, hlt_ba⟩, hwS, hwb_pre⟩
        · refine Or.inr ⟨hwS, ?_, hwx⟩
          rwa [← heq_ba]
        · exfalso
          have hxw : x < w := (list_lt_iff_exists_take_eq (hxlen.trans hwlen.symm)).mpr
            ⟨p.length, hwp_len, hx_take.trans hw_take.symm, by rw [hx_get]; exact hgt_ba⟩
          exact lt_asymm hwx hxw
      · rintro (⟨b, ⟨_, hba⟩, hwS, hpbw⟩ | ⟨hwS, hpaw, hwx⟩)
        · have hwlen : w.length = n := List.length_eq_of_mem_finsetWordsOfLength (hS hwS)
          have hwp_len : p.length < w.length := by omega
          have hw_take : w.take p.length = p := by
            rcases hpbw with ⟨t, ht⟩
            rw [← ht, List.append_assoc, List.take_left]
          have hw_get : w[p.length]'hwp_len = b := by
            rcases hpbw with ⟨t, ht⟩
            simp only [← ht, List.append_assoc, List.singleton_append,
              List.getElem_append_right (le_refl p.length), Nat.sub_self, List.getElem_cons_zero]
          refine ⟨hwS, (List.prefix_append p [b]).trans hpbw,
            (list_lt_iff_exists_take_eq (hwlen.trans hxlen.symm)).mpr
              ⟨p.length, by omega, hw_take.trans hx_take.symm, ?_⟩⟩
          rw [hw_get, hx_get]
          exact hba
        · exact ⟨hwS, (List.prefix_append p [a]).trans hpaw, hwx⟩
    have hdisj : Disjoint
        ((A.filter (· < a)).biUnion fun b ↦ S.filter ((p ++ [b]) <+: ·))
        (S.filter (fun w ↦ (p ++ [a]) <+: w ∧ w < x)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_biUnion] at hw1
      rw [Finset.mem_filter] at hw2
      rcases hw1 with ⟨b, hb, hwb⟩
      rw [Finset.mem_filter] at hb hwb
      rcases hwb.2 with ⟨tb, htb⟩
      rcases hw2.2.1 with ⟨ta, hta⟩
      have hcons : b :: tb = a :: ta := by
        apply List.append_cancel_left (as := p)
        simpa only [List.append_assoc, List.singleton_append] using htb.trans hta.symm
      have hba : b = a := (List.cons.inj hcons).1
      rw [hba] at hb
      exact lt_irrefl a hb.2
    have hdisj_bi : Set.PairwiseDisjoint ↑(A.filter (· < a))
        fun b ↦ S.filter ((p ++ [b]) <+: ·) := by
      intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      rcases hw1.2 with ⟨t₁, ht₁⟩
      rcases hw2.2 with ⟨t₂, ht₂⟩
      have hcons : b₁ :: t₁ = b₂ :: t₂ := by
        apply List.append_cancel_left (as := p)
        simpa only [List.append_assoc, List.singleton_append] using ht₁.trans ht₂.symm
      exact hne (List.cons.inj hcons).1
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hdisj_bi]
    have hsum : ∑ b ∈ A.filter (· < a), (S.filter ((p ++ [b]) <+: ·)).card =
        coverCumCount A S p a := by
      rw [coverCumCount_def]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [prefixCount_def]
    rw [hsum, hcard, hr']
    omega

/-- For `k < S.card`, `coverDecodeWords A S n k` belongs to `S`. -/
lemma coverDecodeWords_mem {A : Finset α} {n : ℕ} {S : Finset (List α)} {k : ℕ}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hk : k < S.card) :
    coverDecodeWords A S n k ∈ S :=
  (coverDecodeWordsAux_spec hS n [] k (by simp only [List.length_nil, Nat.zero_add])
    (by simpa only [prefixCount_nil] using hk)).1

/-- For `k < S.card`, `coverIndex A S` is a left inverse to `coverDecodeWords A S n`. -/
lemma coverIndex_coverDecodeWords {A : Finset α} {n : ℕ} {S : Finset (List α)} {k : ℕ}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hk : k < S.card) :
    coverIndex A S (coverDecodeWords A S n k) = k := by
  have hspec := coverDecodeWordsAux_spec hS n [] k (by simp only [List.length_nil, Nat.zero_add])
    (by simpa only [prefixCount_nil] using hk)
  rw [coverDecodeWords_def, coverIndex_eq_card_filter_lt hS (hS hspec.1)]
  simpa only [List.nil_prefix, true_and] using hspec.2.2

/-- For `x ∈ S`, `coverDecodeWords A S n` is a left inverse to `coverIndex A S`. -/
lemma coverDecodeWords_coverIndex {A : Finset α} {n : ℕ} {S : Finset (List α)} {x : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) :
    coverDecodeWords A S n (coverIndex A S x) = x := by
  have hlt : coverIndex A S x < S.card := coverIndex_lt_card hS hx
  exact coverIndex_injOn hS (coverDecodeWords_mem hS hlt) hx
    (coverIndex_coverDecodeWords hS hlt)

/-- Cover's order isomorphism `(S, <) ≃o (Fin S.card, <)` between a fixed-length codeword set
`S ⊆ List.finsetWordsOfLength A n` and its lexicographic rank set `Fin S.card`. -/
def coverRankOrderIso {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) :
    S ≃o Fin S.card where
  toFun x := ⟨coverIndex A S x.val, coverIndex_lt_card hS x.property⟩
  invFun k := ⟨coverDecodeWords A S n k.val, coverDecodeWords_mem hS k.isLt⟩
  left_inv x := Subtype.ext (coverDecodeWords_coverIndex hS x.property)
  right_inv k := Fin.ext (coverIndex_coverDecodeWords hS k.isLt)
  map_rel_iff' {x y} := by
    change coverIndex A S x.val ≤ coverIndex A S y.val ↔ x.val ≤ y.val
    rw [← not_lt, ← not_lt, coverIndex_lt_iff hS y.property x.property]

/-- Forward evaluation of `coverRankOrderIso hS` equals `coverIndex A S`. -/
@[simp] lemma coverRankOrderIso_apply {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) (x : S) :
    (coverRankOrderIso hS x : ℕ) = coverIndex A S (x : List α) := rfl

/-- Inverse evaluation of `coverRankOrderIso hS` equals `coverDecodeWords A S n`. -/
@[simp] lemma coverRankOrderIso_symm_apply {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) (k : Fin S.card) :
    ((coverRankOrderIso hS).symm k : List α) = coverDecodeWords A S n (k : ℕ) := rfl

end CoverDecodeWords

section CoverCodeLength

variable {α : Type*}

/-- Fixed-width binary code length `Nat.clog 2 S.card` for Cover's enumerative code on `S`. -/
def coverCodeLength (S : Finset (List α)) : ℕ :=
  Nat.clog 2 S.card

/-- Definitional unfolding of `InformationTheory.coverCodeLength`. -/
lemma coverCodeLength_def (S : Finset (List α)) :
    coverCodeLength S = Nat.clog 2 S.card := rfl

/-- The Cover code length of the empty set `∅` is `0`. -/
@[simp, grind =] lemma coverCodeLength_empty :
    coverCodeLength (∅ : Finset (List α)) = 0 := by
  simp only [coverCodeLength_def, Finset.card_empty, Nat.clog_zero_right]

/-- The Cover code length of a singleton codeword set `{x}` is `0`. -/
@[simp, grind =] lemma coverCodeLength_singleton (x : List α) :
    coverCodeLength ({x} : Finset (List α)) = 0 := by
  simp only [coverCodeLength_def, Finset.card_singleton, Nat.clog_one_right]

/-- `S.card` is bounded above by `2 ^ coverCodeLength S`. -/
lemma card_le_two_pow_coverCodeLength (S : Finset (List α)) :
    S.card ≤ 2 ^ coverCodeLength S :=
  Nat.le_pow_clog (by decide) S.card

/-- For every nonempty codeword finset `S`, `coverCodeLength S` equals `⌈Real.logb 2 S.card⌉₊`
(the hypothesis `S.Nonempty` excludes the junk value `Real.logb 2 0 = 0`). -/
lemma coverCodeLength_eq_natCeil_logb {S : Finset (List α)} (hS : S.Nonempty) :
    coverCodeLength S = ⌈Real.logb 2 S.card⌉₊ := by
  have hpos : 0 < S.card := hS.card_pos
  have hposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  rw [coverCodeLength_def]
  rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
  · rw [← h1, Nat.clog_one_right, Nat.cast_one, Real.logb_one, Nat.ceil_zero]
  · have hclog_pos : 0 < Nat.clog 2 S.card :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by rw [pow_zero]; exact hgt)
    have hlt : (2 : ℝ) ^ ((Nat.clog 2 S.card - 1 : ℕ) : ℝ) < (S.card : ℝ) := by
      exact_mod_cast Nat.pow_lt_of_lt_clog (Nat.pred_lt hclog_pos.ne')
    have hle : (S.card : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 S.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pow_clog (by decide) S.card
    have h1lt2 : (1 : ℝ) < 2 := by norm_num
    have hlog_gt : ((Nat.clog 2 S.card - 1 : ℕ) : ℝ) < Real.logb 2 (S.card : ℝ) :=
      (Real.lt_logb_iff_rpow_lt h1lt2 hposR).mpr hlt
    have hlog_le : Real.logb 2 (S.card : ℝ) ≤ (Nat.clog 2 S.card : ℝ) :=
      (Real.logb_le_iff_le_rpow h1lt2 hposR).mpr hle
    exact ((Nat.ceil_eq_iff hclog_pos.ne').mpr ⟨hlog_gt, hlog_le⟩).symm

end CoverCodeLength

section CoverBinaryCode

variable {α : Type*} [LinearOrder α]

/-- Cover's fixed-width binary encoder mapping `x` to the `(coverCodeLength S)`-bit big-endian
binary representation of `coverIndex A S x`. -/
def coverEncode (A : Finset α) (S : Finset (List α)) (x : List α) : List (Fin 2) :=
  natToBits (coverCodeLength S) (coverIndex A S x)

/-- Definitional unfolding of `InformationTheory.coverEncode`. -/
lemma coverEncode_def (A : Finset α) (S : Finset (List α)) (x : List α) :
    coverEncode A S x = natToBits (coverCodeLength S) (coverIndex A S x) := rfl

/-- Cover's fixed-width binary decoder evaluating `bitsToNat bs` and invoking
`coverDecodeWords A S n`. -/
def coverDecode (A : Finset α) (S : Finset (List α)) (n : ℕ) (bs : List (Fin 2)) : List α :=
  coverDecodeWords A S n (bitsToNat bs)

/-- Definitional unfolding of `InformationTheory.coverDecode`. -/
lemma coverDecode_def (A : Finset α) (S : Finset (List α)) (n : ℕ) (bs : List (Fin 2)) :
    coverDecode A S n bs = coverDecodeWords A S n (bitsToNat bs) := rfl

/-- Every output of `coverEncode A S` has bit length `coverCodeLength S`. -/
@[simp, grind =] lemma length_coverEncode (A : Finset α) (S : Finset (List α)) (x : List α) :
    (coverEncode A S x).length = coverCodeLength S :=
  length_natToBits (coverCodeLength S) (coverIndex A S x)

/-- Every output of `coverEncode A S` lies in `List.finsetWordsOfLength Finset.univ
(coverCodeLength S)`. -/
lemma coverEncode_mem_finsetWordsOfLength (A : Finset α) (S : Finset (List α)) (x : List α) :
    coverEncode A S x ∈ List.finsetWordsOfLength (Finset.univ : Finset (Fin 2))
      (coverCodeLength S) :=
  natToBits_mem_finsetWordsOfLength (coverCodeLength S) (coverIndex A S x)

/-- Evaluating the big-endian integer value of `coverEncode A S x` recovers `coverIndex A S x`
for every `x ∈ S`. -/
lemma bitsToNat_coverEncode {A : Finset α} {n : ℕ} {S : Finset (List α)} {x : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) :
    bitsToNat (coverEncode A S x) = coverIndex A S x :=
  bitsToNat_natToBits_of_lt ((coverIndex_lt_card hS hx).trans_le
    (card_le_two_pow_coverCodeLength S))

/-- Left-invertibility: `coverDecode A S n (coverEncode A S x) = x` for every `x ∈ S`. -/
lemma coverDecode_coverEncode {A : Finset α} {n : ℕ} {S : Finset (List α)} {x : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) :
    coverDecode A S n (coverEncode A S x) = x := by
  rw [coverDecode_def, bitsToNat_coverEncode hS hx, coverDecodeWords_coverIndex hS hx]

/-- Whenever `bitsToNat bs < S.card`, `coverDecode A S n bs` returns a codeword in `S`. -/
lemma coverDecode_mem {A : Finset α} {n : ℕ} {S : Finset (List α)} {bs : List (Fin 2)}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hbs : bitsToNat bs < S.card) :
    coverDecode A S n bs ∈ S :=
  coverDecodeWords_mem hS hbs

/-- Right-invertibility: for any `bs` of length `coverCodeLength S` with `bitsToNat bs < S.card`,
`coverEncode A S (coverDecode A S n bs) = bs`. -/
lemma coverEncode_coverDecode {A : Finset α} {n : ℕ} {S : Finset (List α)} {bs : List (Fin 2)}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hlen : bs.length = coverCodeLength S)
    (hbs : bitsToNat bs < S.card) :
    coverEncode A S (coverDecode A S n bs) = bs := by
  rw [coverEncode_def, coverDecode_def, coverIndex_coverDecodeWords hS hbs, ← hlen,
    natToBits_bitsToNat]

/-- Characterization of the binary encoder image `S.image (coverEncode A S)`. -/
lemma coverEncode_mem_image_iff {A : Finset α} {n : ℕ} {S : Finset (List α)}
    {bs : List (Fin 2)} (hS : S ⊆ List.finsetWordsOfLength A n) :
    bs ∈ S.image (coverEncode A S) ↔ bs.length = coverCodeLength S ∧ bitsToNat bs < S.card := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨length_coverEncode A S x, ?_⟩
    rw [bitsToNat_coverEncode hS hx]
    exact coverIndex_lt_card hS hx
  · rintro ⟨hlen, hbs⟩
    exact ⟨coverDecode A S n bs, coverDecode_mem hS hbs, coverEncode_coverDecode hS hlen hbs⟩

/-- `coverEncode A S` strictly preserves lexicographic order on `S`. -/
lemma coverEncode_lt_iff {A : Finset α} {n : ℕ} {S : Finset (List α)} {x y : List α}
    (hS : S ⊆ List.finsetWordsOfLength A n) (hx : x ∈ S) (hy : y ∈ S) :
    coverEncode A S x < coverEncode A S y ↔ x < y := by
  have hlt_pow : ∀ z ∈ S, coverIndex A S z < 2 ^ coverCodeLength S := fun z hz ↦
    (coverIndex_lt_card hS hz).trans_le (card_le_two_pow_coverCodeLength S)
  rw [← coverIndex_lt_iff hS hx hy, coverEncode_def, coverEncode_def]
  constructor
  · intro henc
    rcases lt_trichotomy (coverIndex A S x) (coverIndex A S y) with hlt | heq | hgt
    · exact hlt
    · rw [heq] at henc
      exact absurd henc (lt_irrefl _)
    · exact absurd (natToBits_strictMono hgt (hlt_pow x hx)) (lt_asymm henc)
  · intro hlt
    exact natToBits_strictMono hlt (hlt_pow y hy)

/-- `coverEncode A S` is injective on `S`. -/
lemma coverEncode_injOn {A : Finset α} {n : ℕ} {S : Finset (List α)}
    (hS : S ⊆ List.finsetWordsOfLength A n) :
    Set.InjOn (coverEncode A S) S := by
  intro x hx y hy heq
  rw [← coverDecode_coverEncode hS hx, ← coverDecode_coverEncode hS hy, heq]

end CoverBinaryCode

section ConstWeight

/-- The finite set `W_{n, ν}` of binary words of length `n` and Hamming weight `ν`. -/
def constWeightWords (n ν : ℕ) : Finset (List (Fin 2)) :=
  (List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) n).filter
    fun x ↦ (x.map Fin.val).sum = ν

/-- Definitional unfolding of `InformationTheory.constWeightWords`. -/
lemma constWeightWords_def (n ν : ℕ) :
    constWeightWords n ν =
      (List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) n).filter
        fun x ↦ (x.map Fin.val).sum = ν := rfl

private lemma finTwo_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  rcases b with ⟨_ | _ | _, hb⟩
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)
  · omega

/-- The sum of bit values `(x.map Fin.val).sum` of a binary list equals `x.count 1`. -/
lemma sum_finTwo_val_eq_count_one (x : List (Fin 2)) :
    (x.map Fin.val).sum = x.count 1 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rcases finTwo_cases b with rfl | rfl
    · rw [List.count_cons_of_ne (by decide)]
      simp only [Fin.val_zero, Nat.zero_add]
    · rw [List.count_cons_self]
      simp only [Fin.val_one, Nat.add_comm]

/-- A binary word `x` belongs to `constWeightWords n ν` if and only if `x.length = n` and
`x.count 1 = ν`. -/
@[simp, grind =] lemma mem_constWeightWords {n ν : ℕ} {x : List (Fin 2)} :
    x ∈ constWeightWords n ν ↔ x.length = n ∧ x.count 1 = ν := by
  rw [constWeightWords_def, Finset.mem_filter, List.mem_finsetWordsOfLength,
    sum_finTwo_val_eq_count_one]
  exact ⟨fun ⟨⟨hlen, _⟩, hcnt⟩ ↦ ⟨hlen, hcnt⟩,
    fun ⟨hlen, hcnt⟩ ↦ ⟨⟨hlen, fun _ _ ↦ Finset.mem_univ _⟩, hcnt⟩⟩

/-- Every constant-weight word of length `n` belongs to
`List.finsetWordsOfLength Finset.univ n`. -/
lemma constWeightWords_subset_finsetWordsOfLength (n ν : ℕ) :
    constWeightWords n ν ⊆ List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) n :=
  Finset.filter_subset _ _

/-- There are `Nat.choose n ν` binary words of length `n` and Hamming weight `ν`. -/
theorem card_constWeightWords (n ν : ℕ) :
    (constWeightWords n ν).card = Nat.choose n ν := by
  induction n generalizing ν with
  | zero =>
    cases ν with
    | zero =>
      have hset : constWeightWords 0 0 = {[]} := by
        ext x
        simp only [mem_constWeightWords, Finset.mem_singleton, List.length_eq_zero_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp only [h, List.count_nil]⟩⟩
      rw [hset, Finset.card_singleton, Nat.choose_zero_right]
    | succ ν =>
      have hset : constWeightWords 0 (ν + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_constWeightWords, List.length_eq_zero_iff] at hx
        simp only [hx.1, List.count_nil] at hx
        omega
      rw [hset, Finset.card_empty, Nat.choose_zero_succ]
  | succ n ih =>
    cases ν with
    | zero =>
      have hset : constWeightWords (n + 1) 0 = (constWeightWords n 0).image (0 :: ·) := by
        ext x
        simp only [mem_constWeightWords, Finset.mem_image]
        constructor
        · rintro ⟨hlen, hcnt⟩
          rcases x with _ | ⟨b, u⟩
          · simp only [List.length_nil] at hlen; omega
          · rcases finTwo_cases b with rfl | rfl
            · simp only [List.length_cons, Nat.succ.injEq, List.count_cons, beq_iff_eq,
                zero_ne_one, ↓reduceIte, Nat.add_zero] at hlen hcnt
              exact ⟨u, ⟨hlen, hcnt⟩, rfl⟩
            · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt
              omega
        · rintro ⟨u, ⟨hlen, hcnt⟩, rfl⟩
          simp only [List.length_cons, hlen, List.count_cons, beq_iff_eq, zero_ne_one,
            ↓reduceIte, Nat.add_zero, hcnt, and_self]
      rw [hset, Finset.card_image_of_injective _ (List.cons_injective (a := (0 : Fin 2))), ih 0,
        Nat.choose_zero_right, Nat.choose_zero_right]
    | succ ν =>
      have hset : constWeightWords (n + 1) (ν + 1) =
          (constWeightWords n (ν + 1)).image (0 :: ·) ∪
            (constWeightWords n ν).image (1 :: ·) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, mem_constWeightWords]
        constructor
        · rintro ⟨hlen, hcnt⟩
          rcases x with _ | ⟨b, u⟩
          · simp only [List.length_nil] at hlen; omega
          · rcases finTwo_cases b with rfl | rfl
            · simp only [List.length_cons, Nat.succ.injEq, List.count_cons, beq_iff_eq,
                zero_ne_one, ↓reduceIte, Nat.add_zero] at hlen hcnt
              exact Or.inl ⟨u, ⟨hlen, hcnt⟩, rfl⟩
            · simp only [List.length_cons, Nat.succ.injEq, List.count_cons,
                beq_self_eq_true, ↓reduceIte] at hlen hcnt
              exact Or.inr ⟨u, ⟨hlen, by omega⟩, rfl⟩
        · rintro (⟨u, ⟨hlen, hcnt⟩, rfl⟩ | ⟨u, ⟨hlen, hcnt⟩, rfl⟩)
          · simp only [List.length_cons, hlen, List.count_cons, beq_iff_eq, zero_ne_one,
              ↓reduceIte, Nat.add_zero, hcnt, and_self]
          · simp only [List.length_cons, hlen, List.count_cons, beq_self_eq_true,
              ↓reduceIte, hcnt, and_self]
      have hdisj : Disjoint
          ((constWeightWords n (ν + 1)).image (0 :: ·))
          ((constWeightWords n ν).image (1 :: ·)) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rw [Finset.mem_image] at hx0 hx1
        rcases hx0 with ⟨u, _, rfl⟩
        rcases hx1 with ⟨v, _, hv⟩
        exact absurd (List.cons.inj hv).1 (by decide)
      rw [hset, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (List.cons_injective (a := (0 : Fin 2))),
        Finset.card_image_of_injective _ (List.cons_injective (a := (1 : Fin 2))),
        ih (ν + 1), ih ν, Nat.choose_succ_succ', Nat.add_comm]

/-- For a binary prefix `p` with `p.length ≤ n`, `prefixCount (constWeightWords n ν) p` equals
`Nat.choose (n - p.length) (ν - p.count 1)` if `p.count 1 ≤ ν`, and `0` otherwise. -/
theorem prefixCount_constWeightWords {n ν : ℕ} {p : List (Fin 2)} (hp : p.length ≤ n) :
    prefixCount (constWeightWords n ν) p =
      if p.count 1 ≤ ν then Nat.choose (n - p.length) (ν - p.count 1) else 0 := by
  rw [prefixCount_eq_card_filter_append (constWeightWords_subset_finsetWordsOfLength n ν) hp]
  split_ifs with hwt
  · have hfilt : (List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) (n - p.length)).filter
        (fun suf ↦ p ++ suf ∈ constWeightWords n ν) =
        constWeightWords (n - p.length) (ν - p.count 1) := by
      ext suf
      simp only [Finset.mem_filter, List.mem_finsetWordsOfLength, Finset.mem_univ, implies_true,
        and_true, mem_constWeightWords, List.length_append, List.count_append]
      constructor
      · rintro ⟨hlen, _, hcnt⟩
        exact ⟨hlen, by omega⟩
      · rintro ⟨hlen, hcnt⟩
        exact ⟨hlen, by omega, by omega⟩
    rw [hfilt, card_constWeightWords]
  · have hempty : (List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) (n - p.length)).filter
        (fun suf ↦ p ++ suf ∈ constWeightWords n ν) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro suf _ hmem
      rw [mem_constWeightWords, List.count_append] at hmem
      omega
    rw [hempty, Finset.card_empty]

/-- If `n < p.length`, no constant-weight word of length `n` has prefix `p`, so
`prefixCount (constWeightWords n ν) p = 0`. -/
lemma prefixCount_constWeightWords_of_length_gt {n ν : ℕ} {p : List (Fin 2)}
    (hp : n < p.length) :
    prefixCount (constWeightWords n ν) p = 0 :=
  prefixCount_eq_zero_of_length_gt fun _ hw ↦ by
    rw [(mem_constWeightWords.mp hw).1]; exact hp

/-- Cover's constant-weight binomial formula: for `x ∈ constWeightWords n ν`,
`coverIndex Finset.univ (constWeightWords n ν) x` equals the sum of
`Nat.choose (n - (i + 1)) (ν - ((x.take i).map Fin.val).sum)` over coordinates `i` with
`x[i] = 1`. -/
theorem coverIndex_constWeightWords {n ν : ℕ} {x : List (Fin 2)}
    (hx : x ∈ constWeightWords n ν) :
    coverIndex (Finset.univ : Finset (Fin 2)) (constWeightWords n ν) x =
      ∑ i ∈ (Finset.univ : Finset (Fin n)).filter
          (fun i ↦ x[i.val]'(by rw [(mem_constWeightWords.mp hx).1]; exact i.isLt) = 1),
        Nat.choose (n - (i.val + 1)) (ν - ((x.take i.val).map Fin.val).sum) := by
  have hxlen : x.length = n := (mem_constWeightWords.mp hx).1
  have hxcnt : x.count 1 = ν := (mem_constWeightWords.mp hx).2
  have hrange : Finset.range x.length = Finset.range n := by rw [hxlen]
  rw [coverIndex_def, hrange, Finset.sum_filter]
  refine Finset.sum_bij (fun (i : ℕ) hi ↦ (⟨i, Finset.mem_range.mp hi⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun j _ ↦ ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩) fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hix : i < x.length := hxlen ▸ hin
  simp only [hix, ↓reduceDIte]
  rcases finTwo_cases (x[i]'hix) with h0 | h1
  · have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < x[i]'hix) = ∅ := by
      rw [h0, Finset.filter_eq_empty_iff]
      intro a _ ha
      exact not_lt_of_ge (Fin.zero_le a) ha
    have hif_false : ¬ x[i]'hix = 1 := by rw [h0]; decide
    simp only [hfilt, Finset.sum_empty, hif_false, ↓reduceIte]
  · have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < x[i]'hix) = {0} := by
      rw [h1]
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases finTwo_cases a with rfl | rfl
      · exact ⟨fun _ ↦ rfl, fun _ ↦ by decide⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (by decide)⟩
    have hp_len : (x.take i ++ [0]).length ≤ n := by
      rw [List.length_append, List.length_singleton, List.length_take_of_le hix.le]
      omega
    have htake_cnt : (x.take i).count 1 ≤ ν := by
      have hsplit : x.count 1 = (x.take i).count 1 + (x.drop i).count 1 := by
        conv_lhs => rw [← List.take_append_drop i x, List.count_append]
      omega
    have hp_cnt : (x.take i ++ [0]).count 1 = (x.take i).count 1 := by
      rw [List.count_append, List.count_singleton]
      simp only [beq_iff_eq, zero_ne_one, ↓reduceIte, Nat.add_zero]
    have hp_len_eq : (x.take i ++ [0]).length = i + 1 := by
      rw [List.length_append, List.length_singleton, List.length_take_of_le hix.le]
    rw [hfilt, Finset.sum_singleton, prefixCount_constWeightWords hp_len, hp_cnt]
    simp only [htake_cnt, h1, ↓reduceIte, hp_len_eq, sum_finTwo_val_eq_count_one]

end ConstWeight

section Witnesses

/-- Positive witness for Cover's constant-weight code of length `3` and weight `2`:
`W_{3, 2} = {[0, 1, 1], [1, 0, 1], [1, 1, 0]}`, code length `2`, exact indices/encodings,
step-by-step decoding of `[1, 0]` to `[1, 1, 0]`, and unused codeword `[1, 1]`. -/
theorem cover_constWeight_three_two_witness :
    let A : Finset (Fin 2) := Finset.univ
    let S := constWeightWords 3 2
    S = {[0, 1, 1], [1, 0, 1], [1, 1, 0]} ∧
      S.card = 3 ∧
      coverCodeLength S = 2 ∧
      (coverIndex A S [0, 1, 1] = 0 ∧ coverEncode A S [0, 1, 1] = [0, 0]) ∧
      (coverIndex A S [1, 0, 1] = 1 ∧ coverEncode A S [1, 0, 1] = [0, 1]) ∧
      (coverIndex A S [1, 1, 0] = 2 ∧ coverEncode A S [1, 1, 0] = [1, 0]) ∧
      coverDecode A S 3 [1, 0] = [1, 1, 0] ∧
      [1, 1] ∉ S.image (coverEncode A S) := by
  intro A S
  have hcore : S = {[0, 1, 1], [1, 0, 1], [1, 1, 0]} ∧
      S.card = 3 ∧
      coverCodeLength S = 2 ∧
      (coverIndex A S [0, 1, 1] = 0 ∧ coverEncode A S [0, 1, 1] = [0, 0]) ∧
      (coverIndex A S [1, 0, 1] = 1 ∧ coverEncode A S [1, 0, 1] = [0, 1]) ∧
      (coverIndex A S [1, 1, 0] = 2 ∧ coverEncode A S [1, 1, 0] = [1, 0]) ∧
      [1, 1] ∉ S.image (coverEncode A S) := by
    decide
  have hmem : ([1, 1, 0] : List (Fin 2)) ∈ S := by decide
  have henc : coverEncode A S [1, 1, 0] = [1, 0] := hcore.2.2.2.2.2.1.2
  have hdec : coverDecode A S 3 [1, 0] = [1, 1, 0] := by
    have hdec0 := coverDecode_coverEncode (constWeightWords_subset_finsetWordsOfLength 3 2) hmem
    change coverDecode A S 3 (coverEncode A S [1, 1, 0]) = [1, 1, 0] at hdec0
    rwa [henc] at hdec0
  exact ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2.1,
    hcore.2.2.2.2.2.1, hdec, hcore.2.2.2.2.2.2⟩

/-- Sharpness witness for the weight-overflow guard in `prefixCount_constWeightWords`:
for `n = 3`, `ν = 1`, and prefix `[1, 1]`, we have `[1, 1].length ≤ 3` and `[1, 1].count 1 = 2 > 1`,
so `prefixCount (constWeightWords 3 1) [1, 1] = 0`, whereas unguarded natural subtraction
would yield `Nat.choose (3 - 2) (1 - 2) = 1 ≠ 0`. -/
theorem constWeight_overflow_guard_witness :
    ([1, 1] : List (Fin 2)).length ≤ 3 ∧
      1 < ([1, 1] : List (Fin 2)).count 1 ∧
      prefixCount (constWeightWords 3 1) [1, 1] = 0 ∧
      Nat.choose (3 - ([1, 1] : List (Fin 2)).length)
        (1 - ([1, 1] : List (Fin 2)).count 1) = 1 := by
  decide

end Witnesses

end InformationTheory
