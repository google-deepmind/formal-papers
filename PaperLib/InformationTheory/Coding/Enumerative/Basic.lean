module

public import PaperLib.Combinatorics.Words.Bifix
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite Fixed-Length Words, Prefix Counts, and Binary Radix Representations

This module develops the combinatorial and binary-radix primitives underlying enumerative source
coding over finite alphabets:

1. **Fixed-length words over an arbitrary finite subset alphabet (`List.finsetWordsOfLength`)**:
   inductive `Finset (List α)` construction of words of length `n` with letters in `A : Finset α`,
   membership and cardinality (`A.card ^ n`), coincidence with `List.wordsOfLength α n` when
   `A = Finset.univ`, head/tail recursive decompositions (`finsetWordsOfLength_succ_cons`,
   `finsetWordsOfLength_succ_snoc`), monotonicity, prefix/suffix splitting, and image transport.
2. **Prefix counts (`InformationTheory.prefixCount`)**: the count `N(S, p)` of codewords in
   `S : Finset (List α)` beginning with prefix `p`, together with empty/nil evaluations,
   monotonicity in `S` and anti-monotonicity under prefix extension, exact fixed-length and
   oversized-prefix formulas, suffix-filter and one-step alphabet-sum recurrences, and invariance
   under injective alphabet maps.
3. **Fixed-width binary radix coding (`InformationTheory.natToBits`,
   `InformationTheory.bitsToNat`)**: big-endian conversion between natural numbers `< 2 ^ len` and
   length-`len` binary words `List (Fin 2)`, exact modulo and roundtrip identities, strict
   lexicographic monotonicity on `[0, 2 ^ len)`, and injectivity on `Set.Iio (2 ^ len)`.
4. **Concrete witnesses**: positive, negative, and overflow/sharpness witnesses for prefix counts
   and binary radix roundtrips.

## Main declarations

* `List.finsetWordsOfLength`, `List.finsetWordsOfLength_def`, `List.finsetWordsOfLength_zero`,
  `List.finsetWordsOfLength_succ`, `List.mem_finsetWordsOfLength`,
  `List.length_eq_of_mem_finsetWordsOfLength`, `List.mem_of_mem_of_mem_finsetWordsOfLength`,
  `List.finsetWordsOfLength_univ`, `List.finsetWordsOfLength_succ_cons`,
  `List.finsetWordsOfLength_succ_snoc`, `List.card_finsetWordsOfLength`,
  `List.finsetWordsOfLength_mono`, `List.finsetWordsOfLength_add_iff`,
  `List.append_mem_finsetWordsOfLength`, `List.take_mem_finsetWordsOfLength`,
  `List.drop_mem_finsetWordsOfLength`, `List.mem_finsetWordsOfLength_map`,
  `List.finsetWordsOfLength_image`.
* `InformationTheory.prefixCount`, `InformationTheory.prefixCount_def`,
  `InformationTheory.prefixCount_empty`, `InformationTheory.prefixCount_nil`,
  `InformationTheory.prefixCount_le_card`, `InformationTheory.prefixCount_mono`,
  `InformationTheory.prefixCount_append_le`, `InformationTheory.prefixCount_of_length_eq`,
  `InformationTheory.prefixCount_eq_zero_of_length_gt`,
  `InformationTheory.prefixCount_eq_card_filter_append`,
  `InformationTheory.prefixCount_eq_sum_append_singleton`,
  `InformationTheory.prefixCount_map_injective`.
* `InformationTheory.natToBits`, `InformationTheory.natToBits_def`,
  `InformationTheory.natToBits_zero`, `InformationTheory.natToBits_succ`,
  `InformationTheory.length_natToBits`, `InformationTheory.natToBits_mem_finsetWordsOfLength`,
  `InformationTheory.bitsToNat`, `InformationTheory.bitsToNat_def`,
  `InformationTheory.bitsToNat_nil`, `InformationTheory.bitsToNat_singleton`,
  `InformationTheory.bitsToNat_append_singleton`, `InformationTheory.bitsToNat_lt_two_pow`,
  `InformationTheory.bitsToNat_natToBits`, `InformationTheory.bitsToNat_natToBits_of_lt`,
  `InformationTheory.natToBits_bitsToNat`, `InformationTheory.natToBits_strictMono`,
  `InformationTheory.natToBits_injOn`.
* `InformationTheory.finsetWordsOfLength_witness`, `InformationTheory.prefixCount_witness_pos`,
  `InformationTheory.prefixCount_witness_zero`, `InformationTheory.natToBits_bitsToNat_witness`,
  `InformationTheory.bitsToNat_natToBits_overflow_witness`,
  `InformationTheory.not_natToBits_lt_overflow_witness`.

## References

* Boris Ryabko, *A general method for the development of constrained codes*, arXiv:2405.14570
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section FinsetWordsOfLength

variable {α : Type*} [DecidableEq α]

/-- The finite set of all words of exact length `n` whose letters belong to `A : Finset α`. -/
def finsetWordsOfLength (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (finsetWordsOfLength A n).biUnion fun w ↦ A.image fun a ↦ w ++ [a]

/-- Definitional unfolding of `List.finsetWordsOfLength`. -/
lemma finsetWordsOfLength_def (A : Finset α) (n : ℕ) :
    finsetWordsOfLength A n = match n with
      | 0 => {[]}
      | m + 1 => (finsetWordsOfLength A m).biUnion fun w ↦ A.image fun a ↦ w ++ [a] := by
  cases n <;> rfl

/-- The set of length-`0` words over `A` is the singleton `{[]}`. -/
@[simp, grind =] lemma finsetWordsOfLength_zero (A : Finset α) :
    finsetWordsOfLength A 0 = {[]} := rfl

/-- Recursive snoc-extension formula for `List.finsetWordsOfLength A (n + 1)`. -/
lemma finsetWordsOfLength_succ (A : Finset α) (n : ℕ) :
    finsetWordsOfLength A (n + 1) =
      (finsetWordsOfLength A n).biUnion fun w ↦ A.image fun a ↦ w ++ [a] := rfl

/-- A word `w` belongs to `List.finsetWordsOfLength A n` if and only if `w.length = n` and
every letter of `w` belongs to `A`. -/
@[simp, grind =] lemma mem_finsetWordsOfLength {A : Finset α} {n : ℕ} {w : List α} :
    w ∈ finsetWordsOfLength A n ↔ w.length = n ∧ ∀ a ∈ w, a ∈ A := by
  induction n generalizing w with
  | zero =>
    simp only [finsetWordsOfLength_zero, Finset.mem_singleton, length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h ↦ nomatch h⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    rw [finsetWordsOfLength_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hwu⟩
      rw [Finset.mem_image] at hwu
      obtain ⟨a, ha, rfl⟩ := hwu
      obtain ⟨hlen, hmem⟩ := ih.mp hu
      refine ⟨by simp only [length_append, length_singleton, hlen], fun b hb ↦ ?_⟩
      simp only [mem_append, mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hmem b hb
      · exact ha
    · rintro ⟨hlen, hmem⟩
      have hne : w ≠ [] := ne_nil_of_length_pos (by omega)
      refine ⟨w.dropLast, ih.mpr ⟨by simp only [length_dropLast, hlen, Nat.add_sub_cancel],
        fun b hb ↦ hmem b (mem_of_mem_dropLast hb)⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨w.getLast hne, hmem _ (getLast_mem hne), dropLast_concat_getLast hne⟩

/-- Any word in `List.finsetWordsOfLength A n` has length `n`. -/
lemma length_eq_of_mem_finsetWordsOfLength {A : Finset α} {n : ℕ} {w : List α}
    (hw : w ∈ finsetWordsOfLength A n) : w.length = n :=
  (mem_finsetWordsOfLength.mp hw).1

/-- Every letter of a word in `List.finsetWordsOfLength A n` belongs to `A`. -/
lemma mem_of_mem_of_mem_finsetWordsOfLength {A : Finset α} {n : ℕ} {w : List α} {a : α}
    (hw : w ∈ finsetWordsOfLength A n) (ha : a ∈ w) : a ∈ A :=
  (mem_finsetWordsOfLength.mp hw).2 a ha

/-- Over the full finite alphabet `Finset.univ`, `List.finsetWordsOfLength` coincides with
`List.wordsOfLength`. -/
lemma finsetWordsOfLength_univ [Fintype α] (n : ℕ) :
    finsetWordsOfLength (Finset.univ : Finset α) n = wordsOfLength α n := by
  ext w
  simp only [mem_finsetWordsOfLength, Finset.mem_univ, implies_true, and_true, mem_wordsOfLength]

/-- Prefix-cons decomposition of `List.finsetWordsOfLength A (n + 1)` indexed by the leading
letter `a ∈ A`. -/
lemma finsetWordsOfLength_succ_cons (A : Finset α) (n : ℕ) :
    finsetWordsOfLength A (n + 1) =
      A.biUnion fun a ↦ (finsetWordsOfLength A n).image fun w ↦ a :: w := by
  ext w
  simp only [mem_finsetWordsOfLength, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨hlen, hmem⟩
    rcases w with _ | ⟨a, u⟩
    · simp only [length_nil] at hlen; omega
    · refine ⟨a, hmem a mem_cons_self, u, ⟨by simp only [length_cons] at hlen; omega,
        fun b hb ↦ hmem b (mem_cons_of_mem a hb)⟩, rfl⟩
  · rintro ⟨a, ha, u, ⟨hlen, hmem⟩, rfl⟩
    refine ⟨by simp only [length_cons, hlen], fun b hb ↦ ?_⟩
    rcases mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hmem b hb

/-- Suffix-snoc decomposition of `List.finsetWordsOfLength A (n + 1)` indexed by the trailing
letter `a ∈ A`. -/
lemma finsetWordsOfLength_succ_snoc (A : Finset α) (n : ℕ) :
    finsetWordsOfLength A (n + 1) =
      A.biUnion fun a ↦ (finsetWordsOfLength A n).image fun w ↦ w ++ [a] := by
  ext w
  rw [finsetWordsOfLength_succ]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨u, hu, a, ha, h⟩ ↦ ⟨a, ha, u, hu, h⟩,
    fun ⟨a, ha, u, hu, h⟩ ↦ ⟨u, hu, a, ha, h⟩⟩

/-- There are `A.card ^ n` words of length `n` over `A`. -/
@[simp] lemma card_finsetWordsOfLength (A : Finset α) (n : ℕ) :
    (finsetWordsOfLength A n).card = A.card ^ n := by
  induction n with
  | zero => simp only [finsetWordsOfLength_zero, Finset.card_singleton, pow_zero]
  | succ n ih =>
    rw [finsetWordsOfLength_succ_cons, Finset.card_biUnion]
    · have hterm : ∀ a ∈ A, ((finsetWordsOfLength A n).image (a :: ·)).card =
          (finsetWordsOfLength A n).card := fun a _ ↦
        Finset.card_image_of_injective _ (cons_injective (a := a))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const_nat (fun _ _ ↦ rfl), ih, pow_succ']
    · intro a _ b _ hab
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hwa hwb
      rw [Finset.mem_image] at hwa hwb
      obtain ⟨u, _, rfl⟩ := hwa
      obtain ⟨v, _, hv⟩ := hwb
      exact hab (cons.inj hv).1.symm

/-- `List.finsetWordsOfLength` is monotone with respect to subset inclusion of alphabets. -/
lemma finsetWordsOfLength_mono {A B : Finset α} (hAB : A ⊆ B) (n : ℕ) :
    finsetWordsOfLength A n ⊆ finsetWordsOfLength B n := by
  intro w hw
  rw [mem_finsetWordsOfLength] at hw ⊢
  exact ⟨hw.1, fun a ha ↦ hAB (hw.2 a ha)⟩

/-- A word has length `m + n` over `A` if and only if its length-`m` prefix belongs to
`finsetWordsOfLength A m` and the remaining suffix belongs to `finsetWordsOfLength A n`. -/
lemma finsetWordsOfLength_add_iff {A : Finset α} {m n : ℕ} {w : List α} :
    w ∈ finsetWordsOfLength A (m + n) ↔
      w.take m ∈ finsetWordsOfLength A m ∧ w.drop m ∈ finsetWordsOfLength A n := by
  simp only [mem_finsetWordsOfLength]
  constructor
  · rintro ⟨hlen, hmem⟩
    refine ⟨⟨length_take_of_le (by omega), fun a ha ↦ hmem a (mem_of_mem_take ha)⟩,
      ⟨by simp only [length_drop, hlen, Nat.add_sub_cancel_left],
        fun a ha ↦ hmem a (mem_of_mem_drop ha)⟩⟩
  · rintro ⟨⟨htlen, htmem⟩, ⟨hdlen, hdmem⟩⟩
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [← take_append_drop m w, length_append, htlen, hdlen]
    · rw [← take_append_drop m w, mem_append] at ha
      rcases ha with ha | ha
      · exact htmem a ha
      · exact hdmem a ha

/-- Concatenating words in `List.finsetWordsOfLength A m` and `List.finsetWordsOfLength A n`
yields a word in `List.finsetWordsOfLength A (m + n)`. -/
lemma append_mem_finsetWordsOfLength {A : Finset α} {m n : ℕ} {u v : List α}
    (hu : u ∈ finsetWordsOfLength A m) (hv : v ∈ finsetWordsOfLength A n) :
    u ++ v ∈ finsetWordsOfLength A (m + n) := by
  rw [mem_finsetWordsOfLength] at hu hv ⊢
  refine ⟨by simp only [length_append, hu.1, hv.1], fun a ha ↦ ?_⟩
  rcases mem_append.mp ha with ha | ha
  · exact hu.2 a ha
  · exact hv.2 a ha

/-- Taking a prefix of length `k ≤ n` from a word in `List.finsetWordsOfLength A n` produces a
word in `List.finsetWordsOfLength A k`. -/
lemma take_mem_finsetWordsOfLength {A : Finset α} {n k : ℕ} {w : List α}
    (hw : w ∈ finsetWordsOfLength A n) (hk : k ≤ n) :
    w.take k ∈ finsetWordsOfLength A k := by
  rw [mem_finsetWordsOfLength] at hw ⊢
  exact ⟨length_take_of_le (by omega), fun a ha ↦ hw.2 a (mem_of_mem_take ha)⟩

/-- Dropping `k` leading letters from a word in `List.finsetWordsOfLength A n` produces a word in
`List.finsetWordsOfLength A (n - k)`. -/
lemma drop_mem_finsetWordsOfLength {A : Finset α} {n k : ℕ} {w : List α}
    (hw : w ∈ finsetWordsOfLength A n) :
    w.drop k ∈ finsetWordsOfLength A (n - k) := by
  rw [mem_finsetWordsOfLength] at hw ⊢
  exact ⟨by simp only [length_drop, hw.1], fun a ha ↦ hw.2 a (mem_of_mem_drop ha)⟩

end FinsetWordsOfLength

section FinsetWordsOfLengthMap

/-- Characterization of when a letterwise-mapped word `w.map f` belongs to
`List.finsetWordsOfLength B n`. -/
lemma mem_finsetWordsOfLength_map {α β : Type*} [DecidableEq β] {f : α → β} {B : Finset β}
    {n : ℕ} {w : List α} :
    w.map f ∈ finsetWordsOfLength B n ↔ w.length = n ∧ ∀ a ∈ w, f a ∈ B := by
  simp only [mem_finsetWordsOfLength, length_map, mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

/-- Mapping all letters of `A` by `f` sends `List.finsetWordsOfLength A n` onto
`List.finsetWordsOfLength (A.image f) n`. -/
lemma finsetWordsOfLength_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (A : Finset α) (n : ℕ) :
    finsetWordsOfLength (A.image f) n = (finsetWordsOfLength A n).image (List.map f) := by
  ext v
  simp only [Finset.mem_image, mem_finsetWordsOfLength]
  constructor
  · rintro ⟨rfl, hv⟩
    induction v with
    | nil => exact ⟨[], ⟨rfl, fun _ h ↦ nomatch h⟩, rfl⟩
    | cons b v ih =>
      obtain ⟨a, ha, rfl⟩ := hv b mem_cons_self
      obtain ⟨u, ⟨hul, hu⟩, huv⟩ := ih fun c hc ↦ hv c (mem_cons_of_mem _ hc)
      refine ⟨a :: u, ⟨by simp only [length_cons, hul], fun x hx ↦ ?_⟩,
        by simp only [map_cons, huv]⟩
      rcases mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hu x hx
  · rintro ⟨w, ⟨rfl, hw⟩, rfl⟩
    refine ⟨length_map f, fun b hb ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact ⟨a, hw a ha, rfl⟩

end FinsetWordsOfLengthMap

end List

namespace InformationTheory

section PrefixCount

variable {α : Type*} [DecidableEq α]

/-- The number of words in `S` that have `p` as a prefix. -/
def prefixCount (S : Finset (List α)) (p : List α) : ℕ :=
  (S.filter (p <+: ·)).card

/-- Definitional unfolding of `InformationTheory.prefixCount`. -/
lemma prefixCount_def (S : Finset (List α)) (p : List α) :
    prefixCount S p = (S.filter (p <+: ·)).card := rfl

/-- The prefix count over the empty codeword finset is `0`. -/
@[simp, grind =] lemma prefixCount_empty (p : List α) :
    prefixCount (∅ : Finset (List α)) p = 0 := by
  simp only [prefixCount_def, Finset.filter_empty, Finset.card_empty]

/-- Every word admits the empty word `[]` as a prefix, so `prefixCount S [] = S.card`. -/
@[simp, grind =] lemma prefixCount_nil (S : Finset (List α)) :
    prefixCount S [] = S.card := by
  simp only [prefixCount_def, List.nil_prefix, Finset.filter_true]

/-- The prefix count of `p` in `S` is at most `S.card`. -/
lemma prefixCount_le_card (S : Finset (List α)) (p : List α) :
    prefixCount S p ≤ S.card :=
  Finset.card_filter_le S (p <+: ·)

/-- `InformationTheory.prefixCount` is monotone with respect to inclusion of codeword finsets. -/
lemma prefixCount_mono {S T : Finset (List α)} (hST : S ⊆ T) (p : List α) :
    prefixCount S p ≤ prefixCount T p :=
  Finset.card_le_card (Finset.filter_subset_filter _ hST)

/-- Extending a prefix `p` to `p ++ q` cannot increase its prefix count. -/
lemma prefixCount_append_le (S : Finset (List α)) (p q : List α) :
    prefixCount S (p ++ q) ≤ prefixCount S p := by
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, (List.prefix_append p q).trans hw.2⟩

/-- If every word in `S` has length `n` and `p.length = n`, then `prefixCount S p` is `1` when
`p ∈ S` and `0` otherwise. Not tagged `@[simp]` so `prefixCount_empty` stays in `simpNF` and
because `n` is unconstrained by the LHS. -/
lemma prefixCount_of_length_eq {S : Finset (List α)} {n : ℕ} {p : List α}
    (hS : ∀ w ∈ S, w.length = n) (hp : p.length = n) :
    prefixCount S p = if p ∈ S then 1 else 0 := by
  have hfilt : S.filter (p <+: ·) = if p ∈ S then {p} else ∅ := by
    ext w
    simp only [Finset.mem_filter]
    split_ifs with hpS
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, r, rfl⟩
        have hlen := hS (p ++ r) hwS
        simp only [List.length_append, hp] at hlen
        have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
        simp only [hr, List.append_nil]
      · rintro rfl
        exact ⟨hpS, List.prefix_rfl⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      intro hwS hpre
      rcases hpre with ⟨r, rfl⟩
      have hlen := hS (p ++ r) hwS
      simp only [List.length_append, hp] at hlen
      have hr : r = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [hr, List.append_nil] at hwS
      exact hpS hwS
  rw [prefixCount_def, hfilt]
  split_ifs <;> simp

/-- If every word in `S` is strictly shorter than `p`, then `prefixCount S p = 0`. -/
lemma prefixCount_eq_zero_of_length_gt {S : Finset (List α)} {p : List α}
    (hS : ∀ w ∈ S, w.length < p.length) : prefixCount S p = 0 := by
  rw [prefixCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hpre
  have hle : p.length ≤ w.length := hpre.length_le
  have hlt := hS w hw
  omega

/-- For `S ⊆ List.finsetWordsOfLength A n` and `p.length ≤ n`, `prefixCount S p` equals the number
of length-`(n - p.length)` suffixes `suf` over `A` such that `p ++ suf ∈ S`. -/
lemma prefixCount_eq_card_filter_append {A : Finset α} {n : ℕ} {S : Finset (List α)}
    {p : List α} (hS : S ⊆ List.finsetWordsOfLength A n) (hp : p.length ≤ n) :
    prefixCount S p =
      ((List.finsetWordsOfLength A (n - p.length)).filter fun suf ↦ p ++ suf ∈ S).card := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
  subst hk
  rw [Nat.add_sub_cancel_left, prefixCount_def]
  refine Finset.card_bij (fun w _ ↦ w.drop p.length) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    rcases hw with ⟨hwS, r, rfl⟩
    refine ⟨?_, ?_⟩
    · have hpair := (List.finsetWordsOfLength_add_iff.mp (hS hwS)).2
      simpa only [List.drop_left] using hpair
    · simpa only [List.drop_left] using hwS
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_filter] at hw₁ hw₂
    rcases hw₁.2 with ⟨r₁, rfl⟩
    rcases hw₂.2 with ⟨r₂, rfl⟩
    simp only [List.drop_left] at heq
    rw [heq]
  · intro suf hsuf
    rw [Finset.mem_filter] at hsuf
    exact ⟨p ++ suf, Finset.mem_filter.mpr ⟨hsuf.2, List.prefix_append p suf⟩, List.drop_left⟩

/-- One-step prefix branching identity: for `S ⊆ List.finsetWordsOfLength A n` and `p.length < n`,
`prefixCount S p` equals the sum of `prefixCount S (p ++ [a])` over `a ∈ A`. -/
lemma prefixCount_eq_sum_append_singleton {A : Finset α} {n : ℕ} {S : Finset (List α)}
    {p : List α} (hS : S ⊆ List.finsetWordsOfLength A n) (hp : p.length < n) :
    prefixCount S p = ∑ a ∈ A, prefixCount S (p ++ [a]) := by
  have hpart : S.filter (p <+: ·) = A.biUnion fun a ↦ S.filter ((p ++ [a]) <+: ·) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hwS, r, rfl⟩
      have hlen : (p ++ r).length = n := List.length_eq_of_mem_finsetWordsOfLength (hS hwS)
      rcases r with _ | ⟨a, r'⟩
      · simp only [List.append_nil] at hlen; omega
      · refine ⟨a, List.mem_of_mem_of_mem_finsetWordsOfLength (hS hwS) ?_, hwS, r',
          by simp only [List.append_assoc, List.singleton_append]⟩
        simp only [List.mem_append, List.mem_cons, true_or, or_true]
    · rintro ⟨a, _, hwS, hpre⟩
      exact ⟨hwS, (List.prefix_append p [a]).trans hpre⟩
  rw [prefixCount_def, hpart, Finset.card_biUnion]
  · rfl
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hwa hwb
    rw [Finset.mem_filter] at hwa hwb
    rcases hwa.2 with ⟨ra, hra⟩
    rcases hwb.2 with ⟨rb, hrb⟩
    have hcons : a :: ra = b :: rb := by
      apply List.append_cancel_left (as := p)
      simpa only [List.append_assoc, List.singleton_append] using hra.trans hrb.symm
    exact hab (List.cons.inj hcons).1

/-- Pushing a codeword set and a prefix forward along an injective alphabet map `f : α → β`
preserves `InformationTheory.prefixCount`. -/
lemma prefixCount_map_injective {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (S : Finset (List α)) (p : List α) :
    prefixCount (S.image (List.map f)) (p.map f) = prefixCount S p := by
  have hfilt : (S.image (List.map f)).filter ((p.map f) <+: ·) =
      (S.filter (p <+: ·)).image (List.map f) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨w, hwS, rfl⟩, hpre⟩
      refine ⟨w, ⟨hwS, ?_⟩, rfl⟩
      rw [List.prefix_iff_eq_take, List.length_map, ← List.map_take] at hpre
      exact List.prefix_iff_eq_take.mpr (List.map_injective_iff.mpr hf hpre)
    · rintro ⟨w, ⟨hwS, hpre⟩, rfl⟩
      exact ⟨⟨w, hwS, rfl⟩, hpre.map f⟩
  rw [prefixCount_def, hfilt, Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf),
    prefixCount_def]

end PrefixCount

section RadixBits

/-- Big-endian fixed-width binary expansion of `k` in `len` bits (`Fin 2`).
When `k ≥ 2 ^ len`, `natToBits len k` encodes `k % 2 ^ len`. -/
def natToBits : ℕ → ℕ → List (Fin 2)
  | 0, _ => []
  | len + 1, k => natToBits len (k / 2) ++ [⟨k % 2, Nat.mod_lt k (by decide)⟩]

/-- Definitional unfolding of `InformationTheory.natToBits`. -/
lemma natToBits_def (len k : ℕ) :
    natToBits len k = match len with
      | 0 => []
      | m + 1 => natToBits m (k / 2) ++ [⟨k % 2, Nat.mod_lt k (by decide)⟩] := by
  cases len <;> rfl

/-- Zero-width binary expansion is the empty list. -/
@[simp, grind =] lemma natToBits_zero (k : ℕ) : natToBits 0 k = [] := rfl

/-- Recursive step of `InformationTheory.natToBits` appending the least significant bit. -/
lemma natToBits_succ (len k : ℕ) :
    natToBits (len + 1) k = natToBits len (k / 2) ++ [⟨k % 2, Nat.mod_lt k (by decide)⟩] := rfl

/-- `InformationTheory.natToBits len k` always has length `len`. -/
@[simp, grind =] lemma length_natToBits (len k : ℕ) : (natToBits len k).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => simp only [natToBits_succ, List.length_append, List.length_singleton, ih]

/-- `InformationTheory.natToBits len k` belongs to `List.finsetWordsOfLength Finset.univ len`. -/
lemma natToBits_mem_finsetWordsOfLength (len k : ℕ) :
    natToBits len k ∈ List.finsetWordsOfLength (Finset.univ : Finset (Fin 2)) len := by
  rw [List.mem_finsetWordsOfLength]
  exact ⟨length_natToBits len k, fun _ _ ↦ Finset.mem_univ _⟩

/-- Evaluates a big-endian binary word `bs : List (Fin 2)` as a natural number. -/
def bitsToNat (bs : List (Fin 2)) : ℕ :=
  bs.foldl (fun acc b ↦ 2 * acc + b.val) 0

/-- Definitional unfolding of `InformationTheory.bitsToNat`. -/
lemma bitsToNat_def (bs : List (Fin 2)) :
    bitsToNat bs = bs.foldl (fun acc b ↦ 2 * acc + b.val) 0 := rfl

/-- The empty bit list evaluates to `0`. -/
@[simp, grind =] lemma bitsToNat_nil : bitsToNat [] = 0 := rfl

/-- A single-bit list evaluates to its underlying bit value `b.1`. -/
@[simp, grind =] lemma bitsToNat_singleton (b : Fin 2) : bitsToNat [b] = b.val := by
  simp only [bitsToNat_def, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]

/-- Appending one least-significant bit `b` doubles `bitsToNat bs` and adds `b.1`. -/
@[simp, grind =] lemma bitsToNat_append_singleton (bs : List (Fin 2)) (b : Fin 2) :
    bitsToNat (bs ++ [b]) = 2 * bitsToNat bs + b.val := by
  simp only [bitsToNat_def, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Every bit list `bs` evaluates to a natural number strictly smaller than `2 ^ bs.length`. -/
lemma bitsToNat_lt_two_pow (bs : List (Fin 2)) : bitsToNat bs < 2 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp only [bitsToNat_nil, List.length_nil, pow_zero, Nat.zero_lt_one]
  | append_singleton u b ih =>
    rw [bitsToNat_append_singleton, List.length_append, List.length_singleton, pow_succ]
    have hb : b.val < 2 := b.isLt
    omega

/-- Decoding `natToBits len k` recovers `k % 2 ^ len`. -/
@[simp, grind =] lemma bitsToNat_natToBits (len k : ℕ) :
    bitsToNat (natToBits len k) = k % 2 ^ len := by
  induction len generalizing k with
  | zero => simp only [natToBits_zero, bitsToNat_nil, pow_zero, Nat.mod_one]
  | succ len ih =>
    rw [natToBits_succ, bitsToNat_append_singleton, ih (k / 2)]
    have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hq : k / 2 = 2 ^ len * (k / 2 / 2 ^ len) + k / 2 % 2 ^ len :=
      (Nat.div_add_mod (k / 2) (2 ^ len)).symm
    have hlt : 2 * (k / 2 % 2 ^ len) + k % 2 < 2 ^ (len + 1) := by
      have h1 : k / 2 % 2 ^ len < 2 ^ len := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have h2 : k % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [pow_succ']
      omega
    have hpow : 2 ^ (len + 1) = 2 * 2 ^ len := pow_succ' 2 len
    calc
      2 * (k / 2 % 2 ^ len) + k % 2
        = (2 * (k / 2 % 2 ^ len) + k % 2) % 2 ^ (len + 1) := (Nat.mod_eq_of_lt hlt).symm
      _ = (2 ^ (len + 1) * (k / 2 / 2 ^ len) +
            (2 * (k / 2 % 2 ^ len) + k % 2)) % 2 ^ (len + 1) := by
          rw [Nat.mul_add_mod]
      _ = k % 2 ^ (len + 1) := by
          rw [hpow, Nat.mul_assoc]
          congr 1
          omega

/-- When `k < 2 ^ len`, `bitsToNat` is a left inverse to `natToBits len`. -/
lemma bitsToNat_natToBits_of_lt {len k : ℕ} (hk : k < 2 ^ len) :
    bitsToNat (natToBits len k) = k := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt hk]

/-- `natToBits bs.length` is a left inverse to `bitsToNat` on all bit lists `bs`. -/
@[simp, grind =] lemma natToBits_bitsToNat (bs : List (Fin 2)) :
    natToBits bs.length (bitsToNat bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => simp only [List.length_nil, bitsToNat_nil, natToBits_zero]
  | append_singleton u b ih =>
    rw [List.length_append, List.length_singleton, natToBits_succ, bitsToNat_append_singleton]
    have hb : b.val < 2 := b.isLt
    have hdiv : (2 * bitsToNat u + b.val) / 2 = bitsToNat u := by omega
    have hmod : (⟨(2 * bitsToNat u + b.val) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = b :=
      Fin.ext (by change (2 * bitsToNat u + b.val) % 2 = b.val; omega)
    rw [hdiv, hmod, ih]

private lemma list_lex_append_of_length_eq {α : Type*} [LinearOrder α] {u v : List α}
    (hlen : u.length = v.length) (huv : u < v) (x y : List α) : u ++ x < v ++ y := by
  change List.Lex (· < ·) u v at huv
  change List.Lex (· < ·) (u ++ x) (v ++ y)
  induction u generalizing v with
  | nil =>
    have hv : v = [] := List.length_eq_zero_iff.mp (by simpa only [List.length_nil] using hlen.symm)
    subst hv
    cases huv
  | cons a u' ih =>
    rcases v with _ | ⟨b, v'⟩
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases huv with
      | rel hab => exact List.Lex.rel hab
      | cons hu'v' => exact List.Lex.cons (ih hlen hu'v')

/-- On `[0, 2 ^ len)`, `natToBits len` strictly preserves order into Mathlib's lexicographic order
`LinearOrder (List (Fin 2))`. -/
lemma natToBits_strictMono {len k₁ k₂ : ℕ} (h₁₂ : k₁ < k₂) (h₂ : k₂ < 2 ^ len) :
    natToBits len k₁ < natToBits len k₂ := by
  induction len generalizing k₁ k₂ with
  | zero =>
    simp only [pow_zero] at h₂
    omega
  | succ len ih =>
    rw [pow_succ'] at h₂
    rw [natToBits_succ, natToBits_succ]
    rcases Nat.lt_or_ge (k₁ / 2) (k₂ / 2) with hq | hq
    · refine list_lex_append_of_length_eq
        ((length_natToBits len _).trans (length_natToBits len _).symm)
        (ih hq (by omega)) _ _
    · have hq_eq : k₁ / 2 = k₂ / 2 := by omega
      rw [hq_eq]
      change List.Lex (· < ·) _ _
      refine List.Lex.append_left _ ?_ _
      rw [List.lex_singleton_iff]
      change k₁ % 2 < k₂ % 2
      omega

/-- `InformationTheory.natToBits len` is injective on `Set.Iio (2 ^ len)`. -/
lemma natToBits_injOn (len : ℕ) : Set.InjOn (natToBits len) (Set.Iio (2 ^ len)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [← bitsToNat_natToBits_of_lt hk₁, ← bitsToNat_natToBits_of_lt hk₂, heq]

end RadixBits

section Witnesses

/-- Concrete positive and negative word-membership witness over a proper sub-alphabet `{0, 1}`
of `Fin 3`. -/
theorem finsetWordsOfLength_witness :
    let A : Finset (Fin 3) := {0, 1}
    ([0, 1] : List (Fin 3)) ∈ List.finsetWordsOfLength A 2 ∧
      ([0, 2] : List (Fin 3)) ∉ List.finsetWordsOfLength A 2 := by
  decide

/-- Concrete positive and negative prefix-count witness on a 4-word binary code of length `3`. -/
theorem prefixCount_witness_pos :
    let S : Finset (List (Fin 2)) := {[0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0]}
    prefixCount S [0] = 3 ∧ prefixCount S [0, 1] = 2 ∧ prefixCount S [0, 1, 0] = 1 := by
  decide

/-- Concrete zero prefix-count witness for an absent prefix and an overlong prefix. -/
theorem prefixCount_witness_zero :
    let S : Finset (List (Fin 2)) := {[0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0]}
    prefixCount S [1, 1] = 0 ∧ prefixCount S [0, 0, 1, 0] = 0 := by
  decide

/-- Concrete roundtrip and strict lexicographic order witness for `natToBits` and `bitsToNat`. -/
theorem natToBits_bitsToNat_witness :
    natToBits 3 5 = [1, 0, 1] ∧ bitsToNat [1, 0, 1] = 5 ∧ natToBits 3 5 < natToBits 3 6 := by
  decide

/-- Overflow witness showing `k < 2 ^ len` is necessary in `bitsToNat_natToBits_of_lt`. -/
theorem bitsToNat_natToBits_overflow_witness :
    bitsToNat (natToBits 2 5) = 1 ∧ bitsToNat (natToBits 2 5) ≠ 5 := by
  decide

/-- Overflow witness showing `k₂ < 2 ^ len` is necessary in `natToBits_strictMono`. -/
theorem not_natToBits_lt_overflow_witness :
    ¬ (natToBits 2 3 < natToBits 2 4) := by
  decide

end Witnesses

end InformationTheory
