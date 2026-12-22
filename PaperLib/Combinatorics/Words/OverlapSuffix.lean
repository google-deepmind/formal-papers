module

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import TauCeti.Data.List.CommonPrefix

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

/-!
# Overlap-Free Words, Suffix-Cancelled Concatenation, and the Thue–Morse Morphism

This module develops the combinatorics of overlap-free finite words `List α`, longest common
prefixes and suffixes, suffix-cancelled overlap-free concatenation, and overlap-freeness under the
canonical Thue–Morse morphism `TauCeti.thueMorseMorphism.expandWord`:

1. **Overlaps and overlap-free words**: `List.IsOverlap` and `List.IsOverlapFree`, single-letter
   and indexed offset characterizations, decidability over `[DecidableEq α]`, closure under
   factors, prefixes, suffixes, reversals, injective letterwise maps, and bitwise complementation,
   concrete binary witnesses, and overlap-freeness of all finite factors, slices, and prefixes of
   `TauCeti.thueMorse`.
2. **Longest common suffixes and suffix-cancelled concatenation**: `List.longestCommonPrefix`,
   `List.longestCommonSuffix`, compatibility `List.length_longestCommonPrefix_eq_commonPrefixLength`
   with `List.commonPrefixLength`, and prefix truncation `List.stripSuffix`, culminating in the
   general suffix-cancelled overlap-free concatenation theorem
   `List.isOverlapFree_append_stripSuffix_longestCommonSuffix` (whenever `x.length ≤ w.length`,
   `IsOverlapFree (x ++ w)`, and `IsOverlapFree (w ++ w)`), its specialization when
   `longestCommonSuffix x w = []`, and a binary sharpness counterexample when `w.length < x.length`.
3. **Thue–Morse morphism and square-prefix avoidance**: slice and prefix compatibility of
   `TauCeti.thueMorseMorphism.expandWord` with `TauCeti.thueMorse`, the Thue / Berstel–Séébold
   morphism characterization `List.isOverlapFree_expandWord_thueMorseMorphism_iff`, square-prefix
   avoidance `List.not_square_prefix_infPrefix_thueMorse`, and overlap-freeness of
   `false :: infPrefix TauCeti.thueMorse n`.

## Main declarations

- `List.IsOverlap`, `List.IsOverlapFree`, `List.isOverlapFree_iff_forall_singleton`,
  `List.isOverlapFree_iff_forall_offset`, `List.instDecidableIsOverlapFree`:
  overlaps, overlap-free finite words, structural characterizations, and decidability.
- `List.IsOverlapFree.of_infix`, `List.isOverlapFree_reverse_iff`,
  `List.isOverlapFree_map_iff_of_injective`, `List.isOverlapFree_bitCompl_iff`,
  `List.isOverlapFree_of_isFactorOfInf_thueMorse`, `List.isOverlapFree_infSlice_thueMorse`,
  `List.isOverlapFree_infPrefix_thueMorse`:
  invariance properties and bridge from the infinite Thue–Morse sequence.
- `List.longestCommonPrefix`, `List.longestCommonSuffix`, `List.stripSuffix`,
  `List.length_longestCommonPrefix_eq_commonPrefixLength`:
  maximal common prefixes and suffixes of two finite words, common-prefix length compatibility,
  and right suffix cancellation.
- `List.isOverlapFree_append_stripSuffix_longestCommonSuffix`,
  `List.isOverlapFree_append_self_of_longestCommonSuffix_eq_nil`,
  `List.exists_not_isOverlapFree_append_stripSuffix_of_gt`:
  suffix-cancelled overlap-free concatenation and length-bound sharpness.
- `List.expandWord_thueMorseMorphism_infSlice_thueMorse`,
  `List.expandWord_thueMorseMorphism_infPrefix_thueMorse`,
  `List.isOverlapFree_expandWord_thueMorseMorphism_iff`,
  `List.not_square_prefix_infPrefix_thueMorse`,
  `List.isOverlapFree_false_cons_infPrefix_thueMorse`:
  Thue–Morse morphism overlap-freeness preservation and reflection, and square-prefix avoidance on
  Thue–Morse prefixes.

## References

* Tero Harju, *A Note on Squares in Binary Words*, arXiv:2108.04572 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace List

/-! ### Overlaps and overlap-free finite words -/

section OverlapBasic

variable {α : Type*}

private lemma getElem_idx_eq {l : List α} {a b : ℕ}
    (ha : a < l.length) (hb : b < l.length) (h : a = b) : l[a]'ha = l[b]'hb := by subst h; rfl

/-- A finite word `w : List α` is an *overlap* if `w = u ++ v ++ u ++ v ++ u` for some words
`u, v : List α` with `u ≠ []`. -/
def IsOverlap (w : List α) : Prop := ∃ u v : List α, u ≠ [] ∧ w = u ++ v ++ u ++ v ++ u

lemma isOverlap_def (w : List α) :
    IsOverlap w = ∃ u v : List α, u ≠ [] ∧ w = u ++ v ++ u ++ v ++ u := by
  rw [IsOverlap]

@[simp, grind =] lemma isOverlap_iff {w : List α} :
    IsOverlap w ↔ ∃ u v : List α, u ≠ [] ∧ w = u ++ v ++ u ++ v ++ u := by
  rw [isOverlap_def]

/-- A finite word `w : List α` is *overlap-free* if no overlap `u ++ v ++ u ++ v ++ u` (`u ≠ []`)
occurs as a contiguous factor (infix) of `w`. -/
def IsOverlapFree (w : List α) : Prop := ∀ u v : List α, u ≠ [] → ¬ (u ++ v ++ u ++ v ++ u) <:+: w

lemma isOverlapFree_def (w : List α) :
    IsOverlapFree w = ∀ u v : List α, u ≠ [] → ¬ (u ++ v ++ u ++ v ++ u) <:+: w := by
  rw [IsOverlapFree]

@[simp, grind =] lemma isOverlapFree_iff {w : List α} :
    IsOverlapFree w ↔ ∀ u v : List α, u ≠ [] → ¬ (u ++ v ++ u ++ v ++ u) <:+: w := by
  rw [isOverlapFree_def]

/-- An overlap word is never overlap-free. -/
lemma IsOverlap.not_isOverlapFree {w : List α} (h : IsOverlap w) : ¬ IsOverlapFree w := by
  rcases h with ⟨u, v, hu, rfl⟩; exact fun hfree ↦ hfree u v hu infix_rfl

/-- Single-letter overlap characterization: `w` is overlap-free iff `w` avoids all infixes of the
form `[a] ++ z ++ [a] ++ z ++ [a]`. -/
theorem isOverlapFree_iff_forall_singleton {w : List α} :
    IsOverlapFree w ↔ ∀ (a : α) (z : List α), ¬ ([a] ++ z ++ [a] ++ z ++ [a]) <:+: w := by
  refine ⟨fun hw a z ↦ hw [a] z (cons_ne_nil a []), fun h u v hu hinf ↦ ?_⟩
  rcases exists_cons_of_ne_nil hu with ⟨a, u', rfl⟩
  have hpref : [a] ++ (u' ++ v) ++ [a] ++ (u' ++ v) ++ [a] <+:
      (a :: u') ++ v ++ (a :: u') ++ v ++ (a :: u') :=
    ⟨u', by simp only [cons_append, nil_append, append_assoc]⟩
  exact h a (u' ++ v) (hpref.isInfix.trans hinf)

private lemma infix_iff_exists_prefix_drop {t w : List α} :
    t <:+: w ↔ ∃ i : ℕ, t <+: w.drop i := by
  refine ⟨fun ⟨l, r, h⟩ ↦ ⟨l.length, r, ?_⟩,
    fun ⟨i, hp⟩ ↦ hp.isInfix.trans (drop_suffix i w).isInfix⟩
  rw [← h, append_assoc, drop_left]

private lemma not_isOverlapFree_iff_exists_prefix_drop {w : List α} :
    ¬ IsOverlapFree w ↔
      ∃ (i : ℕ) (a : α) (q : List α), ((a :: q) ++ (a :: q) ++ [a]) <+: w.drop i := by
  rw [isOverlapFree_iff_forall_singleton]; push Not
  exact ⟨fun ⟨a, z, hz⟩ ↦ let ⟨i, hi⟩ := infix_iff_exists_prefix_drop.mp hz
      ⟨i, a, z, by simpa only [cons_append, nil_append, append_assoc] using hi⟩,
    fun ⟨i, a, q, hi⟩ ↦ ⟨a, q, infix_iff_exists_prefix_drop.mpr
      ⟨i, by simpa only [cons_append, nil_append, append_assoc] using hi⟩⟩⟩

/-- Bounded `Finset` characterization of `List.IsOverlapFree` via slice equality. -/
lemma isOverlapFree_iff_forall_finset {w : List α} :
    IsOverlapFree w ↔
      ∀ i ∈ Finset.range w.length, ∀ d ∈ Finset.Ico 1 w.length,
        i + 2 * d < w.length → (w.drop i).take (d + 1) ≠ (w.drop (i + d)).take (d + 1) := by
  rw [← not_iff_not, not_isOverlapFree_iff_exists_prefix_drop]; push Not
  constructor
  · rintro ⟨i, a, q, r, hr⟩
    have hdrop_len : (w.drop i).length = 2 * (q.length + 1) + 1 + r.length := by
      have := congrArg length hr; simp only [length_append, length_cons, length_nil] at this; omega
    have hi_bound : i + 2 * (q.length + 1) < w.length := by rw [length_drop] at hdrop_len; omega
    refine ⟨i, Finset.mem_range.mpr (by omega), q.length + 1,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hi_bound, ?_⟩
    rw [show w.drop (i + (q.length + 1)) = (w.drop i).drop (q.length + 1) by
      rw [drop_drop, Nat.add_comm], ← hr]
    have hlen1 : (a :: q).length = q.length + 1 := rfl
    have hlen2 : ((a :: q) ++ [a]).length = q.length + 2 := by simp
    have hL : (((a :: q) ++ (a :: q) ++ [a]) ++ r).take (q.length + 2) = (a :: q) ++ [a] := by
      rw [show ((a :: q) ++ (a :: q) ++ [a]) ++ r = ((a :: q) ++ [a]) ++ (q ++ [a] ++ r) by
        simp only [cons_append, nil_append, append_assoc], ← hlen2, take_left]
    have hR : ((((a :: q) ++ (a :: q) ++ [a]) ++ r).drop (q.length + 1)).take (q.length + 2) =
        (a :: q) ++ [a] := by
      rw [show ((a :: q) ++ (a :: q) ++ [a]) ++ r = (a :: q) ++ (((a :: q) ++ [a]) ++ r) by
        simp only [append_assoc], ← hlen1, drop_left, ← hlen2, take_left]
    exact hL.trans hR.symm
  · rintro ⟨i, _, d, hd, hlt, heq⟩
    rw [Finset.mem_Ico] at hd
    rw [show w.drop (i + d) = (w.drop i).drop d by simp only [drop_drop]] at heq
    have hz_len : 2 * d < (w.drop i).length := by rw [length_drop]; omega
    refine ⟨i, ?_⟩
    generalize w.drop i = z at heq hz_len
    have hp_len : (z.take d).length = d := length_take_of_le (by omega)
    rcases exists_cons_of_ne_nil (ne_nil_of_length_pos (hp_len ▸ hd.1)) with ⟨a, q, hp_eq⟩
    refine ⟨a, q, ?_⟩; rw [← hp_eq]
    have ha : z[d]'(by omega) = a := by
      have hcongr := congrArg (fun l ↦ l[0]?) heq
      have hl1 : 0 < (z.take (d + 1)).length := by rw [length_take]; omega
      have hl2 : 0 < ((z.drop d).take (d + 1)).length := by rw [length_take, length_drop]; omega
      rw [getElem?_eq_getElem hl1, getElem?_eq_getElem hl2, Option.some.injEq,
        getElem_take, getElem_take, getElem_drop,
        getElem_idx_eq (l := z) (a := d + 0) (b := d) (by omega) (by omega) rfl] at hcongr
      have hp0 : (z.take d)[0]'(by omega) = a := by simp [hp_eq]
      rw [getElem_take] at hp0
      exact hcongr.symm.trans hp0
    have htake : z.take (d + (d + 1)) = z.take d ++ z.take d ++ [a] := by
      rw [take_add, ← heq, take_succ_eq_append_getElem (by omega), ha, append_assoc]
    exact htake ▸ take_prefix (d + (d + 1)) z

/-- Indexed offset characterization of `List.IsOverlapFree`: `w` is overlap-free if and only if for
every starting index `i` and positive period `d > 0` with `i + 2 * d < w.length`, the slices of
length `d + 1` starting at `i` and `i + d` differ at some offset `j ≤ d`. -/
theorem isOverlapFree_iff_forall_offset {w : List α} :
    IsOverlapFree w ↔
      ∀ i d : ℕ, 0 < d → (h : i + 2 * d < w.length) →
        ¬ ∀ j : ℕ, (hj : j ≤ d) → w[i + j]'(by omega) = w[i + d + j]'(by omega) := by
  rw [isOverlapFree_iff_forall_finset]
  constructor
  · intro hw i d hd hlt hall
    refine hw i (Finset.mem_range.mpr (by omega)) d (Finset.mem_Ico.mpr ⟨hd, by omega⟩) hlt ?_
    refine ext_getElem (by simp [length_take, length_drop]; omega) fun j hj1 _ ↦ ?_
    have hj : j ≤ d := by rw [length_take, length_drop] at hj1; omega
    rw [getElem_take, getElem_drop, getElem_take, getElem_drop]; exact hall j hj
  · intro h i _ d hd hlt heq
    rw [Finset.mem_Ico] at hd
    refine h i d hd.1 hlt fun j hj ↦ ?_
    have hget := congrArg (fun l ↦ l[j]?) heq
    have hlen1 : j < ((w.drop i).take (d + 1)).length := by rw [length_take, length_drop]; omega
    have hlen2 : j < ((w.drop (i + d)).take (d + 1)).length := by
      rw [length_take, length_drop]; omega
    rwa [getElem?_eq_getElem hlen1, getElem?_eq_getElem hlen2, Option.some.injEq,
      getElem_take, getElem_drop, getElem_take, getElem_drop] at hget

/-- Decidability of `List.IsOverlapFree w` when `α` has decidable equality. -/
instance instDecidableIsOverlapFree [DecidableEq α] (w : List α) :
    Decidable (IsOverlapFree w) :=
  decidable_of_iff _ isOverlapFree_iff_forall_finset.symm

/-- Every word of length at most `2` is overlap-free. -/
lemma isOverlapFree_of_length_le_two {w : List α} (hw : w.length ≤ 2) : IsOverlapFree w := by
  rw [isOverlapFree_iff_forall_offset]; intro i d hd hlt; omega

/-- The empty word is overlap-free. -/
lemma isOverlapFree_nil : IsOverlapFree ([] : List α) :=
  isOverlapFree_of_length_le_two (by simp)

/-- Every single-letter word `[a]` is overlap-free. -/
lemma isOverlapFree_singleton (a : α) : IsOverlapFree [a] :=
  isOverlapFree_of_length_le_two (by simp)

/-- Every two-letter word `[a, b]` is overlap-free. -/
lemma isOverlapFree_pair (a b : α) : IsOverlapFree [a, b] :=
  isOverlapFree_of_length_le_two (by simp)

/-- Three consecutive copies `[a, a, a]` of any letter `a` are never overlap-free. -/
lemma not_isOverlapFree_triple_self (a : α) : ¬ IsOverlapFree [a, a, a] :=
  fun h ↦ h [a] [] (cons_ne_nil a []) infix_rfl

/-- Any factor (infix) of an overlap-free word is overlap-free. -/
lemma IsOverlapFree.of_infix {u w : List α} (h : u <:+: w) (hw : IsOverlapFree w) :
    IsOverlapFree u := fun x y hx hxy ↦ hw x y hx (hxy.trans h)

/-- Any prefix of an overlap-free word is overlap-free. -/
lemma IsOverlapFree.of_prefix {u w : List α} (h : u <+: w) (hw : IsOverlapFree w) :
    IsOverlapFree u := hw.of_infix h.isInfix

/-- Any suffix of an overlap-free word is overlap-free. -/
lemma IsOverlapFree.of_suffix {u w : List α} (h : u <:+ w) (hw : IsOverlapFree w) :
    IsOverlapFree u := hw.of_infix h.isInfix

/-- The tail of an overlap-free word is overlap-free. -/
lemma IsOverlapFree.tail {w : List α} (hw : IsOverlapFree w) : IsOverlapFree w.tail :=
  hw.of_suffix (tail_suffix w)

/-- Dropping the last letter of an overlap-free word preserves overlap-freeness. -/
lemma IsOverlapFree.dropLast {w : List α} (hw : IsOverlapFree w) : IsOverlapFree w.dropLast :=
  hw.of_prefix (dropLast_prefix w)

/-- Taking any prefix `w.take n` of an overlap-free word preserves overlap-freeness. -/
lemma IsOverlapFree.take {w : List α} (n : ℕ) (hw : IsOverlapFree w) :
    IsOverlapFree (w.take n) := hw.of_prefix (take_prefix n w)

/-- Dropping any prefix `w.drop n` of an overlap-free word preserves overlap-freeness. -/
lemma IsOverlapFree.drop {w : List α} (n : ℕ) (hw : IsOverlapFree w) :
    IsOverlapFree (w.drop n) := hw.of_suffix (drop_suffix n w)

/-- Reversing an overlap-free word preserves overlap-freeness. -/
lemma IsOverlapFree.reverse {w : List α} (hw : IsOverlapFree w) : IsOverlapFree w.reverse := by
  intro u v hu ⟨l, r, hlr⟩
  have hrev := congrArg List.reverse hlr
  simp only [reverse_reverse, reverse_append, append_assoc] at hrev
  exact hw u.reverse v.reverse (reverse_ne_nil_iff.mpr hu)
    ⟨r.reverse, l.reverse, by simpa only [append_assoc] using hrev⟩

/-- A word `w.reverse` is overlap-free if and only if `w` is overlap-free. -/
@[grind =] theorem isOverlapFree_reverse_iff {w : List α} :
    IsOverlapFree w.reverse ↔ IsOverlapFree w :=
  ⟨fun h ↦ by simpa only [reverse_reverse] using h.reverse, IsOverlapFree.reverse⟩

/-- An injective letterwise map `f : α → β` preserves and reflects `List.IsOverlapFree`. -/
theorem isOverlapFree_map_iff_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) {w : List α} :
    IsOverlapFree (w.map f) ↔ IsOverlapFree w := by
  simp only [isOverlapFree_iff_forall_offset, length_map, getElem_map, hf.eq_iff]

/-- Mapping an overlap-free word along an injective function produces an overlap-free word. -/
lemma IsOverlapFree.map_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) {w : List α} (hw : IsOverlapFree w) :
    IsOverlapFree (w.map f) := (isOverlapFree_map_iff_of_injective hf).mpr hw

/-- Bitwise complementation preserves and reflects overlap-freeness on `List Bool`. -/
@[grind =] theorem isOverlapFree_bitCompl_iff {w : List Bool} :
    IsOverlapFree (bitCompl w) ↔ IsOverlapFree w := by
  rw [bitCompl_def]
  exact isOverlapFree_map_iff_of_injective (Function.Involutive.injective Bool.not_not)

/-- Positive witness for `List.IsOverlap`: `[false, true, false, true, false]` is an overlap. -/
lemma isOverlap_alt_five : IsOverlap [false, true, false, true, false] :=
  ⟨[false], [true], cons_ne_nil _ _, rfl⟩

/-- Negative witness for `List.IsOverlap`: `[false, false, true, false, false, true]` is not an
overlap. -/
lemma not_isOverlap_six_witness : ¬ IsOverlap [false, false, true, false, false, true] :=
  fun h ↦ h.not_isOverlapFree (by decide)

/-- Concrete non-vacuity witness: `[false, false, true, false, false, true]` is overlap-free. -/
lemma isOverlapFree_six_witness : IsOverlapFree [false, false, true, false, false, true] := by
  decide

/-- Concrete non-tautology witness: `[false, true, false, true, false]` is not overlap-free. -/
lemma not_isOverlapFree_alt_five : ¬ IsOverlapFree [false, true, false, true, false] := by decide

/-- Every finite factor of the infinite Thue–Morse sequence `TauCeti.thueMorse` is overlap-free. -/
theorem isOverlapFree_of_isFactorOfInf_thueMorse {w : List Bool}
    (hw : IsFactorOfInf w TauCeti.thueMorse) : IsOverlapFree w :=
  fun u v hu hinf ↦
    PaperLib.ThueMorse.not_isFactorOfInf_overlap_thueMorse (a := u) (b := v) hu
      (hw.of_infix hinf)

/-- Every contiguous slice `infSlice TauCeti.thueMorse i n` is overlap-free. -/
theorem isOverlapFree_infSlice_thueMorse (i n : ℕ) :
    IsOverlapFree (infSlice TauCeti.thueMorse i n) :=
  isOverlapFree_of_isFactorOfInf_thueMorse (isFactorOfInf_infSlice TauCeti.thueMorse i n)

/-- Every finite prefix `infPrefix TauCeti.thueMorse n` is overlap-free. -/
theorem isOverlapFree_infPrefix_thueMorse (n : ℕ) :
    IsOverlapFree (infPrefix TauCeti.thueMorse n) :=
  isOverlapFree_of_isFactorOfInf_thueMorse (isFactorOfInf_infPrefix TauCeti.thueMorse n)

end OverlapBasic

/-! ### Longest common prefixes, longest common suffixes, and suffix-cancelled concatenation -/

section LongestCommonSuffix

variable {α : Type*}

/-- The longest common prefix of two finite words over an alphabet with decidable equality. -/
@[expose] def longestCommonPrefix [DecidableEq α] : List α → List α → List α
  | a :: xs, b :: ys => if a = b then a :: longestCommonPrefix xs ys else []
  | _, _ => []

lemma longestCommonPrefix_def [DecidableEq α] (xs ys : List α) :
    longestCommonPrefix xs ys = match xs, ys with
      | a :: xs', b :: ys' => if a = b then a :: longestCommonPrefix xs' ys' else []
      | _, _ => [] := by cases xs <;> cases ys <;> rfl

@[simp, grind =] lemma longestCommonPrefix_nil_left [DecidableEq α] (ys : List α) :
    longestCommonPrefix [] ys = [] := rfl

@[simp, grind =] lemma longestCommonPrefix_nil_right [DecidableEq α] (xs : List α) :
    longestCommonPrefix xs [] = [] := by cases xs <;> rfl

@[simp, grind =] lemma longestCommonPrefix_cons_cons [DecidableEq α] (a b : α) (xs ys : List α) :
    longestCommonPrefix (a :: xs) (b :: ys) =
      if a = b then a :: longestCommonPrefix xs ys else [] := rfl

/-- Symmetry of `List.longestCommonPrefix`. -/
lemma longestCommonPrefix_symm [DecidableEq α] (xs ys : List α) :
    longestCommonPrefix xs ys = longestCommonPrefix ys xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [longestCommonPrefix_cons_cons, ih ys]
      by_cases hab : a = b
      · subst hab; rfl
      · simp [hab, Ne.symm hab]

/-- `longestCommonPrefix xs ys` is a prefix of `xs`. -/
lemma longestCommonPrefix_isPrefix_left [DecidableEq α] (xs ys : List α) :
    longestCommonPrefix xs ys <+: xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [longestCommonPrefix_cons_cons]
      split_ifs with h
      · exact cons_prefix_cons.mpr ⟨rfl, ih ys⟩
      · exact nil_prefix

/-- `longestCommonPrefix xs ys` is a prefix of `ys`. -/
lemma longestCommonPrefix_isPrefix_right [DecidableEq α] (xs ys : List α) :
    longestCommonPrefix xs ys <+: ys :=
  longestCommonPrefix_symm xs ys ▸ longestCommonPrefix_isPrefix_left ys xs

/-- Any common prefix of `xs` and `ys` is a prefix of `longestCommonPrefix xs ys`. -/
lemma isPrefix_longestCommonPrefix_of_isPrefix [DecidableEq α] {p xs ys : List α}
    (hpx : p <+: xs) (hpy : p <+: ys) : p <+: longestCommonPrefix xs ys := by
  induction p generalizing xs ys with
  | nil => exact nil_prefix
  | cons c p ih =>
    rcases xs with _ | ⟨a, xs⟩
    · rcases hpx with ⟨_, h⟩; cases h
    rcases ys with _ | ⟨b, ys⟩
    · rcases hpy with ⟨_, h⟩; cases h
    obtain ⟨rfl, hpx'⟩ := cons_prefix_cons.mp hpx
    obtain ⟨rfl, hpy'⟩ := cons_prefix_cons.mp hpy
    simp only [longestCommonPrefix_cons_cons, ↓reduceIte, cons_prefix_cons, true_and]
    exact ih hpx' hpy'

/-- Length compatibility between `List.longestCommonPrefix` and `List.commonPrefixLength`. -/
lemma length_longestCommonPrefix_eq_commonPrefixLength [DecidableEq α] (xs ys : List α) :
    (longestCommonPrefix xs ys).length = commonPrefixLength xs ys := by
  induction xs generalizing ys with
  | nil => simp [commonPrefixLength_nil_left]
  | cons a xs ih =>
    cases ys with
    | nil => simp [commonPrefixLength_nil_right]
    | cons b ys =>
      simp only [longestCommonPrefix_cons_cons, commonPrefixLength_cons_cons]
      split_ifs <;> simp [ih]

/-- The longest common suffix of two finite words `x` and `w`, defined via mirror reversal of
`List.longestCommonPrefix`. -/
@[expose] def longestCommonSuffix [DecidableEq α] (x w : List α) : List α :=
  (longestCommonPrefix x.reverse w.reverse).reverse

lemma longestCommonSuffix_def [DecidableEq α] (x w : List α) :
    longestCommonSuffix x w = (longestCommonPrefix x.reverse w.reverse).reverse := rfl

@[simp, grind =] lemma longestCommonSuffix_nil_left [DecidableEq α] (w : List α) :
    longestCommonSuffix [] w = [] := by simp [longestCommonSuffix]

@[simp, grind =] lemma longestCommonSuffix_nil_right [DecidableEq α] (x : List α) :
    longestCommonSuffix x [] = [] := by simp [longestCommonSuffix]

/-- Symmetry of `List.longestCommonSuffix`. -/
lemma longestCommonSuffix_symm [DecidableEq α] (x w : List α) :
    longestCommonSuffix x w = longestCommonSuffix w x := by
  simp only [longestCommonSuffix, longestCommonPrefix_symm x.reverse w.reverse]

/-- `longestCommonSuffix x w` is a suffix of `x`. -/
lemma longestCommonSuffix_isSuffix_left [DecidableEq α] (x w : List α) :
    longestCommonSuffix x w <:+ x := by
  rw [← reverse_prefix, longestCommonSuffix, reverse_reverse]
  exact longestCommonPrefix_isPrefix_left x.reverse w.reverse

/-- `longestCommonSuffix x w` is a suffix of `w`. -/
lemma longestCommonSuffix_isSuffix_right [DecidableEq α] (x w : List α) :
    longestCommonSuffix x w <:+ w :=
  longestCommonSuffix_symm x w ▸ longestCommonSuffix_isSuffix_left w x

/-- Any common suffix `t` of `x` and `w` is a suffix of `longestCommonSuffix x w`. -/
lemma isSuffix_longestCommonSuffix_of_isSuffix [DecidableEq α] {t x w : List α}
    (htx : t <:+ x) (htw : t <:+ w) : t <:+ longestCommonSuffix x w := by
  rw [← reverse_prefix, longestCommonSuffix, reverse_reverse]
  exact isPrefix_longestCommonPrefix_of_isPrefix
    (reverse_prefix.mpr htx) (reverse_prefix.mpr htw)

/-- Every common suffix `t` of `x` and `w` has length at most `(longestCommonSuffix x w).length`. -/
lemma length_le_length_longestCommonSuffix_of_isSuffix [DecidableEq α] {t x w : List α}
    (htx : t <:+ x) (htw : t <:+ w) : t.length ≤ (longestCommonSuffix x w).length :=
  (isSuffix_longestCommonSuffix_of_isSuffix htx htw).length_le

/-- Prefix truncation `w s⁻¹` obtained by deleting the last `s.length` letters of `w`. -/
@[expose] def stripSuffix (w s : List α) : List α := w.take (w.length - s.length)

lemma stripSuffix_def (w s : List α) : stripSuffix w s = w.take (w.length - s.length) := rfl

@[simp, grind =] lemma stripSuffix_nil (w : List α) : stripSuffix w [] = w := by simp [stripSuffix]

@[simp, grind =] lemma stripSuffix_append_self (u s : List α) : stripSuffix (u ++ s) s = u := by
  simp [stripSuffix]

/-- When `s` is a suffix of `w`, appending `s` to `stripSuffix w s` recovers `w`. -/
lemma stripSuffix_append_of_isSuffix {s w : List α} (h : s <:+ w) : stripSuffix w s ++ s = w := by
  rcases h with ⟨u, rfl⟩; rw [stripSuffix_append_self]

/-- `stripSuffix w s` is always a prefix of `w`. -/
lemma stripSuffix_isPrefix (w s : List α) : stripSuffix w s <+: w := take_prefix _ _

/-- When `s` is a suffix of `w`, the length of `stripSuffix w s` is `w.length - s.length`. -/
lemma length_stripSuffix {s w : List α} (h : s <:+ w) :
    (stripSuffix w s).length = w.length - s.length := by
  have hlen := congrArg length (stripSuffix_append_of_isSuffix h)
  rw [length_append] at hlen; omega

private lemma prefix_of_append_prefix_append {l u v : List α} (h : l ++ u <+: l ++ v) :
    u <+: v := by
  rcases h with ⟨r, hr⟩; exact ⟨r, append_cancel_left (by simpa only [append_assoc] using hr)⟩

private lemma prefix_of_prefix_append_of_length_le {l₁ l₂ l₃ : List α}
    (h : l₁ <+: l₂ ++ l₃) (hlen : l₁.length ≤ l₂.length) : l₁ <+: l₂ := by
  rcases h with ⟨r, hr⟩
  have htake := congrArg (take l₁.length) hr
  rw [take_left, take_append_of_le_length hlen] at htake
  exact htake ▸ take_prefix l₁.length l₂

private lemma prefix_of_prefix_of_length_le {l₁ l₂ w : List α}
    (h₁ : l₁ <+: w) (h₂ : l₂ <+: w) (hlen : l₁.length ≤ l₂.length) : l₁ <+: l₂ := by
  rcases h₂ with ⟨r, rfl⟩; exact prefix_of_prefix_append_of_length_le h₁ hlen

private lemma suffix_of_append_eq_of_length_le {a₁ b₁ a₂ b₂ : List α}
    (heq : a₁ ++ b₁ = a₂ ++ b₂) (hlen : b₁.length ≤ b₂.length) : b₁ <:+ b₂ := by
  rw [← reverse_prefix]
  have hrev := congrArg List.reverse heq; simp only [reverse_append] at hrev
  exact prefix_of_prefix_of_length_le ⟨a₁.reverse, hrev⟩ ⟨a₂.reverse, rfl⟩ (by simpa using hlen)

private lemma not_isOverlapFree_of_append_eq {l m r : List α}
    (hl : l ≠ []) (hm : m ≠ []) (heq : l ++ m = m ++ r) :
    ¬ IsOverlapFree (l ++ m ++ r) := by
  rw [isOverlapFree_iff_forall_offset]; push Not
  have hl_pos : 0 < l.length := length_pos_of_ne_nil hl
  have hm_pos : 0 < m.length := length_pos_of_ne_nil hm
  have hr_len : r.length = l.length := by
    have := congrArg length heq; simp only [length_append] at this; omega
  refine ⟨0, l.length, hl_pos, by simp only [length_append]; omega, fun j hj ↦ ?_⟩
  simp only [Nat.zero_add]
  have hL : (l ++ m ++ r)[j]'(by simp only [length_append]; omega) =
      (l ++ m)[j]'(by simp only [length_append]; omega) :=
    getElem_append_left (by simp only [length_append]; omega)
  have hR : (l ++ m ++ r)[l.length + j]'(by simp only [length_append]; omega) =
      (l ++ m)[j]'(by simp only [length_append]; omega) := by
    simp only [append_assoc l m r, ← heq]
    rw [getElem_append_right (Nat.le_add_right l.length j)]
    simp only [Nat.add_sub_cancel_left]
  exact hL.trans hR.symm

private lemma stripSuffix_contra_u_lt_v {w x₁ u y v t₀ : List α} {a : α}
    (h2 : IsOverlapFree (w ++ w)) (hx₁w : IsOverlapFree (x₁ ++ w)) (hu_ne : u ≠ [])
    (hw_uy : u ++ y = w) (hy_v : y ++ v = x₁ ++ u) (hw_vt : (v ++ [a]) ++ t₀ = w)
    (huv_lt : u.length < v.length) : False := by
  have hu_pref_v : u <+: v :=
    prefix_of_prefix_of_length_le ⟨y, hw_uy⟩ ((prefix_append v [a]).trans ⟨t₀, hw_vt⟩) huv_lt.le
  have hu_suff_v : u <:+ v := suffix_of_append_eq_of_length_le hy_v.symm huv_lt.le
  by_cases hv_lt_2u : v.length < 2 * u.length
  · rcases hu_pref_v with ⟨r, hv_ur⟩
    rcases hu_suff_v with ⟨l, hv_lu⟩
    have hl_len : l.length = v.length - u.length := by
      have := congrArg length hv_lu; simp only [length_append] at this; omega
    have hl_ne : l ≠ [] := ne_nil_of_length_pos (by omega)
    rcases prefix_of_prefix_of_length_le ⟨u, hv_lu⟩ ⟨r, hv_ur⟩ (by omega) with ⟨m, rfl⟩
    have hm_ne : m ≠ [] := by
      have : l.length < (l ++ m).length := by omega
      simp only [length_append] at this; exact ne_nil_of_length_pos (by omega)
    have hcomm : l ++ m = m ++ r :=
      append_cancel_left (by simpa only [append_assoc] using hv_lu.trans hv_ur.symm)
    have hv_pref_ww : l ++ m ++ r <+: w ++ w := by
      rw [hv_ur]; exact ((prefix_append v [a]).trans ⟨t₀, hw_vt⟩).trans (prefix_append w w)
    exact not_isOverlapFree_of_append_eq hl_ne hm_ne hcomm (h2.of_prefix hv_pref_ww)
  · rcases hu_pref_v with ⟨v₁, hv_uv₁⟩
    rcases hu_suff_v with ⟨l, hv_lu⟩
    have hu_le_v₁ : u.length ≤ v₁.length := by
      have := congrArg length hv_uv₁; simp only [length_append] at this; omega
    rcases suffix_of_append_eq_of_length_le (hv_lu.trans hv_uv₁.symm) hu_le_v₁ with ⟨z, rfl⟩
    have hy_eq : y = z ++ u ++ (a :: t₀) := append_cancel_left (as := u) <| by
      calc u ++ y = w := hw_uy
        _ = (u ++ (z ++ u) ++ [a]) ++ t₀ := by rw [← hw_vt, ← hv_uv₁]
        _ = u ++ (z ++ u ++ (a :: t₀)) := by simp only [singleton_append, append_assoc]
    have hx₁_eq : x₁ = z ++ u ++ (a :: t₀) ++ u ++ z := by
      refine append_cancel_right (bs := u) ?_
      calc x₁ ++ u = y ++ (u ++ (z ++ u)) := by rw [← hy_v, ← hv_uv₁]
        _ = (z ++ u ++ (a :: t₀) ++ u ++ z) ++ u := by simp only [hy_eq, append_assoc]
    refine hx₁w u z hu_ne ⟨z ++ u ++ (a :: t₀), a :: t₀, ?_⟩
    calc (z ++ u ++ (a :: t₀)) ++ (u ++ z ++ u ++ z ++ u) ++ (a :: t₀)
        = (z ++ u ++ (a :: t₀) ++ u ++ z) ++ ((u ++ (z ++ u) ++ [a]) ++ t₀) := by
          simp only [singleton_append, append_assoc]
      _ = x₁ ++ w := by rw [← hx₁_eq, hv_uv₁, hw_vt]

private lemma stripSuffix_overlap_contra_gt [DecidableEq α] {x w x₁ p : List α} {a : α}
    (h2 : IsOverlapFree (w ++ w)) (hx₁_suff : x₁ <:+ x) (hx₁_pos : 1 ≤ x₁.length)
    (ha_x₁ : [a] <+: x₁) (hx₁w : IsOverlapFree (x₁ ++ w))
    (hp_pref : p ++ p ++ [a] <+: x₁ ++ w ++ stripSuffix w (longestCommonSuffix x w))
    (h2p : x₁.length + w.length ≤ 2 * p.length) (hlt : x₁.length < p.length) : False := by
  have hs_w : longestCommonSuffix x w <:+ w := longestCommonSuffix_isSuffix_right x w
  have hw'_pref : stripSuffix w (longestCommonSuffix x w) <+: w := stripSuffix_isPrefix w _
  have hw'_len : (stripSuffix w (longestCommonSuffix x w)).length =
      w.length - (longestCommonSuffix x w).length := length_stripSuffix hs_w
  have hw'_le : (stripSuffix w (longestCommonSuffix x w)).length ≤ w.length := hw'_pref.length_le
  have hx₁_pref_p : x₁ <+: p := prefix_of_prefix_of_length_le
    ⟨w ++ stripSuffix w (longestCommonSuffix x w), (append_assoc x₁ w _).symm⟩
    ((prefix_append p (p ++ [a])).trans (by simpa only [append_assoc] using hp_pref)) hlt.le
  rcases hx₁_pref_p with ⟨u, rfl⟩
  have hu_pos : 0 < u.length := by simp only [length_append] at hlt; omega
  have hu_ne : u ≠ [] := ne_nil_of_length_pos hu_pos
  have hp_len_le : 2 * (x₁.length + u.length) + 1 ≤
      x₁.length + w.length + (stripSuffix w (longestCommonSuffix x w)).length := by
    have := hp_pref.length_le; simp only [length_append, length_singleton] at this; omega
  have hu_lt_w : u.length < w.length := by omega
  have hu_pref_w : u <+: w := prefix_of_prefix_append_of_length_le
    (prefix_of_append_prefix_append ((prefix_append (x₁ ++ u) (x₁ ++ u ++ [a])).trans
      (by simpa only [append_assoc] using hp_pref))) hu_lt_w.le
  rcases hu_pref_w with ⟨y, hw_uy⟩
  have hx₁ua_pref : x₁ ++ u ++ [a] <+: y ++ stripSuffix w (longestCommonSuffix x w) :=
    prefix_of_append_prefix_append (l := x₁ ++ u)
      (by simpa only [← hw_uy, append_assoc] using hp_pref)
  have hy_le : y.length ≤ (x₁ ++ u).length := by
    have : w.length = u.length + y.length := by rw [← hw_uy, length_append]
    simp only [length_append] at h2p ⊢; omega
  rcases prefix_of_prefix_of_length_le (prefix_append y _)
    ((prefix_append (x₁ ++ u) [a]).trans hx₁ua_pref) hy_le with ⟨v, hy_v⟩
  have hva_pref_w' : v ++ [a] <+: stripSuffix w (longestCommonSuffix x w) :=
    prefix_of_append_prefix_append (l := y)
      (by rwa [show y ++ (v ++ [a]) = x₁ ++ u ++ [a] by rw [← hy_v, append_assoc]])
  rcases hva_pref_w'.trans hw'_pref with ⟨t₀, hw_vt⟩
  rcases v with _ | ⟨v_hd, v_tl⟩
  · simp only [append_nil] at hy_v
    simp only [nil_append, singleton_append] at hw_vt
    rcases ha_x₁ with ⟨x₁', rfl⟩
    rcases exists_cons_of_ne_nil hu_ne with ⟨c, u', rfl⟩
    have hc_eq : a = c := (Option.some.inj <| by
      simpa only [cons_append, head?_cons] using congrArg head? (hw_uy.trans hw_vt.symm)).symm
    cases hc_eq
    have hover_sub : ([a] ++ u' ++ [a] ++ u' ++ [a]) <+: (a :: u') ++ (a :: u') ++ ([a] ++ x₁') :=
      ⟨x₁', by simp only [cons_append, nil_append, append_assoc]⟩
    have hsub_inf : (a :: u') ++ (a :: u') ++ ([a] ++ x₁') <:+: w ++ w :=
      ⟨(a :: u') ++ ([a] ++ x₁'), a :: u', by
        rw [← hw_uy, hy_v]; simp only [cons_append, nil_append, append_assoc]⟩
    exact h2 [a] u' (cons_ne_nil a []) (hover_sub.isInfix.trans hsub_inf)
  · set v := v_hd :: v_tl
    have hv_ne : v ≠ [] := cons_ne_nil v_hd v_tl
    by_cases hvu_lt : v.length < u.length
    · rcases suffix_of_append_eq_of_length_le hy_v hvu_lt.le with ⟨u₁, hu₁v⟩
      have hu₁_ne : u₁ ≠ [] := by
        have := congrArg length hu₁v; simp only [length_append] at this
        exact ne_nil_of_length_pos (by omega)
      have hu₁_suff_y : u₁ <:+ y := ⟨x₁, (append_cancel_right <| by
        simpa only [← hu₁v, append_assoc] using hy_v).symm⟩
      rcases hu₁_suff_y with ⟨y₀, rfl⟩
      rcases prefix_of_prefix_of_length_le ((prefix_append v [a]).trans ⟨t₀, hw_vt⟩)
        ⟨y₀ ++ u₁, hw_uy⟩ hvu_lt.le with ⟨u₂, hu_vu₂⟩
      have hinf_ww : u₁ ++ v ++ u₂ <:+: w ++ w := ⟨u ++ y₀, y₀ ++ u₁, by
        conv_rhs => rw [← hw_uy]
        conv_lhs => rw [show (u ++ y₀) ++ (u₁ ++ v ++ u₂) ++ (y₀ ++ u₁) =
          (u ++ (y₀ ++ u₁)) ++ ((v ++ u₂) ++ (y₀ ++ u₁)) by simp only [append_assoc]]
        rw [← hu_vu₂]⟩
      exact not_isOverlapFree_of_append_eq hu₁_ne hv_ne (hu₁v.trans hu_vu₂.symm)
        (h2.of_infix hinf_ww)
    · rcases le_iff_eq_or_lt.mp (Nat.le_of_not_lt hvu_lt) with huv_eq | huv_lt
      · have hvu : u = v := (prefix_of_prefix_of_length_le
          ⟨y, hw_uy⟩ ((prefix_append v [a]).trans ⟨t₀, hw_vt⟩) huv_eq.le).eq_of_length huv_eq
        subst hvu
        have hy_eq_x₁ : y = x₁ := append_cancel_right hy_v
        subst hy_eq_x₁
        have hx₁_le_s : y.length ≤ (longestCommonSuffix x w).length :=
          length_le_length_longestCommonSuffix_of_isSuffix hx₁_suff ⟨v, hw_uy⟩
        have hw_len : w.length = v.length + y.length := by rw [← hw_uy, length_append]
        have hva_le_w' : v.length + 1 ≤ (stripSuffix w (longestCommonSuffix x w)).length := by
          simpa only [length_append, length_singleton] using hva_pref_w'.length_le
        omega
      · exact stripSuffix_contra_u_lt_v h2 hx₁w hu_ne hw_uy hy_v hw_vt huv_lt

/-- **Suffix-cancelled overlap-free concatenation theorem**: for any words `x, w : List α` over an
alphabet with decidable equality such that `x.length ≤ w.length`, `IsOverlapFree (x ++ w)`, and
`IsOverlapFree (w ++ w)`, the suffix-cancelled concatenation
`x ++ w ++ stripSuffix w (longestCommonSuffix x w)` is also overlap-free. -/
theorem isOverlapFree_append_stripSuffix_longestCommonSuffix [DecidableEq α] {x w : List α}
    (hxw : x.length ≤ w.length) (h1 : IsOverlapFree (x ++ w)) (h2 : IsOverlapFree (w ++ w)) :
    IsOverlapFree (x ++ w ++ stripSuffix w (longestCommonSuffix x w)) := by
  have hs_w : longestCommonSuffix x w <:+ w := longestCommonSuffix_isSuffix_right x w
  have hw'_len : (stripSuffix w (longestCommonSuffix x w)).length =
      w.length - (longestCommonSuffix x w).length := length_stripSuffix hs_w
  have hww'_free : IsOverlapFree (w ++ stripSuffix w (longestCommonSuffix x w)) :=
    h2.of_prefix
      ⟨longestCommonSuffix x w, by rw [append_assoc, stripSuffix_append_of_isSuffix hs_w]⟩
  by_contra hnot
  obtain ⟨i, a, q, hp_drop⟩ := not_isOverlapFree_iff_exists_prefix_drop.mp hnot
  by_cases hxi : x.length ≤ i
  · rw [append_assoc x w _, drop_append, drop_eq_nil_of_le hxi, nil_append] at hp_drop
    exact hww'_free [a] q (cons_ne_nil a []) (infix_iff_exists_prefix_drop.mpr
      ⟨i - x.length, by simpa only [cons_append, nil_append, append_assoc] using hp_drop⟩)
  · push Not at hxi
    have hx₁_suff : x.drop i <:+ x := drop_suffix i x
    have hx₁_len : (x.drop i).length = x.length - i := length_drop
    have hx₁_pos : 1 ≤ (x.drop i).length := by omega
    rw [append_assoc x w _, drop_append, Nat.sub_eq_zero_of_le hxi.le, drop_zero,
      ← append_assoc (x.drop i) w _] at hp_drop
    have hx₁w : IsOverlapFree (x.drop i ++ w) := by
      have hdrop_xw : (x ++ w).drop i = x.drop i ++ w := by
        rw [drop_append, Nat.sub_eq_zero_of_le hxi.le, drop_zero]
      exact hdrop_xw ▸ h1.drop i
    have ha_x₁ : [a] <+: x.drop i := prefix_of_prefix_append_of_length_le
      ((show [a] <+: (a :: q) ++ (a :: q) ++ [a] from
        ⟨q ++ (a :: q) ++ [a], by simp [append_assoc]⟩).trans
        (by simpa only [append_assoc] using hp_drop)) (by simpa using hx₁_pos)
    have hnot_pref_x₁w : ¬ ((a :: q) ++ (a :: q) ++ [a]) <+: x.drop i ++ w := fun hp_x₁w ↦
      hx₁w [a] q (cons_ne_nil a [])
        (show ([a] ++ q ++ [a] ++ q ++ [a]) <+: x.drop i ++ w by
          simpa only [cons_append, nil_append, append_assoc] using hp_x₁w).isInfix
    have h2p : (x.drop i).length + w.length ≤ 2 * (a :: q).length := by
      by_contra hlt_2p; simp only [length_cons] at hlt_2p
      refine hnot_pref_x₁w (prefix_of_prefix_append_of_length_le hp_drop ?_)
      simp only [length_append, length_cons, length_nil]; omega
    rcases eq_or_lt_of_le (show (x.drop i).length ≤ (a :: q).length by omega) with hlen_eq | hlen_lt
    · have hw_eq_p_len : (a :: q).length = w.length := by omega
      have hp_eq_x₁ : a :: q = x.drop i :=
        (prefix_of_prefix_append_of_length_le
          ((prefix_append (a :: q) ((a :: q) ++ [a])).trans
            (by simpa only [append_assoc] using hp_drop))
          hlen_eq.symm.le).eq_of_length hlen_eq.symm
      have hp_pref_ww' : (a :: q) ++ [a] <+: w ++ stripSuffix w (longestCommonSuffix x w) := by
        refine prefix_of_append_prefix_append (l := x.drop i) ?_
        have h1 : (a :: q) ++ ((a :: q) ++ [a]) <+:
            x.drop i ++ (w ++ stripSuffix w (longestCommonSuffix x w)) := by
          simpa only [append_assoc] using hp_drop
        conv at h1 => lhs; arg 1; rw [hp_eq_x₁]
        exact h1
      have hp_eq_w : a :: q = w :=
        (prefix_of_prefix_append_of_length_le
          ((prefix_append (a :: q) [a]).trans hp_pref_ww') hw_eq_p_len.le).eq_of_length hw_eq_p_len
      have hw_suff_x : w <:+ x := by rwa [← hp_eq_w, hp_eq_x₁]
      have hw_le_s : w.length ≤ (longestCommonSuffix x w).length :=
        length_le_length_longestCommonSuffix_of_isSuffix hw_suff_x suffix_rfl
      have hp_len := hp_drop.length_le
      simp only [length_append, length_cons, length_nil] at hp_len hw_eq_p_len; omega
    · exact stripSuffix_overlap_contra_gt h2 hx₁_suff hx₁_pos ha_x₁ hx₁w hp_drop h2p hlen_lt

/-- When `x` and `w` share no nonempty suffix (`longestCommonSuffix x w = []`),
`x.length ≤ w.length`, `IsOverlapFree (x ++ w)`, and `IsOverlapFree (w ++ w)` imply
`IsOverlapFree (x ++ w ++ w)`. -/
theorem isOverlapFree_append_self_of_longestCommonSuffix_eq_nil [DecidableEq α] {x w : List α}
    (hxw : x.length ≤ w.length) (hs : longestCommonSuffix x w = [])
    (h1 : IsOverlapFree (x ++ w)) (h2 : IsOverlapFree (w ++ w)) :
    IsOverlapFree (x ++ w ++ w) := by
  have h := isOverlapFree_append_stripSuffix_longestCommonSuffix hxw h1 h2
  rwa [hs, stripSuffix_nil] at h

/-- Sharpness of the hypothesis `x.length ≤ w.length` in
`isOverlapFree_append_stripSuffix_longestCommonSuffix`: there exist binary words `x, w` with
`w.length < x.length`, `IsOverlapFree (x ++ w)`, and `IsOverlapFree (w ++ w)` for which
`x ++ w ++ stripSuffix w (longestCommonSuffix x w)` is not overlap-free. -/
theorem exists_not_isOverlapFree_append_stripSuffix_of_gt :
    ∃ x w : List Bool,
      w.length < x.length ∧ IsOverlapFree (x ++ w) ∧ IsOverlapFree (w ++ w) ∧
        ¬ IsOverlapFree (x ++ w ++ stripSuffix w (longestCommonSuffix x w)) :=
  ⟨[false, false, true, false], [false, true], by decide, by decide, by decide, by decide⟩

end LongestCommonSuffix

/-! ### Canonical Thue–Morse morphism and overlap-freeness -/

section ThueMorseSubst

private lemma wordBlock_thueMorseMorphism (b : Bool) :
    TauCeti.thueMorseMorphism.wordBlock b = [b, !b] := by
  rw [TauCeti.UniformMorphism.wordBlock_def, finRange_succ, finRange_succ, finRange_zero]
  simp [TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]

private lemma expandWord_thueMorseMorphism_cons (b : Bool) (w : List Bool) :
    TauCeti.thueMorseMorphism.expandWord (b :: w) =
      b :: (!b) :: TauCeti.thueMorseMorphism.expandWord w := by
  rw [TauCeti.UniformMorphism.expandWord_cons, wordBlock_thueMorseMorphism]; rfl

private lemma getElem_expandWord_thueMorseMorphism_two_mul (w : List Bool) (k : ℕ)
    (hk : 2 * k < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k] =
      w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
  have hm : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  have hidx : (⟨(2 * k) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 0 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_zero]

private lemma getElem_expandWord_thueMorseMorphism_two_mul_add_one (w : List Bool) (k : ℕ)
    (hk : 2 * k + 1 < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k + 1] =
      !(w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega)) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hidx : (⟨(2 * k + 1) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 1 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_one]

/-- Aligned pairs `(2 * k, 2 * k + 1)` in `TauCeti.thueMorseMorphism.expandWord w` carry
opposite bits. -/
lemma getElem_two_mul_ne_succ_expandWord_thueMorseMorphism (w : List Bool) (k : ℕ)
    (hk : 2 * k + 1 < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k]'(by omega) ≠
      (TauCeti.thueMorseMorphism.expandWord w)[2 * k + 1] := by
  rw [getElem_expandWord_thueMorseMorphism_two_mul,
    getElem_expandWord_thueMorseMorphism_two_mul_add_one]
  cases w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega) <;> decide

/-- `TauCeti.thueMorseMorphism.expandWord` commutes with bitwise complementation
`List.bitCompl`. -/
lemma expandWord_thueMorseMorphism_bitCompl (w : List Bool) :
    TauCeti.thueMorseMorphism.expandWord (bitCompl w) =
      bitCompl (TauCeti.thueMorseMorphism.expandWord w) := by
  induction w with
  | nil => simp [bitCompl_nil]
  | cons b w ih =>
    rw [bitCompl_cons, expandWord_thueMorseMorphism_cons, expandWord_thueMorseMorphism_cons,
      bitCompl_cons, bitCompl_cons, Bool.not_not, ih]

/-- `TauCeti.thueMorseMorphism.expandWord` is injective on `List Bool`. -/
lemma expandWord_thueMorseMorphism_injective :
    Function.Injective TauCeti.thueMorseMorphism.expandWord := by
  intro u v h
  have hlen : u.length = v.length := by
    have := congrArg length h; simp only [TauCeti.UniformMorphism.length_expandWord] at this; omega
  refine ext_getElem hlen fun k hk1 hk2 ↦ ?_
  have hk_u : 2 * k < (TauCeti.thueMorseMorphism.expandWord u).length := by
    rw [TauCeti.UniformMorphism.length_expandWord]; omega
  have hget := congrArg (fun l ↦ l[2 * k]?) h
  rwa [getElem?_eq_getElem hk_u, getElem?_eq_getElem (h ▸ hk_u), Option.some.injEq,
    getElem_expandWord_thueMorseMorphism_two_mul,
    getElem_expandWord_thueMorseMorphism_two_mul] at hget

/-- Applying `TauCeti.thueMorseMorphism.expandWord` to a contiguous slice
`infSlice TauCeti.thueMorse i k` yields `infSlice TauCeti.thueMorse (2 * i) (2 * k)`. -/
theorem expandWord_thueMorseMorphism_infSlice_thueMorse (i k : ℕ) :
    TauCeti.thueMorseMorphism.expandWord (infSlice TauCeti.thueMorse i k) =
      infSlice TauCeti.thueMorse (2 * i) (2 * k) := by
  refine ext_getElem (by simp [TauCeti.UniformMorphism.length_expandWord]) fun j hj1 hj2 ↦ ?_
  have hj : j < 2 * k := by simpa using hj2
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [getElem_idx_eq (b := 2 * r) hj1
        (by simp [TauCeti.UniformMorphism.length_expandWord]; omega) (by omega),
      getElem_expandWord_thueMorseMorphism_two_mul, getElem_infSlice, getElem_infSlice,
      show 2 * i + (r + r) = 2 * (i + r) by omega, TauCeti.thueMorse_two_mul]
  · rw [getElem_expandWord_thueMorseMorphism_two_mul_add_one, getElem_infSlice, getElem_infSlice,
      show 2 * i + (2 * r + 1) = 2 * (i + r) + 1 by omega, TauCeti.thueMorse_two_mul_add_one]

/-- Applying `TauCeti.thueMorseMorphism.expandWord` to `infPrefix TauCeti.thueMorse k` yields
`infPrefix TauCeti.thueMorse (2 * k)`. -/
theorem expandWord_thueMorseMorphism_infPrefix_thueMorse (k : ℕ) :
    TauCeti.thueMorseMorphism.expandWord (infPrefix TauCeti.thueMorse k) =
      infPrefix TauCeti.thueMorse (2 * k) := by
  simpa only [← infSlice_zero_left, Nat.mul_zero] using
    expandWord_thueMorseMorphism_infSlice_thueMorse 0 k

/-- **Thue / Berstel–Séébold morphism overlap-freeness theorem**:
`TauCeti.thueMorseMorphism.expandWord w` is overlap-free if and only if `w` is overlap-free. -/
theorem isOverlapFree_expandWord_thueMorseMorphism_iff {w : List Bool} :
    IsOverlapFree (TauCeti.thueMorseMorphism.expandWord w) ↔ IsOverlapFree w := by
  constructor
  · intro hM u v hu ⟨l, r, hlr⟩
    have hsub := congrArg TauCeti.thueMorseMorphism.expandWord hlr
    simp only [TauCeti.UniformMorphism.expandWord_append, append_assoc] at hsub
    have hu' : TauCeti.thueMorseMorphism.expandWord u ≠ [] := ne_nil_of_length_pos
      (by have := length_pos_of_ne_nil hu
          rw [TauCeti.UniformMorphism.length_expandWord]; omega)
    exact hM (TauCeti.thueMorseMorphism.expandWord u) (TauCeti.thueMorseMorphism.expandWord v) hu'
      ⟨TauCeti.thueMorseMorphism.expandWord l, TauCeti.thueMorseMorphism.expandWord r,
        by simpa only [append_assoc] using hsub⟩
  · intro hw
    rw [isOverlapFree_iff_forall_offset]
    intro s d hd hsd h
    have hM_len : (TauCeti.thueMorseMorphism.expandWord w).length = 2 * w.length :=
      TauCeti.UniformMorphism.length_expandWord _ w
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | hd_odd
    · have hm_pos : 0 < m := by omega
      rcases Nat.even_or_odd s with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine isOverlapFree_iff_forall_offset.mp hw i m hm_pos (by omega) fun r hr ↦ ?_
        have hstep := h (2 * r) (by omega)
        have hL := (getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord w)
          (a := i + i + 2 * r) (b := 2 * (i + r)) (by omega) (by omega) (by omega)).trans
          (getElem_expandWord_thueMorseMorphism_two_mul w (i + r) (by omega))
        have hR := (getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord w)
          (a := i + i + (m + m) + 2 * r) (b := 2 * (i + m + r))
          (by omega) (by omega) (by omega)).trans
          (getElem_expandWord_thueMorseMorphism_two_mul w (i + m + r) (by omega))
        exact hL.symm.trans (hstep.trans hR)
      · refine isOverlapFree_iff_forall_offset.mp hw i m hm_pos (by omega) fun r hr ↦ ?_
        have hstep := h (2 * r) (by omega)
        have hL := (getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord w)
          (a := 2 * i + 1 + 2 * r) (b := 2 * (i + r) + 1)
          (by omega) (by omega) (by omega)).trans
          (getElem_expandWord_thueMorseMorphism_two_mul_add_one w (i + r) (by omega))
        have hR := (getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord w)
          (a := 2 * i + 1 + (m + m) + 2 * r) (b := 2 * (i + m + r) + 1)
          (by omega) (by omega) (by omega)).trans
          (getElem_expandWord_thueMorseMorphism_two_mul_add_one w (i + m + r) (by omega))
        exact Bool.not_inj (hL.symm.trans (hstep.trans hR))
    · have hstep_not : ∀ j : ℕ, (hj : j < d) →
          (TauCeti.thueMorseMorphism.expandWord w)[s + j + 1]'(by omega) =
            !((TauCeti.thueMorseMorphism.expandWord w)[s + j]'(by omega)) := by
        intro j hj
        have hne : (TauCeti.thueMorseMorphism.expandWord w)[s + j]'(by omega) ≠
            (TauCeti.thueMorseMorphism.expandWord w)[s + j + 1]'(by omega) := by
          rcases Nat.even_or_odd (s + j) with ⟨k, hk⟩ | hsj_odd
          · rw [getElem_idx_eq (a := s + j) (b := 2 * k) _ (by omega) (by omega),
              getElem_idx_eq (a := s + j + 1) (b := 2 * k + 1) _ (by omega) (by omega)]
            exact getElem_two_mul_ne_succ_expandWord_thueMorseMorphism w k (by omega)
          · have hev' : Even (s + d + j) :=
              (show s + d + j = (s + j) + d by omega) ▸ hsj_odd.add_odd hd_odd
            rcases hev' with ⟨k, hk⟩
            have hB := (getElem_idx_eq (l := TauCeti.thueMorseMorphism.expandWord w)
              (a := s + j + 1) (b := s + (j + 1)) (by omega) (by omega) (by omega)).trans
              ((h (j + 1) (by omega)).trans
                (getElem_idx_eq (a := s + d + (j + 1)) (b := 2 * k + 1) _ (by omega) (by omega)))
            rw [h j hj.le,
              getElem_idx_eq (a := s + d + j) (b := 2 * k) _ (by omega) (by omega), hB]
            exact getElem_two_mul_ne_succ_expandWord_thueMorseMorphism w k (by omega)
        cases hA : (TauCeti.thueMorseMorphism.expandWord w)[s + j]'(by omega) <;>
          cases hB : (TauCeti.thueMorseMorphism.expandWord w)[s + j + 1]'(by omega) <;> simp_all
      have halt : ∀ j : ℕ, (hj : j ≤ d) →
          (TauCeti.thueMorseMorphism.expandWord w)[s + j]'(by omega) =
            if j % 2 = 0 then (TauCeti.thueMorseMorphism.expandWord w)[s]'(by omega)
            else !((TauCeti.thueMorseMorphism.expandWord w)[s]'(by omega)) := by
        intro j; induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          rw [getElem_idx_eq (a := s + (j + 1)) (b := s + j + 1) _ (by omega) (by omega),
            hstep_not j (by omega), ihj (by omega)]
          rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod <;> simp [Nat.add_mod, hmod]
      have hd_eq := halt d le_rfl
      simp only [Nat.odd_iff.mp hd_odd, Nat.one_ne_zero, ↓reduceIte] at hd_eq
      have h0 := h 0 (Nat.zero_le d)
      rw [getElem_idx_eq (a := s + 0) (b := s) _ (by omega) (by omega),
        getElem_idx_eq (a := s + d + 0) (b := s + d) _ (by omega) (by omega)] at h0
      rw [← h0] at hd_eq
      cases hval : (TauCeti.thueMorseMorphism.expandWord w)[s]'(by omega) <;> simp [hval] at hd_eq

/-- Dot-notation wrapper: `TauCeti.thueMorseMorphism.expandWord` preserves overlap-freeness. -/
lemma IsOverlapFree.expandWord_thueMorseMorphism {w : List Bool} (hw : IsOverlapFree w) :
    IsOverlapFree (TauCeti.thueMorseMorphism.expandWord w) :=
  isOverlapFree_expandWord_thueMorseMorphism_iff.mpr hw

private lemma not_thueMorse_square_prefix_index {k : ℕ} (hk : 0 < k) :
    ¬ ∀ j < k, TauCeti.thueMorse j = TauCeti.thueMorse (k + j) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro h
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ih m (by omega) (by omega) fun r hr ↦ ?_
      have hstep := h (2 * r) (by omega)
      rwa [TauCeti.thueMorse_two_mul, show m + m + 2 * r = 2 * (m + r) by omega,
        TauCeti.thueMorse_two_mul] at hstep
    · have hstep := h (2 * m) (by omega)
      rw [show 2 * m + 1 + 2 * m = 2 * (2 * m) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one] at hstep
      cases hval : TauCeti.thueMorse (2 * m) <;> simp [hval] at hstep

/-- No nonempty square `u ++ u` (`u ≠ []`) is a prefix of `infPrefix TauCeti.thueMorse n`. -/
theorem not_square_prefix_infPrefix_thueMorse {u : List Bool} (hu : u ≠ []) (n : ℕ) :
    ¬ (u ++ u) <+: infPrefix TauCeti.thueMorse n := by
  rintro ⟨r, hr⟩
  have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
  have hlen : 2 * u.length + r.length = n := by
    have := congrArg length hr; simp only [length_append, length_infPrefix] at this; omega
  refine not_thueMorse_square_prefix_index hu_pos fun j hj ↦ ?_
  have h1 := congrArg (fun l ↦ l[j]?) hr
  have h2 := congrArg (fun l ↦ l[u.length + j]?) hr
  have hj_n : j < (infPrefix TauCeti.thueMorse n).length := by rw [length_infPrefix]; omega
  have hkj_n : u.length + j < (infPrefix TauCeti.thueMorse n).length := by
    rw [length_infPrefix]; omega
  have hj_uu : j < (u ++ u ++ r).length := by simp only [length_append]; omega
  have hkj_uu : u.length + j < (u ++ u ++ r).length := by simp only [length_append]; omega
  rw [getElem?_eq_getElem hj_uu, getElem?_eq_getElem hj_n, Option.some.injEq,
    getElem_infPrefix, getElem_append_left (by simp only [length_append]; omega),
    getElem_append_left hj] at h1
  rw [getElem?_eq_getElem hkj_uu, getElem?_eq_getElem hkj_n, Option.some.injEq,
    getElem_infPrefix, getElem_append_left (by simp only [length_append]; omega),
    getElem_append_right (Nat.le_add_right u.length j)] at h2
  simp only [Nat.add_sub_cancel_left] at h2
  exact h1.symm.trans h2

/-- Prepending `false` to any finite prefix `infPrefix TauCeti.thueMorse n` of the Thue–Morse
sequence yields an overlap-free word. -/
theorem isOverlapFree_false_cons_infPrefix_thueMorse (n : ℕ) :
    IsOverlapFree (false :: infPrefix TauCeti.thueMorse n) := by
  by_contra hnot
  obtain ⟨i, a, q, hp⟩ := not_isOverlapFree_iff_exists_prefix_drop.mp hnot
  cases i with
  | zero =>
    simp only [drop_zero] at hp
    have hp' : a :: ((q ++ [a]) ++ (q ++ [a])) <+: false :: infPrefix TauCeti.thueMorse n := by
      simpa only [cons_append, nil_append, append_assoc] using hp
    obtain ⟨rfl, hsq⟩ := cons_prefix_cons.mp hp'
    exact not_square_prefix_infPrefix_thueMorse
      (append_ne_nil_of_right_ne_nil q (cons_ne_nil _ _)) n hsq
  | succ i =>
    simp only [drop_succ_cons] at hp
    exact isOverlapFree_infPrefix_thueMorse n [a] q (cons_ne_nil a [])
      (infix_iff_exists_prefix_drop.mpr
        ⟨i, by simpa only [cons_append, nil_append, append_assoc] using hp⟩)

end ThueMorseSubst

end List
