module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Finite.List

import Mathlib.Data.Finset.Card
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.List.Sublists

/-!
# Minimal Absent Words of Finite Strings

This module develops the theory of absent words and minimal absent words (MAWs) of finite words
`S : List α` over an arbitrary alphabet `α : Type*`:

1. **Infix enumeration and absent words**: `List.infixList` enumerating all contiguous substrings
   (infixes) of a finite word, and `List.IsAbsentWord` (`¬ w <:+: S`) with basic properties.
2. **Minimal absent words**: `List.IsMinimalAbsentWord w S` asserting that `w` is absent from `S`
   while every proper contiguous infix of `w` occurs in `S`, together with the Crochemore–Mignosi–
   Restivo characterization `List.isMinimalAbsentWord_iff_drop_dropLast`
   (`¬ w <:+: S ∧ w.drop 1 <:+: S ∧ w.dropLast <:+: S`), length bounds (`w.length ≤ S.length + 1`),
   character occurrence inclusions for length `≥ 2`, reversal invariance
   (`List.isMinimalAbsentWord_reverse_iff`), and injective alphabet-map invariance.
3. **Finite MAW sets and symmetric-difference invariance**: `List.minimalAbsentWordSet` (as a
   `Set (List α)`), finiteness over finite alphabets (`List.finite_setOf_isMinimalAbsentWord`), the
   canonical finite set `List.minimalAbsentWords` (`Finset (List α)`), reversal symmetry
   (`List.minimalAbsentWords_reverse`), and injective alphabet-embedding invariance of symmetric
   differences (`List.symmDiff_minimalAbsentWords_map_of_injective`,
   `List.card_symmDiff_minimalAbsentWords_map_of_injective`).

## Main declarations

* `List.infixList`: list enumerating all contiguous infixes of `S : List α`.
* `List.IsAbsentWord`: predicate asserting `¬ w <:+: S`.
* `List.IsMinimalAbsentWord`: predicate asserting that `w` is a minimal absent word for `S`.
* `List.isMinimalAbsentWord_iff_drop_dropLast`: characterization via `¬ w <:+: S`,
  `w.drop 1 <:+: S`, and `w.dropLast <:+: S`.
* `List.minimalAbsentWordSet`, `List.minimalAbsentWords`: set and finite set of all minimal absent
  words for `S`.
* `List.minimalAbsentWords_reverse`, `List.card_symmDiff_minimalAbsentWords_reverse`: reversal
  invariance of `minimalAbsentWords` and symmetric-difference cardinalities.
* `List.card_symmDiff_minimalAbsentWords_map_of_injective`: alphabet-embedding invariance of
  symmetric-difference cardinalities of minimal absent word sets.

## References

* Tooru Akagi, Yuki Kuhara, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga, et al.,
  *Combinatorics of minimal absent words for a sliding window*, arXiv:2105.08496 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped symmDiff

namespace List

section AbsentAndMinimalAbsent

variable {α : Type*}

/-- List enumerating all contiguous infixes (substrings) of a finite word `S : List α`. -/
def infixList (S : List α) : List (List α) :=
  S.tails.flatMap List.inits

/-- Definitional unfolding of `List.infixList`. -/
theorem infixList_def (S : List α) : S.infixList = S.tails.flatMap List.inits := by
  rw [infixList]

/-- A word `v : List α` appears in `S.infixList` if and only if `v` is a contiguous infix of
`S`. -/
@[simp, grind =]
theorem mem_infixList {v S : List α} : v ∈ S.infixList ↔ v <:+: S := by
  simp only [infixList, mem_flatMap, mem_tails, mem_inits]
  constructor
  · rintro ⟨t, ht, hvt⟩
    exact hvt.isInfix.trans ht.isInfix
  · rintro ⟨l, r, hlr⟩
    refine ⟨v ++ r, ⟨l, by simpa [append_assoc] using hlr⟩, ⟨r, rfl⟩⟩

/-- A word `w : List α` is an absent word for `S : List α` if `w` does not occur as a contiguous
infix of `S`. -/
def IsAbsentWord (w S : List α) : Prop :=
  ¬ w <:+: S

/-- Definitional unfolding of `List.IsAbsentWord`. -/
theorem isAbsentWord_iff {w S : List α} : IsAbsentWord w S ↔ ¬ w <:+: S := by
  rw [IsAbsentWord]

/-- The empty word `[]` occurs in every word `S` and is therefore never an absent word. -/
@[simp]
theorem not_isAbsentWord_nil (S : List α) : ¬ IsAbsentWord ([] : List α) S :=
  fun h ↦ (isAbsentWord_iff.mp h) nil_infix

/-- A single-letter word `[a]` is absent from `S` if and only if `a` does not occur in `S`. -/
@[simp, grind =]
theorem isAbsentWord_singleton_iff {a : α} {S : List α} : IsAbsentWord [a] S ↔ a ∉ S := by
  simp [isAbsentWord_iff, singleton_infix_iff]

/-- Every absent word is nonempty. -/
theorem IsAbsentWord.ne_nil {w S : List α} (h : IsAbsentWord w S) : w ≠ [] := by
  rintro rfl
  exact not_isAbsentWord_nil S h

/-- Any word containing an absent word as a contiguous infix is itself absent. -/
theorem IsAbsentWord.of_infix {u w S : List α} (huw : u <:+: w) (hu : IsAbsentWord u S) :
    IsAbsentWord w S :=
  fun hw ↦ hu (huw.trans hw)

/-- A word `w : List α` is a minimal absent word (MAW) for `S : List α` if `w` does not occur in
`S`, whereas every proper contiguous infix of `w` occurs in `S`. -/
def IsMinimalAbsentWord (w S : List α) : Prop :=
  ¬ w <:+: S ∧ ∀ v : List α, v <:+: w → v ≠ w → v <:+: S

/-- Definitional unfolding of `List.IsMinimalAbsentWord`. -/
theorem isMinimalAbsentWord_iff {w S : List α} :
    IsMinimalAbsentWord w S ↔ ¬ w <:+: S ∧ ∀ v : List α, v <:+: w → v ≠ w → v <:+: S := by
  rw [IsMinimalAbsentWord]

/-- A minimal absent word for `S` does not occur as an infix of `S`. -/
theorem IsMinimalAbsentWord.not_infix {w S : List α} (h : IsMinimalAbsentWord w S) : ¬ w <:+: S :=
  h.1

/-- Every proper contiguous infix of a minimal absent word for `S` occurs in `S`. -/
theorem IsMinimalAbsentWord.infix_of_proper_infix {w S v : List α}
    (h : IsMinimalAbsentWord w S) (hvw : v <:+: w) (hne : v ≠ w) : v <:+: S :=
  h.2 v hvw hne

/-- Every minimal absent word is nonempty. -/
theorem IsMinimalAbsentWord.ne_nil {w S : List α} (h : IsMinimalAbsentWord w S) : w ≠ [] :=
  IsAbsentWord.ne_nil h.1

/-- Every minimal absent word has length at least `1`. -/
theorem IsMinimalAbsentWord.length_pos {w S : List α} (h : IsMinimalAbsentWord w S) :
    0 < w.length :=
  List.length_pos_of_ne_nil h.ne_nil

/-- The empty word `[]` is never a minimal absent word. -/
@[simp]
theorem isMinimalAbsentWord_nil_left (S : List α) : ¬ IsMinimalAbsentWord ([] : List α) S :=
  fun h ↦ h.not_infix nil_infix

/-- A single-letter word `[a]` is a minimal absent word for `S` if and only if `a ∉ S`. -/
@[simp, grind =]
theorem isMinimalAbsentWord_singleton_iff {a : α} {S : List α} :
    IsMinimalAbsentWord [a] S ↔ a ∉ S := by
  constructor
  · intro h ha
    exact h.not_infix ((singleton_infix_iff a S).mpr ha)
  · intro ha
    refine ⟨by rwa [singleton_infix_iff], fun v hv hne ↦ ?_⟩
    rcases (infix_singleton_iff v a).mp hv with rfl | rfl
    · exact nil_infix
    · exact (hne rfl).elim

end AbsentAndMinimalAbsent

section CharacterizationAndSymmetries

variable {α : Type*}

private theorem dropLast_isInfix (w : List α) : w.dropLast <:+: w :=
  (dropLast_prefix w).isInfix

private theorem drop_one_isInfix (w : List α) : w.drop 1 <:+: w :=
  (drop_suffix 1 w).isInfix

/-- Characterization of minimal absent words: `w` is a minimal absent word for `S` if and only if
`w` does not occur in `S`, while both `w.drop 1` and `w.dropLast` occur in `S`. -/
theorem isMinimalAbsentWord_iff_drop_dropLast {w S : List α} :
    IsMinimalAbsentWord w S ↔ ¬ w <:+: S ∧ w.drop 1 <:+: S ∧ w.dropLast <:+: S := by
  constructor
  · intro h
    refine ⟨h.not_infix, ?_, ?_⟩
    · refine h.infix_of_proper_infix (drop_one_isInfix w) fun heq ↦ ?_
      have hlen := congrArg length heq
      have hpos := h.length_pos
      simp only [length_drop] at hlen
      omega
    · refine h.infix_of_proper_infix (dropLast_isInfix w) fun heq ↦ ?_
      have hlen := congrArg length heq
      have hpos := h.length_pos
      simp only [length_dropLast] at hlen
      omega
  · rintro ⟨hnin, hdrop, hdl⟩
    refine ⟨hnin, fun v ⟨l, r, hlr⟩ hne ↦ ?_⟩
    cases l with
    | nil =>
      simp only [nil_append] at hlr
      cases r using List.reverseRecOn with
      | nil => exact (hne (by simpa using hlr)).elim
      | append_singleton r' b =>
        have hdl_eq : w.dropLast = v ++ r' := by
          rw [← hlr, ← append_assoc, dropLast_concat]
        rw [hdl_eq] at hdl
        exact IsInfix.trans ⟨[], r', rfl⟩ hdl
    | cons a l' =>
      have hdrop_eq : w.drop 1 = l' ++ v ++ r := by
        rw [← hlr]
        simp [append_assoc]
      rw [hdrop_eq] at hdrop
      exact IsInfix.trans ⟨l', r, rfl⟩ hdrop

/-- Characterization of minimal absent words of length at least `2` in `a :: u ++ [b]` form:
`a :: u ++ [b]` is a minimal absent word for `S` if and only if it does not occur in `S`, while
both `u ++ [b]` and `a :: u` occur in `S`. -/
theorem isMinimalAbsentWord_cons_append_iff {a b : α} {u S : List α} :
    IsMinimalAbsentWord (a :: (u ++ [b])) S ↔
      ¬ (a :: (u ++ [b])) <:+: S ∧ (u ++ [b]) <:+: S ∧ (a :: u) <:+: S := by
  rw [isMinimalAbsentWord_iff_drop_dropLast]
  have hdrop : (a :: (u ++ [b])).drop 1 = u ++ [b] := rfl
  have hdl : (a :: (u ++ [b])).dropLast = a :: u := by
    change (a :: u ++ [b]).dropLast = a :: u
    exact dropLast_concat
  rw [hdrop, hdl]

/-- Every minimal absent word `w` for `S` of length at least `2` decomposes as `w = a :: (u ++ [b])`
with both `u ++ [b]` and `a :: u` occurring as contiguous infixes of `S`. -/
theorem IsMinimalAbsentWord.exists_cons_append_of_two_le {w S : List α}
    (h : IsMinimalAbsentWord w S) (hw : 2 ≤ w.length) :
    ∃ (a b : α) (u : List α),
      w = a :: (u ++ [b]) ∧ (u ++ [b]) <:+: S ∧ (a :: u) <:+: S := by
  rcases w with _ | ⟨a, rest⟩
  · simp at hw
  · cases rest using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton u b =>
      have h' := h
      rw [isMinimalAbsentWord_cons_append_iff] at h'
      exact ⟨a, b, u, rfl, h'.2.1, h'.2.2⟩

/-- Every letter appearing in a minimal absent word for `S` of length at least `2` occurs in `S`. -/
theorem IsMinimalAbsentWord.mem_of_mem_of_two_le {w S : List α}
    (h : IsMinimalAbsentWord w S) (hw : 2 ≤ w.length) {x : α} (hx : x ∈ w) : x ∈ S := by
  obtain ⟨a, b, u, rfl, hub, hau⟩ := h.exists_cons_append_of_two_le hw
  simp only [mem_cons, mem_append, mem_nil_iff, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact hau.subset (by simp)
  · exact hau.subset (by simp [hx])
  · exact hub.subset (by simp)

/-- Any minimal absent word for `S` has length at most `S.length + 1`. -/
theorem IsMinimalAbsentWord.length_le_succ {w S : List α} (h : IsMinimalAbsentWord w S) :
    w.length ≤ S.length + 1 := by
  have hdl : w.dropLast <:+: S := (isMinimalAbsentWord_iff_drop_dropLast.mp h).2.2
  have hle := hdl.length_le
  simp only [length_dropLast] at hle
  omega

private theorem reverse_infix_reverse_iff {u v : List α} :
    u.reverse <:+: v.reverse ↔ u <:+: v := by
  constructor
  · rintro ⟨l, r, hlr⟩
    refine ⟨r.reverse, l.reverse, ?_⟩
    have h := congrArg List.reverse hlr
    simpa [reverse_append, reverse_reverse, append_assoc] using h
  · rintro ⟨l, r, rfl⟩
    refine ⟨r.reverse, l.reverse, ?_⟩
    simp [reverse_append, append_assoc]

private theorem drop_one_reverse_eq (w : List α) : w.reverse.drop 1 = w.dropLast.reverse := by
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b => simp

private theorem dropLast_reverse_eq (w : List α) : w.reverse.dropLast = (w.drop 1).reverse := by
  cases w with
  | nil => simp
  | cons a t => simp

/-- Reversal symmetry: `w.reverse` is a minimal absent word for `S.reverse` if and only if `w` is a
minimal absent word for `S`. -/
theorem isMinimalAbsentWord_reverse_iff {w S : List α} :
    IsMinimalAbsentWord w.reverse S.reverse ↔ IsMinimalAbsentWord w S := by
  rw [isMinimalAbsentWord_iff_drop_dropLast, isMinimalAbsentWord_iff_drop_dropLast]
  rw [reverse_infix_reverse_iff, drop_one_reverse_eq, dropLast_reverse_eq,
    reverse_infix_reverse_iff, reverse_infix_reverse_iff]
  tauto

private theorem map_infix_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f)
    {u v : List α} : u.map f <:+: v.map f ↔ u <:+: v := by
  constructor
  · rintro ⟨l, r, hlr⟩
    have h1 : ((v.map f).drop l.length).take u.length = u.map f := by
      rw [← hlr, append_assoc, drop_left' rfl, take_left' (by simp)]
    have hu_eq : ((v.drop l.length).take u.length).map f = u.map f := by
      simpa [map_drop, map_take] using h1
    have hu_eq' : (v.drop l.length).take u.length = u := map_injective_iff.mpr hf hu_eq
    rw [← hu_eq']
    exact (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix
  · exact fun h ↦ h.map f

/-- Under any injective letter map `f : α → β`, minimal absentness of words of length at least `2`
is preserved and reflected. -/
theorem isMinimalAbsentWord_map_iff_of_injective_of_two_le {β : Type*} {f : α → β}
    (hf : Function.Injective f) {w S : List α} (_hw : 2 ≤ w.length) :
    IsMinimalAbsentWord (w.map f) (S.map f) ↔ IsMinimalAbsentWord w S := by
  rw [isMinimalAbsentWord_iff_drop_dropLast, isMinimalAbsentWord_iff_drop_dropLast]
  have hmap_drop : (w.map f).drop 1 = (w.drop 1).map f := map_drop.symm
  have hmap_dl : (w.map f).dropLast = w.dropLast.map f := map_dropLast.symm
  rw [hmap_drop, hmap_dl, map_infix_map_iff hf, map_infix_map_iff hf, map_infix_map_iff hf]

private theorem exists_list_map_eq_of_subset_range {β : Type*} (f : α → β) {l : List β}
    (hl : ∀ b ∈ l, b ∈ Set.range f) : ∃ u : List α, u.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b t ih =>
    obtain ⟨a, rfl⟩ := hl b (by simp)
    obtain ⟨u, rfl⟩ := ih fun y hy ↦ hl y (by simp [hy])
    exact ⟨a :: u, rfl⟩

/-- Any minimal absent word `w'` of length at least `2` for `S.map f` (with `f` injective) is the
image `w.map f` of a minimal absent word `w` for `S`. -/
theorem exists_isMinimalAbsentWord_map_of_two_le {β : Type*} {f : α → β}
    (hf : Function.Injective f) {w' : List β} {S : List α}
    (hw' : IsMinimalAbsentWord w' (S.map f)) (hlen : 2 ≤ w'.length) :
    ∃ w : List α, w.map f = w' ∧ IsMinimalAbsentWord w S := by
  have hsub : ∀ b ∈ w', b ∈ Set.range f := by
    intro b hb
    have hb_mem : b ∈ S.map f := hw'.mem_of_mem_of_two_le hlen hb
    obtain ⟨a, _, rfl⟩ := mem_map.mp hb_mem
    exact ⟨a, rfl⟩
  obtain ⟨w, rfl⟩ := exists_list_map_eq_of_subset_range f hsub
  have hw_len : 2 ≤ w.length := by simpa using hlen
  exact ⟨w, rfl, (isMinimalAbsentWord_map_iff_of_injective_of_two_le hf hw_len).mp hw'⟩

end CharacterizationAndSymmetries

section MinimalAbsentWordFinset

variable {α : Type*}

/-- The set of all minimal absent words for `S : List α`. -/
def minimalAbsentWordSet (S : List α) : Set (List α) :=
  { w : List α | IsMinimalAbsentWord w S }

/-- Definitional unfolding of `List.minimalAbsentWordSet`. -/
theorem minimalAbsentWordSet_def (S : List α) :
    S.minimalAbsentWordSet = { w : List α | IsMinimalAbsentWord w S } := by
  rw [minimalAbsentWordSet]

/-- Membership characterization for `List.minimalAbsentWordSet`. -/
@[simp, grind =]
theorem mem_minimalAbsentWordSet {w S : List α} :
    w ∈ S.minimalAbsentWordSet ↔ IsMinimalAbsentWord w S := by
  rw [minimalAbsentWordSet]
  rfl

/-- Over any finite alphabet `α`, the set of minimal absent words for any string `S : List α` is
finite. -/
theorem finite_setOf_isMinimalAbsentWord [Finite α] (S : List α) :
    { w : List α | IsMinimalAbsentWord w S }.Finite := by
  have hfin_len : ∀ k : ℕ, { w : List α | w.length = k }.Finite := by
    intro k
    have hbij : { w : List α | w.length = k } ⊆ Set.range (List.ofFn : (Fin k → α) → List α) := by
      intro w hw
      have hw' : w.length = k := hw
      refine ⟨fun i ↦ w[i.val]'(by omega), ext_getElem (by simp [hw']) (by simp)⟩
    exact (Set.finite_range _).subset hbij
  have hsub : { w : List α | IsMinimalAbsentWord w S } ⊆
      ⋃ k ∈ (Finset.range (S.length + 2) : Set ℕ), { w : List α | w.length = k } := by
    intro w hw
    exact Set.mem_biUnion
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hw.length_le_succ))) rfl
  exact ((Finset.range (S.length + 2)).finite_toSet.biUnion fun k _ ↦ hfin_len k).subset hsub

/-- Decidability of `List.IsMinimalAbsentWord w S` under `[DecidableEq α]`. -/
instance instDecidablePredIsMinimalAbsentWord [DecidableEq α] (S : List α) :
    DecidablePred (fun w : List α ↦ IsMinimalAbsentWord w S) :=
  fun w ↦ decidable_of_iff (¬ w <:+: S ∧ w.drop 1 <:+: S ∧ w.dropLast <:+: S)
    isMinimalAbsentWord_iff_drop_dropLast.symm

/-- The finite set of all minimal absent words for `S : List α` over a finite alphabet `α` with
decidable equality. -/
def minimalAbsentWords [Fintype α] [DecidableEq α] (S : List α) : Finset (List α) :=
  ((Finset.univ.image fun a : α ↦ [a]) ∪
    S.toFinset.biUnion fun a ↦ S.infixList.toFinset.image (a :: ·)).filter
      (fun w ↦ ¬ w <:+: S ∧ w.drop 1 <:+: S ∧ w.dropLast <:+: S)

/-- Definitional unfolding of `List.minimalAbsentWords`. -/
theorem minimalAbsentWords_def [Fintype α] [DecidableEq α] (S : List α) :
    S.minimalAbsentWords =
      ((Finset.univ.image fun a : α ↦ [a]) ∪
        S.toFinset.biUnion fun a ↦ S.infixList.toFinset.image (a :: ·)).filter
          (fun w ↦ ¬ w <:+: S ∧ w.drop 1 <:+: S ∧ w.dropLast <:+: S) := by
  rw [minimalAbsentWords]

/-- Membership characterization for `List.minimalAbsentWords`: a word `w` lies in
`S.minimalAbsentWords` if and only if `IsMinimalAbsentWord w S`. -/
@[simp, grind =]
theorem mem_minimalAbsentWords [Fintype α] [DecidableEq α] {w S : List α} :
    w ∈ S.minimalAbsentWords ↔ IsMinimalAbsentWord w S := by
  rw [minimalAbsentWords, Finset.mem_filter, ← isMinimalAbsentWord_iff_drop_dropLast,
    and_iff_right_iff_imp]
  intro hw
  rw [Finset.mem_union]
  by_cases hlen : w.length ≤ 1
  · left
    have hpos := hw.length_pos
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (by omega : w.length = 1)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  · right
    have htwo : 2 ≤ w.length := by omega
    obtain ⟨a, b, u, heq, hub, hau⟩ := hw.exists_cons_append_of_two_le htwo
    rw [heq]
    refine Finset.mem_biUnion.mpr ⟨a, ?_, Finset.mem_image.mpr ⟨u ++ [b], ?_, rfl⟩⟩
    · exact mem_toFinset.mpr (hau.subset (by simp))
    · exact mem_toFinset.mpr (mem_infixList.mpr hub)

/-- The minimal absent words for the empty string `[]` are precisely the single-letter words `[a]`
for `a : α`. -/
theorem minimalAbsentWords_nil [Fintype α] [DecidableEq α] :
    ([] : List α).minimalAbsentWords = Finset.univ.image (fun a : α ↦ [a]) := by
  ext w
  rw [mem_minimalAbsentWords, Finset.mem_image]
  constructor
  · intro hw
    have hle := hw.length_le_succ
    have hpos := hw.length_pos
    simp only [length_nil] at hle
    obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (by omega : w.length = 1)
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · rintro ⟨a, _, rfl⟩
    simp

/-- The number of minimal absent words for the empty string `[]` equals `Fintype.card α`. -/
@[simp]
theorem card_minimalAbsentWords_nil [Fintype α] [DecidableEq α] :
    ([] : List α).minimalAbsentWords.card = Fintype.card α := by
  rw [minimalAbsentWords_nil, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_univ]

/-- Reversal symmetry of `List.minimalAbsentWords`: `(S.reverse).minimalAbsentWords` is the
image of `S.minimalAbsentWords` under `List.reverse`. -/
theorem minimalAbsentWords_reverse [Fintype α] [DecidableEq α] (S : List α) :
    S.reverse.minimalAbsentWords = S.minimalAbsentWords.image List.reverse := by
  ext w
  rw [mem_minimalAbsentWords, Finset.mem_image]
  constructor
  · intro hw
    refine ⟨w.reverse, ?_, reverse_reverse w⟩
    rw [mem_minimalAbsentWords, ← isMinimalAbsentWord_reverse_iff]
    simpa [reverse_reverse] using hw
  · rintro ⟨u, hu, rfl⟩
    rw [mem_minimalAbsentWords] at hu
    exact isMinimalAbsentWord_reverse_iff.mpr hu

/-- Reversal invariance of symmetric-difference cardinalities of minimal absent word sets. -/
theorem card_symmDiff_minimalAbsentWords_reverse [Fintype α] [DecidableEq α]
    (S₁ S₂ : List α) :
    (S₁.reverse.minimalAbsentWords ∆ S₂.reverse.minimalAbsentWords).card =
      (S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords).card := by
  rw [minimalAbsentWords_reverse, minimalAbsentWords_reverse,
    ← Finset.image_symmDiff S₁.minimalAbsentWords S₂.minimalAbsentWords reverse_injective]
  exact Finset.card_image_of_injective _ reverse_injective

/-- Under any injective alphabet embedding `f : α → β`, the symmetric difference between
`(S₁.map f).minimalAbsentWords` and `(S₂.map f).minimalAbsentWords` is the image under
`List.map f` of `S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords`. -/
theorem symmDiff_minimalAbsentWords_map_of_injective {β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S₁ S₂ : List α) :
    (S₁.map f).minimalAbsentWords ∆ (S₂.map f).minimalAbsentWords =
      (S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords).image (List.map f) := by
  ext w'
  rw [Finset.mem_symmDiff, mem_minimalAbsentWords, mem_minimalAbsentWords, Finset.mem_image]
  constructor
  · intro h
    have hcase : ∀ A B : List α,
        IsMinimalAbsentWord w' (A.map f) → ¬ IsMinimalAbsentWord w' (B.map f) →
        ∃ w : List α, w.map f = w' ∧ IsMinimalAbsentWord w A ∧ ¬ IsMinimalAbsentWord w B := by
      intro A B hA hnB
      by_cases hlen : w'.length ≤ 1
      · have hpos := hA.length_pos
        obtain ⟨b, rfl⟩ := length_eq_one_iff.mp (by omega : w'.length = 1)
        rw [isMinimalAbsentWord_singleton_iff] at hA hnB
        push Not at hnB
        obtain ⟨a, haB, rfl⟩ := mem_map.mp hnB
        refine ⟨[a], rfl, ?_, ?_⟩
        · rw [isMinimalAbsentWord_singleton_iff]
          intro ha
          exact hA (mem_map_of_mem ha)
        · rw [isMinimalAbsentWord_singleton_iff]
          push Not
          exact haB
      · have htwo : 2 ≤ w'.length := by omega
        obtain ⟨w, rfl, hwA⟩ := exists_isMinimalAbsentWord_map_of_two_le hf hA htwo
        refine ⟨w, rfl, hwA, ?_⟩
        intro hwB
        have hw_len : 2 ≤ w.length := by simpa using htwo
        exact hnB ((isMinimalAbsentWord_map_iff_of_injective_of_two_le hf hw_len).mpr hwB)
    rcases h with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
    · obtain ⟨w, rfl, hw1, hwn2⟩ := hcase S₁ S₂ h1 hn2
      exact ⟨w, Finset.mem_symmDiff.mpr (Or.inl ⟨by simpa using hw1, by simpa using hwn2⟩), rfl⟩
    · obtain ⟨w, rfl, hw2, hwn1⟩ := hcase S₂ S₁ h2 hn1
      exact ⟨w, Finset.mem_symmDiff.mpr (Or.inr ⟨by simpa using hw2, by simpa using hwn1⟩), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_symmDiff, mem_minimalAbsentWords, mem_minimalAbsentWords] at hw
    have htransfer : ∀ A B : List α,
        IsMinimalAbsentWord w A → ¬ IsMinimalAbsentWord w B →
        IsMinimalAbsentWord (w.map f) (A.map f) ∧ ¬ IsMinimalAbsentWord (w.map f) (B.map f) := by
      intro A B hwA hwnB
      by_cases hlen : w.length ≤ 1
      · have hpos := hwA.length_pos
        obtain ⟨a, rfl⟩ := length_eq_one_iff.mp (by omega : w.length = 1)
        simp only [map_cons, map_nil, isMinimalAbsentWord_singleton_iff] at hwA hwnB ⊢
        push Not at hwnB
        refine ⟨?_, ?_⟩
        · intro ha
          obtain ⟨a', ha'A, heq⟩ := mem_map.mp ha
          exact hwA ((hf heq) ▸ ha'A)
        · push Not
          exact mem_map_of_mem hwnB
      · have htwo : 2 ≤ w.length := by omega
        rw [isMinimalAbsentWord_map_iff_of_injective_of_two_le hf htwo,
          isMinimalAbsentWord_map_iff_of_injective_of_two_le hf htwo]
        exact ⟨hwA, hwnB⟩
    rcases hw with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
    · exact Or.inl (htransfer S₁ S₂ h1 hn2)
    · exact Or.inr (htransfer S₂ S₁ h2 hn1)

/-- Injective alphabet embeddings preserve the cardinality of symmetric differences between minimal
absent word sets. -/
theorem card_symmDiff_minimalAbsentWords_map_of_injective {β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (S₁ S₂ : List α) :
    ((S₁.map f).minimalAbsentWords ∆ (S₂.map f).minimalAbsentWords).card =
      (S₁.minimalAbsentWords ∆ S₂.minimalAbsentWords).card := by
  rw [symmDiff_minimalAbsentWords_map_of_injective hf]
  exact Finset.card_image_of_injective _ (map_injective_iff.mpr hf)

/-- Positive non-vacuity witness: `[0, 0]` is a minimal absent word for `[0, 1]` over `Fin 2`. -/
theorem isMinimalAbsentWord_zero_zero_of_zero_one :
    IsMinimalAbsentWord ([0, 0] : List (Fin 2)) ([0, 1] : List (Fin 2)) := by
  rw [isMinimalAbsentWord_iff_drop_dropLast]
  decide

/-- Negative witness: `[0, 1, 0]` is not a minimal absent word for `[0, 1]` over `Fin 2`. -/
theorem not_isMinimalAbsentWord_zero_one_zero_of_zero_one :
    ¬ IsMinimalAbsentWord ([0, 1, 0] : List (Fin 2)) ([0, 1] : List (Fin 2)) := by
  rw [isMinimalAbsentWord_iff_drop_dropLast]
  decide

end MinimalAbsentWordFinset

end List
