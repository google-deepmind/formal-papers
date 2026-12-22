/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Combinatorics.Young.RSK

import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Decreasing Subsequences and Monotone Transport under Schensted Insertion

This module establishes two foundational results for Schensted row insertion and the
Robinson--Schensted correspondence over linearly ordered alphabets, complementing
`TauCeti.Combinatorics.Young.LongestSubsequence`:

1. **Monotone alphabet transport**: single-row bumping (`TauCeti.rowBump`), tableau row insertion
   (`TauCeti.rowInsert`), recording row indices (`TauCeti.rowInsertIndex`), and the word-level
   Robinson--Schensted correspondence (`TauCeti.robinsonSchensted`) commute with any strictly
   increasing map `f : α → β` between linearly ordered alphabets, preserving the insertion shape and
   recording word identically.
2. **Schensted's longest decreasing subsequence theorem**: for any word `w` over a linearly ordered
   alphabet `α`, `w` contains a strictly decreasing subsequence (`List.SortedGT`) of length `n` if
   and only if `n` is at most the number of rows `(TauCeti.robinsonSchensted w).1.length` of its
   insertion tableau; for duplicate-free words (`w.Nodup`), this also characterizes weakly
   decreasing subsequences (`List.SortedGE`). Specializing to one-line words `List.ofFn σ` of
   permutations `σ : Equiv.Perm (Fin n)` under `TauCeti.rsk` identifies the first-row length
   `rowLen 0` and first-column length `colLen 0` of the RSK shape with the maximum lengths of
   strictly increasing and strictly decreasing subsequences of `σ`.

The proof of the decreasing subsequence theorem proceeds by showing that elementary Knuth
transformations preserve the set of strictly decreasing subsequence lengths in arbitrary two-sided
concatenation contexts, deducing that Schensted row insertion preserves these lengths down to the
bottom-to-top row reading word of the insertion tableau, where weakly increasing rows bound every
strictly decreasing subsequence by the row count while the strictly increasing first column attains
it.

## Main declarations

* `Schensted.rowBump_map_of_strictMono`, `Schensted.rowInsert_map_of_strictMono`,
  `Schensted.rowInsertIndex_map_of_strictMono`, `Schensted.robinsonSchensted_map_of_strictMono`,
  `Schensted.map_length_robinsonSchensted_fst_map_of_strictMono`,
  `Schensted.robinsonSchensted_map_of_strictMonoOn`,
  `Schensted.map_length_robinsonSchensted_fst_map_of_strictMonoOn`: equivariance of Schensted row
  bumping, tableau insertion, recording row indices, and `TauCeti.robinsonSchensted` under strictly
  increasing maps of linearly ordered alphabets (globally and on subsets containing the word).
* `Schensted.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst`: Schensted's
  longest decreasing subsequence theorem for general words.
* `Schensted.exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst`: weakly decreasing
  subsequence characterization for words without repeated letters.
* `Equiv.Perm.rowLen_ofPartition_rsk_apply`, `Equiv.Perm.rowLen_zero_ofPartition_rsk_apply`,
  `Equiv.Perm.colLen_zero_ofPartition_rsk_apply`: row and first-column lengths of the RSK partition
  shape in terms of word-level Robinson--Schensted insertion.
* `Equiv.Perm.exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk`,
  `Equiv.Perm.exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk`: longest increasing and
  decreasing subsequence characterizations for permutations `σ : Equiv.Perm (Fin n)` via the first
  row and first column of their RSK shape.
* `Schensted.robinsonSchensted_two_five_one_four_six_three`,
  `Schensted.exists_sortedGE_not_sortedGT_sublist_pair_one`,
  `Equiv.Perm.rsk_swap_zero_two_fin_four_subsequences`: concrete word and permutation benchmarks and
  sharpness witnesses.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics
  13 (1961), 179–191.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific Journal of
  Mathematics 34 (1970), 709–727.
* C. Greene, *An extension of Schensted's theorem*, Advances in Mathematics 14 (1974), 254–265.
* Agastya Goel, Simon Rubinstein-Salzedo, *RSK-Complete Cycle Decompositions*, arXiv:2301.07216
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped List

namespace Schensted

open List TauCeti

/-! ### Monotone alphabet transport under Schensted insertion -/

section MonotoneTransport

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {f : α → β}

/-- Single-row bumping commutes with any strictly increasing map between linearly ordered
alphabets. -/
theorem rowBump_map_of_strictMono (hf : StrictMono f) (x : α) (row : List α) :
    rowBump (f x) (row.map f) = ((rowBump x row).1.map f, (rowBump x row).2.map f) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases hxy : x < y
    · rw [map_cons, rowBump_cons_of_lt _ (hf hxy), rowBump_cons_of_lt _ hxy]
      rfl
    · have hyx : y ≤ x := not_lt.mp hxy
      rw [map_cons, rowBump_cons_of_le _ (hf.monotone hyx), rowBump_cons_of_le _ hyx, ih]
      rfl

/-- Schensted tableau row insertion commutes with any strictly increasing map between linearly
ordered alphabets. -/
theorem rowInsert_map_of_strictMono (hf : StrictMono f) (x : α) (rows : List (List α)) :
    rowInsert (f x) (rows.map (List.map f)) = (rowInsert x rows).map (List.map f) := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hbump := rowBump_map_of_strictMono hf x row
    have h1 : (rowBump (f x) (row.map f)).1 = (rowBump x row).1.map f :=
      congrArg Prod.fst hbump
    have h2 : (rowBump (f x) (row.map f)).2 = (rowBump x row).2.map f :=
      congrArg Prod.snd hbump
    cases hb : (rowBump x row).2 with
    | none =>
      rw [hb] at h2
      rw [map_cons, rowInsert_cons_of_eq_none _ h2, rowInsert_cons_of_eq_none _ hb, map_cons, h1]
    | some y =>
      rw [hb] at h2
      rw [map_cons, rowInsert_cons_of_eq_some _ h2, rowInsert_cons_of_eq_some _ hb, map_cons, h1,
        ih y]

/-- The row index at which Schensted insertion appends its new cell is invariant under any strictly
increasing map between linearly ordered alphabets. -/
theorem rowInsertIndex_map_of_strictMono (hf : StrictMono f) (x : α) (rows : List (List α)) :
    rowInsertIndex (f x) (rows.map (List.map f)) = rowInsertIndex x rows := by
  induction rows generalizing x with
  | nil => simp
  | cons row rows ih =>
    have h2 : (rowBump (f x) (row.map f)).2 = (rowBump x row).2.map f :=
      congrArg Prod.snd (rowBump_map_of_strictMono hf x row)
    cases hb : (rowBump x row).2 with
    | none =>
      rw [hb] at h2
      rw [map_cons, rowInsertIndex_cons_of_eq_none _ h2, rowInsertIndex_cons_of_eq_none _ hb]
    | some y =>
      rw [hb] at h2
      rw [map_cons, rowInsertIndex_cons_of_eq_some _ h2, rowInsertIndex_cons_of_eq_some _ hb, ih y]

/-- The word-level Robinson--Schensted correspondence commutes with any strictly increasing map
between linearly ordered alphabets: the insertion tableau is mapped entrywise and the recording word
is preserved identically. -/
theorem robinsonSchensted_map_of_strictMono (hf : StrictMono f) (w : List α) :
    robinsonSchensted (w.map f) =
      ((robinsonSchensted w).1.map (List.map f), (robinsonSchensted w).2) := by
  induction w using reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [map_append, map_singleton, robinsonSchensted_append_singleton,
      robinsonSchensted_append_singleton, ih, rowInsert_map_of_strictMono hf,
      rowInsertIndex_map_of_strictMono hf]

/-- Mapping a word through a strictly increasing map preserves the sequence of row lengths of its
Robinson--Schensted insertion tableau. -/
theorem map_length_robinsonSchensted_fst_map_of_strictMono (hf : StrictMono f) (w : List α) :
    ((robinsonSchensted (w.map f)).1).map List.length =
      (robinsonSchensted w).1.map List.length := by
  rw [robinsonSchensted_map_of_strictMono hf, map_map]
  simp [Function.comp_def]

/-- The word-level Robinson--Schensted correspondence commutes with any map `f` that is strictly
increasing on a set `s` containing all letters of `w`. -/
theorem robinsonSchensted_map_of_strictMonoOn {s : Set α} (w : List α)
    (hf : StrictMonoOn f s) (hw : ∀ x ∈ w, x ∈ s) :
    robinsonSchensted (w.map f) =
      ((robinsonSchensted w).1.map (List.map f), (robinsonSchensted w).2) := by
  let w' : List s := w.attach.map fun x ↦ ⟨x.val, hw x.val x.property⟩
  have hw_coe : w'.map Subtype.val = w := by
    simp [w', List.map_map, Function.comp_def]
  have hw_f : w'.map (fun x : s ↦ f x.val) = w.map f := by
    simp [w', List.map_map, Function.comp_def]
  have hf_sub : StrictMono (fun x : s ↦ f x.val) := fun a b hab ↦ hf a.property b.property hab
  have h1 := robinsonSchensted_map_of_strictMono
    (f := (Subtype.val : s → α)) (fun _ _ h ↦ h) w'
  have h2 := robinsonSchensted_map_of_strictMono hf_sub w'
  rw [hw_coe] at h1
  rw [hw_f] at h2
  rw [h2, h1]
  simp [List.map_map, Function.comp_def]

/-- Mapping a word `w` through a map `f` that is strictly increasing on a set `s` containing
all letters of `w` preserves the sequence of row lengths of its Robinson--Schensted insertion
tableau. -/
theorem map_length_robinsonSchensted_fst_map_of_strictMonoOn {s : Set α} (w : List α)
    (hf : StrictMonoOn f s) (hw : ∀ x ∈ w, x ∈ s) :
    ((robinsonSchensted (w.map f)).1).map List.length =
      (robinsonSchensted w).1.map List.length := by
  rw [robinsonSchensted_map_of_strictMonoOn w hf hw, map_map]
  simp [Function.comp_def]

end MonotoneTransport

/-! ### Knuth transformations and Schensted's longest decreasing subsequence theorem -/

section ListHelpers

variable {α : Type*}

private theorem sublist_three_cases {a b c : α} {m : List α} (hm : m <+ [a, b, c]) :
    m = [] ∨ m = [c] ∨ m = [b] ∨ m = [b, c] ∨
      m = [a] ∨ m = [a, c] ∨ m = [a, b] ∨ m = [a, b, c] := by
  rcases sublist_cons_iff.mp hm with hm₁ | ⟨m₁, rfl, hm₁⟩ <;>
    rcases sublist_cons_iff.mp hm₁ with hm₂ | ⟨m₂, rfl, hm₂⟩ <;>
    rcases sublist_cons_iff.mp hm₂ with hm₃ | ⟨m₃, rfl, hm₃⟩ <;>
    simp [sublist_nil.mp hm₃]

private theorem sublist_append_three {p u q s : List α} (hs : s <+ p ++ u ++ q) :
    ∃ sp m sq, s = sp ++ m ++ sq ∧ sp <+ p ∧ m <+ u ∧ sq <+ q := by
  obtain ⟨s₁, sq, rfl, hs₁, hsq⟩ := sublist_append_iff.mp hs
  obtain ⟨sp, m, rfl, hsp, hm⟩ := sublist_append_iff.mp hs₁
  exact ⟨sp, m, sq, rfl, hsp, hm, hsq⟩

/-- Bottom-to-top row reading word `R_{h-1} ++ ⋯ ++ R_0` of a list of tableau rows. -/
private def botUpReading (rows : List (List α)) : List α :=
  rows.reverse.flatten

private theorem botUpReading_nil : botUpReading ([] : List (List α)) = [] :=
  rfl

private theorem botUpReading_cons (row : List α) (rows : List (List α)) :
    botUpReading (row :: rows) = botUpReading rows ++ row := by
  simp [botUpReading]

/-- Reversed list of first-column entries of `rows`, read from bottom row to top row. -/
private def firstColRev : List (List α) → List α
  | [] => []
  | [] :: rows => firstColRev rows
  | (a :: _) :: rows => firstColRev rows ++ [a]

private theorem firstColRev_sublist_botUpReading (rows : List (List α)) :
    firstColRev rows <+ botUpReading rows := by
  induction rows with
  | nil => exact nil_sublist []
  | cons row rows ih =>
    cases row with
    | nil =>
      simpa [firstColRev, botUpReading_cons] using ih
    | cons a r =>
      rw [firstColRev, botUpReading_cons]
      exact ih.append ((nil_sublist r).cons_cons a)

private theorem length_firstColRev {rows : List (List α)} (hne : [] ∉ rows) :
    (firstColRev rows).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | nil => exact absurd mem_cons_self hne
    | cons a r =>
      simp [firstColRev, ih (fun h ↦ hne (mem_cons_of_mem _ h))]

end ListHelpers

section DecreasingSubsequence

variable {α : Type*} [LinearOrder α]

/-- Two words `u` and `v` have the same achievable strictly decreasing subsequence lengths. -/
private def SameLDS (u v : List α) : Prop :=
  ∀ k : ℕ, (∃ s, s <+ u ∧ s.SortedGT ∧ s.length = k) ↔
    (∃ s, s <+ v ∧ s.SortedGT ∧ s.length = k)

/-- Contextual equality of strictly decreasing subsequence lengths under arbitrary two-sided
concatenation `p ++ · ++ q`. -/
private def SameLDSCtx (u v : List α) : Prop :=
  ∀ p q : List α, SameLDS (p ++ u ++ q) (p ++ v ++ q)

private theorem SameLDSCtx.sameLDS {u v : List α} (h : SameLDSCtx u v) : SameLDS u v := by
  simpa using h [] []

private theorem SameLDSCtx.refl (u : List α) : SameLDSCtx u u :=
  fun _ _ _ ↦ Iff.rfl

private theorem SameLDSCtx.symm {u v : List α} (h : SameLDSCtx u v) : SameLDSCtx v u :=
  fun p q k ↦ (h p q k).symm

private theorem SameLDSCtx.trans {u v w : List α} (h₁ : SameLDSCtx u v) (h₂ : SameLDSCtx v w) :
    SameLDSCtx u w :=
  fun p q k ↦ (h₁ p q k).trans (h₂ p q k)

private theorem SameLDSCtx.append_left (l : List α) {u v : List α} (h : SameLDSCtx u v) :
    SameLDSCtx (l ++ u) (l ++ v) := by
  intro p q k
  simpa only [append_assoc] using h (p ++ l) q k

private theorem SameLDSCtx.append_right (r : List α) {u v : List α} (h : SameLDSCtx u v) :
    SameLDSCtx (u ++ r) (v ++ r) := by
  intro p q k
  simpa only [append_assoc] using h p (r ++ q) k

private theorem SameLDSCtx.cons (a : α) {u v : List α} (h : SameLDSCtx u v) :
    SameLDSCtx (a :: u) (a :: v) := by
  simpa using h.append_left [a]

private theorem sortedGT_append_three {l₁ l₂ l₃ : List α} :
    (l₁ ++ l₂ ++ l₃).SortedGT ↔
      l₁.SortedGT ∧ l₂.SortedGT ∧ l₃.SortedGT ∧
        (∀ a ∈ l₁, ∀ b ∈ l₂, b < a) ∧
        (∀ a ∈ l₁, ∀ c ∈ l₃, c < a) ∧
        (∀ b ∈ l₂, ∀ c ∈ l₃, c < b) := by
  simp only [sortedGT_append, mem_append]
  grind

/-- First elementary Knuth transformation: for `x < y ≤ z`, `[y, x, z]` and `[y, z, x]` have the
same strictly decreasing subsequence lengths in every two-sided context. -/
private theorem sameLDSCtx_knuth1 {x y z : α} (hxy : x < y) (hyz : y ≤ z) :
    SameLDSCtx [y, x, z] [y, z, x] := by
  intro p q k
  constructor
  · rintro ⟨s, hs, hsort, rfl⟩
    obtain ⟨sp, m, sq, rfl, hsp, hm, hsq⟩ := sublist_append_three hs
    obtain ⟨_, hm_s, _, _, _, _⟩ := sortedGT_append_three.mp hsort
    have hm' : m <+ [y, z, x] := by
      rcases sublist_three_cases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nil_sublist _
      · exact ((nil_sublist [x]).cons_cons z).cons y
      · exact (((nil_sublist []).cons_cons x).cons z).cons y
      · exfalso
        have hzx : z < x := (sortedGT_cons.mp hm_s).1 z mem_cons_self
        exact not_lt_of_ge (hxy.le.trans hyz) hzx
      · exact (nil_sublist [z, x]).cons_cons y
      · exfalso
        have hzy : z < y := (sortedGT_cons.mp hm_s).1 z mem_cons_self
        exact not_lt_of_ge hyz hzy
      · exact (((nil_sublist []).cons_cons x).cons z).cons_cons y
      · exfalso
        have hzx : z < x := (sortedGT_cons.mp (sortedGT_cons.mp hm_s).2).1 z mem_cons_self
        exact not_lt_of_ge (hxy.le.trans hyz) hzx
    exact ⟨sp ++ m ++ sq, (hsp.append hm').append hsq, hsort, rfl⟩
  · rintro ⟨s, hs, hsort, rfl⟩
    obtain ⟨sp, m, sq, rfl, hsp, hm, hsq⟩ := sublist_append_three hs
    obtain ⟨hsp_s, hm_s, hsq_s, hpm, hpq, hmq⟩ := sortedGT_append_three.mp hsort
    rcases sublist_three_cases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨sp ++ [] ++ sq, (hsp.append (nil_sublist _)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [x] ++ sq,
        (hsp.append (((nil_sublist [z]).cons_cons x).cons y)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [z] ++ sq,
        (hsp.append ((((nil_sublist []).cons_cons z).cons x).cons y)).append hsq, hsort, rfl⟩
    · -- Replace `[z, x]` by `[y, x]`.
      have hyx_sub : [y, x] <+ [y, x, z] := ((nil_sublist [z]).cons_cons x).cons_cons y
      have hyx_sort : [y, x].SortedGT := by simp [hxy, sortedGT_nil]
      refine ⟨sp ++ [y, x] ++ sq, (hsp.append hyx_sub).append hsq,
        sortedGT_append_three.mpr ⟨hsp_s, hyx_sort, hsq_s, ?_, hpq, ?_⟩, by simp⟩
      · intro a ha b hb
        rcases mem_cons.mp hb with rfl | hb
        · exact hyz.trans_lt (hpm a ha z mem_cons_self)
        · rw [mem_singleton.mp hb]
          exact hpm a ha x (mem_cons_of_mem _ mem_cons_self)
      · intro b hb c hc
        have hcx : c < x := hmq x (mem_cons_of_mem _ mem_cons_self) c hc
        rcases mem_cons.mp hb with rfl | hb
        · exact hcx.trans hxy
        · rwa [mem_singleton.mp hb]
    · exact ⟨sp ++ [y] ++ sq,
        (hsp.append ((nil_sublist [x, z]).cons_cons y)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [y, x] ++ sq,
        (hsp.append (((nil_sublist [z]).cons_cons x).cons_cons y)).append hsq, hsort, rfl⟩
    · exfalso
      have hzy : z < y := (sortedGT_cons.mp hm_s).1 z mem_cons_self
      exact not_lt_of_ge hyz hzy
    · exfalso
      have hzy : z < y := (sortedGT_cons.mp hm_s).1 z mem_cons_self
      exact not_lt_of_ge hyz hzy

/-- Second elementary Knuth transformation: for `x ≤ y < z`, `[x, z, y]` and `[z, x, y]` have the
same strictly decreasing subsequence lengths in every two-sided context. -/
private theorem sameLDSCtx_knuth2 {x y z : α} (hxy : x ≤ y) (hyz : y < z) :
    SameLDSCtx [x, z, y] [z, x, y] := by
  intro p q k
  constructor
  · rintro ⟨s, hs, hsort, rfl⟩
    obtain ⟨sp, m, sq, rfl, hsp, hm, hsq⟩ := sublist_append_three hs
    obtain ⟨_, hm_s, _, _, _, _⟩ := sortedGT_append_three.mp hsort
    have hm' : m <+ [z, x, y] := by
      rcases sublist_three_cases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nil_sublist _
      · exact (((nil_sublist []).cons_cons y).cons x).cons z
      · exact (nil_sublist [x, y]).cons_cons z
      · exact (((nil_sublist []).cons_cons y).cons x).cons_cons z
      · exact ((nil_sublist [y]).cons_cons x).cons z
      · exfalso
        have hyx : y < x := (sortedGT_cons.mp hm_s).1 y mem_cons_self
        exact not_lt_of_ge hxy hyx
      · exfalso
        have hzx : z < x := (sortedGT_cons.mp hm_s).1 z mem_cons_self
        exact not_lt_of_ge (hxy.trans hyz.le) hzx
      · exfalso
        have hzx : z < x := (sortedGT_cons.mp hm_s).1 z mem_cons_self
        exact not_lt_of_ge (hxy.trans hyz.le) hzx
    exact ⟨sp ++ m ++ sq, (hsp.append hm').append hsq, hsort, rfl⟩
  · rintro ⟨s, hs, hsort, rfl⟩
    obtain ⟨sp, m, sq, rfl, hsp, hm, hsq⟩ := sublist_append_three hs
    obtain ⟨hsp_s, hm_s, hsq_s, hpm, hpq, hmq⟩ := sortedGT_append_three.mp hsort
    rcases sublist_three_cases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨sp ++ [] ++ sq, (hsp.append (nil_sublist _)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [y] ++ sq,
        (hsp.append ((((nil_sublist []).cons_cons y).cons z).cons x)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [x] ++ sq,
        (hsp.append ((nil_sublist [z, y]).cons_cons x)).append hsq, hsort, rfl⟩
    · exfalso
      have hyx : y < x := (sortedGT_cons.mp hm_s).1 y mem_cons_self
      exact not_lt_of_ge hxy hyx
    · exact ⟨sp ++ [z] ++ sq,
        (hsp.append (((nil_sublist [y]).cons_cons z).cons x)).append hsq, hsort, rfl⟩
    · exact ⟨sp ++ [z, y] ++ sq,
        (hsp.append ((((nil_sublist []).cons_cons y).cons_cons z).cons x)).append hsq, hsort, rfl⟩
    · -- Replace `[z, x]` by `[z, y]`.
      have hzy_sub : [z, y] <+ [x, z, y] := (((nil_sublist []).cons_cons y).cons_cons z).cons x
      have hzy_sort : [z, y].SortedGT := by simp [hyz, sortedGT_nil]
      refine ⟨sp ++ [z, y] ++ sq, (hsp.append hzy_sub).append hsq,
        sortedGT_append_three.mpr ⟨hsp_s, hzy_sort, hsq_s, ?_, hpq, ?_⟩, by simp⟩
      · intro a ha b hb
        have hza : z < a := hpm a ha z mem_cons_self
        rcases mem_cons.mp hb with rfl | hb
        · exact hza
        · rw [mem_singleton.mp hb]
          exact hyz.trans hza
      · intro b hb c hc
        have hcx : c < x := hmq x (mem_cons_of_mem _ mem_cons_self) c hc
        rcases mem_cons.mp hb with rfl | hb
        · exact hcx.trans (hxy.trans_lt hyz)
        · rw [mem_singleton.mp hb]
          exact hcx.trans_le hxy
    · exfalso
      have hyx : y < x := (sortedGT_cons.mp (sortedGT_cons.mp hm_s).2).1 y mem_cons_self
      exact not_lt_of_ge hxy hyx

/-- Commuting a strictly smaller letter `x < y` leftward past a weakly increasing suffix `after` in
`(y :: after) ++ [x]`. -/
private theorem sameLDSCtx_comm_after {x y : α} {after : List α}
    (hsort : (y :: after).SortedLE) (hxy : x < y) :
    SameLDSCtx ((y :: after) ++ [x]) (y :: x :: after) := by
  induction after generalizing y with
  | nil => exact SameLDSCtx.refl [y, x]
  | cons z after ih =>
    obtain ⟨hy_all, hz_sort⟩ := sortedLE_cons.mp hsort
    have hyz : y ≤ z := hy_all z mem_cons_self
    have hstep1 : SameLDSCtx (y :: ((z :: after) ++ [x])) (y :: z :: x :: after) :=
      (ih hz_sort (hxy.trans_le hyz)).cons y
    have hstep2 : SameLDSCtx ([y, z, x] ++ after) ([y, x, z] ++ after) :=
      (sameLDSCtx_knuth1 hxy hyz).symm.append_right after
    simpa only [cons_append, nil_append] using hstep1.trans hstep2

/-- Commuting a bumped letter `y > x` leftward past a weakly increasing prefix `before` bounded by
`x` in `before ++ y :: x :: after`. -/
private theorem sameLDSCtx_comm_before {x y : α} {before : List α} (after : List α)
    (hsort : (before ++ [x]).SortedLE) (hxy : x < y) :
    SameLDSCtx (before ++ y :: x :: after) (y :: before ++ x :: after) := by
  induction before with
  | nil => exact SameLDSCtx.refl (y :: x :: after)
  | cons w before ih =>
    obtain ⟨hw_all, hb_sort⟩ := sortedLE_cons.mp (by simpa only [cons_append] using hsort)
    have hstep1 : SameLDSCtx (w :: (before ++ y :: x :: after))
        (w :: y :: (before ++ x :: after)) :=
      (ih hb_sort).cons w
    cases before with
    | nil =>
      have hwx : w ≤ x := hw_all x mem_cons_self
      have hstep2 : SameLDSCtx ([w, y, x] ++ after) ([y, w, x] ++ after) :=
        (sameLDSCtx_knuth2 hwx hxy).append_right after
      simpa only [cons_append, nil_append] using hstep1.trans hstep2
    | cons b bs =>
      have hwb : w ≤ b := hw_all b (mem_append_left _ mem_cons_self)
      have hbx : b ≤ x :=
        (sortedLE_cons.mp (by simpa only [cons_append] using hb_sort)).1 x
          (mem_append_right _ mem_cons_self)
      have hstep2 : SameLDSCtx ([w, y, b] ++ (bs ++ x :: after))
          ([y, w, b] ++ (bs ++ x :: after)) :=
        (sameLDSCtx_knuth2 hwb (hbx.trans_lt hxy)).append_right (bs ++ x :: after)
      simpa only [cons_append, nil_append] using hstep1.trans hstep2

/-- Single-row bump invariance: if inserting `x` into a weakly increasing row `row` bumps `y` and
leaves `row'`, then `row ++ [x]` and `y :: row'` are contextually LDS-equivalent. -/
private theorem sameLDSCtx_rowBump {x y : α} {row row' : List α} (hrow : row.SortedLE)
    (hbump : rowBump x row = (row', some y)) :
    SameLDSCtx (row ++ [x]) (y :: row') := by
  obtain ⟨before, after, rfl, rfl, hle, hxy⟩ := (rowBump_eq_some_iff x y row row').mp hbump
  obtain ⟨hbefore, hyafter, -⟩ := sortedLE_append.mp hrow
  have hbx_sort : (before ++ [x]).SortedLE :=
    sortedLE_append.mpr ⟨hbefore, sortedLE_cons.mpr ⟨by simp, sortedLE_nil⟩,
      fun z hz u hu ↦ mem_singleton.mp hu ▸ hle z hz⟩
  have h1 : SameLDSCtx (before ++ ((y :: after) ++ [x])) (before ++ y :: x :: after) :=
    (sameLDSCtx_comm_after hyafter hxy).append_left before
  have h2 : SameLDSCtx (before ++ y :: x :: after) (y :: before ++ x :: after) :=
    sameLDSCtx_comm_before after hbx_sort hxy
  simpa only [append_assoc, cons_append] using h1.trans h2

/-- Schensted row insertion into a semistandard tableau preserves strictly decreasing subsequence
lengths in every context relative to the bottom-to-top row reading word. -/
private theorem sameLDSCtx_rowInsert {rows : List (List α)} (hrows : rows.IsTableauRows) (x : α) :
    SameLDSCtx (botUpReading rows ++ [x]) (botUpReading (rowInsert x rows)) := by
  induction rows generalizing x with
  | nil =>
    rw [rowInsert_nil, botUpReading_cons, botUpReading_nil, nil_append]
    exact SameLDSCtx.refl [x]
  | cons row rows ih =>
    obtain ⟨_, hrow, _, hrows'⟩ := isTableauRows_cons.mp hrows
    cases hb : (rowBump x row).2 with
    | none =>
      have hle : ∀ z ∈ row, z ≤ x := (rowBump_snd_eq_none_iff x row).mp hb
      have hfst : (rowBump x row).1 = row ++ [x] :=
        congrArg Prod.fst (rowBump_of_forall_le x row hle)
      rw [rowInsert_cons_of_eq_none rows hb, hfst, botUpReading_cons, botUpReading_cons,
        append_assoc]
      exact SameLDSCtx.refl _
    | some y =>
      rw [rowInsert_cons_of_eq_some rows hb, botUpReading_cons, botUpReading_cons, append_assoc]
      have h1 : SameLDSCtx (botUpReading rows ++ (row ++ [x]))
          (botUpReading rows ++ (y :: (rowBump x row).1)) :=
        (sameLDSCtx_rowBump hrow (Prod.ext rfl hb)).append_left (botUpReading rows)
      have h2 : SameLDSCtx ((botUpReading rows ++ [y]) ++ (rowBump x row).1)
          (botUpReading (rowInsert y rows) ++ (rowBump x row).1) :=
        (ih hrows' y).append_right (rowBump x row).1
      have heq : botUpReading rows ++ (y :: (rowBump x row).1) =
          (botUpReading rows ++ [y]) ++ (rowBump x row).1 := by
        simp [append_assoc]
      exact h1.trans (heq ▸ h2)

/-- Every word `w` has the same achievable strictly decreasing subsequence lengths as the
bottom-to-top row reading word of its Robinson--Schensted insertion tableau. -/
private theorem sameLDS_robinsonSchensted (w : List α) :
    SameLDS w (botUpReading (robinsonSchensted w).1) := by
  suffices SameLDSCtx w (botUpReading (robinsonSchensted w).1) from this.sameLDS
  induction w using reverseRecOn with
  | nil =>
    rw [robinsonSchensted_nil, botUpReading_nil]
    exact SameLDSCtx.refl ([] : List α)
  | append_singleton w x ih =>
    rw [robinsonSchensted_append_singleton]
    exact (ih.append_right [x]).trans
      (sameLDSCtx_rowInsert (isTableauRows_robinsonSchensted_fst w) x)

/-- A list that is simultaneously weakly increasing and strictly decreasing has length at most
`1`. -/
private theorem length_le_one_of_sortedLE_of_sortedGT {s : List α} (hle : s.SortedLE)
    (hgt : s.SortedGT) : s.length ≤ 1 := by
  rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩
  · simp
  · simp
  · exfalso
    have hab : a ≤ b := (sortedLE_cons.mp hle).1 b mem_cons_self
    have hba : b < a := (sortedGT_cons.mp hgt).1 b mem_cons_self
    exact not_lt_of_ge hab hba

/-- Upper bound: any strictly decreasing subsequence of `botUpReading rows` for a semistandard
tableau `rows` has length at most `rows.length`. -/
private theorem length_le_of_sublist_botUpReading_of_sortedGT {rows : List (List α)}
    (hrows : rows.IsTableauRows) {s : List α} (hs : s <+ botUpReading rows) (hsort : s.SortedGT) :
    s.length ≤ rows.length := by
  induction rows generalizing s with
  | nil =>
    rw [botUpReading_nil] at hs
    rw [sublist_nil.mp hs]
    exact le_rfl
  | cons row rows ih =>
    obtain ⟨_, hrow, _, hrows'⟩ := isTableauRows_cons.mp hrows
    rw [botUpReading_cons] at hs
    obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := sublist_append_iff.mp hs
    obtain ⟨hs₁_gt, hs₂_gt, _⟩ := sortedGT_append.mp hsort
    have h₁ : s₁.length ≤ rows.length := ih hrows' hs₁ hs₁_gt
    have hs₂_le : s₂.SortedLE := (hrow.pairwise.sublist hs₂).sortedLE
    have h₂ : s₂.length ≤ 1 := length_le_one_of_sortedLE_of_sortedGT hs₂_le hs₂_gt
    rw [length_append, length_cons]
    omega

private theorem lt_of_mem_firstColRev {a : α} {r : List α} {rows : List (List α)}
    (hrows : rows.IsTableauRows) (hab : (a :: r).IsRowAbove (rows.headD [])) :
    ∀ b ∈ firstColRev rows, a < b := by
  induction rows generalizing a r with
  | nil => simp [firstColRev]
  | cons row₁ rows₁ ih =>
    obtain ⟨hne₁, _, hab₁, hrows₁⟩ := isTableauRows_cons.mp hrows
    cases row₁ with
    | nil => exact absurd rfl hne₁
    | cons b₁ r₁ =>
      have hab₀ : a < b₁ := by
        have h0 := hab.getElem_lt 0 (by simp) (by simp)
        simpa using h0
      intro c hc
      rw [firstColRev, mem_append, mem_singleton] at hc
      rcases hc with hc | rfl
      · exact hab₀.trans (ih hrows₁ hab₁ c hc)
      · exact hab₀

private theorem sortedGT_firstColRev {rows : List (List α)} (hrows : rows.IsTableauRows) :
    (firstColRev rows).SortedGT := by
  induction rows with
  | nil => exact sortedGT_nil
  | cons row rows ih =>
    obtain ⟨hne, _, hab, hrows'⟩ := isTableauRows_cons.mp hrows
    cases row with
    | nil => exact absurd rfl hne
    | cons a r =>
      rw [firstColRev, sortedGT_append]
      refine ⟨ih hrows', sortedGT_cons.mpr ⟨by simp, sortedGT_nil⟩, fun b hb c hc ↦ ?_⟩
      rw [mem_singleton.mp hc]
      exact lt_of_mem_firstColRev hrows' hab b hb

private theorem exists_sortedGT_sublist_botUpReading_iff {rows : List (List α)}
    (hrows : rows.IsTableauRows) (n : ℕ) :
    (∃ s, s <+ botUpReading rows ∧ s.SortedGT ∧ s.length = n) ↔ n ≤ rows.length := by
  constructor
  · rintro ⟨s, hs, hsort, rfl⟩
    exact length_le_of_sublist_botUpReading_of_sortedGT hrows hs hsort
  · intro hn
    refine ⟨(firstColRev rows).take n,
      (take_sublist n _).trans (firstColRev_sublist_botUpReading rows),
      ((sortedGT_firstColRev hrows).pairwise.sublist (take_sublist n _)).sortedGT, ?_⟩
    rw [length_take_of_le (by rw [length_firstColRev hrows.nil_notMem]; exact hn)]

/-- **Schensted's longest decreasing subsequence theorem**: a word `w` over a linearly ordered
alphabet contains a strictly decreasing subsequence of length `n` if and only if `n` is at most the
number of rows of its Robinson--Schensted insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst
    (w : List α) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = n) ↔
      n ≤ (robinsonSchensted w).1.length := by
  rw [sameLDS_robinsonSchensted w n]
  exact exists_sortedGT_sublist_botUpReading_iff (isTableauRows_robinsonSchensted_fst w) n

/-- For a word `w` without repeated letters, `w` contains a weakly decreasing subsequence of length
`n` if and only if `n` is at most the number of rows of its Robinson--Schensted insertion
tableau. -/
theorem exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst
    (w : List α) (hw : w.Nodup) (n : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGE ∧ s.length = n) ↔
      n ≤ (robinsonSchensted w).1.length := by
  rw [← exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst]
  constructor
  · rintro ⟨s, hs, hsort, hlen⟩
    exact ⟨s, hs, hsort.sortedGT_of_nodup (hw.sublist hs), hlen⟩
  · rintro ⟨s, hs, hsort, hlen⟩
    exact ⟨s, hs, hsort.sortedGE, hlen⟩

end DecreasingSubsequence

end Schensted

/-! ### Specialization to permutations under RSK -/

namespace Equiv.Perm

open List TauCeti Schensted

/-- Row `i` of the RSK partition shape of a permutation `σ` has the length of row `i` of the
word-level insertion tableau of `List.ofFn σ`. -/
theorem rowLen_ofPartition_rsk_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen i =
      ((TauCeti.robinsonSchensted (List.ofFn σ)).1.getD i []).length := by
  rw [← YoungDiagram.getD_rowLens, rowLens_ofPartition_rsk_apply]
  exact List.getD_map _ [] List.length

/-- The first-row length `rowLen 0` of the RSK partition shape of `σ` equals the length of the
first row of the word-level insertion tableau of `List.ofFn σ`. -/
theorem rowLen_zero_ofPartition_rsk_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 =
      ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length := by
  rw [rowLen_ofPartition_rsk_apply]
  cases (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> rfl

/-- The first-column length `colLen 0` (number of rows) of the RSK partition shape of `σ` equals
the number of rows of the word-level insertion tableau of `List.ofFn σ`. -/
theorem colLen_zero_ofPartition_rsk_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 =
      (TauCeti.robinsonSchensted (List.ofFn σ)).1.length := by
  rw [← YoungDiagram.length_rowLens, rowLens_ofPartition_rsk_apply, List.length_map]

/-- **Schensted's longest increasing subsequence theorem for permutations**: the one-line word
`List.ofFn σ` of `σ : Equiv.Perm (Fin n)` contains a strictly increasing subsequence of length `k`
if and only if `k` is at most the first-row length `rowLen 0` of the RSK shape of `σ`. -/
theorem exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ s, s <+ List.ofFn σ ∧ s.SortedLT ∧ s.length = k) ↔
      k ≤ (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
  rw [rowLen_zero_ofPartition_rsk_apply,
    TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective) k]

/-- **Schensted's longest decreasing subsequence theorem for permutations**: the one-line word
`List.ofFn σ` of `σ : Equiv.Perm (Fin n)` contains a strictly decreasing subsequence of length `k`
if and only if `k` is at most the first-column length `colLen 0` of the RSK shape of `σ`. -/
theorem exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    (∃ s, s <+ List.ofFn σ ∧ s.SortedGT ∧ s.length = k) ↔
      k ≤ (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).colLen 0 := by
  rw [colLen_zero_ofPartition_rsk_apply,
    Schensted.exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst (List.ofFn σ) k]

end Equiv.Perm

/-! ### Concrete benchmarks and sharpness witnesses -/

namespace Schensted

open List TauCeti

section Benchmarks

private theorem rowInsert_cons_elim {α : Type*} [LinearOrder α] (x : α) (row : List α)
    (rows : List (List α)) :
    rowInsert x (row :: rows) =
      (rowBump x row).1 :: (rowBump x row).2.elim rows (rowInsert · rows) := by
  cases hb : (rowBump x row).2 with
  | none => exact rowInsert_cons_of_eq_none rows hb
  | some y => exact rowInsert_cons_of_eq_some rows hb

private theorem rowInsertIndex_cons_elim {α : Type*} [LinearOrder α] (x : α) (row : List α)
    (rows : List (List α)) :
    rowInsertIndex x (row :: rows) =
      (rowBump x row).2.elim 0 (rowInsertIndex · rows + 1) := by
  cases hb : (rowBump x row).2 with
  | none => exact rowInsertIndex_cons_of_eq_none rows hb
  | some y => exact rowInsertIndex_cons_of_eq_some rows hb

/-- Concrete benchmark on `w = [2, 5, 1, 4, 6, 3]`: its insertion tableau has `3` rows
`[[1, 3, 6], [2, 4], [5]]` and recording word `[0, 0, 1, 1, 0, 2]`, its strictly decreasing
subsequence lengths are precisely `k ≤ 3`, and transporting by `t ↦ 2 * t + 1` maps the tableau
entrywise while preserving the recording word. -/
theorem robinsonSchensted_two_five_one_four_six_three :
    robinsonSchensted [2, 5, 1, 4, 6, 3] =
        ([[1, 3, 6], [2, 4], [5]], [0, 0, 1, 1, 0, 2]) ∧
      robinsonSchensted [5, 11, 3, 9, 13, 7] =
        ([[3, 7, 13], [5, 9], [11]], [0, 0, 1, 1, 0, 2]) ∧
      ∀ k : ℕ, (∃ s, s <+ [2, 5, 1, 4, 6, 3] ∧ s.SortedGT ∧ s.length = k) ↔ k ≤ 3 := by
  have hw : robinsonSchensted [2, 5, 1, 4, 6, 3] =
      ([[1, 3, 6], [2, 4], [5]], [0, 0, 1, 1, 0, 2]) := by
    rw [show ([2, 5, 1, 4, 6, 3] : List ℕ) =
        ((((([] ++ [2]) ++ [5]) ++ [1]) ++ [4]) ++ [6]) ++ [3] from rfl]
    simp only [robinsonSchensted_append_singleton, robinsonSchensted_nil]
    simp [rowInsert_cons_elim, rowInsertIndex_cons_elim, rowBump_cons]
  have hf : StrictMono (fun t : ℕ ↦ 2 * t + 1) := fun _ _ h ↦ by dsimp only; omega
  have hmap : robinsonSchensted ([2, 5, 1, 4, 6, 3].map (fun t : ℕ ↦ 2 * t + 1)) =
      ([[3, 7, 13], [5, 9], [11]], [0, 0, 1, 1, 0, 2]) := by
    rw [robinsonSchensted_map_of_strictMono hf, hw]
    rfl
  refine ⟨hw, by simpa using hmap, fun k ↦ ?_⟩
  rw [exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst, hw]
  rfl

/-- Sharpness witness for `Nodup` in
`Schensted.exists_sortedGE_sublist_length_iff_le_length_robinsonSchensted_fst`: the repeated-letter
word `[1, 1]` has `1` insertion-tableau row and no strictly decreasing subsequence of length `2`,
yet admits `[1, 1]` as a weakly decreasing subsequence of length `2`. -/
theorem exists_sortedGE_not_sortedGT_sublist_pair_one :
    (robinsonSchensted ([1, 1] : List ℕ)).1.length = 1 ∧
      ¬ (∃ s, s <+ ([1, 1] : List ℕ) ∧ s.SortedGT ∧ s.length = 2) ∧
      ∃ s, s <+ ([1, 1] : List ℕ) ∧ s.SortedGE ∧ s.length = 2 := by
  have hlen : (robinsonSchensted ([1, 1] : List ℕ)).1.length = 1 := by
    rw [show ([1, 1] : List ℕ) = ([] ++ [1]) ++ [1] from rfl]
    simp only [robinsonSchensted_append_singleton, robinsonSchensted_nil]
    simp [rowInsert_cons_elim]
  refine ⟨hlen, ?_, ⟨[1, 1], List.Sublist.refl _, by decide, rfl⟩⟩
  rw [exists_sortedGT_sublist_length_iff_le_length_robinsonSchensted_fst, hlen]
  omega

end Benchmarks

end Schensted

namespace Equiv.Perm

/-- Asymmetric permutation benchmark on `Equiv.swap (0 : Fin 4) 2` (one-line word `[2, 1, 0, 3]`):
its RSK shape `(2, 1, 1)` has `rowLen 0 = 2` and `colLen 0 = 3`, separating maximum strictly
increasing subsequence length `2` from maximum strictly decreasing subsequence length `3`. -/
theorem rsk_swap_zero_two_fin_four_subsequences :
    (YoungDiagram.ofPartition (TauCeti.rsk 4 (Equiv.swap 0 2)).1).rowLen 0 = 2 ∧
      (YoungDiagram.ofPartition (TauCeti.rsk 4 (Equiv.swap 0 2)).1).colLen 0 = 3 ∧
      (∀ k : ℕ,
        (∃ s, s <+ List.ofFn (Equiv.swap (0 : Fin 4) 2) ∧ s.SortedLT ∧ s.length = k) ↔ k ≤ 2) ∧
      ∀ k : ℕ,
        (∃ s, s <+ List.ofFn (Equiv.swap (0 : Fin 4) 2) ∧ s.SortedGT ∧ s.length = k) ↔ k ≤ 3 := by
  have hofFn : List.ofFn (Equiv.swap (0 : Fin 4) 2) = [2, 1, 0, 3] := by decide
  have hrs : TauCeti.robinsonSchensted ([2, 1, 0, 3] : List (Fin 4)) =
      ([[0, 3], [1], [2]], [0, 1, 2, 0]) := by
    rw [show ([2, 1, 0, 3] : List (Fin 4)) = ((([] ++ [2]) ++ [1]) ++ [0]) ++ [3] from rfl]
    simp only [TauCeti.robinsonSchensted_append_singleton, TauCeti.robinsonSchensted_nil]
    simp [Schensted.rowInsert_cons_elim, Schensted.rowInsertIndex_cons_elim, TauCeti.rowBump_cons]
  have hrow : (YoungDiagram.ofPartition (TauCeti.rsk 4 (Equiv.swap 0 2)).1).rowLen 0 = 2 := by
    rw [rowLen_zero_ofPartition_rsk_apply, hofFn, hrs]
    rfl
  have hcol : (YoungDiagram.ofPartition (TauCeti.rsk 4 (Equiv.swap 0 2)).1).colLen 0 = 3 := by
    rw [colLen_zero_ofPartition_rsk_apply, hofFn, hrs]
    rfl
  refine ⟨hrow, hcol, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [exists_sortedLT_sublist_ofFn_iff_le_rowLen_zero_rsk, hrow]
  · rw [exists_sortedGT_sublist_ofFn_iff_le_colLen_zero_rsk, hcol]

end Equiv.Perm
