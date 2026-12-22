module

public import PaperLib.Combinatorics.Words.PrefixOrder
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.List.Sublists

/-!
# k-Subsequence Universal Words and Hebrard's Arch Factorisation

This module develops the theory of $k$-subsequence universal words over an alphabet $\alpha$,
minimal $1$-subsequence universal words (arches), greedy left-to-right arch factorisations, and
Hebrard's characterisation of $k$-subsequence universality by arch count.

## Main declarations

- `List.IsSubsequenceUniversal`, `List.isSubsequenceUniversal_def`,
  `List.isSubsequenceUniversal_iff`, `List.isSubsequenceUniversal_zero`,
  `List.isSubsequenceUniversal_one_iff`, `List.IsSubsequenceUniversal.anti_left`,
  `List.IsSubsequenceUniversal.of_sublist`, `List.IsSubsequenceUniversal.append_of_add`,
  `List.IsSubsequenceUniversal.length_ge`, `List.not_isSubsequenceUniversal_nil_of_pos`:
  $k$-subsequence universality predicate on `List α` and its closure, monotonicity, and length
  bounds.
- `List.IsArch`, `List.isArch_def`, `List.isArch_iff`, `List.isArch_iff_exists_snoc`,
  `List.IsArch.length_ge`, `List.IsArch.ne_nil`, `List.IsArch.eq_of_isPrefix`:
  arches (prefix-minimal $1$-subsequence universal words) and their last-letter uniqueness
  characterisation.
- `List.firstArchSplit`, `List.firstArchSplit_eq_some_iff`, `List.firstArchSplit_eq_none_iff`,
  `List.archFactorisation`, `List.archFactorisation_spec`, `List.archFactorisation_unique`:
  canonical greedy arch factorisation of a finite word and its uniqueness.
- `List.isSubsequenceUniversal_succ_iff_exists_arch_append`,
  `List.isSubsequenceUniversal_iff_le_length_archFactorisation`:
  inductive decomposition and Hebrard's theorem equating $k$-subsequence universality with having
  at least $k$ arches in the canonical arch factorisation.

## References

* Duncan Adamson, *Ranking and Unranking k-subsequence universal words*, arXiv:2304.04583 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace List

section Universality

variable {α : Type*}

/-- A finite word `w : List α` is `k`-subsequence universal over an alphabet `α` if every word
`v : List α` of length `k` occurs as a subsequence (`v <+ w`) of `w`. -/
@[expose] def IsSubsequenceUniversal (k : ℕ) (w : List α) : Prop :=
  ∀ v : List α, v.length = k → v <+ w

/-- Definitional unfolding of `List.IsSubsequenceUniversal`. -/
theorem isSubsequenceUniversal_def (k : ℕ) (w : List α) :
    IsSubsequenceUniversal k w = (∀ v : List α, v.length = k → v <+ w) :=
  rfl

/-- Equivalence characterization of `List.IsSubsequenceUniversal`. -/
theorem isSubsequenceUniversal_iff {k : ℕ} {w : List α} :
    IsSubsequenceUniversal k w ↔ ∀ v : List α, v.length = k → v <+ w :=
  Iff.rfl

/-- Every word `w` is `0`-subsequence universal, as the empty list is a subsequence of `w`. -/
@[simp]
theorem isSubsequenceUniversal_zero (w : List α) : IsSubsequenceUniversal 0 w := by
  intro v hv
  cases v with
  | nil => exact nil_sublist w
  | cons _ _ => simp at hv

/-- A word `w` is `1`-subsequence universal if and only if every symbol of `α` appears in `w`. -/
theorem isSubsequenceUniversal_one_iff {w : List α} :
    IsSubsequenceUniversal 1 w ↔ ∀ a : α, a ∈ w := by
  constructor
  · intro hw a
    exact singleton_sublist.mp (hw [a] rfl)
  · intro ha v hv
    rcases length_eq_one_iff.mp hv with ⟨a, rfl⟩
    exact singleton_sublist.mpr (ha a)

/-- If `w` is `k`-subsequence universal and `j ≤ k`, then `w` is `j`-subsequence universal. -/
theorem IsSubsequenceUniversal.anti_left {j k : ℕ} (hjk : j ≤ k) {w : List α}
    (hw : IsSubsequenceUniversal k w) : IsSubsequenceUniversal j w := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact hw
  · intro v hv
    rcases isEmpty_or_nonempty α with hemp | ⟨⟨a⟩⟩
    · cases v with
      | nil => exact nil_sublist w
      | cons x _ => exact False.elim (hemp.false x)
    · have hlen : (v ++ replicate (k - j) a).length = k := by simp [hv]; omega
      exact (sublist_append_left v (replicate (k - j) a)).trans (hw _ hlen)

/-- Subsequence universality is upward closed under the subsequence relation on `w`. -/
theorem IsSubsequenceUniversal.of_sublist {k : ℕ} {w₁ w₂ : List α} (hsub : w₁ <+ w₂)
    (hw : IsSubsequenceUniversal k w₁) : IsSubsequenceUniversal k w₂ :=
  fun v hv ↦ (hw v hv).trans hsub

/-- Concatenating a `k₁`-subsequence universal word and a `k₂`-subsequence universal word yields
a `(k₁ + k₂)`-subsequence universal word. -/
theorem IsSubsequenceUniversal.append_of_add {k₁ k₂ : ℕ} {w₁ w₂ : List α}
    (h₁ : IsSubsequenceUniversal k₁ w₁) (h₂ : IsSubsequenceUniversal k₂ w₂) :
    IsSubsequenceUniversal (k₁ + k₂) (w₁ ++ w₂) := by
  intro v hv
  have htake : (v.take k₁).length = k₁ := length_take_of_le (by omega)
  simpa [take_append_drop] using
    (h₁ (v.take k₁) htake).append (h₂ (v.drop k₁) (by simp [hv]))

/-- Over a nonempty alphabet, the empty word is not `k`-subsequence universal for any `k ≥ 1`. -/
theorem not_isSubsequenceUniversal_nil_of_pos [Nonempty α] {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSubsequenceUniversal k ([] : List α) := by
  intro hw
  obtain ⟨a⟩ := ‹Nonempty α›
  have hsub : replicate k a <+ ([] : List α) := hw (replicate k a) length_replicate
  have hlen := hsub.length_le
  simp at hlen
  omega

/-- An **arch** over an alphabet `α` is a `1`-subsequence universal word `w` such that no strict
prefix of `w` is `1`-subsequence universal. -/
@[expose] def IsArch (w : List α) : Prop :=
  IsSubsequenceUniversal 1 w ∧ ∀ u : List α, StrictPrefix u w → ¬ IsSubsequenceUniversal 1 u

/-- Definitional unfolding of `List.IsArch`. -/
theorem isArch_def (w : List α) :
    IsArch w =
      (IsSubsequenceUniversal 1 w ∧
        ∀ u : List α, StrictPrefix u w → ¬ IsSubsequenceUniversal 1 u) :=
  rfl

/-- Equivalence characterization of `List.IsArch`. -/
theorem isArch_iff {w : List α} :
    IsArch w ↔
      IsSubsequenceUniversal 1 w ∧
        ∀ u : List α, StrictPrefix u w → ¬ IsSubsequenceUniversal 1 u :=
  Iff.rfl

/-- Every arch `w` over a finite alphabet `α` has length at least `Fintype.card α`. -/
theorem IsArch.length_ge [Fintype α] {w : List α} (hw : IsArch w) : Fintype.card α ≤ w.length := by
  classical
  have hall : ∀ a : α, a ∈ w := isSubsequenceUniversal_one_iff.mp hw.1
  calc Fintype.card α = (Finset.univ : Finset α).card := rfl
    _ ≤ w.toFinset.card := Finset.card_le_card fun a _ ↦ mem_toFinset.mpr (hall a)
    _ ≤ w.length := toFinset_card_le w

/-- Over a nonempty alphabet, every arch is nonempty. -/
theorem IsArch.ne_nil [Nonempty α] {w : List α} (hw : IsArch w) : w ≠ [] := by
  intro hnil
  subst hnil
  exact not_isSubsequenceUniversal_nil_of_pos (le_refl 1) hw.1

private lemma strictPrefix_append_singleton_iff {u p : List α} {a : α} :
    StrictPrefix u (p ++ [a]) ↔ u = p ∨ StrictPrefix u p := by
  constructor
  · rintro ⟨⟨t, ht⟩, hne⟩
    cases t using List.reverseRecOn with
    | nil =>
      simp only [append_nil] at ht
      exact absurd ht hne
    | append_singleton t' b =>
      rw [← append_assoc] at ht
      have heq := append_inj_left' ht (by simp)
      rcases eq_or_ne u p with rfl | hup
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨t', heq⟩, hup⟩
  · rintro (rfl | ⟨⟨t, ht⟩, hne⟩)
    · exact ⟨⟨[a], rfl⟩, by simp⟩
    · refine ⟨⟨t ++ [a], by rw [← append_assoc, ht]⟩, fun heq ↦ ?_⟩
      have hlen : u.length = (p ++ [a]).length := congrArg length heq
      have hle : u.length ≤ p.length := by rw [← ht, length_append]; exact Nat.le_add_right _ _
      simp at hlen
      omega

/-- An arch over a nonempty alphabet is equivalently a `1`-subsequence universal word of the form
`p ++ [a]` whose final symbol `a` does not occur in `p`. -/
theorem isArch_iff_exists_snoc [Nonempty α] {w : List α} :
    IsArch w ↔
      IsSubsequenceUniversal 1 w ∧ ∃ (p : List α) (a : α), w = p ++ [a] ∧ a ∉ p := by
  constructor
  · intro hw
    refine ⟨hw.1, ?_⟩
    cases w using List.reverseRecOn with
    | nil => exact absurd rfl hw.ne_nil
    | append_singleton p a =>
      refine ⟨p, a, rfl, fun ha_in ↦ ?_⟩
      have hsp : StrictPrefix p (p ++ [a]) := ⟨⟨[a], rfl⟩, by simp⟩
      apply hw.2 p hsp
      rw [isSubsequenceUniversal_one_iff]
      intro b
      have hb : b ∈ p ++ [a] := isSubsequenceUniversal_one_iff.mp hw.1 b
      rcases mem_append.mp hb with hbp | hba
      · exact hbp
      · simp only [mem_singleton] at hba
        rwa [hba]
  · rintro ⟨hw1, p, a, rfl, ha_not⟩
    refine ⟨hw1, fun u hsp hu1 ↦ ?_⟩
    have hp_pref : u <+: p := by
      rcases strictPrefix_append_singleton_iff.mp hsp with rfl | hsp'
      · exact prefix_rfl
      · exact hsp'.isPrefix
    have ha_in_u : a ∈ u := isSubsequenceUniversal_one_iff.mp hu1 a
    exact ha_not (hp_pref.mem ha_in_u)

/-- Prefix-incomparability of arches: if `u` and `w` are both arches and `u <+: w`, then `u = w`. -/
theorem IsArch.eq_of_isPrefix {u w : List α} (hu : IsArch u) (hw : IsArch w) (hp : u <+: w) :
    u = w := by
  by_contra hne
  exact hw.2 u ⟨hp, hne⟩ hu.1

private lemma isSubsequenceUniversal_one_iff_card_toFinset [Fintype α] [DecidableEq α]
    {w : List α} :
    IsSubsequenceUniversal 1 w ↔ w.toFinset.card = Fintype.card α := by
  rw [isSubsequenceUniversal_one_iff]
  constructor
  · intro hall
    have heq : w.toFinset = Finset.univ := by
      ext a
      simp [hall a]
    rw [heq, Finset.card_univ]
  · intro hcard a
    have heq : w.toFinset = Finset.univ :=
      Finset.eq_univ_of_card w.toFinset hcard
    have hmem : a ∈ w.toFinset := by rw [heq]; exact Finset.mem_univ a
    exact mem_toFinset.mp hmem

/-- Greedy extraction of the shortest `1`-subsequence universal prefix `(a, r)` of `w`, returning
`some (a, r)` with `w = a ++ r` and `IsArch a` when `w` is `1`-subsequence universal, and `none`
otherwise. -/
def firstArchSplit [Fintype α] [DecidableEq α] (w : List α) : Option (List α × List α) :=
  let rec go : List α → List α → Finset α → Option (List α × List α)
    | [], acc, seen =>
      if seen.card = Fintype.card α then some (acc, []) else none
    | x :: xs, acc, seen =>
      if seen.card = Fintype.card α then some (acc, x :: xs)
      else go xs (acc ++ [x]) (insert x seen)
  go w [] ∅

private lemma firstArchSplit_go_spec [Fintype α] [DecidableEq α] (xs acc : List α)
    (seen : Finset α) (hseen : seen = acc.toFinset)
    (hnot : ∀ u : List α, StrictPrefix u acc → ¬ IsSubsequenceUniversal 1 u) :
    (∀ a r : List α, firstArchSplit.go xs acc seen = some (a, r) →
      acc ++ xs = a ++ r ∧ IsArch a) ∧
    (firstArchSplit.go xs acc seen = none → ¬ IsSubsequenceUniversal 1 (acc ++ xs)) := by
  induction xs generalizing acc seen with
  | nil =>
    rw [firstArchSplit.go]
    split_ifs with hcard
    · refine ⟨fun a r h ↦ ?_, fun h ↦ by simp at h⟩
      have heq : (acc, ([] : List α)) = (a, r) := Option.some.inj h
      cases heq
      refine ⟨rfl, ?_, hnot⟩
      rw [isSubsequenceUniversal_one_iff_card_toFinset, ← hseen]
      exact hcard
    · refine ⟨fun a r h ↦ by simp at h, fun _ h1 ↦ ?_⟩
      rw [append_nil, isSubsequenceUniversal_one_iff_card_toFinset, ← hseen] at h1
      exact hcard h1
  | cons x xs ih =>
    rw [firstArchSplit.go]
    split_ifs with hcard
    · refine ⟨fun a r h ↦ ?_, fun h ↦ by simp at h⟩
      have heq : (acc, x :: xs) = (a, r) := Option.some.inj h
      cases heq
      refine ⟨rfl, ?_, hnot⟩
      rw [isSubsequenceUniversal_one_iff_card_toFinset, ← hseen]
      exact hcard
    · have hseen' : insert x seen = (acc ++ [x]).toFinset := by
        ext y
        simp [hseen]
      have hnot' : ∀ u : List α, StrictPrefix u (acc ++ [x]) → ¬ IsSubsequenceUniversal 1 u := by
        intro u hsp
        rcases strictPrefix_append_singleton_iff.mp hsp with rfl | hsp'
        · rw [isSubsequenceUniversal_one_iff_card_toFinset, ← hseen]
          exact hcard
        · exact hnot u hsp'
      have hrec := ih (acc ++ [x]) (insert x seen) hseen' hnot'
      simpa [append_assoc] using hrec

/-- `firstArchSplit w = some (a, r)` holds if and only if `w = a ++ r` and `a` is an arch. -/
theorem firstArchSplit_eq_some_iff [Fintype α] [DecidableEq α] {w a r : List α} :
    firstArchSplit w = some (a, r) ↔ w = a ++ r ∧ IsArch a := by
  unfold firstArchSplit
  have hspec := firstArchSplit_go_spec w [] ∅ (by simp) (fun u hsp ↦
    absurd hsp.length_lt (by simp))
  constructor
  · exact hspec.1 a r
  · rintro ⟨hcat, ha⟩
    cases hres : firstArchSplit.go w [] ∅ with
    | none =>
      exact absurd (ha.1.of_sublist (hcat ▸ sublist_append_left a r)) (hspec.2 hres)
    | some p =>
      obtain ⟨hcat', ha'⟩ := hspec.1 p.1 p.2 hres
      have hlen_eq : p.1.length = a.length := by
        rcases le_total p.1.length a.length with hle | hle
        · have hp : p.1 <+: a := by
            have htk := congrArg (take p.1.length) (hcat'.symm.trans hcat)
            rw [take_left, take_append_of_le_length hle] at htk
            refine ⟨a.drop p.1.length, ?_⟩
            conv_rhs => rw [← take_append_drop p.1.length a]
            rw [← htk]
          rw [ha'.eq_of_isPrefix ha hp]
        · have hp : a <+: p.1 := by
            have htk := congrArg (take a.length) (hcat.symm.trans hcat')
            rw [take_left, take_append_of_le_length hle] at htk
            refine ⟨p.1.drop a.length, ?_⟩
            conv_rhs => rw [← take_append_drop a.length p.1]
            rw [← htk]
          rw [ha.eq_of_isPrefix ha' hp]
      have h1 : p.1 = a := by
        have := congrArg (take a.length) (hcat'.symm.trans hcat)
        simpa [hlen_eq, take_left] using this
      have h2 : p.2 = r := append_cancel_left (hcat'.symm.trans (hcat.trans (by rw [h1])))
      rw [← h1, ← h2]

/-- `firstArchSplit w = none` holds if and only if `w` is not `1`-subsequence universal. -/
theorem firstArchSplit_eq_none_iff [Fintype α] [DecidableEq α] {w : List α} :
    firstArchSplit w = none ↔ ¬ IsSubsequenceUniversal 1 w := by
  unfold firstArchSplit
  cases hres : firstArchSplit.go w [] ∅ with
  | none =>
    simp only [true_iff]
    exact (firstArchSplit_go_spec w [] ∅ (by simp) (fun u hsp ↦
      absurd hsp.length_lt (by simp))).2 hres
  | some p =>
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    obtain ⟨hcat, ha⟩ := firstArchSplit_eq_some_iff.mp (show firstArchSplit w = some p from hres)
    exact ha.1.of_sublist (hcat ▸ sublist_append_left p.1 p.2)

/-- Hebrard's greedy left-to-right arch factorisation of `w : List α` over a nonempty finite
alphabet `α`, returning `(arches, rem)` where `arches` is the list of consecutive arches and
`rem` is the remaining suffix containing no arch. -/
def archFactorisation [Fintype α] [Nonempty α] [DecidableEq α] (w : List α) :
    List (List α) × List α :=
  match h : firstArchSplit w with
  | none => ([], w)
  | some (a, r) =>
    have hlt : r.length < w.length := by
      obtain ⟨hcat, ha⟩ := firstArchSplit_eq_some_iff.mp h
      have hpos : 0 < a.length := length_pos_iff.mpr ha.ne_nil
      have hlen : w.length = a.length + r.length := by rw [hcat, length_append]
      omega
    let recRes := archFactorisation r
    (a :: recRes.1, recRes.2)
termination_by w.length

private lemma archFactorisation_of_none [Fintype α] [Nonempty α] [DecidableEq α] {w : List α}
    (h : firstArchSplit w = none) : archFactorisation w = ([], w) := by
  rw [archFactorisation]
  split
  · rfl
  · rename_i hsome
    rw [h] at hsome
    cases hsome

private lemma archFactorisation_of_some [Fintype α] [Nonempty α] [DecidableEq α] {w a r : List α}
    (h : firstArchSplit w = some (a, r)) :
    archFactorisation w = (a :: (archFactorisation r).1, (archFactorisation r).2) := by
  rw [archFactorisation]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i a' r' hsome
    rw [h] at hsome
    have heq : (a, r) = (a', r') := Option.some.inj hsome
    cases heq
    rfl

private lemma archFactorisation_spec_aux [Fintype α] [Nonempty α] [DecidableEq α] :
    ∀ (n : ℕ) (w : List α), w.length ≤ n →
      (archFactorisation w).1.flatten ++ (archFactorisation w).2 = w ∧
        (∀ a ∈ (archFactorisation w).1, IsArch a) ∧
        ¬ IsSubsequenceUniversal 1 (archFactorisation w).2
  | 0, w, hlen => by
    have hnil : w = [] := length_eq_zero_iff.mp (by omega)
    subst hnil
    have hnone : firstArchSplit ([] : List α) = none :=
      firstArchSplit_eq_none_iff.mpr (not_isSubsequenceUniversal_nil_of_pos (le_refl 1))
    rw [archFactorisation_of_none hnone]
    exact ⟨rfl, by simp, not_isSubsequenceUniversal_nil_of_pos (le_refl 1)⟩
  | n + 1, w, hlen => by
    cases hsplit : firstArchSplit w with
    | none =>
      rw [archFactorisation_of_none hsplit]
      exact ⟨rfl, by simp, firstArchSplit_eq_none_iff.mp hsplit⟩
    | some p =>
      rw [archFactorisation_of_some hsplit]
      obtain ⟨hcat, ha⟩ := firstArchSplit_eq_some_iff.mp hsplit
      have hpos : 0 < p.1.length := length_pos_iff.mpr ha.ne_nil
      have hwlen : w.length = p.1.length + p.2.length := by rw [hcat, length_append]
      obtain ⟨hcat_r, harch_r, hrem_r⟩ := archFactorisation_spec_aux n p.2 (by omega)
      refine ⟨?_, ?_, hrem_r⟩
      · simp only [flatten_cons, append_assoc, hcat_r, ← hcat]
      · intro b hb
        rcases mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact harch_r b hb'

/-- Specification of `List.archFactorisation`:
`(archFactorisation w).1.flatten ++ (archFactorisation w).2 = w`, every factor in
`(archFactorisation w).1` is an arch, and `(archFactorisation w).2` is not `1`-subsequence
universal. -/
theorem archFactorisation_spec [Fintype α] [Nonempty α] [DecidableEq α] (w : List α) :
    (archFactorisation w).1.flatten ++ (archFactorisation w).2 = w ∧
      (∀ a ∈ (archFactorisation w).1, IsArch a) ∧
      ¬ IsSubsequenceUniversal 1 (archFactorisation w).2 :=
  archFactorisation_spec_aux w.length w le_rfl

/-- Uniqueness of the arch factorisation: if `arches.flatten ++ rem = w`, every `a ∈ arches` is an
arch, and `rem` is not `1`-subsequence universal, then `archFactorisation w = (arches, rem)`. -/
theorem archFactorisation_unique [Fintype α] [Nonempty α] [DecidableEq α] {w : List α}
    {arches : List (List α)} {rem : List α}
    (hcat : arches.flatten ++ rem = w)
    (harch : ∀ a ∈ arches, IsArch a)
    (hrem : ¬ IsSubsequenceUniversal 1 rem) :
    archFactorisation w = (arches, rem) := by
  induction arches generalizing w with
  | nil =>
    simp only [flatten_nil, nil_append] at hcat
    subst hcat
    exact archFactorisation_of_none (firstArchSplit_eq_none_iff.mpr hrem)
  | cons a arches ih =>
    have ha : IsArch a := harch a (mem_cons_self ..)
    have hcat' : w = a ++ (arches.flatten ++ rem) := by
      rw [← hcat, flatten_cons, append_assoc]
    have hsome : firstArchSplit w = some (a, arches.flatten ++ rem) :=
      firstArchSplit_eq_some_iff.mpr ⟨hcat', ha⟩
    rw [archFactorisation_of_some hsome, ih rfl (fun b hb ↦ harch b (mem_cons_of_mem _ hb))]

private lemma sublist_of_cons_sublist_append_of_not_mem {x : α} {v pref r : List α}
    (hx : x ∉ pref) (h : x :: v <+ pref ++ (x :: r)) : v <+ r := by
  induction pref with
  | nil => exact cons_sublist_cons.mp h
  | cons y pref ih =>
    simp only [cons_append] at h
    cases h with
    | cons _ h' => exact ih (fun hmem ↦ hx (mem_cons_of_mem _ hmem)) h'
    | cons_cons _ h' => exact absurd (mem_cons_self ..) hx

/-- Inductive arch-splitting characterisation of `(k + 1)`-subsequence universality: `w` is
`(k + 1)`-subsequence universal if and only if `w = a ++ r` for some arch `a` and `k`-subsequence
universal suffix `r`. -/
theorem isSubsequenceUniversal_succ_iff_exists_arch_append {k : ℕ} {w : List α} :
    IsSubsequenceUniversal (k + 1) w ↔
      ∃ (a r : List α), w = a ++ r ∧ IsArch a ∧ IsSubsequenceUniversal k r := by
  classical
  constructor
  · intro hw
    rcases isEmpty_or_nonempty α with hemp | _
    · refine ⟨[], w, rfl, ⟨?_, fun u hsp ↦ absurd hsp.length_lt (by simp)⟩, ?_⟩
      · intro v hv
        cases v with
        | nil => simp at hv
        | cons x _ => exact False.elim (hemp.false x)
      · intro v _
        cases v with
        | nil => exact nil_sublist w
        | cons x _ => exact False.elim (hemp.false x)
    · have hw1 : IsSubsequenceUniversal 1 w := hw.anti_left (by omega)
      let _ : Fintype α :=
        ⟨w.toFinset, fun a ↦ mem_toFinset.mpr (isSubsequenceUniversal_one_iff.mp hw1 a)⟩
      have hnot_none : firstArchSplit w ≠ none := by
        rw [ne_eq, firstArchSplit_eq_none_iff]
        exact not_not.mpr hw1
      cases hsplit : firstArchSplit w with
      | none => exact absurd hsplit hnot_none
      | some p =>
        obtain ⟨hcat, ha⟩ := firstArchSplit_eq_some_iff.mp hsplit
        refine ⟨p.1, p.2, hcat, ha, ?_⟩
        obtain ⟨_, pref, x, hp1_eq, hx_not⟩ := isArch_iff_exists_snoc.mp ha
        intro v hv
        have hsub : x :: v <+ w := hw (x :: v) (by simp [hv])
        rw [hcat, hp1_eq, append_assoc, singleton_append] at hsub
        exact sublist_of_cons_sublist_append_of_not_mem hx_not hsub
  · rintro ⟨a, r, rfl, ha, hr⟩
    simpa [Nat.add_comm] using ha.1.append_of_add hr

/-- **Hebrard's theorem**: over a nonempty finite alphabet `α`, a word `w` is `k`-subsequence
universal if and only if its canonical arch factorisation contains at least `k` arches. -/
theorem isSubsequenceUniversal_iff_le_length_archFactorisation [Fintype α] [Nonempty α]
    [DecidableEq α] (k : ℕ) (w : List α) :
    IsSubsequenceUniversal k w ↔ k ≤ (archFactorisation w).1.length := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [isSubsequenceUniversal_succ_iff_exists_arch_append]
    constructor
    · rintro ⟨a, r, hcat, ha, hr⟩
      have hsome : firstArchSplit w = some (a, r) := firstArchSplit_eq_some_iff.mpr ⟨hcat, ha⟩
      rw [archFactorisation_of_some hsome, length_cons]
      have hk := (ih r).mp hr
      omega
    · intro hle
      obtain ⟨hcat, harch, _⟩ := archFactorisation_spec w
      cases harches : (archFactorisation w).1 with
      | nil =>
        rw [harches, length_nil] at hle
        omega
      | cons a rest =>
        have hcat' : w = a ++ (rest.flatten ++ (archFactorisation w).2) := by
          calc w = (archFactorisation w).1.flatten ++ (archFactorisation w).2 := hcat.symm
            _ = (a :: rest).flatten ++ (archFactorisation w).2 := by rw [harches]
            _ = a ++ (rest.flatten ++ (archFactorisation w).2) := by
              simp only [flatten_cons, append_assoc]
        have ha : IsArch a := harch a (harches ▸ mem_cons_self ..)
        have hsome : firstArchSplit w = some (a, rest.flatten ++ (archFactorisation w).2) :=
          firstArchSplit_eq_some_iff.mpr ⟨hcat', ha⟩
        have hfact := archFactorisation_of_some hsome
        have hrest_eq : rest = (archFactorisation (rest.flatten ++ (archFactorisation w).2)).1 := by
          have := congrArg Prod.fst hfact
          rw [harches] at this
          exact (cons.inj this).2
        rw [harches, length_cons] at hle
        refine ⟨a, rest.flatten ++ (archFactorisation w).2, hcat', ha, (ih _).mpr ?_⟩
        rw [← hrest_eq]
        omega

/-- Any `k`-subsequence universal word over a finite alphabet `α` has length at least
`k * Fintype.card α`. -/
theorem IsSubsequenceUniversal.length_ge [Fintype α] {k : ℕ} {w : List α}
    (hw : IsSubsequenceUniversal k w) :
    k * Fintype.card α ≤ w.length := by
  classical
  rcases isEmpty_or_nonempty α with hemp | _
  · simp [Fintype.card_eq_zero]
  · have hk : k ≤ (archFactorisation w).1.length :=
      (isSubsequenceUniversal_iff_le_length_archFactorisation k w).mp hw
    obtain ⟨hcat, harch, _⟩ := archFactorisation_spec w
    have hflat_len :
        (archFactorisation w).1.length * Fintype.card α ≤
          (archFactorisation w).1.flatten.length := by
      have haux : ∀ l : List (List α), (∀ a ∈ l, IsArch a) →
          l.length * Fintype.card α ≤ l.flatten.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [length_cons, flatten_cons, length_append, Nat.succ_mul]
          have ha_len : Fintype.card α ≤ a.length := (hl a (mem_cons_self ..)).length_ge
          have hrest_len := ih (fun b hb ↦ hl b (mem_cons_of_mem _ hb))
          omega
      exact haux (archFactorisation w).1 harch
    calc k * Fintype.card α ≤ (archFactorisation w).1.length * Fintype.card α :=
          Nat.mul_le_mul_right _ hk
      _ ≤ (archFactorisation w).1.flatten.length := hflat_len
      _ ≤ ((archFactorisation w).1.flatten ++ (archFactorisation w).2).length := by
          simp
      _ = w.length := by rw [hcat]

end Universality

end List
