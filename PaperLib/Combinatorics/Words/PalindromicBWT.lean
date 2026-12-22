module

public import PaperLib.Combinatorics.Words.PalindromicClosure
public import PaperLib.Combinatorics.Words.BurrowsWheeler

/-!
# Two-Palindrome Words, Justin's Morphisms, and Perfect Burrows–Wheeler Clustering

This module connects two-palindrome words (`List.IsTwoPalindrome`), Justin's insertion morphisms
(`List.justinLeft`, `List.justinRight`), Lyndon words (`List.IsLyndon`), and perfectly clustering
words (`List.IsPerfectlyClustering`) over linearly ordered alphabets under standard Lean axioms.

## Main declarations

- `List.IsTwoPalindrome.isRotated_reverse`, `List.IsTwoPalindrome.burrowsWheeler_reverse`,
  `List.IsTwoPalindrome.isPerfectlyClustering_reverse_iff`: every product of two palindromes is
  cyclically conjugate to its reversal, hence shares its Burrows–Wheeler transform and perfect
  clustering property.
- `List.justinLeft_lt_justinLeft_iff`, `List.justinRight_lt_justinRight_iff`:
  lexicographic order preservation and reflection for Justin's morphisms `justinLeft x` (when all
  letters are `≥ x`) and `justinRight x` (when all letters are `≤ x`).
- `List.isLyndon_justinLeft_iff`, `List.isLyndon_justinRight_iff`,
  `List.isPerfectlyClustering_justinLeft_iff_justinRight`,
  `List.isPerfectlyClustering_justinLeft_iff`, `List.isPerfectlyClustering_justinRight_iff_of_le`,
  `List.isPerfectlyClustering_justinRight_iff`, `List.isPerfectlyClustering_justinLeft_iff_of_ge`:
  preservation and reflection of `IsLyndon` and `IsPerfectlyClustering` under Justin's morphisms
  and their cross-dualities via `List.rotate_one_justinLeft`.
- `List.exists_justinLeft_or_justinRight_of_two_letter_isTwoPalindrome`,
  `List.isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome`: recursive Justin
  decomposition of two-letter central words `a :: m ++ [b]`, implying every ordered central word
  (`a < b`, `m.Palindrome`, `(a :: m ++ [b]).IsTwoPalindrome`) is both Lyndon and perfectly
  clustering.
- `List.palindromicBWT_witness`: concrete binary and ternary witnesses verifying central
  decomposition, reversal conjugacy, Lyndonness, and perfect clustering.

## References

* Mélodie Lapointe, Nathan Plourde-Hébert, *Perfectly Clustering Words and Iterated Palindromes
  over a Ternary Alphabet*, arXiv:2406.16410 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace List

/-! ### Reversal symmetry of two-palindrome words -/

section TwoPalindromeReversal

/-- Every product of two palindromes is cyclically conjugate to its reversal. -/
theorem IsTwoPalindrome.isRotated_reverse {α : Type*} {w : List α}
    (hw : w.IsTwoPalindrome) : w.IsRotated w.reverse := by
  rcases isTwoPalindrome_iff.mp hw with ⟨p₁, p₂, hp₁, hp₂, rfl⟩
  rw [reverse_append, hp₁.reverse_eq, hp₂.reverse_eq]
  exact isRotated_iff_exists_append.mpr ⟨p₁, p₂, rfl, rfl⟩

/-- Every product of two palindromes has the same Burrows–Wheeler transform as its reversal. -/
theorem IsTwoPalindrome.burrowsWheeler_reverse {α : Type*} [LinearOrder α] {w : List α}
    (hw : w.IsTwoPalindrome) : w.reverse.burrowsWheeler = w.burrowsWheeler :=
  (burrowsWheeler_eq_of_isRotated hw.isRotated_reverse).symm

/-- Reversing a product of two palindromes preserves and reflects perfect clustering. -/
theorem IsTwoPalindrome.isPerfectlyClustering_reverse_iff {α : Type*} [LinearOrder α]
    {w : List α} (hw : w.IsTwoPalindrome) :
    w.reverse.IsPerfectlyClustering ↔ w.IsPerfectlyClustering :=
  (isPerfectlyClustering_iff_of_isRotated hw.isRotated_reverse).symm

end TwoPalindromeReversal

/-! ### Private order and morphism helpers -/

section Helpers

private lemma palBWT_cons_lt_cons_iff {α : Type*} [LinearOrder α] {a b : α} {u v : List α} :
    a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (lt_iff_lex_lt (a :: u) (b :: v)).mpr ?_⟩
  · cases (lt_iff_lex_lt (a :: u) (b :: v)).mp h with
    | rel h => exact Or.inl h
    | cons h => exact Or.inr ⟨rfl, (lt_iff_lex_lt u v).mpr h⟩
  · rcases h with h | ⟨rfl, h⟩
    · exact Lex.rel h
    · exact Lex.cons ((lt_iff_lex_lt u v).mp h)

private lemma palBWT_nil_lt_cons {α : Type*} [LinearOrder α] (a : α) (l : List α) :
    [] < a :: l :=
  (lt_iff_lex_lt [] (a :: l)).mpr Lex.nil

private lemma palBWT_not_lt_nil {α : Type*} [LinearOrder α] (l : List α) : ¬ l < [] :=
  fun h ↦ by cases (lt_iff_lex_lt l []).mp h

private lemma append_lt_append_left_iff {α : Type*} [LinearOrder α] (u : List α)
    {a b : List α} : u ++ a < u ++ b ↔ a < b := by
  induction u with
  | nil => simp
  | cons c u ih => simp [ih]

private lemma justinLeft_ne_nil {α : Type*} [DecidableEq α] {x : α} {w : List α}
    (hw : w ≠ []) : justinLeft x w ≠ [] :=
  justinLeft_eq_nil_iff.not.mpr hw

private lemma justinRight_ne_nil {α : Type*} [DecidableEq α] {x : α} {w : List α}
    (hw : w ≠ []) : justinRight x w ≠ [] :=
  justinRight_eq_nil_iff.not.mpr hw

private lemma justinLeft_head_eq {α : Type*} [DecidableEq α] {x y : α} {v : List α} :
    ∃ t, justinLeft x (y :: v) = x :: t := by
  rw [justinLeft_cons]
  split_ifs
  · exact ⟨justinLeft x v, rfl⟩
  · exact ⟨y :: justinLeft x v, rfl⟩

private lemma justinLeft_getLast {α : Type*} [DecidableEq α] {x : α} {w : List α}
    (hw : w ≠ []) : (justinLeft x w).getLast (justinLeft_ne_nil hw) = w.getLast hw := by
  cases w using reverseRecOn with
  | nil => exact absurd rfl hw
  | append_singleton u z =>
    simp only [justinLeft_append, justinLeft_singleton, getLast_append_singleton]
    split_ifs with h
    · subst h; simp
    · simp

private lemma justinRight_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (x : α) (w : List α) :
    (justinRight x w).map f = justinRight (f x) (w.map f) := by
  induction w with
  | nil => simp [justinRight_nil]
  | cons y v ih =>
    rw [justinRight_cons, map_append, ih, map_cons, justinRight_cons]
    by_cases hyx : y = x
    · subst y; simp
    · simp [hyx, hf.ne hyx]

private lemma isRotated_justinLeft {α : Type*} [DecidableEq α] (x : α) {u v : List α}
    (h : u.IsRotated v) : (justinLeft x u).IsRotated (justinLeft x v) := by
  rcases isRotated_iff_exists_append.mp h with ⟨a, b, rfl, rfl⟩
  exact isRotated_iff_exists_append.mpr
    ⟨justinLeft x a, justinLeft x b, justinLeft_append x a b, justinLeft_append x b a⟩

private lemma exists_rotate_eq_of_isRotated {α : Type*} {w v : List α} (hw : w ≠ [])
    (h : w.IsRotated v) : ∃ i : Fin w.length, w.rotate i = v := by
  rcases h with ⟨n, rfl⟩
  exact ⟨⟨n % w.length, Nat.mod_lt n (length_pos_of_ne_nil hw)⟩, rotate_mod w n⟩

private lemma replicate_of_forall_eq {α : Type*} {a : α} {l : List α}
    (h : ∀ z ∈ l, z = a) : l = replicate l.length a := by
  refine ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [getElem_replicate]
  exact h _ (getElem_mem hi)

end Helpers

/-! ### Lexicographic order preservation under Justin's morphisms -/

section JustinOrder

variable {α : Type*} [LinearOrder α]

private lemma justinLeft_lt_justinLeft_of_lt {x : α} {u v : List α}
    (hu : ∀ y ∈ u, x ≤ y) (hv : ∀ y ∈ v, x ≤ y) (huv : u < v) :
    justinLeft x u < justinLeft x v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd huv (lt_irrefl _)
    | cons b v' =>
      obtain ⟨t, ht⟩ := justinLeft_head_eq (x := x) (y := b) (v := v')
      rw [justinLeft_nil, ht]
      exact palBWT_nil_lt_cons x t
  | cons a u' ih =>
    cases v with
    | nil => exact absurd huv (palBWT_not_lt_nil _)
    | cons b v' =>
      have hu' : ∀ y ∈ u', x ≤ y := fun y hy ↦ hu y (mem_cons_of_mem _ hy)
      have hv' : ∀ y ∈ v', x ≤ y := fun y hy ↦ hv y (mem_cons_of_mem _ hy)
      rcases palBWT_cons_lt_cons_iff.mp huv with hab | ⟨rfl, huv'⟩
      · have hxb : x < b := lt_of_le_of_lt (hu a mem_cons_self) hab
        have hright : justinLeft x (b :: v') = x :: b :: justinLeft x v' := by
          rw [justinLeft_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hxb.ne')]; rfl
        rw [hright, justinLeft_cons]
        split_ifs
        · rw [singleton_append, palBWT_cons_lt_cons_iff]
          right; refine ⟨rfl, ?_⟩
          cases u' with
          | nil => rw [justinLeft_nil]; exact palBWT_nil_lt_cons b _
          | cons c u'' =>
            obtain ⟨t, ht⟩ := justinLeft_head_eq (x := x) (y := c) (v := u'')
            rw [ht]; exact palBWT_cons_lt_cons_iff.mpr (Or.inl hxb)
        · rw [cons_append, palBWT_cons_lt_cons_iff]
          exact Or.inr ⟨rfl, palBWT_cons_lt_cons_iff.mpr (Or.inl hab)⟩
      · rw [justinLeft_cons, justinLeft_cons]
        exact (append_lt_append_left_iff _).mpr (ih hu' hv' huv')

/-- Over a linear order, `justinLeft x` preserves and reflects strict lexicographic order on
words whose letters are all `≥ x`. -/
theorem justinLeft_lt_justinLeft_iff (x : α) {u v : List α}
    (hu : ∀ y ∈ u, x ≤ y) (hv : ∀ y ∈ v, x ≤ y) :
    justinLeft x u < justinLeft x v ↔ u < v := by
  constructor
  · intro h
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (justinLeft_lt_justinLeft_of_lt hv hu hgt) (lt_asymm h)
  · exact justinLeft_lt_justinLeft_of_lt hu hv

private lemma justinRight_lt_justinRight_of_lt {x : α} {u v : List α}
    (hu : ∀ y ∈ u, y ≤ x) (hv : ∀ y ∈ v, y ≤ x) (huv : u < v) :
    justinRight x u < justinRight x v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd huv (lt_irrefl _)
    | cons b v' =>
      rw [justinRight_nil, justinRight_cons]
      split_ifs <;> simp only [cons_append, nil_append] <;>
        exact palBWT_nil_lt_cons _ _
  | cons a u' ih =>
    cases v with
    | nil => exact absurd huv (palBWT_not_lt_nil _)
    | cons b v' =>
      have hu' : ∀ y ∈ u', y ≤ x := fun y hy ↦ hu y (mem_cons_of_mem _ hy)
      have hv' : ∀ y ∈ v', y ≤ x := fun y hy ↦ hv y (mem_cons_of_mem _ hy)
      rcases palBWT_cons_lt_cons_iff.mp huv with hab | ⟨rfl, huv'⟩
      · have hax : a ≠ x := ne_of_lt (lt_of_lt_of_le hab (hv b mem_cons_self))
        rw [justinRight_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hax)]
        rcases eq_or_ne b x with rfl | hbx
        · rw [justinRight_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          exact palBWT_cons_lt_cons_iff.mpr (Or.inl hab)
        · rw [justinRight_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hbx)]
          exact palBWT_cons_lt_cons_iff.mpr (Or.inl hab)
      · rw [justinRight_cons, justinRight_cons]
        exact (append_lt_append_left_iff _).mpr (ih hu' hv' huv')

/-- Over a linear order, `justinRight x` preserves and reflects strict lexicographic order on
words whose letters are all `≤ x`. -/
theorem justinRight_lt_justinRight_iff (x : α) {u v : List α}
    (hu : ∀ y ∈ u, y ≤ x) (hv : ∀ y ∈ v, y ≤ x) :
    justinRight x u < justinRight x v ↔ u < v := by
  constructor
  · intro h
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (justinRight_lt_justinRight_of_lt hv hu hgt) (lt_asymm h)
  · exact justinRight_lt_justinRight_of_lt hu hv

end JustinOrder

/-! ### Preservation of Lyndonness and perfect clustering under Justin's morphisms -/

section JustinLyndonBWT

private lemma justinLeft_eq_append {α : Type*} [DecidableEq α] {x : α} {w A B : List α}
    (h : justinLeft x w = A ++ B) (hB : B ≠ []) :
    (∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₂ ≠ [] ∧ A = justinLeft x w₁ ∧ B = justinLeft x w₂) ∨
      (∃ w₁ z w₂, w = w₁ ++ [z] ++ w₂ ∧ z ≠ x ∧
        A = justinLeft x w₁ ++ [x] ∧ B = z :: justinLeft x w₂) := by
  induction w generalizing A with
  | nil =>
    rw [justinLeft_nil] at h
    exact absurd (append_eq_nil_iff.mp h.symm).2 hB
  | cons y v ih =>
    cases A with
    | nil =>
      exact Or.inl ⟨[], y :: v, rfl, cons_ne_nil y v, (justinLeft_nil x).symm,
        by simpa using h.symm⟩
    | cons a A' =>
      rw [justinLeft_cons] at h
      split_ifs at h with hyx
      · subst y
        simp only [cons_append, cons.injEq] at h
        rcases h with ⟨ha, htail⟩
        subst a
        rcases ih htail with
          ⟨w₁, w₂, rfl, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, rfl, hz, rfl, rfl⟩
        · exact Or.inl ⟨x :: w₁, w₂, rfl, hw₂, by simp [justinLeft_cons], rfl⟩
        · exact Or.inr ⟨x :: w₁, z, w₂, rfl, hz, by simp [justinLeft_cons], rfl⟩
      · simp only [cons_append, cons.injEq] at h
        rcases h with ⟨ha, htail⟩
        subst a
        cases A' with
        | nil =>
          simp only [nil_append] at htail
          exact Or.inr ⟨[], y, v, rfl, hyx, by simp [justinLeft_nil], htail.symm⟩
        | cons b A'' =>
          simp only [cons_append, cons.injEq] at htail
          rcases htail with ⟨hb, htail'⟩
          subst b
          rcases ih htail' with
            ⟨w₁, w₂, rfl, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, rfl, hz, rfl, rfl⟩
          · exact Or.inl ⟨y :: w₁, w₂, rfl, hw₂, by simp [justinLeft_cons, hyx], rfl⟩
          · exact Or.inr ⟨y :: w₁, z, w₂, rfl, hz, by simp [justinLeft_cons, hyx], rfl⟩

private lemma justinRight_eq_append {α : Type*} [DecidableEq α] {x : α} {w A B : List α}
    (h : justinRight x w = A ++ B) (hB : B ≠ []) :
    (∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₂ ≠ [] ∧ A = justinRight x w₁ ∧ B = justinRight x w₂) ∨
      (∃ w₁ z w₂, w = w₁ ++ [z] ++ w₂ ∧ z ≠ x ∧
        A = justinRight x w₁ ++ [z] ∧ B = x :: justinRight x w₂) := by
  induction w generalizing A with
  | nil =>
    rw [justinRight_nil] at h
    exact absurd (append_eq_nil_iff.mp h.symm).2 hB
  | cons y v ih =>
    cases A with
    | nil =>
      exact Or.inl ⟨[], y :: v, rfl, cons_ne_nil y v, (justinRight_nil x).symm,
        by simpa using h.symm⟩
    | cons a A' =>
      rw [justinRight_cons] at h
      split_ifs at h with hyx
      · subst y
        simp only [cons_append, cons.injEq] at h
        rcases h with ⟨ha, htail⟩
        subst a
        rcases ih htail with
          ⟨w₁, w₂, rfl, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, rfl, hz, rfl, rfl⟩
        · exact Or.inl ⟨x :: w₁, w₂, rfl, hw₂, by simp [justinRight_cons], rfl⟩
        · exact Or.inr ⟨x :: w₁, z, w₂, rfl, hz, by simp [justinRight_cons], rfl⟩
      · simp only [cons_append, cons.injEq] at h
        rcases h with ⟨ha, htail⟩
        subst a
        cases A' with
        | nil =>
          simp only [nil_append] at htail
          exact Or.inr ⟨[], y, v, rfl, hyx, by simp [justinRight_nil], htail.symm⟩
        | cons b A'' =>
          simp only [cons_append, cons.injEq] at htail
          rcases htail with ⟨hb, htail'⟩
          subst b
          rcases ih htail' with
            ⟨w₁, w₂, rfl, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, rfl, hz, rfl, rfl⟩
          · exact Or.inl ⟨y :: w₁, w₂, rfl, hw₂, by simp [justinRight_cons, hyx], rfl⟩
          · exact Or.inr ⟨y :: w₁, z, w₂, rfl, hz, by simp [justinRight_cons, hyx], rfl⟩

private lemma rotate_justinLeft_cases {α : Type*} [DecidableEq α] {x : α} {w : List α}
    (k : Fin (justinLeft x w).length) :
    (∃ m : Fin w.length, (justinLeft x w).rotate k = justinLeft x (w.rotate m)) ∨
      (∃ z ∈ w, z ≠ x ∧ ∃ t, (justinLeft x w).rotate k = z :: (t ++ [x])) := by
  let J := justinLeft x w
  have hB : J.drop k ≠ [] := fun h0 ↦ by
    have hlen := congrArg length h0
    simp only [length_drop, length_nil] at hlen
    have : (k : ℕ) < J.length := k.isLt
    omega
  have hsplit : justinLeft x w = J.take k ++ J.drop k := (take_append_drop k J).symm
  have hrot : J.rotate k = J.drop k ++ J.take k := rotate_eq_drop_append_take k.isLt.le
  rcases justinLeft_eq_append hsplit hB with
    ⟨w₁, w₂, heqw, hw₂, hA, hB'⟩ | ⟨w₁, z, w₂, heqw, hzx, hA, hB'⟩
  · have hm_lt : w₁.length < w.length := by
      rw [heqw, length_append]; exact Nat.lt_add_of_pos_right (length_pos_of_ne_nil hw₂)
    refine Or.inl ⟨⟨w₁.length, hm_lt⟩, ?_⟩
    rw [hrot, hB', hA, ← justinLeft_append]
    congr 1
    have hrot_w : w.rotate w₁.length = w₂ ++ w₁ := by
      conv_lhs => rw [heqw]
      exact rotate_append_length_eq w₁ w₂
    exact hrot_w.symm
  · refine Or.inr ⟨z, ?_, hzx, justinLeft x w₂ ++ justinLeft x w₁, ?_⟩
    · rw [heqw]; simp
    · rw [hrot, hB', hA]; simp [append_assoc]

variable {α : Type*} [LinearOrder α]

/-- Preservation and reflection of Lyndon words under `justinLeft x` when all letters of `w`
are `≥ x`. -/
theorem isLyndon_justinLeft_iff (x : α) {w : List α} (hx : ∀ y ∈ w, x ≤ y) :
    (justinLeft x w).IsLyndon ↔ w.IsLyndon := by
  by_cases hw : w = []
  · subst hw; rw [justinLeft_nil]
  · constructor
    · intro hL
      rw [isLyndon_iff_lt_suffix_append] at hL ⊢
      refine ⟨hw, fun u v hu hv heq ↦ ?_⟩
      have hJ : justinLeft x w = justinLeft x u ++ justinLeft x v := by
        rw [heq, justinLeft_append]
      have hlt := hL.2 (justinLeft x u) (justinLeft x v)
        (justinLeft_ne_nil hu) (justinLeft_ne_nil hv) hJ
      rw [← justinLeft_append] at hlt
      have hmem : ∀ y ∈ v ++ u, x ≤ y := fun y hy ↦ by
        rcases mem_append.mp hy with h1 | h2
        · exact hx y (heq ▸ mem_append_right u h1)
        · exact hx y (heq ▸ mem_append_left v h2)
      exact (justinLeft_lt_justinLeft_iff x hx hmem).mp hlt
    · intro hL
      rw [isLyndon_iff_lt_suffix_append] at hL ⊢
      refine ⟨justinLeft_ne_nil hw, fun A B hA hB heq ↦ ?_⟩
      rcases justinLeft_eq_append heq hB with
        ⟨w₁, w₂, rfl, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, rfl, hzx, _, rfl⟩
      · have hw₁ : w₁ ≠ [] := by rintro rfl; exact hA (justinLeft_nil x)
        have hlt := hL.2 w₁ w₂ hw₁ hw₂ rfl
        have hmem : ∀ y ∈ w₂ ++ w₁, x ≤ y := fun y hy ↦ by
          rcases mem_append.mp hy with h1 | h2
          · exact hx y (mem_append_right w₁ h1)
          · exact hx y (mem_append_left w₂ h2)
        rw [← justinLeft_append]
        exact (justinLeft_lt_justinLeft_iff x hx hmem).mpr hlt
      · have hxz : x < z := lt_of_le_of_ne (hx z (by simp)) hzx.symm
        cases hw_eq : w₁ ++ [z] ++ w₂ with
        | nil => exact absurd hw_eq (by simp)
        | cons h t =>
          obtain ⟨r, hr⟩ := justinLeft_head_eq (x := x) (y := h) (v := t)
          rw [hr, cons_append]
          exact palBWT_cons_lt_cons_iff.mpr (Or.inl hxz)

/-- Preservation and reflection of Lyndon words under `justinRight x` when all letters of `w`
are `≤ x`. -/
theorem isLyndon_justinRight_iff (x : α) {w : List α} (hx : ∀ y ∈ w, y ≤ x) :
    (justinRight x w).IsLyndon ↔ w.IsLyndon := by
  by_cases hw : w = []
  · subst hw; rw [justinRight_nil]
  · constructor
    · intro hL
      rw [isLyndon_iff_lt_suffix_append] at hL ⊢
      refine ⟨hw, fun u v hu hv heq ↦ ?_⟩
      have hJ : justinRight x w = justinRight x u ++ justinRight x v := by
        rw [heq, justinRight_append]
      have hlt := hL.2 (justinRight x u) (justinRight x v)
        (justinRight_ne_nil hu) (justinRight_ne_nil hv) hJ
      rw [← justinRight_append] at hlt
      have hmem : ∀ y ∈ v ++ u, y ≤ x := fun y hy ↦ by
        rcases mem_append.mp hy with h1 | h2
        · exact hx y (heq ▸ mem_append_right u h1)
        · exact hx y (heq ▸ mem_append_left v h2)
      exact (justinRight_lt_justinRight_iff x hx hmem).mp hlt
    · intro hL
      cases w with
      | nil => exact absurd rfl hw
      | cons h t =>
        by_cases hhx : h = x
        · subst h
          have hall : ∀ y ∈ t, y = x := fun y hy ↦
            le_antisymm (hx y (mem_cons_of_mem _ hy)) (hL.head_le_of_mem hy)
          cases t with
          | nil =>
            rw [justinRight_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), justinRight_nil]
            exact isLyndon_singleton x
          | cons y s =>
            exfalso
            have hrep : x :: y :: s = replicate (y :: s).length.succ x :=
              replicate_of_forall_eq fun z hz ↦ by
                rcases mem_cons.mp hz with rfl | hzs
                · rfl
                · exact hall z hzs
            have hrot : (x :: y :: s).rotate 1 = x :: y :: s := by rw [hrep, rotate_replicate]
            exact (isPrimitive_iff.mp hL.isPrimitive).2 1 Nat.zero_lt_one (by simp) hrot
        · have hhlt : h < x := lt_of_le_of_ne (hx h mem_cons_self) hhx
          rw [isLyndon_iff_lt_suffix_append] at hL ⊢
          refine ⟨justinRight_ne_nil hw, fun A B hA hB heq ↦ ?_⟩
          rcases justinRight_eq_append heq hB with
            ⟨w₁, w₂, heqw, hw₂, rfl, rfl⟩ | ⟨w₁, z, w₂, _, _, _, rfl⟩
          · have hw₁ : w₁ ≠ [] := by rintro rfl; exact hA (justinRight_nil x)
            have hlt := hL.2 w₁ w₂ hw₁ hw₂ heqw
            have hmem : ∀ y ∈ w₂ ++ w₁, y ≤ x := fun y hy ↦ by
              rcases mem_append.mp hy with h1 | h2
              · exact hx y (heqw ▸ mem_append_right w₁ h1)
              · exact hx y (heqw ▸ mem_append_left w₂ h2)
            rw [← justinRight_append]
            exact (justinRight_lt_justinRight_iff x hx hmem).mpr hlt
          · rw [justinRight_cons, ite_eq_right_iff.mpr (fun hh ↦ absurd hh hhx),
              cons_append, cons_append]
            exact palBWT_cons_lt_cons_iff.mpr (Or.inl hhlt)

/-- Unconditional equivalence of perfect clustering between `justinLeft x w` and
`justinRight x w`, via `List.rotate_one_justinLeft`. -/
theorem isPerfectlyClustering_justinLeft_iff_justinRight (x : α) (w : List α) :
    (justinLeft x w).IsPerfectlyClustering ↔ (justinRight x w).IsPerfectlyClustering :=
  isPerfectlyClustering_iff_of_isRotated ⟨1, rotate_one_justinLeft x w⟩

/-- Preservation and reflection of perfect clustering under `justinLeft x` when all letters of
`w` are `≥ x`. -/
theorem isPerfectlyClustering_justinLeft_iff (x : α) {w : List α} (hx : ∀ y ∈ w, x ≤ y) :
    (justinLeft x w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  by_cases hw : w = []
  · subst hw; simp [isPerfectlyClustering_nil]
  · let J := justinLeft x w
    have hJne : J ≠ [] := justinLeft_ne_nil hw
    rw [isPerfectlyClustering_iff_forall_rotate_lt, isPerfectlyClustering_iff_forall_rotate_lt]
    constructor
    · intro hJ i j hij
      obtain ⟨k₁, hk₁⟩ := exists_rotate_eq_of_isRotated hJne (isRotated_justinLeft x ⟨i, rfl⟩)
      obtain ⟨k₂, hk₂⟩ := exists_rotate_eq_of_isRotated hJne (isRotated_justinLeft x ⟨j, rfl⟩)
      have hmi : ∀ y ∈ w.rotate i, x ≤ y := fun y hy ↦ hx y ((rotate_perm _ _).mem_iff.mp hy)
      have hmj : ∀ y ∈ w.rotate j, x ≤ y := fun y hy ↦ hx y ((rotate_perm _ _).mem_iff.mp hy)
      have hltJ : J.rotate k₁ < J.rotate k₂ := by
        rw [hk₁, hk₂]
        exact (justinLeft_lt_justinLeft_iff x hmi hmj).mpr hij
      have hne_i : w.rotate i ≠ [] := by simp [hw]
      have hne_j : w.rotate j ≠ [] := by simp [hw]
      have hl₁ : (J.rotate k₁).getLast (by simp [hJne]) = (w.rotate i).getLast hne_i := by
        simp only [hk₁]; exact justinLeft_getLast hne_i
      have hl₂ : (J.rotate k₂).getLast (by simp [hJne]) = (w.rotate j).getLast hne_j := by
        simp only [hk₂]; exact justinLeft_getLast hne_j
      rw [← hl₁, ← hl₂]
      exact hJ k₁ k₂ hltJ
    · intro hw_pc k₁ k₂ hklt
      rcases rotate_justinLeft_cases k₁ with
        ⟨m₁, hm₁⟩ | ⟨z₁, hz₁, hzx₁, t₁, ht₁⟩ <;>
      rcases rotate_justinLeft_cases k₂ with
        ⟨m₂, hm₂⟩ | ⟨z₂, hz₂, hzx₂, t₂, ht₂⟩
      · have hm₁_mem : ∀ y ∈ w.rotate m₁, x ≤ y := fun y hy ↦
          hx y ((rotate_perm _ _).mem_iff.mp hy)
        have hm₂_mem : ∀ y ∈ w.rotate m₂, x ≤ y := fun y hy ↦
          hx y ((rotate_perm _ _).mem_iff.mp hy)
        rw [hm₁, hm₂] at hklt
        have hwlt := (justinLeft_lt_justinLeft_iff x hm₁_mem hm₂_mem).mp hklt
        have hne₁ : w.rotate m₁ ≠ [] := by simp [hw]
        have hne₂ : w.rotate m₂ ≠ [] := by simp [hw]
        have hl₁ : (J.rotate k₁).getLast (by simp [hJne]) = (w.rotate m₁).getLast hne₁ := by
          simp only [J, hm₁]; exact justinLeft_getLast hne₁
        have hl₂ : (J.rotate k₂).getLast (by simp [hJne]) = (w.rotate m₂).getLast hne₂ := by
          simp only [J, hm₂]; exact justinLeft_getLast hne₂
        rw [hl₁, hl₂]; exact hw_pc m₁ m₂ hwlt
      · have hne₁ : w.rotate m₁ ≠ [] := by simp [hw]
        have hl₁ : (J.rotate k₁).getLast (by simp [hJne]) = (w.rotate m₁).getLast hne₁ := by
          simp only [J, hm₁]; exact justinLeft_getLast hne₁
        have hl₂ : (J.rotate k₂).getLast (by simp [hJne]) = x := by
          simp only [J, ht₂]; exact getLast_append_singleton (z₂ :: t₂)
        rw [hl₁, hl₂]
        exact hx _ ((rotate_perm _ _).mem_iff.mp (getLast_mem hne₁))
      · exfalso
        have hxlt : x < z₁ := lt_of_le_of_ne (hx z₁ hz₁) hzx₁.symm
        have hne₂ : w.rotate m₂ ≠ [] := by simp [hw]
        cases hw₂ : w.rotate m₂ with
        | nil => exact absurd hw₂ hne₂
        | cons h₂ s₂ =>
          obtain ⟨r₂, hr₂⟩ := justinLeft_head_eq (x := x) (y := h₂) (v := s₂)
          have hgt : J.rotate k₂ < J.rotate k₁ := by
            simp only [J, hm₂, hw₂, hr₂, ht₁]
            exact palBWT_cons_lt_cons_iff.mpr (Or.inl hxlt)
          exact lt_asymm hklt hgt
      · have hl₁ : (J.rotate k₁).getLast (by simp [hJne]) = x := by
          simp only [J, ht₁]; exact getLast_append_singleton (z₁ :: t₁)
        have hl₂ : (J.rotate k₂).getLast (by simp [hJne]) = x := by
          simp only [J, ht₂]; exact getLast_append_singleton (z₂ :: t₂)
        rw [hl₁, hl₂]

/-- Cross-duality for `justinRight x`: when all letters of `w` are `≥ x`, `justinRight x w` is
perfectly clustering iff `w` is perfectly clustering. -/
theorem isPerfectlyClustering_justinRight_iff_of_le (x : α) {w : List α}
    (hx : ∀ y ∈ w, x ≤ y) :
    (justinRight x w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering :=
  (isPerfectlyClustering_justinLeft_iff_justinRight x w).symm.trans
    (isPerfectlyClustering_justinLeft_iff x hx)

/-- Preservation and reflection of perfect clustering under `justinRight x` when all letters of
`w` are `≤ x`. -/
theorem isPerfectlyClustering_justinRight_iff (x : α) {w : List α} (hx : ∀ y ∈ w, y ≤ x) :
    (justinRight x w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering := by
  have hf : StrictAnti (OrderDual.toDual : α → αᵒᵈ) := fun _ _ h ↦ h
  have hx' : ∀ y ∈ w.map OrderDual.toDual, OrderDual.toDual x ≤ y := by
    intro y hy
    rcases mem_map.mp hy with ⟨z, hz, rfl⟩
    exact hx z hz
  rw [← isPerfectlyClustering_map_iff_of_strictAnti hf,
    justinRight_map_of_injective OrderDual.toDual.injective,
    isPerfectlyClustering_justinRight_iff_of_le (OrderDual.toDual x) hx',
    isPerfectlyClustering_map_iff_of_strictAnti hf]

/-- Cross-duality for `justinLeft x`: when all letters of `w` are `≤ x`, `justinLeft x w` is
perfectly clustering iff `w` is perfectly clustering. -/
theorem isPerfectlyClustering_justinLeft_iff_of_ge (x : α) {w : List α}
    (hx : ∀ y ∈ w, y ≤ x) :
    (justinLeft x w).IsPerfectlyClustering ↔ w.IsPerfectlyClustering :=
  (isPerfectlyClustering_justinLeft_iff_justinRight x w).trans
    (isPerfectlyClustering_justinRight_iff x hx)

end JustinLyndonBWT

/-! ### Two-letter central words and perfect clustering -/

section TwoLetterCentralWords

private lemma mem_eq_of_append_singleton_eq_cons {α : Type*} {a : α} {l : List α}
    (h : l ++ [a] = a :: l) : ∀ z ∈ l, z = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [cons_append, cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    intro z hz
    rcases mem_cons.mp hz with rfl | hmem
    · rfl
    · exact ih htail z hmem

private lemma palindrome_replicate {α : Type*} (n : ℕ) (a : α) : (replicate n a).Palindrome :=
  Palindrome.of_reverse_eq (by simp)

private lemma palindrome_replicate_concat_replicate {α : Type*} (k : ℕ) (a b : α) :
    (replicate k a ++ [b] ++ replicate k a).Palindrome :=
  Palindrome.of_reverse_eq (by simp [reverse_append, append_assoc])

private lemma justinLeft_cons_append_singleton {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) (u : List α) :
    justinLeft a (a :: u ++ [b]) = a :: justinLeft a u ++ [a, b] := by
  rw [cons_append, justinLeft_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), justinLeft_append,
    justinLeft_singleton, ite_eq_right_iff.mpr (fun h ↦ absurd h hab.symm)]
  simp

private lemma justinRight_cons_append_singleton {α : Type*} [DecidableEq α] {a b : α}
    (hab : a ≠ b) (u : List α) :
    justinRight b (a :: u ++ [b]) = a :: b :: justinRight b u ++ [b] := by
  rw [cons_append, justinRight_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
    justinRight_append, justinRight_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  simp

private lemma central_step_of_eq_justinLeft {α : Type*} [DecidableEq α] {a b : α}
    {m m' : List α} (hab : a ≠ b) (hm : m.Palindrome)
    (htp : (a :: m ++ [b]).IsTwoPalindrome)
    (hfull : a :: m ++ [b] = justinLeft a (a :: m' ++ [b])) :
    m'.Palindrome ∧ m'.length < m.length ∧ (a :: m' ++ [b]).IsTwoPalindrome := by
  have hm_eq : m = justinLeft a m' ++ [a] := by
    have h1 : (a :: m) ++ [b] = (a :: (justinLeft a m' ++ [a])) ++ [b] := by
      simpa [append_assoc] using hfull.trans (justinLeft_cons_append_singleton hab m')
    exact (cons.inj (append_cancel_right h1)).2
  have hm'_lt : m'.length < m.length := by
    have h1 := congrArg length hm_eq
    have h2 := length_le_justinLeft a m'
    simp only [length_append, length_singleton] at h1; omega
  exact ⟨(palindrome_justinLeft_append_iff a m').mp (hm_eq ▸ hm), hm'_lt,
    (isTwoPalindrome_justinLeft_iff a _).mp (hfull ▸ htp)⟩

private lemma central_step_of_eq_justinRight {α : Type*} [DecidableEq α] {a b : α}
    {m m' : List α} (hab : a ≠ b) (hm : m.Palindrome)
    (htp : (a :: m ++ [b]).IsTwoPalindrome)
    (hfull : a :: m ++ [b] = justinRight b (a :: m' ++ [b])) :
    m'.Palindrome ∧ m'.length < m.length ∧ (a :: m' ++ [b]).IsTwoPalindrome := by
  have hm_eq : m = b :: justinRight b m' := by
    have h1 : (a :: m) ++ [b] = (a :: (b :: justinRight b m')) ++ [b] := by
      simpa [append_assoc] using hfull.trans (justinRight_cons_append_singleton hab m')
    exact (cons.inj (append_cancel_right h1)).2
  have hm'_lt : m'.length < m.length := by
    have h1 := congrArg length hm_eq
    have h2 := length_le_justinRight b m'
    simp only [length_cons] at h1; omega
  exact ⟨(palindrome_cons_justinRight_iff b m').mp (hm_eq ▸ hm), hm'_lt,
    (isTwoPalindrome_justinRight_iff b _).mp (hfull ▸ htp)⟩

private lemma central_decomp_case_lt {α : Type*} [DecidableEq α] {n : ℕ}
    (ih : ∀ m' : List α, m'.length < n → ∀ (a b : α), a ≠ b → m'.Palindrome →
      (a :: m' ++ [b]).IsTwoPalindrome →
      m' = [] ∨ ∃ m'' : List α, m''.Palindrome ∧ m''.length < m'.length ∧
        (a :: m'' ++ [b]).IsTwoPalindrome ∧
        (a :: m' ++ [b] = justinLeft a (a :: m'' ++ [b]) ∨
          a :: m' ++ [b] = justinRight b (a :: m'' ++ [b])))
    {a b : α} {m p₁ p₂ : List α} (hm_len : m.length ≤ n) (hab : a ≠ b)
    (hm : m.Palindrome) (hm0 : m ≠ []) (hp₁ : p₁.Palindrome) (hp₂ : p₂.Palindrome)
    (hp₁_ne : p₁ ≠ []) (hp₂_ne : p₂ ≠ []) (hlt : p₁.length < p₂.length)
    (hsplit : a :: m ++ [b] = p₁ ++ p₂) :
    ∃ m' : List α, m'.Palindrome ∧ m'.length < m.length ∧
      (a :: m' ++ [b]).IsTwoPalindrome ∧
      (a :: m ++ [b] = justinLeft a (a :: m' ++ [b]) ∨
        a :: m ++ [b] = justinRight b (a :: m' ++ [b])) := by
  have htp : (a :: m ++ [b]).IsTwoPalindrome :=
    isTwoPalindrome_iff.mpr ⟨p₁, p₂, hp₁, hp₂, hsplit⟩
  cases hp₂ with
  | nil => exact absurd rfl hp₂_ne
  | singleton _ =>
    simp only [length_singleton] at hlt
    exact absurd (length_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)) hp₁_ne
  | cons_concat c hm₀ =>
    rename_i m₀
    have hcb : c = b := by
      have hrev := congrArg List.reverse hsplit
      simp only [cons_append, reverse_append, reverse_cons, reverse_nil, nil_append,
        append_assoc] at hrev
      exact (cons.inj hrev).1.symm
    subst c
    have hmm_eq : a :: m = p₁ ++ b :: m₀ :=
      append_cancel_right (by simpa [append_assoc] using hsplit)
    cases hp₁ with
    | nil => exact absurd rfl hp₁_ne
    | singleton d =>
      simp only [singleton_append, cons.injEq] at hmm_eq
      rcases hmm_eq with ⟨rfl, rfl⟩
      have hm₀_all := mem_eq_of_append_singleton_eq_cons
        (by have hrev := hm.reverse_eq; rwa [reverse_cons, hm₀.reverse_eq] at hrev)
      have hjm : justinRight b m₀ = m₀ := by
        rw [replicate_of_forall_eq hm₀_all]
        induction m₀.length with
        | zero => simp
        | succ k ihk => simp [replicate_succ, justinRight_cons, ihk]
      have hfull : a :: (b :: m₀) ++ [b] = justinRight b (a :: m₀ ++ [b]) := by
        rw [justinRight_cons_append_singleton hab m₀, hjm]
      have hs := central_step_of_eq_justinRight hab hm htp hfull
      exact ⟨m₀, hs.1, hs.2.1, hs.2.2, Or.inr hfull⟩
    | cons_concat d hr₁ =>
      rename_i r₁
      have hda : d = a := by simpa using (congrArg head? hmm_eq).symm
      subst d
      simp only [cons_append, cons.injEq] at hmm_eq
      have hm_decomp : m = r₁ ++ [a, b] ++ m₀ := by simpa [append_assoc] using hmm_eq.2
      have hm_rev : r₁ ++ [a, b] ++ m₀ = m₀ ++ [b, a] ++ r₁ := by
        calc r₁ ++ [a, b] ++ m₀ = m := hm_decomp.symm
          _ = m.reverse := hm.reverse_eq.symm
          _ = (r₁ ++ [a, b] ++ m₀).reverse := by rw [hm_decomp]
          _ = m₀ ++ [b, a] ++ r₁ := by
            simp [reverse_append, hm₀.reverse_eq, hr₁.reverse_eq, append_assoc]
      have hrm : r₁.length < m₀.length := by
        simp only [length_cons, length_append] at hlt; omega
      have hr₁_pref : r₁ <+: m₀ := by
        have h1 : r₁ <+: r₁ ++ ([a, b] ++ m₀) := prefix_append _ _
        have hrev' : r₁ ++ ([a, b] ++ m₀) = m₀ ++ ([b, a] ++ r₁) := by
          simpa [append_assoc] using hm_rev
        rw [hrev'] at h1
        exact (isPrefix_append_of_length (le_of_lt hrm)).mp h1
      rcases hr₁_pref with ⟨t, ht⟩
      have ht_len : 1 ≤ t.length := by
        have := congrArg length ht; rw [length_append] at this; omega
      rcases Nat.eq_or_lt_of_le ht_len with ht1 | ht2
      · obtain ⟨e, rfl⟩ : ∃ e, t = [e] := by
          cases t with
          | nil => simp at ht1
          | cons e t' =>
            have : t' = [] := eq_nil_of_length_eq_zero (by simpa using ht1)
            subst this; exact ⟨e, rfl⟩
        have hcancel : [a, b] ++ (r₁ ++ [e]) = [e, b, a] ++ r₁ := by
          have h := hm_rev; rw [← ht] at h; simp only [append_assoc] at h
          exact append_cancel_left h
        have hea : e = a := by simpa using (congrArg head? hcancel).symm
        subst e
        have hr₁_rep := replicate_of_forall_eq <| mem_eq_of_append_singleton_eq_cons
          (by simp only [cons_append, cons.injEq, true_and] at hcancel; exact hcancel)
        let m' := replicate r₁.length a ++ [b] ++ replicate r₁.length a
        have hrepL : ∀ n : ℕ, justinLeft a (replicate n a) = replicate n a := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn => simp [replicate_succ, justinLeft_cons, ihn]
        have hjl : a :: m ++ [b] = justinLeft a (a :: m' ++ [b]) := by
          rw [justinLeft_cons_append_singleton hab m', hm_decomp, ← ht, hr₁_rep]
          simp [m', justinLeft_append, ite_eq_right_iff.mpr (fun hh ↦ absurd hh hab.symm), hrepL,
            append_assoc]
        have hs := central_step_of_eq_justinLeft hab hm htp hjl
        exact ⟨m', hs.1, hs.2.1, hs.2.2, Or.inl hjl⟩
      · have hcancel : [a, b] ++ m₀ = t ++ ([b, a] ++ r₁) := by
          have h : r₁ ++ ([a, b] ++ m₀) = r₁ ++ (t ++ ([b, a] ++ r₁)) := by
            calc r₁ ++ ([a, b] ++ m₀) = m₀ ++ ([b, a] ++ r₁) := by
                    simpa [append_assoc] using hm_rev
              _ = (r₁ ++ t) ++ ([b, a] ++ r₁) := by rw [← ht]
              _ = r₁ ++ (t ++ ([b, a] ++ r₁)) := by simp [append_assoc]
          exact append_cancel_left h
        obtain ⟨s, rfl⟩ : ∃ s, t = [a, b] ++ s := by
          cases t with
          | nil => simp at ht2
          | cons t0 t' => cases t' with
            | nil => simp at ht2
            | cons t1 s =>
              simp only [cons_append, cons.injEq] at hcancel
              rcases hcancel with ⟨rfl, rfl, _⟩; exact ⟨s, rfl⟩
        have hm₀_eq : m₀ = s ++ [b, a] ++ r₁ := by
          simp only [cons_append, cons.injEq, true_and, append_assoc] at hcancel
          simpa [append_assoc] using hcancel
        have hs_pal : s.Palindrome := by
          have h1 : r₁ ++ [a, b] ++ s = m₀ := by rw [← ht, append_assoc]
          have h2 : m₀ = s.reverse ++ [b, a] ++ r₁ := by
            calc m₀ = m₀.reverse := hm₀.reverse_eq.symm
              _ = (r₁ ++ [a, b] ++ s).reverse := by rw [← h1]
              _ = s.reverse ++ [b, a] ++ r₁ := by
                simp [reverse_append, hr₁.reverse_eq, append_assoc]
          rw [hm₀_eq] at h2
          have h2' : s ++ ([b, a] ++ r₁) = s.reverse ++ ([b, a] ++ r₁) := by
            simpa [append_assoc] using h2
          have hs_eq : s = s.reverse := append_cancel_right h2'
          exact Palindrome.of_reverse_eq hs_eq.symm
        have hm₀_tp : (a :: m₀ ++ [b]).IsTwoPalindrome :=
          isTwoPalindrome_iff.mpr ⟨a :: (r₁ ++ [a]), b :: (s ++ [b]),
            Palindrome.cons_concat a hr₁, Palindrome.cons_concat b hs_pal,
            by rw [← ht]; simp [append_assoc]⟩
        have hm₀_lt : m₀.length < n := by
          have := congrArg length hm_decomp
          simp only [length_append, length_cons, length_nil] at this; omega
        have hm₀_ne : m₀ ≠ [] := by rw [← ht]; simp
        rcases ih m₀ hm₀_lt a b hab hm₀ hm₀_tp with
          rfl | ⟨m'', _, _, _, hL | hR⟩
        · exact absurd rfl hm₀_ne
        · have hm₀_j : m₀ = justinLeft a m'' ++ [a] := by
            have h1 : (a :: m₀) ++ [b] = (a :: (justinLeft a m'' ++ [a])) ++ [b] := by
              simpa [append_assoc] using hL.trans (justinLeft_cons_append_singleton hab m'')
            exact (cons.inj (append_cancel_right h1)).2
          have hsplit₀ : justinLeft a (a :: m'' ++ [b]) =
              (a :: (r₁ ++ [a])) ++ (b :: (s ++ [b])) := by
            rw [← hL, ← ht]; simp [append_assoc]
          rcases justinLeft_eq_append hsplit₀ (cons_ne_nil b _) with
            ⟨w₁, w₂, _, hw₂, _, hB⟩ | ⟨w₁, z, w₂, _, _, hA, hB⟩
          · exfalso
            cases w₂ with
            | nil => exact hw₂ rfl
            | cons y v =>
              obtain ⟨t', ht'⟩ := justinLeft_head_eq (x := a) (y := y) (v := v)
              rw [ht'] at hB; exact hab (cons.inj hB).1.symm
          · have hzb : z = b := (cons.inj hB).1.symm
            subst z
            have hw₁_eq : justinLeft a w₁ = a :: r₁ :=
              append_cancel_right (by simpa [cons_append] using hA.symm)
            have hw₁_ne : w₁ ≠ [] := by
              intro hw10; rw [hw10, justinLeft_nil] at hw₁_eq; exact absurd hw₁_eq (by simp)
            obtain ⟨c, w₁', rfl⟩ := exists_cons_of_ne_nil hw₁_ne
            have hca : c = a := by
              by_contra hca_ne
              rw [justinLeft_cons, ite_eq_right_iff.mpr (fun hh ↦ absurd hh hca_ne)] at hw₁_eq
              have hr₁_eq : c :: justinLeft a w₁' = r₁ := by
                simpa [cons_append] using hw₁_eq
              obtain ⟨t', rfl⟩ : ∃ t', r₁ = c :: t' := ⟨justinLeft a w₁', hr₁_eq.symm⟩
              have hm₀_start : m₀ = c :: (t' ++ [a, b] ++ s) := by rw [← ht]; simp [append_assoc]
              have hm₀_end : m₀.reverse = a :: (justinLeft a m'').reverse := by
                rw [hm₀_j, reverse_append]; simp
              rw [hm₀.reverse_eq, hm₀_start] at hm₀_end
              exact hca_ne (cons.inj hm₀_end).1
            subst c
            let m' := w₁' ++ [b] ++ m''
            have hfull : a :: m ++ [b] = justinLeft a (a :: m' ++ [b]) := by
              have hjl : justinLeft a (a :: m' ++ [b]) =
                  justinLeft a (a :: w₁') ++ justinLeft a [b] ++ justinLeft a (m'' ++ [b]) := by
                have hsplit_m : a :: m' ++ [b] = (a :: w₁') ++ [b] ++ (m'' ++ [b]) := by
                  simp [m', append_assoc]
                rw [hsplit_m, justinLeft_append, justinLeft_append]
              rw [hjl, hw₁_eq, justinLeft_singleton,
                ite_eq_right_iff.mpr (fun hh ↦ absurd hh hab.symm),
                justinLeft_append, justinLeft_singleton,
                ite_eq_right_iff.mpr (fun hh ↦ absurd hh hab.symm)]
              have hm₀_b : justinLeft a m'' ++ [a, b] = m₀ ++ [b] := by
                rw [hm₀_j]; simp [append_assoc]
              rw [hm₀_b, hm_decomp]; simp [append_assoc]
            have hs := central_step_of_eq_justinLeft hab hm htp hfull
            exact ⟨m', hs.1, hs.2.1, hs.2.2, Or.inl hfull⟩
        · have hm₀_j : m₀ = b :: justinRight b m'' := by
            have h1 : (a :: m₀) ++ [b] = (a :: (b :: justinRight b m'')) ++ [b] := by
              simpa [append_assoc] using hR.trans (justinRight_cons_append_singleton hab m'')
            exact (cons.inj (append_cancel_right h1)).2
          have hsplit₀ : justinRight b (a :: m'' ++ [b]) =
              (a :: (r₁ ++ [a])) ++ (b :: (s ++ [b])) := by
            rw [← hR, ← ht]; simp [append_assoc]
          rcases justinRight_eq_append hsplit₀ (cons_ne_nil b _) with
            ⟨w₁, _, _, _, hA, _⟩ | ⟨w₁, z, w₂, _, hzb, hA, _⟩
          · exfalso
            have hw₁_ne : w₁ ≠ [] := by
              intro hw10; rw [hw10, justinRight_nil] at hA; simp at hA
            have hlast_a : (a :: (r₁ ++ [a])).getLast (cons_ne_nil a _) = a :=
              getLast_append_singleton (a :: r₁)
            have hlast_b : (a :: (r₁ ++ [a])).getLast (cons_ne_nil a _) = b := by
              cases w₁ using reverseRecOn with
              | nil => exact absurd rfl hw₁_ne
              | append_singleton u z =>
                have hA' : a :: (r₁ ++ [a]) = justinRight b u ++ justinRight b [z] := by
                  simpa [justinRight_append] using hA
                simp only [justinRight_singleton] at hA'
                split_ifs at hA'
                · simp only [hA']; exact getLast_append_singleton _
                · have hA'' : a :: (r₁ ++ [a]) = (justinRight b u ++ [z]) ++ [b] := by
                    simpa [append_assoc] using hA'
                  simp only [hA'']; exact getLast_append_singleton _
            exact hab (hlast_a.symm.trans hlast_b)
          · have hza : z = a := by
              have hrev := congrArg List.reverse hA
              simp only [reverse_cons, reverse_append, reverse_nil, nil_append,
                cons_append] at hrev
              exact (cons.inj hrev).1.symm
            subst z
            have hw₁_eq : justinRight b w₁ = a :: r₁ :=
              append_cancel_right (by simpa [cons_append] using hA.symm)
            have hw₁_ne : w₁ ≠ [] := by
              intro hw10; rw [hw10, justinRight_nil] at hw₁_eq; exact absurd hw₁_eq (by simp)
            obtain ⟨c, w₁', rfl⟩ := exists_cons_of_ne_nil hw₁_ne
            have hca : c = a := by
              rw [justinRight_cons] at hw₁_eq
              split_ifs at hw₁_eq with hcb
              · subst c; exact absurd (cons.inj hw₁_eq).1.symm hzb
              · have h_eq : c = a ∧ b :: justinRight b w₁' = r₁ := by
                  simpa [cons_append] using hw₁_eq
                exact h_eq.1
            subst c
            let m' := w₁' ++ [a, b] ++ m''
            have hfull : a :: m ++ [b] = justinRight b (a :: m' ++ [b]) := by
              have hjr : justinRight b (a :: m' ++ [b]) =
                  justinRight b (a :: w₁') ++ justinRight b [a] ++
                    justinRight b (b :: m'' ++ [b]) := by
                have hsplit_m : a :: m' ++ [b] = (a :: w₁') ++ [a] ++ (b :: m'' ++ [b]) := by
                  simp [m', append_assoc]
                rw [hsplit_m, justinRight_append, justinRight_append]
              have hjr_tail : justinRight b (b :: m'' ++ [b]) = b :: justinRight b m'' ++ [b] := by
                rw [cons_append, justinRight_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                  justinRight_append, justinRight_singleton,
                  ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
                simp
              rw [hjr, hw₁_eq, justinRight_singleton, ite_eq_right_iff.mpr (fun hh ↦ absurd hh hzb),
                hjr_tail, ← hm₀_j, hm_decomp]
              simp [append_assoc]
            have hs := central_step_of_eq_justinRight hab hm htp hfull
            exact ⟨m', hs.1, hs.2.1, hs.2.2, Or.inr hfull⟩

private lemma central_decomp_aux {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (m : List α), m.length ≤ n → ∀ (a b : α), a ≠ b → m.Palindrome →
      (a :: m ++ [b]).IsTwoPalindrome →
      m = [] ∨ ∃ m' : List α, m'.Palindrome ∧ m'.length < m.length ∧
        (a :: m' ++ [b]).IsTwoPalindrome ∧
        (a :: m ++ [b] = justinLeft a (a :: m' ++ [b]) ∨
          a :: m ++ [b] = justinRight b (a :: m' ++ [b])) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ih' : ∀ m' : List α, m'.length < n → ∀ (a b : α), a ≠ b → m'.Palindrome →
        (a :: m' ++ [b]).IsTwoPalindrome →
        m' = [] ∨ ∃ m'' : List α, m''.Palindrome ∧ m''.length < m'.length ∧
          (a :: m'' ++ [b]).IsTwoPalindrome ∧
          (a :: m' ++ [b] = justinLeft a (a :: m'' ++ [b]) ∨
            a :: m' ++ [b] = justinRight b (a :: m'' ++ [b])) :=
      fun m' hm' a b hab hpm htp ↦ ih m'.length hm' m' le_rfl a b hab hpm htp
    intro m hm_len a b hab hm htp
    by_cases hm0 : m = []
    · exact Or.inl hm0
    · refine Or.inr ?_
      rcases isTwoPalindrome_iff.mp htp with ⟨p₁, p₂, hp₁, hp₂, heq⟩
      have hnot_pal : ¬ (a :: (m ++ [b])).Palindrome := by
        intro h
        have hrev := h.reverse_eq
        simp only [reverse_cons, reverse_append, reverse_nil, nil_append, cons_append] at hrev
        exact hab (cons.inj hrev).1.symm
      have hp₁_ne : p₁ ≠ [] := by
        rintro rfl; rw [nil_append, cons_append] at heq; exact hnot_pal (heq ▸ hp₂)
      have hp₂_ne : p₂ ≠ [] := by
        rintro rfl; rw [append_nil, cons_append] at heq; exact hnot_pal (heq ▸ hp₁)
      have hlen_ne : p₁.length ≠ p₂.length := by
        intro hlen_eq
        have htot : m.length + 2 = p₁.length + p₂.length := by
          have := congrArg length heq; simpa [length_append] using this
        have hm_pos : 0 < m.length := length_pos_of_ne_nil hm0
        cases hp₁ with
        | nil => exact absurd rfl hp₁_ne
        | singleton _ => simp only [length_singleton] at hlen_eq htot; omega
        | cons_concat c hr₁ =>
          rename_i r₁
          cases hp₂ with
          | nil => exact absurd rfl hp₂_ne
          | singleton _ => simp only [length_cons, length_append, length_nil] at hlen_eq; omega
          | cons_concat d hr₂ =>
            rename_i r₂
            have hca : c = a := by simpa using (congrArg head? heq).symm
            subst c
            have hdb : d = b := by
              have hrev := congrArg List.reverse heq
              simp only [cons_append, reverse_append, reverse_cons, reverse_nil,
                nil_append, append_assoc] at hrev
              exact (cons.inj hrev).1.symm
            subst d
            have hmm_eq : a :: m = a :: (r₁ ++ [a, b] ++ r₂) :=
              append_cancel_right (by simpa [append_assoc] using heq)
            have hm_eq : m = r₁ ++ [a, b] ++ r₂ := by
              simpa [append_assoc] using (cons.inj hmm_eq).2
            have hr_eq : r₁.length = r₂.length := by
              simp only [length_cons, length_append] at hlen_eq; omega
            have hm_rev : r₁ ++ ([a, b] ++ r₂) = r₂ ++ ([b, a] ++ r₁) := by
              calc r₁ ++ ([a, b] ++ r₂) = m := by simpa [append_assoc] using hm_eq.symm
                _ = m.reverse := hm.reverse_eq.symm
                _ = (r₁ ++ [a, b] ++ r₂).reverse := by rw [hm_eq]
                _ = r₂ ++ ([b, a] ++ r₁) := by
                  simp [reverse_append, hr₁.reverse_eq, hr₂.reverse_eq, append_assoc]
            exact hab (cons.inj (append_inj hm_rev hr_eq).2).1
      rcases lt_or_gt_of_ne hlen_ne with h12 | h21
      · exact central_decomp_case_lt ih' hm_len hab hm hm0 hp₁ hp₂ hp₁_ne hp₂_ne h12 heq
      · have heq_rev : b :: m ++ [a] = p₂ ++ p₁ := by
          have h := congrArg List.reverse heq
          simpa [reverse_cons, reverse_append, hm.reverse_eq, hp₁.reverse_eq, hp₂.reverse_eq,
            append_assoc] using h
        obtain ⟨m', hm'_pal, hm'_lt, htp', hLR⟩ :=
          central_decomp_case_lt ih' hm_len hab.symm hm hm0 hp₂ hp₁ hp₂_ne hp₁_ne h21 heq_rev
        have htp_rev : (a :: m' ++ [b]).IsTwoPalindrome := by
          rw [← isTwoPalindrome_reverse_iff]
          simpa [reverse_cons, reverse_append, hm'_pal.reverse_eq, append_assoc] using htp'
        refine ⟨m', hm'_pal, hm'_lt, htp_rev, ?_⟩
        rcases hLR with hL | hR
        · have hrev := congrArg List.reverse hL
          simp only [reverse_cons, reverse_append, reverse_nil, nil_append, hm.reverse_eq,
            hm'_pal.reverse_eq, justinLeft_reverse] at hrev
          exact Or.inr (by simpa [append_assoc] using hrev)
        · have hrev := congrArg List.reverse hR
          simp only [reverse_cons, reverse_append, reverse_nil, nil_append, hm.reverse_eq,
            hm'_pal.reverse_eq, justinRight_reverse] at hrev
          exact Or.inl (by simpa [append_assoc] using hrev)

/-- Recursive Justin decomposition of two-letter central words: if `a ≠ b`, `m` is a palindrome,
and `a :: m ++ [b]` is a product of two palindromes, then either `m = []` or `a :: m ++ [b]` is
the image under `justinLeft a` or `justinRight b` of a strictly shorter two-letter central word
`a :: m' ++ [b]`. -/
theorem exists_justinLeft_or_justinRight_of_two_letter_isTwoPalindrome {α : Type*} [DecidableEq α]
    {a b : α} {m : List α} (hab : a ≠ b) (hm : m.Palindrome)
    (htp : (a :: m ++ [b]).IsTwoPalindrome) :
    m = [] ∨ ∃ m' : List α, m'.Palindrome ∧ m'.length < m.length ∧
      (a :: m' ++ [b]).IsTwoPalindrome ∧
      (a :: m ++ [b] = justinLeft a (a :: m' ++ [b]) ∨
        a :: m ++ [b] = justinRight b (a :: m' ++ [b])) :=
  central_decomp_aux m.length m le_rfl a b hab hm htp

private lemma isLyndon_and_isPerfectlyClustering_pair {α : Type*} [LinearOrder α]
    {a b : α} (hab : a < b) : [a, b].IsLyndon ∧ [a, b].IsPerfectlyClustering := by
  constructor
  · rw [isLyndon_iff_lt_rotate]
    refine ⟨by simp, fun k hk0 hk ↦ ?_⟩
    simp only [length_cons, length_nil] at hk
    have hk1 : k = 1 := by omega
    subst hk1
    simp only [rotate_cons_succ, rotate_zero]
    exact palBWT_cons_lt_cons_iff.mpr (Or.inl hab)
  · rw [isPerfectlyClustering_iff_forall_rotate_lt]
    intro i j hij
    have hi_lt : i.val < 2 := by simpa using i.isLt
    have hj_lt : j.val < 2 := by simpa using j.isLt
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · exfalso; simp [hi0, hj0] at hij
    · simp [hi0, hj1, hab.le]
    · exfalso
      have hgt : ([a, b] : List α).rotate j < ([a, b] : List α).rotate i := by
        simp only [hi1, hj0, rotate_zero, rotate_cons_succ]
        exact palBWT_cons_lt_cons_iff.mpr (Or.inl hab)
      exact lt_asymm hij hgt
    · exfalso; simp [hi1, hj1] at hij

private lemma isLyndon_and_isPerfectlyClustering_central_aux {α : Type*} [LinearOrder α] :
    ∀ n : ℕ, ∀ (m : List α), m.length ≤ n → ∀ (a b : α), a < b → m.Palindrome →
      (a :: m ++ [b]).IsTwoPalindrome →
      (a :: m ++ [b]).IsLyndon ∧ (a :: m ++ [b]).IsPerfectlyClustering := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm_len a b hab hm htp
    rcases exists_justinLeft_or_justinRight_of_two_letter_isTwoPalindrome
        (ne_of_lt hab) hm htp with rfl | ⟨m', hm'_pal, hm'_lt, hu_tp, heq⟩
    · exact isLyndon_and_isPerfectlyClustering_pair hab
    · obtain ⟨hu_lyn, hu_pc⟩ :=
        ih m'.length (Nat.lt_of_lt_of_le hm'_lt hm_len) m' le_rfl a b hab hm'_pal hu_tp
      have hu_mem : ∀ y ∈ a :: m' ++ [b], y = a ∨ y = b := fun y hy ↦ by
        simp only [cons_append, mem_cons, mem_append, mem_nil_iff, or_false] at hy
        rcases hy with rfl | hym | rfl
        · exact Or.inl rfl
        · exact mem_eq_or_eq_of_palindrome_of_isTwoPalindrome (ne_of_lt hab) hm'_pal hu_tp y hym
        · exact Or.inr rfl
      have hle_a : ∀ y ∈ a :: m' ++ [b], a ≤ y := fun y hy ↦
        (hu_mem y hy).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hab.le)
      have hle_b : ∀ y ∈ a :: m' ++ [b], y ≤ b := fun y hy ↦
        (hu_mem y hy).elim (fun h ↦ h ▸ hab.le) (fun h ↦ h ▸ le_rfl)
      rcases heq with hL | hR
      · rw [hL]
        exact ⟨(isLyndon_justinLeft_iff a hle_a).mpr hu_lyn,
          (isPerfectlyClustering_justinLeft_iff a hle_a).mpr hu_pc⟩
      · rw [hR]
        exact ⟨(isLyndon_justinRight_iff b hle_b).mpr hu_lyn,
          (isPerfectlyClustering_justinRight_iff b hle_b).mpr hu_pc⟩

/-- Every ordered two-letter central word `a :: m ++ [b]` (`a < b`, `m.Palindrome`,
`(a :: m ++ [b]).IsTwoPalindrome`) is both a Lyndon word and perfectly clustering. -/
theorem isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome
    {α : Type*} [LinearOrder α] {a b : α} {m : List α} (hab : a < b) (hm : m.Palindrome)
    (htp : (a :: m ++ [b]).IsTwoPalindrome) :
    (a :: m ++ [b]).IsLyndon ∧ (a :: m ++ [b]).IsPerfectlyClustering :=
  isLyndon_and_isPerfectlyClustering_central_aux m.length m le_rfl a b hab hm htp

end TwoLetterCentralWords

/-! ### Concrete witnesses -/

section ConcreteWitnesses

/-- Concrete binary and ternary witnesses verifying central word decomposition, two-palindrome
reversal conjugacy, Lyndonness, and perfect clustering. -/
theorem palindromicBWT_witness :
    let w₁ : List Bool := false :: [false, true, false] ++ [true]
    let w₂ : List Bool := false :: [true, false, true] ++ [true]
    let w₃ : List (Fin 3) := [0, 2, 1, 2]
    w₁ = justinLeft false [false, true, true] ∧
      w₂ = justinRight true [false, false, true] ∧
      w₁.IsRotated w₁.reverse ∧
      w₁.IsLyndon ∧ w₁.IsPerfectlyClustering ∧
      w₂.IsLyndon ∧ w₂.IsPerfectlyClustering ∧
      w₃.IsTwoPalindrome ∧ w₃.IsLyndon ∧ w₃.IsPerfectlyClustering := by
  intro w₁ w₂ w₃
  have h1_tp : w₁.IsTwoPalindrome :=
    isTwoPalindrome_iff.mpr ⟨[false, false], [true, false, true],
      Palindrome.of_reverse_eq (by decide), Palindrome.of_reverse_eq (by decide), rfl⟩
  have h1_pair := isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome
    Bool.false_lt_true (Palindrome.of_reverse_eq (by decide)) h1_tp
  have h2_tp : w₂.IsTwoPalindrome :=
    isTwoPalindrome_iff.mpr ⟨[false, true, false], [true, true],
      Palindrome.of_reverse_eq (by decide), Palindrome.of_reverse_eq (by decide), rfl⟩
  have h2_pair := isLyndon_and_isPerfectlyClustering_of_palindrome_of_isTwoPalindrome
    Bool.false_lt_true (Palindrome.of_reverse_eq (by decide)) h2_tp
  have h3_tp : w₃.IsTwoPalindrome :=
    isTwoPalindrome_iff.mpr ⟨[0], [2, 1, 2], Palindrome.singleton 0,
      Palindrome.of_reverse_eq (by decide), rfl⟩
  have h3_pc : w₃.IsPerfectlyClustering := by
    rw [isPerfectlyClustering_iff_forall_rotate_lt]
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  refine ⟨by simp [w₁, justinLeft_cons, justinLeft_nil],
    by simp [w₂, justinRight_cons, justinRight_nil],
    h1_tp.isRotated_reverse, h1_pair.1, h1_pair.2,
    h2_pair.1, h2_pair.2, h3_tp, by decide, h3_pc⟩

end ConcreteWitnesses

end List
