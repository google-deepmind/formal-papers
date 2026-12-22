/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import PaperLib.Combinatorics.Young.TransposeInsert
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.RobinsonSchensted

import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.LongestSubsequence

/-!
# Knuth Equivalence, the Plactic Monoid, Reversal Symmetry, and Longest Subsequences

This module develops Knuth equivalence over an arbitrary `[LinearOrder α]`, the plactic monoid
`Plactic.PlacticMonoid α`, row reading words of semistandard tableaux, **Knuth's theorem** (two
words are Knuth-equivalent iff they have the same Schensted insertion tableau), word-reversal
transposition symmetry, Schensted's row/column insertion commutation theorem, and Schensted's
longest increasing and decreasing subsequence theorems.

An elementary Knuth move (`Plactic.KnuthStep`) swaps adjacent letters in either configuration
`[a, c, b] ↔ [c, a, b]` (`a ≤ b < c`) or `[b, a, c] ↔ [b, c, a]` (`a < b ≤ c`). Its equivalence
closure `Plactic.KnuthEquiv` is a monoid congruence on `List α` yielding `Plactic.PlacticMonoid α`,
and respects word reversal on duplicate-free words (`Plactic.KnuthEquiv.reverse`). Row insertion
preserves Knuth equivalence on `Plactic.rowReadingWord`
(`Plactic.knuthEquiv_rowReadingWord_rowInsert`), while inserting `rowReadingWord T` recovers `T`
(`Plactic.insertionTableau_rowReadingWord`), giving `Plactic.knuthEquiv_iff_insertionTableau_eq`
and `Plactic.PlacticMonoid.equivTableauRows`.

For duplicate-free words and tableaux, reversing `rowReadingWord P` yields the transposed tableau
`RobinsonSchensted.transposeRows P` (`Plactic.insertionTableau_reverse_rowReadingWord`), giving
word-reversal transposition (`Plactic.insertionTableau_reverse`,
`RobinsonSchensted.robinsonSchensted_reverse_fst`), left-insertion as column insertion
(`RobinsonSchensted.robinsonSchensted_cons_fst`), Schensted's commutation theorem
(`RobinsonSchensted.rowInsert_colInsert_comm`), and longest subsequence characterizations
(`RobinsonSchensted.exists_sortedGT_sublist_length_iff`,
`Equiv.Perm.exists_sortedLT_sublist_length_iff_le_rowLen_zero_rsk`,
`Equiv.Perm.exists_sortedGT_sublist_length_iff_le_colLen_zero_rsk`).

## Main declarations

- `Plactic.rowReadingWord`, `rowReadingWord_def`, `rowReadingWord_nil`, `rowReadingWord_cons`,
  `rowReadingWord_perm_flatten`, `mem_rowReadingWord_iff`, `count_rowReadingWord`.
- `Plactic.KnuthStep`, `Plactic.KnuthEquiv`, `KnuthStep.knuthEquiv`, `knuthEquiv_refl`,
  `knuthEquiv_symm`, `knuthEquiv_trans`, `KnuthEquiv.symm`, `KnuthEquiv.trans`,
  `knuthEquiv_equivalence`, `KnuthEquiv.append_left`, `KnuthEquiv.append_right`,
  `KnuthEquiv.append`, `KnuthEquiv.perm`, `KnuthEquiv.length_eq`, `KnuthEquiv.mem_iff`,
  `KnuthEquiv.count_eq`, `knuthStep_reverse`, `KnuthEquiv.reverse`.
- `Plactic.knuthSetoid`, `Plactic.PlacticMonoid`, `PlacticMonoid.instMonoid`,
  `PlacticMonoid.mk`, `PlacticMonoid.mk_nil`, `PlacticMonoid.mk_append`,
  `PlacticMonoid.mk_eq_mk_iff`.
- `Plactic.insertionTableau`, `insertionTableau_def`, `insertionTableau_nil`,
  `insertionTableau_append_singleton`, `insertionTableau_append`, `isTableauRows_insertionTableau`,
  `flatten_insertionTableau_perm`.
- `Plactic.rowBump_knuthEquiv`, `Plactic.knuthEquiv_rowReadingWord_rowInsert`,
  `Plactic.knuthEquiv_rowReadingWord_insertionTableau`,
  `Plactic.foldl_rowInsert_eq_cons_of_isRowAbove`, `Plactic.insertionTableau_rowReadingWord`.
- `Plactic.knuthEquiv_imp_insertionTableau_eq`, `Plactic.knuthEquiv_iff_insertionTableau_eq`,
  `Plactic.PlacticMonoid.toInsertionTableau`, `Plactic.PlacticMonoid.equivTableauRows`.
- `Plactic.insertionTableau_map_of_strictMono`, `Plactic.knuthEquiv_map_iff_of_strictMono`,
  `Plactic.PlacticMonoid.map`, `Plactic.knuthEquiv_one_three_two`,
  `Plactic.not_knuthEquiv_one_two_two_one`.
- `Plactic.insertionTableau_reverse_rowReadingWord`, `Plactic.insertionTableau_reverse`:
  reversal of row reading words and duplicate-free words transposes the insertion tableau.
- `RobinsonSchensted.robinsonSchensted_reverse_fst`, `RobinsonSchensted.robinsonSchensted_cons_fst`,
  `RobinsonSchensted.rowInsert_colInsert_comm`,
  `RobinsonSchensted.exists_sortedGT_sublist_length_iff`,
  `Equiv.Perm.exists_sortedLT_sublist_length_iff_le_rowLen_zero_rsk`,
  `Equiv.Perm.exists_sortedGT_sublist_length_iff_le_colLen_zero_rsk`:
  word-reversal transposition, column-insertion prefixing, Schensted row/column commutation, and
  longest monotone subsequence theorems.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179--191.
* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 2.1 and Appendix A.1.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Appendix 1, Theorem A1.2.10.
* B. E. Sagan, *The Symmetric Group*, 2nd ed., Springer GTM 203 (2001), Sections 3.2--3.4.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Plactic

open TauCeti

open List

/-! ### Row reading words -/

section RowReadingWord

variable {α : Type*}

/-- The **row reading word** of a list of rows `T`, obtained by concatenating its rows from bottom
to top and reading each row from left to right. -/
@[expose]
def rowReadingWord (T : List (List α)) : List α := T.reverse.flatten

/-- Unfolds `Plactic.rowReadingWord`. -/
theorem rowReadingWord_def (T : List (List α)) : rowReadingWord T = T.reverse.flatten := rfl

/-- The row reading word of the empty list of rows is empty. -/
@[simp]
theorem rowReadingWord_nil : rowReadingWord ([] : List (List α)) = [] := rfl

/-- Prepending a top row `row` appends `row` to the end of the row reading word. -/
@[simp]
theorem rowReadingWord_cons (row : List α) (T : List (List α)) :
    rowReadingWord (row :: T) = rowReadingWord T ++ row := by simp [rowReadingWord]

/-- The row reading word of a single-row tableau is that row. -/
theorem rowReadingWord_singleton (row : List α) : rowReadingWord [row] = row := by simp

/-- The row reading word reverses the concatenation of lists of rows. -/
@[simp]
theorem rowReadingWord_append (T₁ T₂ : List (List α)) :
    rowReadingWord (T₁ ++ T₂) = rowReadingWord T₂ ++ rowReadingWord T₁ := by simp [rowReadingWord]

/-- Mapping a function over every entry commutes with `Plactic.rowReadingWord`. -/
@[simp]
theorem rowReadingWord_map {β : Type*} (f : α → β) (T : List (List α)) :
    rowReadingWord (T.map (List.map f)) = (rowReadingWord T).map f := by
  simp [rowReadingWord, List.map_reverse, List.map_flatten]

/-- The row reading word of `T` is a permutation of `T.flatten`. -/
theorem rowReadingWord_perm_flatten (T : List (List α)) :
    (rowReadingWord T).Perm T.flatten := by
  induction T with
  | nil => simp
  | cons row T ih =>
    rw [rowReadingWord_cons, List.flatten_cons]
    exact (ih.append_right row).trans List.perm_append_comm

/-- A letter occurs in `rowReadingWord T` if and only if it belongs to some row of `T`. -/
@[simp]
theorem mem_rowReadingWord_iff {x : α} {T : List (List α)} :
    x ∈ rowReadingWord T ↔ ∃ row ∈ T, x ∈ row := by simp [rowReadingWord]

/-- The multiplicity of `x` in `rowReadingWord T` equals its multiplicity in `T.flatten`. -/
theorem count_rowReadingWord [BEq α] (T : List (List α)) (x : α) :
    (rowReadingWord T).count x = T.flatten.count x := by
  rw [rowReadingWord_def, List.count_flatten, List.count_flatten, List.map_reverse,
    List.sum_reverse]

/-- The length of `rowReadingWord T` equals the length of `T.flatten`. -/
@[simp]
theorem length_rowReadingWord (T : List (List α)) :
    (rowReadingWord T).length = T.flatten.length := (rowReadingWord_perm_flatten T).length_eq

end RowReadingWord

/-! ### Elementary Knuth moves and Knuth equivalence -/

section KnuthRelation

variable {α : Type*} [LinearOrder α]

/-- An **elementary Knuth transposition** on words over `[LinearOrder α]`:
either `x ++ [a, c, b] ++ y ↦ x ++ [c, a, b] ++ y` with `a ≤ b < c`, or
`x ++ [b, a, c] ++ y ↦ x ++ [b, c, a] ++ y` with `a < b ≤ c`. -/
inductive KnuthStep : List α → List α → Prop where
  /-- Elementary Knuth move `a c b ↦ c a b` under `a ≤ b < c`. -/
  | acb_cab (x y : List α) {a b c : α} (hab : a ≤ b) (hbc : b < c) :
      KnuthStep (x ++ [a, c, b] ++ y) (x ++ [c, a, b] ++ y)
  /-- Elementary Knuth move `b a c ↦ b c a` under `a < b ≤ c`. -/
  | bac_bca (x y : List α) {a b c : α} (hab : a < b) (hbc : b ≤ c) :
      KnuthStep (x ++ [b, a, c] ++ y) (x ++ [b, c, a] ++ y)

/-- **Knuth equivalence** (`u ≡ v`) on words over `[LinearOrder α]`, defined as the equivalence
closure of `Plactic.KnuthStep`. -/
@[expose]
def KnuthEquiv (u v : List α) : Prop := Relation.EqvGen KnuthStep u v

/-- Unfolds `Plactic.KnuthEquiv` to `Relation.EqvGen KnuthStep`. -/
theorem knuthEquiv_def (u v : List α) : KnuthEquiv u v ↔ Relation.EqvGen KnuthStep u v := Iff.rfl

/-- Every elementary Knuth move witnesses Knuth equivalence. -/
theorem knuthEquiv_of_step {u v : List α} (h : KnuthStep u v) : KnuthEquiv u v :=
  Relation.EqvGen.rel u v h

/-- Dot-notation wrapper converting a `Plactic.KnuthStep` into `Plactic.KnuthEquiv`. -/
theorem KnuthStep.knuthEquiv {u v : List α} (h : KnuthStep u v) : KnuthEquiv u v :=
  knuthEquiv_of_step h

/-- Knuth equivalence is reflexive. -/
@[simp, refl]
theorem knuthEquiv_refl (w : List α) : KnuthEquiv w w := Relation.EqvGen.refl w

/-- Knuth equivalence is symmetric. -/
@[symm]
theorem knuthEquiv_symm {u v : List α} (h : KnuthEquiv u v) : KnuthEquiv v u :=
  Relation.EqvGen.symm u v h

/-- Dot-notation wrapper for symmetry of `Plactic.KnuthEquiv`. -/
theorem KnuthEquiv.symm {u v : List α} (h : KnuthEquiv u v) : KnuthEquiv v u :=
  knuthEquiv_symm h

/-- Knuth equivalence is transitive. -/
@[trans]
theorem knuthEquiv_trans {u v w : List α} (h₁ : KnuthEquiv u v) (h₂ : KnuthEquiv v w) :
    KnuthEquiv u w := Relation.EqvGen.trans u v w h₁ h₂

/-- Dot-notation wrapper for transitivity of `Plactic.KnuthEquiv`. -/
theorem KnuthEquiv.trans {u v w : List α} (h₁ : KnuthEquiv u v) (h₂ : KnuthEquiv v w) :
    KnuthEquiv u w :=
  knuthEquiv_trans h₁ h₂

/-- `Plactic.KnuthEquiv` is an equivalence relation on `List α`. -/
theorem knuthEquiv_equivalence : Equivalence (KnuthEquiv (α := α)) :=
  Relation.EqvGen.equivalence _

instance instIsEquivKnuthEquiv : IsEquiv (List α) KnuthEquiv := knuthEquiv_equivalence.isEquiv

instance instTransKnuthEquiv : Trans (KnuthEquiv (α := α)) KnuthEquiv KnuthEquiv :=
  ⟨fun h₁ h₂ ↦ knuthEquiv_trans h₁ h₂⟩

instance instTransKnuthStepKnuthEquiv : Trans (KnuthStep (α := α)) KnuthEquiv KnuthEquiv :=
  ⟨fun h₁ h₂ ↦ knuthEquiv_trans (knuthEquiv_of_step h₁) h₂⟩

instance instTransKnuthEquivKnuthStep : Trans (KnuthEquiv (α := α)) KnuthStep KnuthEquiv :=
  ⟨fun h₁ h₂ ↦ knuthEquiv_trans h₁ (knuthEquiv_of_step h₂)⟩

/-- Left concatenation preserves `Plactic.KnuthStep`. -/
theorem KnuthStep.append_left {u v : List α} (h : KnuthStep u v) (z : List α) :
    KnuthStep (z ++ u) (z ++ v) := by
  cases h with
  | acb_cab x y hab hbc => simpa only [List.append_assoc] using acb_cab (z ++ x) y hab hbc
  | bac_bca x y hab hbc => simpa only [List.append_assoc] using bac_bca (z ++ x) y hab hbc

/-- Right concatenation preserves `Plactic.KnuthStep`. -/
theorem KnuthStep.append_right {u v : List α} (h : KnuthStep u v) (z : List α) :
    KnuthStep (u ++ z) (v ++ z) := by
  cases h with
  | acb_cab x y hab hbc => simpa only [List.append_assoc] using acb_cab x (y ++ z) hab hbc
  | bac_bca x y hab hbc => simpa only [List.append_assoc] using bac_bca x (y ++ z) hab hbc

/-- Left concatenation preserves `Plactic.KnuthEquiv`. -/
theorem KnuthEquiv.append_left {u v : List α} (h : KnuthEquiv u v) (z : List α) :
    KnuthEquiv (z ++ u) (z ++ v) :=
  h.rec (fun _ _ hs ↦ knuthEquiv_of_step (hs.append_left z)) (fun _ ↦ knuthEquiv_refl _)
    (fun _ _ _ ↦ knuthEquiv_symm) (fun _ _ _ _ _ ↦ knuthEquiv_trans)

/-- Right concatenation preserves `Plactic.KnuthEquiv`. -/
theorem KnuthEquiv.append_right {u v : List α} (h : KnuthEquiv u v) (z : List α) :
    KnuthEquiv (u ++ z) (v ++ z) :=
  h.rec (fun _ _ hs ↦ knuthEquiv_of_step (hs.append_right z)) (fun _ ↦ knuthEquiv_refl _)
    (fun _ _ _ ↦ knuthEquiv_symm) (fun _ _ _ _ _ ↦ knuthEquiv_trans)

/-- Word concatenation is a congruence for `Plactic.KnuthEquiv`. -/
theorem KnuthEquiv.append {u₁ v₁ u₂ v₂ : List α} (h₁ : KnuthEquiv u₁ v₁) (h₂ : KnuthEquiv u₂ v₂) :
    KnuthEquiv (u₁ ++ u₂) (v₁ ++ v₂) :=
  knuthEquiv_trans (h₁.append_right u₂) (h₂.append_left v₁)

/-- Elementary Knuth move `x ++ [a, c, b] ++ y ≡ x ++ [c, a, b] ++ y` under `a ≤ b < c`. -/
theorem knuthEquiv_acb_cab (x y : List α) {a b c : α} (hab : a ≤ b) (hbc : b < c) :
    KnuthEquiv (x ++ [a, c, b] ++ y) (x ++ [c, a, b] ++ y) :=
  knuthEquiv_of_step (KnuthStep.acb_cab x y hab hbc)

/-- Elementary Knuth move `x ++ [b, a, c] ++ y ≡ x ++ [b, c, a] ++ y` under `a < b ≤ c`. -/
theorem knuthEquiv_bac_bca (x y : List α) {a b c : α} (hab : a < b) (hbc : b ≤ c) :
    KnuthEquiv (x ++ [b, a, c] ++ y) (x ++ [b, c, a] ++ y) :=
  knuthEquiv_of_step (KnuthStep.bac_bca x y hab hbc)

/-- An elementary Knuth move is a permutation of letters. -/
theorem KnuthStep.perm {u v : List α} (h : KnuthStep u v) : u.Perm v := by
  cases h with
  | acb_cab x y _ _ =>
    simpa only [List.append_assoc] using ((List.Perm.swap _ _ [_]).append_right y).append_left x
  | bac_bca x y _ _ =>
    simpa only [List.append_assoc] using
      (((List.Perm.swap _ _ []).cons _).append_right y).append_left x

/-- Knuth-equivalent words are permutations of each other. -/
theorem KnuthEquiv.perm {u v : List α} (h : KnuthEquiv u v) : u.Perm v :=
  h.rec (fun _ _ hs ↦ hs.perm) (fun _ ↦ List.Perm.refl _)
    (fun _ _ _ ↦ List.Perm.symm) (fun _ _ _ _ _ ↦ List.Perm.trans)

/-- Knuth-equivalent words have the same length. -/
theorem KnuthEquiv.length_eq {u v : List α} (h : KnuthEquiv u v) :
    u.length = v.length :=
  h.perm.length_eq

/-- Knuth-equivalent words contain the same letters. -/
theorem KnuthEquiv.mem_iff {u v : List α} (h : KnuthEquiv u v) {x : α} :
    x ∈ u ↔ x ∈ v :=
  h.perm.mem_iff

/-- Knuth-equivalent words have the same letter multiplicities. -/
theorem KnuthEquiv.count_eq {u v : List α} (h : KnuthEquiv u v) (x : α) :
    u.count x = v.count x :=
  h.perm.count_eq x

/-- Word reversal reverses elementary Knuth steps on duplicate-free words. -/
theorem knuthStep_reverse {u v : List α} (hnd : u.Nodup) (h : KnuthStep u v) :
    KnuthStep v.reverse u.reverse := by
  cases h with
  | @acb_cab x y a b c hab hbc =>
    have hnd3 : ([a, c, b] : List α).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    have hab' : a < b := lt_of_le_of_ne hab fun e ↦ (List.nodup_cons.mp hnd3).1 (by simp [e])
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.cons_append] using
      KnuthStep.bac_bca y.reverse x.reverse hab' hbc.le
  | @bac_bca x y a b c hab hbc =>
    have hnd3 : ([b, a, c] : List α).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
    have hbc' : b < c := lt_of_le_of_ne hbc fun e ↦ (List.nodup_cons.mp hnd3).1 (by simp [e])
    simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.append_assoc, List.cons_append] using
      KnuthStep.acb_cab y.reverse x.reverse hab.le hbc'

/-- Word reversal preserves Knuth equivalence on duplicate-free words. -/
theorem KnuthEquiv.reverse {u v : List α} (hnd : u.Nodup) (h : KnuthEquiv u v) :
    KnuthEquiv u.reverse v.reverse := by
  have key : ∀ x y : List α, Relation.EqvGen KnuthStep x y → x.Nodup →
      KnuthEquiv x.reverse y.reverse := by
    intro x y hxy hnx
    induction hxy with
    | rel _ _ hab => exact (knuthStep_reverse hnx hab).knuthEquiv.symm
    | refl _ => exact knuthEquiv_refl _
    | symm _ _ hab ih =>
      exact (ih ((KnuthEquiv.perm ((knuthEquiv_def _ _).mpr hab)).symm.nodup_iff.mp hnx)).symm
    | trans _ _ _ hab _ ih₁ ih₂ =>
      have hp := KnuthEquiv.perm ((knuthEquiv_def _ _).mpr hab)
      exact (ih₁ hnx).trans (ih₂ (hp.nodup_iff.mp hnx))
  exact key u v ((knuthEquiv_def u v).mp h) hnd

end KnuthRelation

/-! ### The plactic monoid -/

section PlacticMonoidDef

/-- The setoid on `List α` induced by Knuth equivalence `Plactic.KnuthEquiv`. -/
@[expose]
def knuthSetoid (α : Type*) [LinearOrder α] : Setoid (List α) :=
  ⟨KnuthEquiv, knuthEquiv_equivalence⟩

/-- The **plactic monoid** over `[LinearOrder α]`, defined as the quotient of the free monoid
`List α` by Knuth equivalence `Plactic.KnuthEquiv`. -/
@[expose]
def PlacticMonoid (α : Type*) [LinearOrder α] : Type _ := Quotient (knuthSetoid α)

namespace PlacticMonoid

variable {α : Type*} [LinearOrder α]

/-- The canonical quotient projection from `List α` to `Plactic.PlacticMonoid α`. -/
@[expose]
def mk (w : List α) : PlacticMonoid α := Quotient.mk (knuthSetoid α) w

/-- Unfolds `Plactic.PlacticMonoid.mk`. -/
theorem mk_def (w : List α) : mk w = Quotient.mk (knuthSetoid α) w := rfl

/-- Two words represent the same element of the plactic monoid iff they are Knuth-equivalent. -/
theorem mk_eq_mk_iff {u v : List α} : mk u = mk v ↔ KnuthEquiv u v :=
  Quotient.eq (r := knuthSetoid α)

/-- The canonical projection `Plactic.PlacticMonoid.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (α := α)) := Quotient.mk_surjective

/-- Induction principle on `Plactic.PlacticMonoid α` via representatives in `List α`. -/
@[elab_as_elim]
protected theorem ind {motive : PlacticMonoid α → Prop} (h : ∀ w : List α, motive (mk w))
    (x : PlacticMonoid α) : motive x := Quotient.ind h x

/-- Descends a Knuth-invariant function on words to `Plactic.PlacticMonoid α`. -/
@[expose]
protected def lift {β : Sort*} (f : List α → β) (h : ∀ u v, KnuthEquiv u v → f u = f v) :
    PlacticMonoid α → β := Quotient.lift f h

/-- Evaluating `PlacticMonoid.lift` on a word representative `mk w`. -/
@[simp]
theorem lift_mk {β : Sort*} (f : List α → β) (h : ∀ u v, KnuthEquiv u v → f u = f v)
    (w : List α) : PlacticMonoid.lift f h (mk w) = f w := rfl

/-- The canonical `Monoid` structure on `Plactic.PlacticMonoid α` induced by word concatenation. -/
instance instMonoid : Monoid (PlacticMonoid α) where
  one := mk []
  mul := Quotient.lift₂ (fun u v ↦ mk (u ++ v)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.append h₂)
  one_mul x := Quotient.inductionOn x fun w ↦ by change mk ([] ++ w) = mk w; simp
  mul_one x := Quotient.inductionOn x fun w ↦ by change mk (w ++ []) = mk w; simp
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun u v w ↦ by
    change mk ((u ++ v) ++ w) = mk (u ++ (v ++ w)); rw [List.append_assoc]

/-- The empty word maps to the identity element `1` of `PlacticMonoid α`. -/
@[simp]
theorem mk_nil : mk ([] : List α) = 1 := rfl

/-- `PlacticMonoid.mk` respects word concatenation. -/
@[simp]
theorem mk_append (u v : List α) : mk (u ++ v) = mk u * mk v := rfl

/-- Over any nonempty alphabet, the plactic monoid is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (PlacticMonoid α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨mk [a], 1, fun h ↦ by have hlen := (mk_eq_mk_iff.mp h).length_eq; simp at hlen⟩⟩

end PlacticMonoid

end PlacticMonoidDef

/-! ### Insertion tableaux -/

section InsertionTableau

variable {α : Type*} [LinearOrder α]

/-- The **Schensted insertion tableau** of a word `w : List α`, namely `(robinsonSchensted w).1`. -/
@[expose]
def insertionTableau (w : List α) : List (List α) := (robinsonSchensted w).1

/-- Unfolds `Plactic.insertionTableau`. -/
theorem insertionTableau_def (w : List α) : insertionTableau w = (robinsonSchensted w).1 := rfl

/-- The insertion tableau of the empty word is the empty tableau. -/
@[simp]
theorem insertionTableau_nil : insertionTableau ([] : List α) = [] := by simp [insertionTableau]

/-- Appending a single letter `x` row-inserts `x` into `insertionTableau w`. -/
@[simp]
theorem insertionTableau_append_singleton (w : List α) (x : α) :
    insertionTableau (w ++ [x]) = rowInsert x (insertionTableau w) := by simp [insertionTableau]

/-- The insertion tableau of a one-letter word `[x]` is `[[x]]`. -/
@[simp]
theorem insertionTableau_singleton (x : α) : insertionTableau [x] = [[x]] := by
  simpa using insertionTableau_append_singleton ([] : List α) x

/-- Appending a suffix `v` folds `rowInsert` across `v` starting from `insertionTableau u`. -/
theorem insertionTableau_append (u v : List α) :
    insertionTableau (u ++ v) =
      v.foldl (fun T x ↦ rowInsert x T) (insertionTableau u) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    rw [← List.append_assoc, insertionTableau_append_singleton, ih, List.foldl_append]; rfl

/-- The insertion tableau of `w` is the left fold of `rowInsert` starting from `[]`. -/
theorem insertionTableau_eq_foldl (w : List α) :
    insertionTableau w = w.foldl (fun T x ↦ rowInsert x T) [] := by
  simpa using insertionTableau_append [] w

/-- The insertion tableau of any word satisfies `List.IsTableauRows`. -/
theorem isTableauRows_insertionTableau (w : List α) :
    (insertionTableau w).IsTableauRows :=
  isTableauRows_robinsonSchensted_fst w

/-- The flattened insertion tableau of `w` is a permutation of `w`. -/
theorem flatten_insertionTableau_perm (w : List α) :
    (insertionTableau w).flatten.Perm w :=
  flatten_robinsonSchensted_fst_perm w

end InsertionTableau

/-! ### Row reading words and row insertion -/

section ReadingWordInsertion

variable {α : Type*} [LinearOrder α]

private theorem knuthEquiv_slide_left_of_sortedLE {x y : α} (hxy : x < y) :
    ∀ after : List α, (y :: after).SortedLE →
      KnuthEquiv (y :: after ++ [x]) (y :: x :: after) := by
  intro after hafter
  induction after using List.reverseRecOn with
  | nil => exact knuthEquiv_refl _
  | append_singleton after z ih =>
    have hafter' : (y :: after).SortedLE := List.sortedLE_iff_pairwise.mpr <|
      (List.sortedLE_iff_pairwise.mp hafter).sublist
        (List.cons_sublist_cons.mpr (List.prefix_append after [z]).sublist)
    obtain hnil | ⟨init, w, hw⟩ := (y :: after).eq_nil_or_concat'
    · simp at hnil
    have hwz : w ≤ z := by
      have hpw := List.sortedLE_iff_pairwise.mp hafter; rw [← List.cons_append, hw] at hpw
      exact (List.pairwise_append.mp hpw).2.2 w
        (List.mem_append_right _ List.mem_cons_self) z List.mem_cons_self
    have hyw : y ≤ w :=
      (List.mem_cons.mp (hw.symm ▸ List.mem_append_right init List.mem_cons_self)).elim
        (fun h ↦ le_of_eq h.symm) ((List.sortedLE_cons.mp hafter').1 w)
    rw [show y :: (after ++ [z]) ++ [x] = init ++ [w, z, x] ++ [] by
      rw [show y :: (after ++ [z]) ++ [x] = (y :: after) ++ [z, x] by simp [List.append_assoc],
        hw]; simp [List.append_assoc]]
    refine knuthEquiv_trans (knuthEquiv_symm (knuthEquiv_bac_bca init [] (hxy.trans_le hyw) hwz)) ?_
    rw [show init ++ [w, x, z] ++ [] = (y :: after ++ [x]) ++ [z] by
      rw [show (y :: after ++ [x]) ++ [z] = (y :: after) ++ [x, z] by simp [List.append_assoc],
        hw]; simp [List.append_assoc]]
    simpa only [List.cons_append, List.append_assoc] using (ih hafter').append_right [z]

private theorem knuthEquiv_slide_right_pair_of_sortedLE {y : α} :
    ∀ (u : List α) (z : α), z < y → u.SortedLE → (∀ a ∈ u, a ≤ z) →
      KnuthEquiv (u ++ [y, z]) (y :: u ++ [z]) := by
  intro u; induction u using List.reverseRecOn with
  | nil => intro z _ _ _; exact knuthEquiv_refl _
  | append_singleton u a ih =>
    intro z hzy hu huz
    have hp := List.pairwise_append.mp (List.sortedLE_iff_pairwise.mp hu)
    have haz : a ≤ z := huz a (by simp)
    rw [show (u ++ [a]) ++ [y, z] = u ++ [a, y, z] ++ [] by simp [List.append_assoc]]
    refine knuthEquiv_trans (knuthEquiv_acb_cab u [] haz hzy) ?_
    rw [show u ++ [y, a, z] ++ [] = (u ++ [y, a]) ++ [z] by simp [List.append_assoc]]
    simpa only [List.cons_append, List.append_assoc] using
      (ih a (haz.trans_lt hzy) (List.sortedLE_iff_pairwise.mpr hp.1)
        (fun w hw ↦ hp.2.2 w hw a (by simp))).append_right [z]

private theorem knuthEquiv_rowBump {x y : α} {row : List α} (hrow : row.SortedLE)
    (hbump : (rowBump x row).2 = some y) :
    KnuthEquiv (row ++ [x]) (y :: (rowBump x row).1) := by
  obtain ⟨before, after, hrow_eq, hout, hle, hxy⟩ :=
    (rowBump_eq_some_iff x y row (rowBump x row).1).mp (Prod.ext rfl hbump)
  rw [hrow_eq] at hrow
  have hsplit := List.sortedLE_append.mp hrow
  rw [hout, hrow_eq, show (before ++ y :: after) ++ [x] = before ++ (y :: after ++ [x]) by
    simp [List.append_assoc]]
  refine knuthEquiv_trans
    ((knuthEquiv_slide_left_of_sortedLE hxy after hsplit.2.1).append_left before) ?_
  rw [show before ++ (y :: x :: after) = (before ++ [y, x]) ++ after by simp [List.append_assoc],
    ← show (y :: before ++ [x]) ++ after = y :: (before ++ x :: after) by simp [List.append_assoc]]
  exact (knuthEquiv_slide_right_pair_of_sortedLE before x hxy hsplit.1 hle).append_right after

/-- One row bump transforms `row ++ [x]` into the Knuth-equivalent word
`(rowBump x row).2.toList ++ (rowBump x row).1`. -/
theorem rowBump_knuthEquiv (x : α) {row : List α} (hrow : row.SortedLE) :
    KnuthEquiv (row ++ [x]) ((rowBump x row).2.toList ++ (rowBump x row).1) := by
  cases hb : (rowBump x row).2 with
  | none =>
    rw [rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb)]
    exact knuthEquiv_refl _
  | some y =>
    simpa [hb] using knuthEquiv_rowBump hrow hb

private theorem knuthEquiv_rowReadingWord_rowInsert_of_sortedLE :
    ∀ {T : List (List α)}, (∀ row ∈ T, row.SortedLE) → ∀ x : α,
      KnuthEquiv (rowReadingWord T ++ [x]) (rowReadingWord (rowInsert x T)) := by
  intro T hT x; induction T generalizing x with
  | nil => simp
  | cons row rows ih =>
    cases hb : (rowBump x row).2 with
    | none =>
      rw [rowInsert_cons_of_eq_none rows hb,
        rowBump_of_forall_le x row ((rowBump_snd_eq_none_iff x row).mp hb),
        rowReadingWord_cons, rowReadingWord_cons, List.append_assoc]
    | some y =>
      rw [rowInsert_cons_of_eq_some rows hb, rowReadingWord_cons, rowReadingWord_cons,
        List.append_assoc]
      refine knuthEquiv_trans
        ((knuthEquiv_rowBump (hT row List.mem_cons_self) hb).append_left (rowReadingWord rows)) ?_
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        (ih (fun r hr ↦ hT r (List.mem_cons_of_mem _ hr)) y).append_right (rowBump x row).1

/-- Row insertion of `x` into a tableau `T` preserves Knuth equivalence on the row reading word:
`rowReadingWord T ++ [x] ≡ rowReadingWord (rowInsert x T)`. -/
theorem knuthEquiv_rowReadingWord_rowInsert {T : List (List α)} (hT : T.IsTableauRows)
    (x : α) : KnuthEquiv (rowReadingWord T ++ [x]) (rowReadingWord (rowInsert x T)) :=
  knuthEquiv_rowReadingWord_rowInsert_of_sortedLE hT.sortedLE x

/-- Every word is Knuth-equivalent to the row reading word of its insertion tableau. -/
theorem knuthEquiv_rowReadingWord_insertionTableau (w : List α) :
    KnuthEquiv w (rowReadingWord (insertionTableau w)) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [insertionTableau_append_singleton]
    exact knuthEquiv_trans (ih.append_right [x])
      (knuthEquiv_rowReadingWord_rowInsert (isTableauRows_insertionTableau w) x)

private theorem foldl_rowInsert_singleton_of_sortedLE (p q : List α) (hs : (p ++ q).SortedLE) :
    q.foldl (fun V x ↦ rowInsert x V) [p] = [p ++ q] := by
  induction q generalizing p with
  | nil => simp
  | cons z q ih =>
    have hle : ∀ a ∈ p, a ≤ z :=
      fun a ha ↦ (List.sortedLE_append.mp hs).2.2 a ha z List.mem_cons_self
    rw [List.foldl_cons, rowInsert_cons_of_eq_none [] ((rowBump_snd_eq_none_iff z p).mpr hle),
      rowBump_of_forall_le z p hle]
    simpa [List.append_assoc] using ih (p ++ [z]) (by simpa [List.append_assoc] using hs)

private theorem foldl_rowInsert_cons_aux (p q b₂ : List α) (U : List (List α))
    (hs : (p ++ q).SortedLE) (habove : q.IsRowAbove b₂) :
    q.foldl (fun V x ↦ rowInsert x V) ((p ++ b₂) :: U) =
      (p ++ q) :: (b₂.foldl (fun V x ↦ rowInsert x V) U) := by
  induction q generalizing p b₂ U with
  | nil =>
    obtain rfl : b₂ = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero habove.length_le)
    simp
  | cons z q ih =>
    have hle : ∀ a ∈ p, a ≤ z :=
      fun a ha ↦ (List.sortedLE_append.mp hs).2.2 a ha z List.mem_cons_self
    have hs' : ((p ++ [z]) ++ q).SortedLE := by simpa [List.append_assoc] using hs
    cases b₂ with
    | nil =>
      rw [List.foldl_cons, rowInsert_cons_of_eq_none U
          ((rowBump_snd_eq_none_iff z (p ++ [])).mpr (by simpa using hle)),
        rowBump_of_forall_le z (p ++ []) (by simpa using hle)]
      simpa [List.append_assoc] using ih (p ++ [z]) [] U hs' (List.isRowAbove_nil q)
    | cons b b₂' =>
      have hzb : z < b := habove.getElem_lt 0 (by simp) (by simp)
      have hq_above : q.IsRowAbove b₂' :=
        ⟨by simpa using habove.length_le, fun j hj₁ hj₂ ↦ by
          simpa using habove.getElem_lt (j + 1) (Nat.succ_lt_succ hj₁) (Nat.succ_lt_succ hj₂)⟩
      have hb_bump : rowBump z (p ++ b :: b₂') = ((p ++ [z]) ++ b₂', some b) := by
        rw [rowBump_append z p (b :: b₂') hle, rowBump_cons_of_lt b₂' hzb]; simp [List.append_assoc]
      rw [List.foldl_cons, rowInsert_cons_of_eq_some U (congrArg Prod.snd hb_bump),
        congrArg Prod.fst hb_bump]
      simpa [List.append_assoc] using ih (p ++ [z]) b₂' (rowInsert b U) hs' hq_above

/-- Inserting a nonempty weakly increasing row `row` that sits strictly above `T` into a tableau
`T` yields `row :: T`. -/
theorem foldl_rowInsert_eq_cons_of_isRowAbove {T : List (List α)} (hT : T.IsTableauRows)
    {row : List α} (hne : row ≠ []) (hrow : row.SortedLE) (habove : row.IsRowAbove (T.headD [])) :
    row.foldl (fun V x ↦ rowInsert x V) T = row :: T := by
  induction T generalizing row with
  | nil =>
    obtain ⟨a, row', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.foldl_cons, rowInsert_nil]
    exact foldl_rowInsert_singleton_of_sortedLE [a] row' hrow
  | cons r₁ T' ih =>
    obtain ⟨hr₁_ne, hr₁_sort, hr₁_above, hT'⟩ := List.isTableauRows_cons.mp hT
    rw [List.headD_cons] at habove
    simpa [ih hT' hr₁_ne hr₁_sort hr₁_above] using foldl_rowInsert_cons_aux [] row r₁ T' hrow habove

/-- Inserting the row reading word of a semistandard tableau `T` recovers `T`. -/
theorem insertionTableau_rowReadingWord {T : List (List α)} (hT : T.IsTableauRows) :
    insertionTableau (rowReadingWord T) = T := by
  induction T with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hne, hrow, habove, hrows⟩ := List.isTableauRows_cons.mp hT
    rw [rowReadingWord_cons, insertionTableau_append, ih hrows]
    exact foldl_rowInsert_eq_cons_of_isRowAbove hrows hne hrow habove

end ReadingWordInsertion

/-! ### Knuth invariance of Schensted insertion and Knuth's theorem -/

section KnuthTheorem

variable {α : Type*} [LinearOrder α]

private theorem rowBump_knuth_yxz {x y z : α} (hxy : x < y) (hyz : y ≤ z)
    (row : List α) (hrow : row.SortedLE) :
    (rowBump z (rowBump x (rowBump y row).1).1).1 =
        (rowBump x (rowBump z (rowBump y row).1).1).1 ∧
      ((∃ u, (rowBump x (rowBump y row).1).2 = some u ∧
          (rowBump z (rowBump x (rowBump y row).1).1).2 = none ∧
          (rowBump z (rowBump y row).1).2 = none ∧
          (rowBump x (rowBump z (rowBump y row).1).1).2 = some u) ∨
       (∃ u v w, (rowBump y row).2 = some v ∧ (rowBump x (rowBump y row).1).2 = some u ∧
          (rowBump z (rowBump x (rowBump y row).1).1).2 = some w ∧
          (rowBump z (rowBump y row).1).2 = some w ∧
          (rowBump x (rowBump z (rowBump y row).1).1).2 = some u ∧ u < v ∧ v ≤ w)) := by
  induction row with
  | nil =>
    have hxz : x < z := hxy.trans_le hyz
    simp [rowBump_nil, rowBump_cons_of_lt [] hxy, rowBump_cons_of_le [] hxz.le,
      rowBump_cons_of_le [] hyz, rowBump_cons_of_lt [z] hxy]
  | cons a row ih =>
    have hrow' : row.SortedLE := (List.sortedLE_cons.mp hrow).2
    have hxz : x < z := hxy.trans_le hyz
    rcases lt_or_ge y a with hya | hay
    · rcases lt_or_ge z a with hza | haz
      · simp only [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
          rowBump_cons_of_le row hxz.le, rowBump_cons_of_le row hyz]
        cases hbz : (rowBump z row).2 with
        | none =>
          simp [rowBump_of_forall_le z row ((rowBump_snd_eq_none_iff z row).mp hbz),
            rowBump_cons_of_lt _ hxy]
        | some w =>
          simp [rowBump_cons_of_lt _ hxy, hya,
            (List.sortedLE_cons.mp hrow).1 w (mem_of_rowBump_snd_eq_some hbz)]
      · cases hbz : (rowBump z row).2 with
        | none =>
          simp [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
            rowBump_cons_of_le _ hxz.le,
            rowBump_of_forall_le z row ((rowBump_snd_eq_none_iff z row).mp hbz),
            rowBump_cons_of_le row hyz, rowBump_cons_of_lt _ hxy]
        | some w =>
          simp [rowBump_cons_of_lt row hya, rowBump_cons_of_lt row hxy,
            rowBump_cons_of_le _ hxz.le, rowBump_cons_of_le row hyz,
            rowBump_cons_of_lt _ hxy, hbz, hya,
            (haz.trans_lt (lt_of_rowBump_snd_eq_some hbz)).le]
    · rcases lt_or_ge x a with hxa | hax
      · have haz : a ≤ z := hay.trans hyz
        cases hby : (rowBump y row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff y row).mp hby
          have hle_z : ∀ t ∈ row ++ [y], t ≤ z := fun t ht ↦
            (List.mem_append.mp ht).elim (fun h ↦ (hle t h).trans hyz) (fun h ↦ by simp_all)
          simp [rowBump_cons_of_le row hay, rowBump_of_forall_le y row hle,
            rowBump_cons_of_lt _ hxa, rowBump_cons_of_le _ hxz.le,
            rowBump_of_forall_le z (row ++ [y]) hle_z, rowBump_cons_of_le _ haz]
        | some v =>
          have hv_gt : y < v := lt_of_rowBump_snd_eq_some hby
          cases hbz : (rowBump z (rowBump y row).1).2 with
          | none =>
            have hle_z := (rowBump_snd_eq_none_iff z (rowBump y row).1).mp hbz
            simp [rowBump_cons_of_le row hay, rowBump_cons_of_lt _ hxa,
              rowBump_cons_of_le _ hxz.le, rowBump_of_forall_le z _ hle_z,
              rowBump_cons_of_le _ haz, hby]
          | some w =>
            have hvw : v ≤ w := rowBump_bumped_le_of_le hrow' hyz hby hbz
            simp [rowBump_cons_of_le row hay, rowBump_cons_of_lt _ hxa,
              rowBump_cons_of_le _ hxz.le, rowBump_cons_of_le _ haz, hby, hbz,
              hay.trans_lt hv_gt, hvw]
      · have haz : a ≤ z := hax.trans hxz.le
        obtain ⟨heq, hcases⟩ := ih hrow'
        simp only [rowBump_cons_of_le _ hay, rowBump_cons_of_le _ hax, rowBump_cons_of_le _ haz]
        exact ⟨congrArg (a :: ·) heq, hcases⟩

private theorem rowInsert_knuth_yxz {x y z : α} (hxy : x < y) (hyz : y ≤ z)
    {rows : List (List α)} (hrows : rows.IsTableauRows) :
    rowInsert z (rowInsert x (rowInsert y rows)) =
      rowInsert x (rowInsert z (rowInsert y rows)) := by
  induction rows generalizing x y z with
  | nil =>
    have hxz : x < z := hxy.trans_le hyz
    have hb1 : rowBump x [y] = ([x], some y) := by simp [hxy]
    have hb2 : rowBump z [x] = ([x, z], none) := by simp [hxz.le]
    have hc1 : rowBump z [y] = ([y, z], none) := by simp [hyz]
    have hc2 : rowBump x [y, z] = ([x, z], some y) := by simp [hxy]
    rw [rowInsert_nil, rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb1), congrArg Prod.fst hb1,
      rowInsert_nil, rowInsert_cons_of_eq_none _ (congrArg Prod.snd hb2), congrArg Prod.fst hb2,
      rowInsert_cons_of_eq_none [] (congrArg Prod.snd hc1), congrArg Prod.fst hc1,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hc2), congrArg Prod.fst hc2, rowInsert_nil]
  | cons row rows ih =>
    obtain ⟨_, hs, _, htail⟩ := List.isTableauRows_cons.mp hrows
    obtain ⟨h1, hcases⟩ := rowBump_knuth_yxz hxy hyz row hs
    rcases hcases with ⟨u, hb2, hb3, hc2, hc3⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc2, hc3, huv, hvw⟩
    · cases hb1 : (rowBump y row).2
      · rw [rowInsert_cons_of_eq_none _ hb1, rowInsert_cons_of_eq_some _ hb2,
          rowInsert_cons_of_eq_none _ hb3, rowInsert_cons_of_eq_none _ hc2,
          rowInsert_cons_of_eq_some _ hc3, h1]
      · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_some _ hb2,
          rowInsert_cons_of_eq_none _ hb3, rowInsert_cons_of_eq_none _ hc2,
          rowInsert_cons_of_eq_some _ hc3, h1]
    · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_some _ hc2,
        rowInsert_cons_of_eq_some _ hc3, h1, ih huv hvw htail]

private theorem rowBump_knuth_xzy {x y z : α} (hxy : x ≤ y) (hyz : y < z)
    (row : List α) (hrow : row.SortedLE) :
    (rowBump y (rowBump z (rowBump x row).1).1).1 =
        (rowBump y (rowBump x (rowBump z row).1).1).1 ∧
      ((∃ w, (rowBump x row).2 = none ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = none ∧ (rowBump x (rowBump z row).1).2 = some w ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = none) ∨
       (∃ u w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = none ∧ (rowBump x (rowBump z row).1).2 = some u ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some w) ∨
       (∃ u w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = none ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some w ∧
          (rowBump z row).2 = some u ∧ (rowBump x (rowBump z row).1).2 = some w ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = none) ∨
       (∃ u v w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = some w ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some v ∧
          (rowBump z row).2 = some u ∧ (rowBump x (rowBump z row).1).2 = some v ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some w ∧ v < u ∧ u ≤ w) ∨
       (∃ u v w, (rowBump x row).2 = some u ∧ (rowBump z (rowBump x row).1).2 = some w ∧
          (rowBump y (rowBump z (rowBump x row).1).1).2 = some v ∧
          (rowBump z row).2 = some w ∧ (rowBump x (rowBump z row).1).2 = some u ∧
          (rowBump y (rowBump x (rowBump z row).1).1).2 = some v ∧ u ≤ v ∧ v < w)) := by
  induction row with
  | nil =>
    have hxz : x < z := hxy.trans_lt hyz
    simp [rowBump_nil, rowBump_cons_of_le [] hxz.le, rowBump_cons_of_le _ hxy,
      rowBump_cons_of_lt [] hyz, rowBump_cons_of_lt [] hxz]
  | cons a row ih =>
    have hrow' : row.SortedLE := (List.sortedLE_cons.mp hrow).2
    have hxz : x < z := hxy.trans_lt hyz
    rcases lt_or_ge z a with hza | haz
    · have hxa : x < a := hxz.trans hza
      cases row with
      | nil =>
        simp [rowBump_cons_of_lt [] hxa, rowBump_cons_of_le [] hxz.le, rowBump_nil,
          rowBump_cons_of_le _ hxy, rowBump_cons_of_lt [] hyz, rowBump_cons_of_lt [] hza,
          rowBump_cons_of_lt [] hxz]
      | cons b rs =>
        have hab : a ≤ b := (List.sortedLE_cons.mp hrow).1 b List.mem_cons_self
        have hzb : z < b := hza.trans_le hab
        have hyb : y < b := hyz.trans hzb
        simp [rowBump_cons_of_lt (b :: rs) hxa, rowBump_cons_of_le (b :: rs) hxz.le,
          rowBump_cons_of_lt rs hzb, rowBump_cons_of_le (z :: rs) hxy, rowBump_cons_of_lt rs hyz,
          rowBump_cons_of_lt (b :: rs) hza, rowBump_cons_of_lt (b :: rs) hxz,
          rowBump_cons_of_le (b :: rs) hxy, rowBump_cons_of_lt rs hyb, hza, hab]
    · rcases lt_or_ge x a with hxa | hax
      · cases hbz : (rowBump z row).2 with
        | none =>
          have hle := (rowBump_snd_eq_none_iff z row).mp hbz
          cases h : (rowBump y row).2 with
          | none =>
            simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
              rowBump_of_forall_le z row hle, rowBump_cons_of_le _ hxy,
              rowBump_append y row [z] ((rowBump_snd_eq_none_iff y row).mp h),
              rowBump_cons_of_lt [] hyz, rowBump_cons_of_le row haz, rowBump_cons_of_lt _ hxa]
          | some v =>
            simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
              rowBump_of_forall_le z row hle, rowBump_cons_of_le _ hxy,
              rowBump_append_of_snd_eq_some h [z], rowBump_cons_of_le row haz,
              rowBump_cons_of_lt _ hxa]
        | some w =>
          obtain ⟨v, hv, hvz⟩ := exists_rowBump_snd_eq_some_le_of_lt hyz row
          have ha_le_v : a ≤ v := by
            have hp := (rowBump_perm z row).subset
              (List.mem_append_left _ (mem_of_rowBump_snd_eq_some hv))
            exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ haz)
              (fun h ↦ (List.sortedLE_cons.mp hrow).1 v h)
          simp [rowBump_cons_of_lt row hxa, rowBump_cons_of_le row hxz.le,
            rowBump_cons_of_le _ hxy, rowBump_cons_of_le row haz, rowBump_cons_of_lt _ hxa,
            hbz, hv, ha_le_v, hvz.trans_lt (lt_of_rowBump_snd_eq_some hbz)]
      · obtain ⟨heq, hcases⟩ := ih hrow'
        simp only [rowBump_cons_of_le _ hax, rowBump_cons_of_le _ haz,
          rowBump_cons_of_le _ (hax.trans hxy)]
        exact ⟨congrArg (a :: ·) heq, hcases⟩

private theorem rowInsert_knuth_xzy {x y z : α} (hxy : x ≤ y) (hyz : y < z)
    {rows : List (List α)} (hrows : rows.IsTableauRows) :
    rowInsert y (rowInsert z (rowInsert x rows)) =
      rowInsert y (rowInsert x (rowInsert z rows)) := by
  induction rows generalizing x y z with
  | nil =>
    have hxz : x < z := hxy.trans_lt hyz
    have hb1 : rowBump z [x] = ([x, z], none) := by simp [hxz.le]
    have hb2 : rowBump y [x, z] = ([x, y], some z) := by simp [hxy, hyz]
    have hc1 : rowBump x [z] = ([x], some z) := by simp [hxz]
    have hc2 : rowBump y [x] = ([x, y], none) := by simp [hxy]
    rw [rowInsert_nil, rowInsert_cons_of_eq_none [] (congrArg Prod.snd hb1), congrArg Prod.fst hb1,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hb2), congrArg Prod.fst hb2, rowInsert_nil,
      rowInsert_cons_of_eq_some [] (congrArg Prod.snd hc1), congrArg Prod.fst hc1, rowInsert_nil,
      rowInsert_cons_of_eq_none _ (congrArg Prod.snd hc2), congrArg Prod.fst hc2]
  | cons row rows ih =>
    obtain ⟨_, hs, _, htail⟩ := List.isTableauRows_cons.mp hrows
    obtain ⟨h1, hcases⟩ := rowBump_knuth_xzy hxy hyz row hs
    rcases hcases with ⟨w, hb1, hb2, hb3, hc1, hc2, hc3⟩ |
      ⟨u, w, hb1, hb2, hb3, hc1, hc2, hc3⟩ | ⟨u, w, hb1, hb2, hb3, hc1, hc2, hc3⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc1, hc2, hc3, hvu, huw⟩ |
      ⟨u, v, w, hb1, hb2, hb3, hc1, hc2, hc3, huv, hvw⟩
    · rw [rowInsert_cons_of_eq_none _ hb1, rowInsert_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_none _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsert_cons_of_eq_none _ hc3, h1]
    · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_none _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsert_cons_of_eq_some _ hc3, h1]
    · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_none _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsert_cons_of_eq_none _ hc3, h1]
    · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsert_cons_of_eq_some _ hc3, h1,
        rowInsert_knuth_yxz hvu huw htail]
    · rw [rowInsert_cons_of_eq_some _ hb1, rowInsert_cons_of_eq_some _ hb2,
        rowInsert_cons_of_eq_some _ hb3, rowInsert_cons_of_eq_some _ hc1,
        rowInsert_cons_of_eq_some _ hc2, rowInsert_cons_of_eq_some _ hc3, h1, ih huv hvw htail]

private theorem insertionTableau_append_triple (x : List α) (a b c : α) :
    insertionTableau (x ++ [a, b, c]) =
      rowInsert c (rowInsert b (rowInsert a (insertionTableau x))) := by
  rw [show x ++ [a, b, c] = ((x ++ [a]) ++ [b]) ++ [c] by simp]
  simp only [insertionTableau_append_singleton]

private theorem knuthStep_imp_insertionTableau_eq {u v : List α} (h : KnuthStep u v) :
    insertionTableau u = insertionTableau v := by
  cases h with
  | acb_cab x y hab hbc =>
    rename_i a b c
    rw [insertionTableau_append (x ++ [a, c, b]) y, insertionTableau_append (x ++ [c, a, b]) y,
      insertionTableau_append_triple, insertionTableau_append_triple,
      rowInsert_knuth_xzy hab hbc (isTableauRows_insertionTableau x)]
  | bac_bca x y hab hbc =>
    rename_i a b c
    rw [insertionTableau_append (x ++ [b, a, c]) y, insertionTableau_append (x ++ [b, c, a]) y,
      insertionTableau_append_triple, insertionTableau_append_triple,
      rowInsert_knuth_yxz hab hbc (isTableauRows_insertionTableau x)]

/-- Knuth-equivalent words have identical Schensted insertion tableaux. -/
theorem knuthEquiv_imp_insertionTableau_eq {u v : List α} (h : KnuthEquiv u v) :
    insertionTableau u = insertionTableau v :=
  h.rec (fun _ _ hs ↦ knuthStep_imp_insertionTableau_eq hs) (fun _ ↦ rfl)
    (fun _ _ _ ih ↦ ih.symm) (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- **Knuth's theorem**: two words over `[LinearOrder α]` are Knuth-equivalent if and only if they
have the same Schensted insertion tableau. -/
theorem knuthEquiv_iff_insertionTableau_eq {u v : List α} :
    KnuthEquiv u v ↔ insertionTableau u = insertionTableau v :=
  ⟨knuthEquiv_imp_insertionTableau_eq, fun h ↦
    knuthEquiv_trans (knuthEquiv_rowReadingWord_insertionTableau u)
      (h ▸ knuthEquiv_symm (knuthEquiv_rowReadingWord_insertionTableau v))⟩

end KnuthTheorem

/-! ### Plactic monoid classification by semistandard tableaux -/

namespace PlacticMonoid

variable {α : Type*} [LinearOrder α]

/-- Sends each element of `Plactic.PlacticMonoid α` to its Schensted insertion tableau. -/
@[expose]
def toInsertionTableau : PlacticMonoid α → {T : List (List α) // T.IsTableauRows} :=
  PlacticMonoid.lift (fun w ↦ ⟨insertionTableau w, isTableauRows_insertionTableau w⟩)
    fun _ _ h ↦ Subtype.ext (knuthEquiv_imp_insertionTableau_eq h)

/-- Evaluating `toInsertionTableau` on a word representative `mk w`. -/
@[simp]
theorem toInsertionTableau_mk (w : List α) :
    toInsertionTableau (mk w) = ⟨insertionTableau w, isTableauRows_insertionTableau w⟩ := rfl

/-- The identity element of `PlacticMonoid α` corresponds to the empty tableau. -/
@[simp]
theorem toInsertionTableau_one : (toInsertionTableau (1 : PlacticMonoid α)).val = [] := by
  rw [← mk_nil, toInsertionTableau_mk]; simp

/-- Canonical bijection between `Plactic.PlacticMonoid α` and `List.IsTableauRows` tableaux, with
inverse `T ↦ mk (rowReadingWord T.1)`. -/
@[expose]
def equivTableauRows : PlacticMonoid α ≃ {T : List (List α) // T.IsTableauRows} where
  toFun := toInsertionTableau
  invFun T := mk (rowReadingWord T.val)
  left_inv x := PlacticMonoid.ind
    (fun w ↦ Quotient.sound (knuthEquiv_symm (knuthEquiv_rowReadingWord_insertionTableau w))) x
  right_inv T := Subtype.ext (insertionTableau_rowReadingWord T.property)

/-- `equivTableauRows` acts by `toInsertionTableau`. -/
@[simp]
theorem equivTableauRows_apply (x : PlacticMonoid α) :
    equivTableauRows x = toInsertionTableau x := rfl

/-- The inverse of `equivTableauRows` sends `T` to `mk (rowReadingWord T.1)`. -/
@[simp]
theorem equivTableauRows_symm_apply (T : {T : List (List α) // T.IsTableauRows}) :
    equivTableauRows.symm T = mk (rowReadingWord T.val) := rfl

/-- `PlacticMonoid.toInsertionTableau` is injective. -/
theorem toInsertionTableau_injective :
    Function.Injective (toInsertionTableau (α := α)) :=
  equivTableauRows.injective

/-- Multiplying `mk (rowReadingWord T)` on the right by `mk [a]` yields
`mk (rowReadingWord (rowInsert a T))`. -/
theorem mk_rowReadingWord_mul_singleton {T : List (List α)} (hT : T.IsTableauRows) (a : α) :
    mk (rowReadingWord T) * mk [a] = mk (rowReadingWord (rowInsert a T)) :=
  Quotient.sound (knuthEquiv_rowReadingWord_rowInsert hT a)

/-- Under `toInsertionTableau`, multiplication in `PlacticMonoid α` corresponds to inserting the
concatenation of the row reading words of the two tableaux. -/
theorem toInsertionTableau_mul (x y : PlacticMonoid α) :
    (toInsertionTableau (x * y)).val =
      insertionTableau (rowReadingWord (toInsertionTableau x).val ++
        rowReadingWord (toInsertionTableau y).val) :=
  PlacticMonoid.ind (fun u ↦ PlacticMonoid.ind (fun v ↦ by
    change insertionTableau (u ++ v) =
      insertionTableau (rowReadingWord (insertionTableau u) ++
        rowReadingWord (insertionTableau v))
    exact knuthEquiv_imp_insertionTableau_eq
      ((knuthEquiv_rowReadingWord_insertionTableau u).append
        (knuthEquiv_rowReadingWord_insertionTableau v))) y) x

end PlacticMonoid

/-! ### Functoriality under strictly monotone maps -/

section Functoriality

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private theorem rowBump_map_of_strictMono {f : α → β} (hf : StrictMono f) (x : α)
    (row : List α) :
    rowBump (f x) (row.map f) = ((rowBump x row).1.map f, (rowBump x row).2.map f) := by
  induction row with
  | nil => simp
  | cons y row ih =>
    by_cases h : x < y
    · simp [rowBump_cons_of_lt, h, hf h]
    · have hle : y ≤ x := not_lt.mp h
      simp [rowBump_cons_of_le, hle, hf.le_iff_le.mpr hle, ih]

/-- Strictly monotone maps commute with Schensted row insertion `Plactic.rowInsert`. -/
theorem rowInsert_map_of_strictMono {f : α → β} (hf : StrictMono f) (x : α)
    (T : List (List α)) :
    rowInsert (f x) (T.map (List.map f)) = (rowInsert x T).map (List.map f) := by
  induction T generalizing x with
  | nil => simp
  | cons row rows ih =>
    have hb := rowBump_map_of_strictMono hf x row
    cases h : (rowBump x row).2 with
    | none =>
      rw [List.map_cons, rowInsert_cons_of_eq_none rows h,
        rowInsert_cons_of_eq_none (rows.map (List.map f)) (by simpa [h] using congrArg Prod.snd hb),
        List.map_cons, congrArg Prod.fst hb]
    | some y =>
      rw [List.map_cons, rowInsert_cons_of_eq_some rows h,
        rowInsert_cons_of_eq_some (rows.map (List.map f)) (by simpa [h] using congrArg Prod.snd hb),
        List.map_cons, congrArg Prod.fst hb, ih y]

/-- Strictly monotone maps commute with `Plactic.insertionTableau`. -/
theorem insertionTableau_map_of_strictMono {f : α → β} (hf : StrictMono f) (w : List α) :
    insertionTableau (w.map f) = (insertionTableau w).map (List.map f) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [List.map_append, List.map_singleton, insertionTableau_append_singleton,
      insertionTableau_append_singleton, ih, rowInsert_map_of_strictMono hf]

/-- Strictly monotone maps preserve and reflect Knuth equivalence. -/
theorem knuthEquiv_map_iff_of_strictMono {f : α → β} (hf : StrictMono f) (u v : List α) :
    KnuthEquiv (u.map f) (v.map f) ↔ KnuthEquiv u v := by
  rw [knuthEquiv_iff_insertionTableau_eq, knuthEquiv_iff_insertionTableau_eq,
    insertionTableau_map_of_strictMono hf, insertionTableau_map_of_strictMono hf,
    (List.map_injective_iff.mpr (List.map_injective_iff.mpr hf.injective)).eq_iff]

/-- Functorial monoid homomorphism `PlacticMonoid α →* PlacticMonoid β` induced by a strictly
monotone map `f : α → β`. -/
@[expose]
def PlacticMonoid.map {f : α → β} (hf : StrictMono f) : PlacticMonoid α →* PlacticMonoid β where
  toFun := PlacticMonoid.lift (fun w ↦ PlacticMonoid.mk (w.map f))
    fun u v h ↦ PlacticMonoid.mk_eq_mk_iff.mpr ((knuthEquiv_map_iff_of_strictMono hf u v).mpr h)
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun u v ↦ by
    change PlacticMonoid.mk ((u ++ v).map f) =
      PlacticMonoid.mk (u.map f) * PlacticMonoid.mk (v.map f); simp

/-- Evaluating `PlacticMonoid.map` on a word representative `mk w`. -/
@[simp]
theorem PlacticMonoid.map_mk {f : α → β} (hf : StrictMono f) (w : List α) :
    PlacticMonoid.map hf (PlacticMonoid.mk w) = PlacticMonoid.mk (w.map f) := rfl

/-- The monoid homomorphism induced by `id` is the identity on `PlacticMonoid α`. -/
@[simp]
theorem PlacticMonoid.map_id :
    PlacticMonoid.map (strictMono_id (α := α)) = MonoidHom.id (PlacticMonoid α) := by
  ext x; induction x using PlacticMonoid.ind; simp

/-- `PlacticMonoid.map` respects composition of strictly monotone maps. -/
theorem PlacticMonoid.map_comp {γ : Type*} [LinearOrder γ] {f : α → β} {g : β → γ}
    (hf : StrictMono f) (hg : StrictMono g) :
    PlacticMonoid.map (hg.comp hf) =
      (PlacticMonoid.map hg).comp (PlacticMonoid.map hf) := by
  ext x; induction x using PlacticMonoid.ind; simp

/-- The monoid homomorphism induced by a strictly monotone map is injective. -/
theorem PlacticMonoid.map_injective {f : α → β} (hf : StrictMono f) :
    Function.Injective (PlacticMonoid.map hf) := fun x y h ↦
  PlacticMonoid.ind (fun u ↦ PlacticMonoid.ind (fun v h' ↦ by
    simpa [PlacticMonoid.mk_eq_mk_iff, knuthEquiv_map_iff_of_strictMono hf] using h') y) x h

end Functoriality

/-! ### Reversal symmetry of row reading words and insertion tableaux -/

section ReversalSymmetry

private def zipAppend {α : Type*} : List α → List (List α) → List (List α)
  | [], C => C
  | x :: xs, [] => [x] :: zipAppend xs []
  | x :: xs, c :: C => (c ++ [x]) :: zipAppend xs C

private theorem zipAppend_nil {α : Type*} (R : List α) :
    zipAppend R [] = R.map fun x ↦ [x] := by
  induction R with
  | nil => rfl
  | cons x xs ih => simp [zipAppend, ih]

private theorem length_zipAppend {α : Type*} {R : List α} {C : List (List α)}
    (h : R.length ≤ C.length) : (zipAppend R C).length = C.length := by
  induction R generalizing C with
  | nil => rfl
  | cons _ _ ih =>
    cases C with
    | nil => simp at h
    | cons _ _ => simp [zipAppend, ih (by simpa using h)]

private theorem getElem_zipAppend {α : Type*} {R : List α} {C : List (List α)}
    (h : R.length ≤ C.length) {j : ℕ} (hj : j < C.length) :
    (zipAppend R C)[j]'(by rw [length_zipAppend h]; exact hj) = C[j] ++ R[j]?.toList := by
  induction R generalizing C j with
  | nil => simp [zipAppend]
  | cons _ _ ih =>
    cases C with
    | nil => simp at h
    | cons _ C' =>
      cases j with
      | zero => simp [zipAppend]
      | succ j =>
        simp only [zipAppend, List.getElem_cons_succ]
        exact ih (C := C') (by simpa using h) (j := j) (by simpa using hj)

variable {α : Type*} [LinearOrder α]

private theorem rowInsert_zipAppend :
    ∀ (ys : List α) (C : List (List α)) (x : α), (x :: ys).SortedLT →
      (∀ j (hj : j < (x :: ys).length), ∀ z ∈ C.getD j [], z < (x :: ys)[j]) →
      rowInsert x (zipAppend ys C) = zipAppend (x :: ys) C
  | [], C, x, _, hlt => by
    have hx : ∀ z ∈ C.headD [], z ≤ x := fun z hz ↦
      (hlt 0 (by simp) z (by rwa [List.headD_eq_getD] at hz)).le
    cases C with
    | nil => simp [zipAppend]
    | cons c₀ C' =>
      have hrb : (rowBump x c₀).2 = none :=
        (rowBump_snd_eq_none_iff x c₀).mpr fun z hz ↦ hx z (by simpa using hz)
      rw [zipAppend, zipAppend, rowInsert_cons_of_eq_none C' hrb,
        rowBump_of_forall_le x c₀ ((rowBump_snd_eq_none_iff x c₀).mp hrb)]
      rfl
  | y :: ys, C, x, hsort, hlt => by
    have hxy : x < y := (List.sortedLT_cons.mp hsort).1 y List.mem_cons_self
    have hys : (y :: ys).SortedLT := (List.sortedLT_cons.mp hsort).2
    cases C with
    | nil =>
      have hrb : rowBump x [y] = ([x], some y) := by simp [rowBump_cons_of_lt _ hxy]
      rw [zipAppend, zipAppend, zipAppend, rowInsert_cons_of_eq_some _ (congrArg Prod.snd hrb),
        congrArg Prod.fst hrb, rowInsert_zipAppend ys [] y hys (by simp)]
      rfl
    | cons c₀ C' =>
      have hx_c₀ : ∀ z ∈ c₀, z ≤ x := fun z hz ↦
        (hlt 0 (by simp) z (by simpa [List.getD_cons_zero] using hz)).le
      have hrb : rowBump x (c₀ ++ [y]) = (c₀ ++ [x], some y) := by
        rw [rowBump_append x c₀ [y] hx_c₀, rowBump_cons_of_lt _ hxy]
      have hy_hlt : ∀ j (hj : j < (y :: ys).length), ∀ z ∈ C'.getD j [], z < (y :: ys)[j] :=
        fun j hj z hz ↦ hlt (j + 1) (Nat.succ_lt_succ hj) z (by simpa using hz)
      rw [zipAppend, zipAppend, rowInsert_cons_of_eq_some _ (congrArg Prod.snd hrb),
        congrArg Prod.fst hrb, rowInsert_zipAppend ys C' y hys hy_hlt]

private theorem foldl_rowInsert_zipAppend (C : List (List α)) :
    ∀ (A B : List α), (A ++ B).SortedLT →
      (∀ j (hj : j < (A ++ B).length), ∀ z ∈ C.getD j [], z < (A ++ B)[j]) →
      A.reverse.foldl (fun T x ↦ rowInsert x T) (zipAppend B C) = zipAppend (A ++ B) C := by
  intro A
  induction A using List.reverseRecOn with
  | nil => intro B _ _; simp
  | append_singleton A a ih =>
    intro B hsort hlt
    have haB_s : (a :: B).SortedLT :=
      List.sortedLT_iff_pairwise.mpr ((List.sortedLT_iff_pairwise.mp hsort).sublist (by simp))
    have hlt_aB : ∀ j (hj : j < (a :: B).length), ∀ z ∈ C.getD j [], z < (a :: B)[j] := by
      intro j hj z hz
      have hj1 : j < (A ++ a :: B).length := by simp only [List.length_append] at hj ⊢; omega
      have h1 := hlt j (by simpa only [List.append_assoc, List.singleton_append] using hj1) z hz
      have hle : (A ++ [a] ++ B)[j]'(by simpa only [List.append_assoc, List.singleton_append]
          using hj1) ≤ (A ++ a :: B)[A.length + j]'(by simp only [List.length_append]; omega) := by
        rcases Nat.lt_or_eq_of_le (Nat.zero_le A.length) with hpos | h0
        · simpa only [List.append_assoc, List.singleton_append] using
            (List.pairwise_iff_getElem.mp hsort.sortedLE.pairwise) j (A.length + j)
              (by simpa [List.append_assoc] using hj1)
              (by simp [List.length_append, List.length_cons] at hj ⊢; omega) (by omega)
        · have : A = [] := List.length_eq_zero_iff.mp h0.symm
          subst this; simp
      have hrhs : (A ++ a :: B)[A.length + j]'(by simp only [List.length_append]; omega) =
          (a :: B)[j] := by rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      exact h1.trans_le (hrhs ▸ hle)
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons,
      rowInsert_zipAppend B C a haB_s hlt_aB]
    simpa only [List.append_assoc, List.singleton_append] using ih (a :: B)
      (by simpa only [List.append_assoc, List.singleton_append] using hsort)
      (by simpa only [List.append_assoc, List.singleton_append] using hlt)

private theorem isTableauRows_prefix {P₀ Q : List (List α)} (h : (P₀ ++ Q).IsTableauRows) :
    P₀.IsTableauRows :=
  ⟨fun hn ↦ h.nil_notMem (List.mem_append_left _ hn),
   fun r hr ↦ h.sortedLE r (List.mem_append_left _ hr),
   (h.isChain.pairwise.sublist (List.sublist_append_left P₀ Q)).isChain⟩

private theorem zipAppend_transposeRows {P₀ : List (List α)} {R : List α}
    (hPR : (P₀ ++ [R]).IsTableauRows) :
    zipAppend R (RobinsonSchensted.transposeRows P₀) =
      RobinsonSchensted.transposeRows (P₀ ++ [R]) := by
  cases P₀ with
  | nil =>
    rw [List.nil_append, RobinsonSchensted.transposeRows_nil, zipAppend_nil,
      RobinsonSchensted.transposeRows_def]
    have hmax : ([R].map List.length).foldr max 0 = R.length := by simp
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    have hjR : j < R.length := by simpa using hj₁
    simp [hjR]
  | cons p₀ P' =>
    have hP₀ : (p₀ :: P').IsTableauRows := isTableauRows_prefix hPR
    have habove : p₀.IsRowAbove R := by
      have hp := List.pairwise_iff_getElem.mp hPR.isChain.pairwise 0 (p₀ :: P').length
        (by simp) (by simp) (by simp)
      simpa using hp
    have hRle : R.length ≤ (RobinsonSchensted.transposeRows (p₀ :: P')).length := by
      rw [RobinsonSchensted.length_transposeRows hP₀, List.headD_cons]; exact habove.length_le
    have hlen_eq : (RobinsonSchensted.transposeRows ((p₀ :: P') ++ [R])).length =
        (RobinsonSchensted.transposeRows (p₀ :: P')).length := by
      rw [RobinsonSchensted.length_transposeRows hPR,
        RobinsonSchensted.length_transposeRows hP₀]; simp
    refine List.ext_getElem (by rw [length_zipAppend hRle, hlen_eq]) fun j _ hj₂ ↦ ?_
    have hjC : j < (RobinsonSchensted.transposeRows (p₀ :: P')).length := by
      rw [← hlen_eq]; exact hj₂
    rw [getElem_zipAppend hRle hjC]
    have hmax1 : ((p₀ :: P').map List.length).foldr max 0 = p₀.length := by
      have h := RobinsonSchensted.length_transposeRows hP₀
      rw [RobinsonSchensted.transposeRows_def, List.length_map, List.length_range,
        List.headD_cons] at h; exact h
    have hmax2 : (((p₀ :: P') ++ [R]).map List.length).foldr max 0 = p₀.length := by
      have h := RobinsonSchensted.length_transposeRows hPR
      rw [RobinsonSchensted.transposeRows_def, List.length_map, List.length_range,
        List.cons_append, List.headD_cons] at h; exact h
    simp only [RobinsonSchensted.transposeRows_def, hmax1, hmax2, List.getElem_map,
      List.getElem_range, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases R[j]? <;> rfl

/-- Reading the rows of a strict tableau right-to-left and top-to-bottom
(`(rowReadingWord P).reverse`) produces `RobinsonSchensted.transposeRows P`. -/
theorem insertionTableau_reverse_rowReadingWord {P : List (List α)} (hP : P.IsTableauRows)
    (hnd : P.flatten.Nodup) :
    insertionTableau (rowReadingWord P).reverse = RobinsonSchensted.transposeRows P := by
  induction P using List.reverseRecOn with
  | nil => simp [RobinsonSchensted.transposeRows_nil]
  | append_singleton P₀ R ih =>
    have hP₀ := isTableauRows_prefix hP
    have hR_lt : R.SortedLT :=
      (hP.sortedLE R (by simp)).sortedLT_of_nodup ((List.nodup_flatten.mp hnd).1 R (by simp))
    have hrev : (rowReadingWord (P₀ ++ [R])).reverse =
        (rowReadingWord P₀).reverse ++ R.reverse := by
      rw [rowReadingWord_append, rowReadingWord_singleton, List.reverse_append]
    rw [hrev, insertionTableau_append, ih hP₀ (hnd.sublist (by simp)), ← zipAppend_transposeRows hP]
    have hfold := foldl_rowInsert_zipAppend (RobinsonSchensted.transposeRows P₀) R []
      (by simpa using hR_lt) fun j hj z hz ↦ by
        simp only [List.append_nil] at hj ⊢
        obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
        have hget := RobinsonSchensted.getElem?_getD_transposeRows hP₀ i j
        rw [List.getElem?_eq_getElem hi] at hget
        have hiP₀ : i < P₀.length := lt_of_not_ge fun hge ↦ by
          rw [List.getD_eq_default _ _ hge] at hget; simp at hget
        have hjP₀ : j < P₀[i].length := lt_of_not_ge fun hge ↦ by
          rw [List.getD_eq_getElem _ _ hiP₀, List.getElem?_eq_none hge] at hget; simp at hget
        have hP0_get : (P₀.getD i [])[j]? = some P₀[i][j] := by
          rw [List.getD_eq_getElem _ _ hiP₀, List.getElem?_eq_getElem hjP₀]
        have hz_eq : z = P₀[i][j] := Option.some.inj (hzi ▸ (hget.trans hP0_get))
        have habove := (List.pairwise_iff_getElem.mp hP.isChain.pairwise) i P₀.length
          (by simp; omega) (by simp) (by simp [hiP₀])
        rw [List.getElem_append_left hiP₀] at habove
        have h2 : (P₀ ++ [R])[P₀.length]'(by simp) = R := by simp
        rw [h2] at habove
        exact hz_eq ▸ habove.getElem_lt j hjP₀ hj
    simpa only [List.append_nil, zipAppend] using hfold

/-- Reversing a word without repeated letters transposes its Schensted insertion tableau. -/
theorem insertionTableau_reverse {w : List α} (hw : w.Nodup) :
    insertionTableau w.reverse = RobinsonSchensted.transposeRows (insertionTableau w) := by
  have hP := isTableauRows_insertionTableau w
  have hPnd : (insertionTableau w).flatten.Nodup :=
    (flatten_insertionTableau_perm w).nodup_iff.mpr hw
  have hk := (knuthEquiv_rowReadingWord_insertionTableau w).reverse hw
  rw [knuthEquiv_imp_insertionTableau_eq hk, insertionTableau_reverse_rowReadingWord hP hPnd]

end ReversalSymmetry

/-! ### Concrete witnesses on `List ℕ` -/

section Witnesses

/-- Positive witness: `[1, 3, 2]` and `[3, 1, 2]` are Knuth-equivalent via `a c b ↦ c a b`. -/
theorem knuthEquiv_one_three_two : KnuthEquiv ([1, 3, 2] : List ℕ) [3, 1, 2] :=
  knuthEquiv_acb_cab [] [] (by decide : (1 : ℕ) ≤ 2) (by decide : (2 : ℕ) < 3)

/-- Positive witness: `[2, 1, 3]` and `[2, 3, 1]` are Knuth-equivalent via `b a c ↦ b c a`. -/
theorem knuthEquiv_two_one_three : KnuthEquiv ([2, 1, 3] : List ℕ) [2, 3, 1] :=
  knuthEquiv_bac_bca [] [] (by decide : (1 : ℕ) < 2) (by decide : (2 : ℕ) ≤ 3)

/-- Negative witness: `[1, 2]` and `[2, 1]` are not Knuth-equivalent, as their insertion
tableaux `[[1, 2]]` and `[[1], [2]]` differ. -/
theorem not_knuthEquiv_one_two_two_one : ¬ KnuthEquiv ([1, 2] : List ℕ) [2, 1] := by
  rw [knuthEquiv_iff_insertionTableau_eq]
  have h12 : insertionTableau ([1, 2] : List ℕ) = [[1, 2]] := by
    rw [show ([1, 2] : List ℕ) = [1] ++ [2] from rfl, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp)]
  have h21 : insertionTableau ([2, 1] : List ℕ) = [[1], [2]] := by
    rw [show ([2, 1] : List ℕ) = [2] ++ [1] from rfl, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_some [] (y := 2) (by simp)]; simp
  rw [h12, h21]; simp

/-- In the plactic monoid over `ℕ`, `mk [1, 2] ≠ mk [2, 1]`. -/
theorem placticMonoid_mk_one_two_ne :
    PlacticMonoid.mk ([1, 2] : List ℕ) ≠ PlacticMonoid.mk [2, 1] :=
  fun h ↦ not_knuthEquiv_one_two_two_one (PlacticMonoid.mk_eq_mk_iff.mp h)

/-- Sharpness witness showing that `Plactic.KnuthEquiv.reverse` fails without `Nodup`:
`[1, 2, 1] ≡ [2, 1, 1]`, yet reversals `[1, 2, 1]` and `[1, 1, 2]` are not Knuth-equivalent. -/
example : KnuthEquiv ([1, 2, 1] : List ℕ) [2, 1, 1] ∧
    ¬ KnuthEquiv ([1, 2, 1] : List ℕ).reverse ([2, 1, 1] : List ℕ).reverse := by
  refine ⟨knuthEquiv_acb_cab [] [] (by decide : (1 : ℕ) ≤ 1) (by decide : (1 : ℕ) < 2), ?_⟩
  rw [knuthEquiv_iff_insertionTableau_eq]
  have hL : insertionTableau (([1, 2, 1] : List ℕ).reverse) = [[1, 1], [2]] := by
    have h0 : ([1, 2, 1] : List ℕ).reverse = (([1] ++ [2]) ++ [1]) := rfl
    rw [h0, insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp), rowInsert_cons_of_eq_some [] (y := 2) (by simp)]
    simp
  have hR : insertionTableau (([2, 1, 1] : List ℕ).reverse) = [[1, 1, 2]] := by
    have h0 : ([2, 1, 1] : List ℕ).reverse = (([1] ++ [1]) ++ [2]) := rfl
    rw [h0, insertionTableau_append_singleton, insertionTableau_append_singleton,
      insertionTableau_singleton, rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp), rowInsert_cons_of_eq_none [] (by simp),
      rowBump_of_forall_le _ _ (by simp)]
    simp
  rw [hL, hR]; decide

end Witnesses

end Plactic

/-! ### Robinson--Schensted symmetry, commutation, and longest subsequences -/

namespace RobinsonSchensted

open List Plactic TauCeti

section CommutationSubseq

variable {α : Type*} [LinearOrder α]

/-- Reversing a word without repeated letters transposes its Robinson--Schensted insertion
tableau. -/
theorem robinsonSchensted_reverse_fst {w : List α} (hw : w.Nodup) :
    (robinsonSchensted w.reverse).1 = transposeRows (robinsonSchensted w).1 :=
  insertionTableau_reverse hw

/-- Prefixing a distinct letter to a nodup word corresponds to column insertion on the
Robinson--Schensted insertion tableau. -/
theorem robinsonSchensted_cons_fst (x : α) {w : List α} (hw : (x :: w).Nodup) :
    (robinsonSchensted (x :: w)).1 = colInsert x (robinsonSchensted w).1 := by
  have h2 := congrArg transposeRows (robinsonSchensted_reverse_fst (w := x :: w) hw)
  rw [transposeRows_transposeRows (isTableauRows_robinsonSchensted_fst _)
      ((flatten_robinsonSchensted_fst_perm _).nodup_iff.mpr hw),
    List.reverse_cons, robinsonSchensted_append_singleton,
    robinsonSchensted_reverse_fst (List.nodup_cons.mp hw).2, ← colInsert_def] at h2
  exact h2.symm

/-- **Schensted's commutation theorem**: for distinct letters `x ≠ y` not already present in a
strict tableau `rows`, row-inserting `y` after column-inserting `x` agrees with column-inserting
`x` after row-inserting `y`. -/
theorem rowInsert_colInsert_comm {rows : List (List α)} (hrows : rows.IsTableauRows)
    (hnodup : rows.flatten.Nodup) {x y : α} (hxy : x ≠ y) (hx : x ∉ rows.flatten)
    (hy : y ∉ rows.flatten) :
    rowInsert y (colInsert x rows) = colInsert x (rowInsert y rows) := by
  set w := rowReadingWord rows
  have hw_perm := rowReadingWord_perm_flatten rows
  have hw_nd : w.Nodup := hw_perm.nodup_iff.mpr hnodup
  have hx_w : x ∉ w := fun h ↦ hx (hw_perm.subset h)
  have hy_w : y ∉ w := fun h ↦ hy (hw_perm.subset h)
  have hxw_nd : (x :: w).Nodup := List.nodup_cons.mpr ⟨hx_w, hw_nd⟩
  have hwy_nd : (w ++ [y]).Nodup := List.nodup_append.mpr
    ⟨hw_nd, List.nodup_singleton y, fun _ h₁ _ h₂ e ↦ hy_w (List.mem_singleton.mp h₂ ▸ e ▸ h₁)⟩
  have hxwy_nd : (x :: (w ++ [y])).Nodup := List.nodup_cons.mpr ⟨fun h ↦
    (List.mem_append.mp h).elim hx_w (fun e ↦ hxy (List.mem_singleton.mp e)), hwy_nd⟩
  have hP : (robinsonSchensted w).1 = rows := insertionTableau_rowReadingWord hrows
  calc rowInsert y (colInsert x rows)
      = rowInsert y (robinsonSchensted (x :: w)).1 := by
        rw [← hP, robinsonSchensted_cons_fst x hxw_nd]
    _ = (robinsonSchensted ((x :: w) ++ [y])).1 := by rw [robinsonSchensted_append_singleton]
    _ = colInsert x (robinsonSchensted (w ++ [y])).1 := robinsonSchensted_cons_fst x hxwy_nd
    _ = colInsert x (rowInsert y rows) := by rw [robinsonSchensted_append_singleton, hP]

/-- **Schensted's longest decreasing subsequence theorem** for words without repeated letters:
`w` contains a strictly decreasing subsequence of length `k` if and only if `k` is at most the
number of rows of its insertion tableau. -/
theorem exists_sortedGT_sublist_length_iff {w : List α} (hw : w.Nodup) (k : ℕ) :
    (∃ s, s <+ w ∧ s.SortedGT ∧ s.length = k) ↔ k ≤ (robinsonSchensted w).1.length := by
  have hlen : ((robinsonSchensted w.reverse).1.headD []).length =
      (robinsonSchensted w).1.length := by
    have hT := isTableauRows_robinsonSchensted_fst w
    rw [robinsonSchensted_reverse_fst hw, List.headD_eq_getD, length_getD_transposeRows hT 0]
    exact List.countP_eq_length.mpr fun r hr ↦ decide_eq_true
      (List.length_pos_iff.mpr fun hnil ↦ hT.nil_notMem (hnil ▸ hr))
  rw [← hlen, ← exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst w.reverse
    (List.nodup_reverse.mpr hw)]
  constructor
  · rintro ⟨s, hs, hsort, rfl⟩
    exact ⟨s.reverse, List.reverse_sublist.mpr hs,
      List.sortedLT_iff_pairwise.mpr (List.pairwise_reverse.mpr
        (by simpa only [gt_iff_lt] using hsort.pairwise)), by simp⟩
  · rintro ⟨t, ht, hsort, rfl⟩
    exact ⟨t.reverse, by simpa using List.reverse_sublist.mpr ht,
      List.sortedGT_iff_pairwise.mpr (List.pairwise_reverse.mpr
        (by simpa only [gt_iff_lt] using hsort.pairwise)), by simp⟩

end CommutationSubseq

end RobinsonSchensted

namespace Equiv.Perm

open List RobinsonSchensted TauCeti

/-- **Schensted's longest increasing subsequence theorem for permutations**: `σ` has a strictly
increasing subsequence of length `k` if and only if `k` is at most the first row length of its
RSK shape. -/
theorem exists_sortedLT_sublist_length_iff_le_rowLen_zero_rsk {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) :
    (∃ s, s <+ List.ofFn ⇑σ ∧ s.SortedLT ∧ s.length = k) ↔
      k ≤ (YoungDiagram.ofPartition (rsk n σ).1).rowLen 0 := by
  rw [exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst _
    (List.nodup_ofFn.mpr σ.injective), ← YoungDiagram.getD_rowLens, rowLens_ofPartition_rsk_apply]
  simp only [List.headD_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (robinsonSchensted (List.ofFn ⇑σ)).1[0]? <;> simp

/-- **Schensted's longest decreasing subsequence theorem for permutations**: `σ` has a strictly
decreasing subsequence of length `k` if and only if `k` is at most the first column length of its
RSK shape. -/
theorem exists_sortedGT_sublist_length_iff_le_colLen_zero_rsk {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) :
    (∃ s, s <+ List.ofFn ⇑σ ∧ s.SortedGT ∧ s.length = k) ↔
      k ≤ (YoungDiagram.ofPartition (rsk n σ).1).colLen 0 := by
  rw [exists_sortedGT_sublist_length_iff (List.nodup_ofFn.mpr σ.injective),
    ← YoungDiagram.length_rowLens, rowLens_ofPartition_rsk_apply, List.length_map]

end Equiv.Perm

