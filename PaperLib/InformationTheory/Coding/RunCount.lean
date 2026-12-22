/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.StickyInsdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts

/-!
# Contiguous Run Counts and Single-Deletion Ball Cardinality

This module extends the contiguous run count $\rho(w)$ (`List.numRuns` from
`PaperLib.InformationTheory.Coding.StickyInsdel`) to finite words and fixed-length block words
`Coding.numRuns` on `Fin n → α`, establishes its two-step recursion, extremal characterizations,
transition-counting formula, concatenation and reversal invariance, and run-separation properties
for single deletions, and proves Levenshtein's single-deletion ball cardinality theorem
$|\mathcal{D}_1(x)| = \rho(x)$, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `List.IsRunBlockDecomp`: maximal constant-block decomposition of a finite word `w : List α` as
  a list of `(symbol, length)` pairs with positive lengths and distinct adjacent symbols.
* `List.singleDelList`: enumerative list of all words obtained by deleting one symbol from
  `w : List α`.
* `Coding.numRuns`: contiguous run count $\rho(x)$ of a fixed-length block word `x : Fin n → α`.

## Main results

* `List.numRuns_cons_cons`, `List.numRuns_cons_self`, `List.numRuns_cons_of_ne`,
  `Coding.numRuns_def`, `Coding.numRuns_le_length`, `Coding.one_le_numRuns`:
  two-step recurrence and basic bounds for contiguous run counts.
* `List.one_le_numRuns_of_ne_nil`, `List.numRuns_eq_one_iff`, `List.numRuns_eq_length_iff`,
  `List.numRuns_eq_one_add_card_transitions`, `List.IsRunBlockDecomp.length_eq_numRuns`,
  `List.existsUnique_isRunBlockDecomp`, `List.numRuns_append_of_getLast_eq_head`,
  `List.numRuns_append_of_getLast_ne_head`, `List.numRuns_append_le`, `List.numRuns_reverse`:
  structural bounds, constant/alternating characterizations, transition-count formula, unique
  maximal constant-block decomposition, and concatenation/reversal identities for `List.numRuns`.
* `Coding.deleteAt_ne_deleteAt_of_exists_adj_ne`, `Coding.deleteAt_eq_deleteAt_iff`:
  exact adjacent-transition separation criterion for single deletions on `Fin (n + 1) → α`.
* `List.mem_singleDelList_iff`, `List.ncard_singleDel_eq_numRuns`,
  `Coding.ncard_delSubBall_one_zero_eq_numRuns`, `Coding.coe_image_deleteAt_eq_delSubBall`,
  `Coding.card_image_deleteAt_eq_numRuns`, `Coding.one_le_ncard_delSubBall_one_zero`,
  `Coding.ncard_delSubBall_one_zero_le`, `Coding.numRuns_eq_one_iff`,
  `Coding.numRuns_eq_length_iff`, `Coding.ncard_delSubBall_one_zero_eq_one_iff`,
  `Coding.ncard_delSubBall_one_zero_eq_length_iff`:
  Levenshtein's single-deletion ball cardinality identity $|\mathcal{D}_1(x)| = \rho(x)$ and its
  extremal characterizations.
* `Coding.numRuns_example_six`, `Coding.card_image_deleteAt_example_six`,
  `Coding.numRuns_const_four`, `Coding.numRuns_alt_four`: concrete run-count and single-deletion
  witnesses.

## References

* V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Doklady **10** (1966), 707–710; Russian original Dokl. Akad. Nauk SSSR **163**
  (1965), 845–848.
* J. Berstel, D. Perrin, and C. Reutenauer, *Codes and Automata*, Encyclopedia of Mathematics and
  its Applications **129**, Cambridge University Press, 2010, ISBN 978-0-521-88831-8.
* Frederik Walter, Omer Sabary, Antonia Wachter-Zeh, Eitan Yaakobi, *Coding for Composite DNA to
  Correct Substitutions, Strand Losses, and Deletions*, arXiv:2404.12868 (2024) (source licensed
  under CC0 1.0).

## Tags

coding theory, run count, single deletion, Levenshtein deletion ball, run-block decomposition
-/

public section

open scoped List

/-! ### Contiguous run count on finite words -/

namespace List

section NumRuns

variable {α : Type*} [DecidableEq α]

/-- Recursive unfolding of `List.numRuns` on a word of length at least $2$. -/
theorem numRuns_cons_cons (a b : α) (u : List α) :
    numRuns (a :: b :: u) = if a = b then numRuns (b :: u) else 1 + numRuns (b :: u) := by
  simp only [numRuns_def, collapse_cons_cons]
  split_ifs
  · rfl
  · rw [List.length_cons, Nat.add_comm]

/-- Prepending a duplicate symbol does not change `List.numRuns`. -/
@[simp]
theorem numRuns_cons_self (a : α) (u : List α) :
    numRuns (a :: a :: u) = numRuns (a :: u) := by
  rw [numRuns_cons_cons]
  simp only [↓reduceIte]

/-- Prepending a distinct symbol increases `List.numRuns` by $1$. -/
theorem numRuns_cons_of_ne {a b : α} (hab : a ≠ b) (u : List α) :
    numRuns (a :: b :: u) = 1 + numRuns (b :: u) := by
  rw [numRuns_cons_cons]
  simp only [hab, ↓reduceIte]

/-- Every nonempty word has contiguous run count at least $1$. -/
theorem one_le_numRuns_of_ne_nil {w : List α} (hw : w ≠ []) : 1 ≤ w.numRuns := by
  match w with
  | [] => exact absurd rfl hw
  | [_] => simp
  | a :: b :: u =>
    have ih := one_le_numRuns_of_ne_nil (List.cons_ne_nil b u)
    rw [numRuns_cons_cons]
    split_ifs <;> omega

/-- A word has contiguous run count $1$ if and only if it is a nonempty constant word
$a^n$ ($n \ge 1$). -/
theorem numRuns_eq_one_iff (w : List α) :
    w.numRuns = 1 ↔ ∃ a : α, w = List.replicate w.length a ∧ 1 ≤ w.length := by
  match w with
  | [] => simp
  | [a] => exact ⟨fun _ ↦ ⟨a, rfl, le_rfl⟩, fun _ ↦ rfl⟩
  | a :: b :: u =>
    have ih := numRuns_eq_one_iff (b :: u)
    have hpos := one_le_numRuns_of_ne_nil (List.cons_ne_nil b u)
    rw [numRuns_cons_cons]
    constructor
    · intro h
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte] at h
        obtain ⟨c, hc, _⟩ := ih.mp h
        have hac : a = c := List.head_eq_of_cons_eq hc
        rw [hac] at hc ⊢
        refine ⟨c, ?_, Nat.succ_pos _⟩
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (c :: ·) hc
      · simp only [hab, ↓reduceIte] at h
        omega
    · rintro ⟨c, hc, _⟩
      have ha : a = c := List.head_eq_of_cons_eq hc
      have hbu : b :: u = List.replicate (u.length + 1) c := List.tail_eq_of_cons_eq hc
      have hb : b = c := List.head_eq_of_cons_eq hbu
      rw [ha]
      rw [hb] at ih hbu ⊢
      simp only [↓reduceIte]
      exact ih.mpr ⟨c, hbu, Nat.succ_pos _⟩

/-- A word has contiguous run count equal to its length if and only if all adjacent symbols
are distinct. -/
theorem numRuns_eq_length_iff (w : List α) :
    w.numRuns = w.length ↔ ∀ i : ℕ, (hi : i + 1 < w.length) → w[i] ≠ w[i + 1] := by
  match w with
  | [] => simp
  | [_] => simp
  | a :: b :: u =>
    have ih := numRuns_eq_length_iff (b :: u)
    have hle := numRuns_le_length (b :: u)
    rw [numRuns_cons_cons]
    constructor
    · intro h i hi
      have hab : a ≠ b := by
        intro heq
        simp only [heq, ↓reduceIte] at h
        simp only [List.length_cons] at hle h
        omega
      simp only [hab, ↓reduceIte] at h
      have hlen : (b :: u).numRuns = (b :: u).length := by
        simp only [List.length_cons] at h ⊢
        omega
      cases i with
      | zero => exact hab
      | succ j => exact ih.mp hlen j (by simp only [List.length_cons] at hi ⊢; omega)
    · intro hadj
      have hab : a ≠ b := hadj 0 (by simp)
      simp only [hab, ↓reduceIte]
      rw [ih.mpr (fun j hj ↦ hadj (j + 1) (by simp only [List.length_cons] at hj ⊢; omega))]
      simp only [List.length_cons]
      omega

private lemma numRuns_cons_eq_one_add_sum (a : α) (u : List α) :
    (a :: u).numRuns =
      1 + ∑ k : Fin u.length, if (a :: u)[k.val] ≠ (a :: u)[k.val + 1] then 1 else 0 := by
  induction u generalizing a with
  | nil => simp
  | cons b v ih =>
    let f : Fin (v.length + 1) → ℕ := fun k ↦
      have hk1 : k.val < (a :: b :: v).length := by simp only [List.length_cons]; omega
      have hk2 : k.val + 1 < (a :: b :: v).length := by simp only [List.length_cons]; omega
      if (a :: b :: v)[k.val]'hk1 ≠ (a :: b :: v)[k.val + 1]'hk2 then 1 else 0
    have hsum : (∑ k : Fin (v.length + 1), f k) = f 0 + ∑ i : Fin v.length, f i.succ :=
      Fin.sum_univ_succ f
    have hf0 : f 0 = if a = b then 0 else 1 := by
      change (if a ≠ b then 1 else 0) = if a = b then 0 else 1
      by_cases hab : a = b <;> simp [hab]
    have hfi : ∀ i : Fin v.length, f i.succ =
        if (b :: v)[i.val] ≠ (b :: v)[i.val + 1] then 1 else 0 := fun _ ↦ rfl
    rw [numRuns_cons_cons]
    change _ = 1 + ∑ k : Fin (v.length + 1), f k
    rw [hsum, hf0, Finset.sum_congr rfl fun i _ ↦ hfi i]
    have ihb := ih b
    split_ifs <;> omega

/-- **Transition-counting formula**: for every nonempty word $w \neq []$,
$\rho(w) = 1 + |\{k \in \{0, \dots, |w| - 2\} : w_k \neq w_{k+1}\}|$. -/
theorem numRuns_eq_one_add_card_transitions {w : List α} (hw : w ≠ []) :
    w.numRuns =
      1 + (Finset.univ.filter fun k : Fin (w.length - 1) ↦ w[k.val] ≠ w[k.val + 1]).card := by
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [Finset.card_filter]
  exact numRuns_cons_eq_one_add_sum a u

/-- Concatenation formula for `List.numRuns` when the last symbol of $u$ equals the first
symbol of $v$. -/
theorem numRuns_append_of_getLast_eq_head {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (h : u.getLast hu = v.head hv) :
    (u ++ v).numRuns = u.numRuns + v.numRuns - 1 := by
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  match u with
  | [] => exact absurd rfl hu
  | [a] =>
    simp only [List.getLast_singleton, List.head_cons] at h
    subst h
    simp
  | a :: c :: u' =>
    have hcu : c :: u' ≠ [] := List.cons_ne_nil c u'
    have hlast : (c :: u').getLast hcu = (b :: v').head (List.cons_ne_nil b v') := by
      simpa [List.getLast_cons hcu] using h
    have ih : (c :: (u' ++ b :: v')).numRuns = (c :: u').numRuns + (b :: v').numRuns - 1 :=
      numRuns_append_of_getLast_eq_head hcu (List.cons_ne_nil b v') hlast
    have hpos : 1 ≤ (c :: u').numRuns := one_le_numRuns_of_ne_nil hcu
    change numRuns (a :: c :: (u' ++ b :: v')) =
      numRuns (a :: c :: u') + numRuns (b :: v') - 1
    rw [numRuns_cons_cons, ih, numRuns_cons_cons a c u']
    split_ifs <;> omega

/-- Concatenation formula for `List.numRuns` when the last symbol of $u$ differs from the
first symbol of $v$. -/
theorem numRuns_append_of_getLast_ne_head {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (h : u.getLast hu ≠ v.head hv) :
    (u ++ v).numRuns = u.numRuns + v.numRuns := by
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  match u with
  | [] => exact absurd rfl hu
  | [a] =>
    simp only [List.getLast_singleton, List.head_cons] at h
    rw [List.singleton_append, numRuns_cons_of_ne h, numRuns_singleton]
  | a :: c :: u' =>
    have hcu : c :: u' ≠ [] := List.cons_ne_nil c u'
    have hlast : (c :: u').getLast hcu ≠ (b :: v').head (List.cons_ne_nil b v') := by
      simpa [List.getLast_cons hcu] using h
    have ih : (c :: (u' ++ b :: v')).numRuns = (c :: u').numRuns + (b :: v').numRuns :=
      numRuns_append_of_getLast_ne_head hcu (List.cons_ne_nil b v') hlast
    change numRuns (a :: c :: (u' ++ b :: v')) =
      numRuns (a :: c :: u') + numRuns (b :: v')
    rw [numRuns_cons_cons, ih, numRuns_cons_cons a c u']
    split_ifs <;> omega

/-- Subadditivity of `List.numRuns` under concatenation: $\rho(u \cdot v) \le \rho(u) + \rho(v)$. -/
theorem numRuns_append_le (u v : List α) : (u ++ v).numRuns ≤ u.numRuns + v.numRuns := by
  by_cases hu : u = []
  · subst hu
    simp
  · by_cases hv : v = []
    · subst hv
      simp
    · by_cases heq : u.getLast hu = v.head hv
      · rw [numRuns_append_of_getLast_eq_head hu hv heq]
        omega
      · rw [numRuns_append_of_getLast_ne_head hu hv heq]

/-- Reversal invariance of `List.numRuns`: $\rho(w^{\mathrm{rev}}) = \rho(w)$. -/
@[simp, grind =]
theorem numRuns_reverse (w : List α) : w.reverse.numRuns = w.numRuns := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.reverse_cons]
    by_cases hu : u = []
    · subst hu
      simp
    · have hrev : u.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hu
      have hlast : u.reverse.getLast hrev = u.head hu := List.getLast_reverse hrev
      obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hu
      simp only [List.head_cons] at hlast
      by_cases hab : a = b
      · rw [numRuns_append_of_getLast_eq_head hrev (List.cons_ne_nil a [])
          (by rw [hlast, List.head_cons, hab]), ih, hab, numRuns_cons_self, numRuns_singleton]
        have hpos := one_le_numRuns_of_ne_nil (List.cons_ne_nil b v)
        omega
      · rw [numRuns_append_of_getLast_ne_head hrev (List.cons_ne_nil a [])
          (by rw [hlast, List.head_cons]; exact Ne.symm hab),
          numRuns_cons_of_ne hab, ih, numRuns_singleton]
        omega

end NumRuns

section RunBlockDecomp

/-- A list of symbol-length pairs `blocks : List (α × ℕ)` is a *maximal constant-block
decomposition* of `w : List α` if every block has positive length, adjacent blocks carry distinct
symbols, and concatenating `List.replicate p.2 p.1` across `blocks` recovers `w`. -/
@[expose]
def IsRunBlockDecomp {α : Type*} (w : List α) (blocks : List (α × ℕ)) : Prop :=
  (∀ p ∈ blocks, 1 ≤ p.2) ∧
    (∀ i : ℕ, (hi : i + 1 < blocks.length) → blocks[i].1 ≠ blocks[i + 1].1) ∧
    (blocks.flatMap fun p ↦ List.replicate p.2 p.1) = w

/-- Definitional unfolding of `List.IsRunBlockDecomp`. -/
theorem isRunBlockDecomp_def {α : Type*} (w : List α) (blocks : List (α × ℕ)) :
    IsRunBlockDecomp w blocks =
      ((∀ p ∈ blocks, 1 ≤ p.2) ∧
        (∀ i : ℕ, (hi : i + 1 < blocks.length) → blocks[i].1 ≠ blocks[i + 1].1) ∧
        (blocks.flatMap fun p ↦ List.replicate p.2 p.1) = w) :=
  rfl

/-- Equivalence characterization of `List.IsRunBlockDecomp`. -/
theorem isRunBlockDecomp_iff {α : Type*} {w : List α} {blocks : List (α × ℕ)} :
    IsRunBlockDecomp w blocks ↔
      (∀ p ∈ blocks, 1 ≤ p.2) ∧
        (∀ i : ℕ, (hi : i + 1 < blocks.length) → blocks[i].1 ≠ blocks[i + 1].1) ∧
        (blocks.flatMap fun p ↦ List.replicate p.2 p.1) = w :=
  Iff.rfl

private lemma isRunBlockDecomp_tail {α : Type*} {w : List α} {p : α × ℕ}
    {rest : List (α × ℕ)} (h : IsRunBlockDecomp w (p :: rest)) :
    IsRunBlockDecomp (rest.flatMap fun q ↦ List.replicate q.2 q.1) rest :=
  ⟨fun q hq ↦ h.1 q (List.mem_cons_of_mem p hq),
    fun i hi ↦ h.2.1 (i + 1) (by simpa using Nat.succ_lt_succ hi), rfl⟩

/-- The number of maximal constant blocks in any `IsRunBlockDecomp` of `w` equals `w.numRuns`. -/
theorem IsRunBlockDecomp.length_eq_numRuns {α : Type*} [DecidableEq α] {w : List α}
    {blocks : List (α × ℕ)} (h : IsRunBlockDecomp w blocks) :
    blocks.length = w.numRuns := by
  induction blocks generalizing w with
  | nil =>
    have hw : w = [] := h.2.2.symm
    subst hw
    simp
  | cons p rest ih =>
    rcases p with ⟨a, l⟩
    have hl : 1 ≤ l := h.1 (a, l) (List.mem_cons_self ..)
    have hw_eq : List.replicate l a ++ (rest.flatMap fun q ↦ List.replicate q.2 q.1) = w := by
      simpa using h.2.2
    have hrep_runs : (List.replicate l a).numRuns = 1 :=
      (numRuns_eq_one_iff (List.replicate l a)).mpr ⟨a, by simp, by simp [hl]⟩
    cases rest with
    | nil =>
      have hw : List.replicate l a = w := by simpa using hw_eq
      subst hw
      simpa using hrep_runs.symm
    | cons q rest' =>
      rcases q with ⟨b, m⟩
      have hm : 1 ≤ m := h.1 (b, m) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hab : a ≠ b := h.2.1 0 (by simp)
      have hih := ih (isRunBlockDecomp_tail h)
      have hrep_ne : List.replicate l a ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp at hlen
        omega
      have htail_ne : ((b, m) :: rest').flatMap (fun q ↦ List.replicate q.2 q.1) ≠ [] := by
        intro hemp
        have hlen := congrArg List.length hemp
        simp at hlen
        omega
      have hlast : (List.replicate l a).getLast hrep_ne = a := List.getLast_replicate _
      have hhead :
          (((b, m) :: rest').flatMap (fun q ↦ List.replicate q.2 q.1)).head htail_ne = b := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        simp [List.replicate_succ]
      rw [← hw_eq,
        numRuns_append_of_getLast_ne_head hrep_ne htail_ne (by rw [hlast, hhead]; exact hab),
        hrep_runs, ← hih]
      simp [Nat.add_comm]

private lemma isRunBlockDecomp_length_le_not_lt {α : Type*} {w : List α} {a : α} {l₁ l₂ : ℕ}
    {rest₁ rest₂ : List (α × ℕ)} (h₁ : IsRunBlockDecomp w ((a, l₁) :: rest₁))
    (hw :
      List.replicate l₁ a ++ (rest₁.flatMap fun q ↦ List.replicate q.2 q.1) =
        List.replicate l₂ a ++ (rest₂.flatMap fun q ↦ List.replicate q.2 q.1)) :
    ¬ l₁ < l₂ := by
  intro hlt
  have htail_len : 0 < (rest₁.flatMap fun q ↦ List.replicate q.2 q.1).length := by
    have := congrArg List.length hw
    simp only [List.length_append, List.length_replicate] at this
    omega
  cases rest₁ with
  | nil => simp at htail_len
  | cons q₁ rest₁' =>
    rcases q₁ with ⟨b₁, m₁⟩
    have hm₁ : 1 ≤ m₁ := h₁.1 (b₁, m₁) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hab₁ : a ≠ b₁ := h₁.2.1 0 (by simp)
    have hget := congrArg (·[l₁]?) hw
    rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)] at hget
    simp only [List.length_replicate, Nat.sub_self, List.flatMap_cons, List.getElem?_replicate,
      hlt, ↓reduceIte] at hget
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
    simp only [Nat.pos_of_ne_zero (by omega : m₁ ≠ 0), ↓reduceIte, Option.some.injEq] at hget
    exact hab₁ hget.symm

private lemma isRunBlockDecomp_unique {α : Type*} :
    ∀ {blocks₁ blocks₂ : List (α × ℕ)} {w : List α},
      IsRunBlockDecomp w blocks₁ → IsRunBlockDecomp w blocks₂ → blocks₁ = blocks₂
  | [], [], _, _, _ => rfl
  | [], (a, l) :: _, _, h₁, h₂ => by
    exfalso
    have hl : 1 ≤ l := h₂.1 (a, l) (List.mem_cons_self ..)
    have hlen := congrArg List.length (h₁.2.2.trans h₂.2.2.symm)
    simp at hlen
    omega
  | (a, l) :: _, [], _, h₁, h₂ => by
    exfalso
    have hl : 1 ≤ l := h₁.1 (a, l) (List.mem_cons_self ..)
    have hlen := congrArg List.length (h₁.2.2.trans h₂.2.2.symm)
    simp at hlen
    omega
  | (a₁, l₁) :: rest₁, (a₂, l₂) :: rest₂, w, h₁, h₂ => by
    have hl₁ : 1 ≤ l₁ := h₁.1 (a₁, l₁) (List.mem_cons_self ..)
    have hl₂ : 1 ≤ l₂ := h₂.1 (a₂, l₂) (List.mem_cons_self ..)
    have hw₁ : List.replicate l₁ a₁ ++ (rest₁.flatMap fun q ↦ List.replicate q.2 q.1) = w := by
      simpa using h₁.2.2
    have hw₂ : List.replicate l₂ a₂ ++ (rest₂.flatMap fun q ↦ List.replicate q.2 q.1) = w := by
      simpa using h₂.2.2
    have hw :
        List.replicate l₁ a₁ ++ (rest₁.flatMap fun q ↦ List.replicate q.2 q.1) =
          List.replicate l₂ a₂ ++ (rest₂.flatMap fun q ↦ List.replicate q.2 q.1) :=
      hw₁.trans hw₂.symm
    -- Step 1: Match the leading run symbol `a₁ = a₂`.
    have ha_eq : a₁ = a₂ := by
      have h0 := congrArg (·[0]?) hw
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate, List.getElem?_replicate] at h0
      simp only [Nat.pos_of_ne_zero (by omega : l₁ ≠ 0),
        Nat.pos_of_ne_zero (by omega : l₂ ≠ 0), ↓reduceIte, Option.some.injEq] at h0
      exact h0
    subst ha_eq
    -- Step 2: Match the leading run length `l₁ = l₂` using boundary maximality.
    have hl_eq : l₁ = l₂ := by
      by_contra hlne
      rcases Nat.lt_or_gt_of_ne hlne with hlt | hgt
      · exact isRunBlockDecomp_length_le_not_lt h₁ hw hlt
      · exact isRunBlockDecomp_length_le_not_lt h₂ hw.symm hgt
    subst hl_eq
    -- Step 3: Cancel the common prefix and recurse on the remaining tail.
    have htail_eq :
        (rest₁.flatMap fun q ↦ List.replicate q.2 q.1) =
          (rest₂.flatMap fun q ↦ List.replicate q.2 q.1) :=
      List.append_cancel_left hw
    have hrest_eq := isRunBlockDecomp_unique (isRunBlockDecomp_tail h₁)
      (htail_eq ▸ isRunBlockDecomp_tail h₂)
    simp [hrest_eq]

/-- **Unique maximal constant-block decomposition**: every finite word `w : List α` admits a
unique decomposition `blocks : List (α × ℕ)` into nonempty maximal contiguous constant blocks
whose lengths sum to `w.length` and whose block count equals `w.numRuns`. -/
theorem existsUnique_isRunBlockDecomp {α : Type*} (w : List α) :
    ∃! blocks : List (α × ℕ), IsRunBlockDecomp w blocks := by
  classical
  have hex : ∃ blocks : List (α × ℕ), IsRunBlockDecomp w blocks := by
    induction w with
    | nil => exact ⟨[], by simp [isRunBlockDecomp_iff]⟩
    | cons a u ih =>
      obtain ⟨blocks, hblocks⟩ := ih
      cases blocks with
      | nil =>
        have hu : u = [] := hblocks.2.2.symm
        subst hu
        refine ⟨[(a, 1)], fun p hp ↦ ?_, fun i hi ↦ ?_, by simp⟩
        · simp only [List.mem_singleton] at hp; subst hp; omega
        · simp at hi
      | cons q rest =>
        rcases q with ⟨b, l⟩
        have hl : 1 ≤ l := hblocks.1 (b, l) (List.mem_cons_self ..)
        by_cases hab : a = b
        · subst hab
          refine ⟨(a, l + 1) :: rest, fun p hp ↦ ?_, fun i hi ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hmem
            · omega
            · exact hblocks.1 p (List.mem_cons_of_mem _ hmem)
          · cases i with
            | zero => exact hblocks.2.1 0 (by simpa using hi)
            | succ j => exact hblocks.2.1 (j + 1) (by simpa using hi)
          · have hflat :
                List.replicate l a ++ (rest.flatMap fun r ↦ List.replicate r.2 r.1) = u := by
              simpa using hblocks.2.2
            simpa [List.replicate_succ] using congrArg (a :: ·) hflat
        · refine ⟨(a, 1) :: (b, l) :: rest, fun p hp ↦ ?_, fun i hi ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hmem
            · omega
            · exact hblocks.1 p hmem
          · cases i with
            | zero => exact hab
            | succ j => exact hblocks.2.1 j (by simpa using Nat.lt_of_succ_lt_succ hi)
          · simpa using congrArg (a :: ·) hblocks.2.2
  obtain ⟨blocks, hblocks⟩ := hex
  exact ⟨blocks, hblocks, fun blocks' hblocks' ↦ isRunBlockDecomp_unique hblocks' hblocks⟩

end RunBlockDecomp

/-! ### Single-deletion list enumeration and Levenshtein's theorem on words -/

section SingleDelList

/-- The list of all words obtained by deleting a single symbol from $w \in \alpha^*$. -/
@[expose]
def singleDelList {α : Type*} : List α → List (List α)
  | [] => []
  | a :: u => u :: (singleDelList u).map (a :: ·)

/-- Single-deletion enumeration of the empty word is empty. -/
@[simp]
theorem singleDelList_nil {α : Type*} : singleDelList ([] : List α) = [] := rfl

/-- Single-deletion enumeration of a one-letter word yields `[[]]`. -/
@[simp]
theorem singleDelList_singleton {α : Type*} (a : α) : singleDelList [a] = [[]] := rfl

/-- Recursive unfolding of `List.singleDelList` on a nonempty list `a :: u`. -/
theorem singleDelList_cons {α : Type*} (a : α) (u : List α) :
    singleDelList (a :: u) = u :: (singleDelList u).map (a :: ·) := rfl

/-- Membership in `w.singleDelList` characterizes single-deletion subsequences of $w$. -/
theorem mem_singleDelList_iff {α : Type*} (w v : List α) :
    v ∈ w.singleDelList ↔ v <+ w ∧ v.length + 1 = w.length := by
  induction w generalizing v with
  | nil =>
    simp only [singleDelList_nil, List.not_mem_nil, List.length_nil, false_iff, not_and]
    intro _
    omega
  | cons a u ih =>
    rw [singleDelList_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (hvu | ⟨v', hv', rfl⟩)
      · rw [hvu]
        exact ⟨List.sublist_cons_self a u, rfl⟩
      · obtain ⟨hsub, hlen⟩ := (ih v').mp hv'
        exact ⟨hsub.cons_cons a, by simp [hlen]⟩
    · rintro ⟨hsub, hlen⟩
      rw [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.sublist_cons_iff.mp hsub with hvu | ⟨v', rfl, hv'u⟩
      · exact Or.inl (hvu.eq_of_length hlen)
      · exact Or.inr ⟨v', (ih v').mpr ⟨hv'u, by simpa using hlen⟩, rfl⟩

/-- **Levenshtein's single-deletion ball cardinality theorem on finite words**: for any
$w \in \alpha^*$, the number of distinct single-deletion subsequences of $w$ equals $\rho(w)$. -/
theorem ncard_singleDel_eq_numRuns {α : Type*} [DecidableEq α] (w : List α) :
    {v : List α | v <+ w ∧ v.length + 1 = w.length}.ncard = w.numRuns := by
  have hset : {v : List α | v <+ w ∧ v.length + 1 = w.length} =
      (w.singleDelList.toFinset : Set (List α)) := by
    ext v
    simp [mem_singleDelList_iff]
  rw [hset, Set.ncard_coe_finset]
  match w with
  | [] => simp
  | [_] => simp
  | a :: b :: u =>
    have ih := ncard_singleDel_eq_numRuns (b :: u)
    have hset' : {v : List α | v <+ b :: u ∧ v.length + 1 = (b :: u).length} =
        ((b :: u).singleDelList.toFinset : Set (List α)) := by
      ext v
      simp [mem_singleDelList_iff]
    rw [hset', Set.ncard_coe_finset] at ih
    have hmap : ((b :: u).singleDelList.map (a :: ·)).toFinset =
        (b :: u).singleDelList.toFinset.image (a :: ·) := by
      ext v
      simp
    rw [singleDelList_cons, List.toFinset_cons, hmap, numRuns_cons_cons]
    let S : Finset (List α) := (b :: u).singleDelList.toFinset.image (a :: ·)
    have hScard : S.card = (b :: u).numRuns := by
      rw [Finset.card_image_of_injective _ (List.cons_injective (a := a)), ih]
    by_cases hab : a = b
    · -- Step 1: When `a = b`, `b :: u = a :: u` is already in `S`.
      subst hab
      have hu_mem : u ∈ (a :: u).singleDelList := by
        rw [singleDelList_cons]
        exact List.mem_cons_self
      have hau_mem : a :: u ∈ S :=
        Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu_mem, rfl⟩
      simp only [↓reduceIte]
      rw [Finset.insert_eq_of_mem hau_mem, hScard]
    · -- Step 2: When `a ≠ b`, `b :: u ∉ S` adds one new element.
      have hnot : b :: u ∉ S := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨v', _, hv'⟩ := hmem
        exact hab (List.head_eq_of_cons_eq hv')
      simp only [hab, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnot, hScard, Nat.add_comm]

end SingleDelList

end List

/-! ### Contiguous run counts on block words and Levenshtein's theorem on `Fin n → α` -/

namespace Coding

open TauCeti (delSubBall mem_delSubBall_def deleteAt deleteAt_apply
  deleteAt_eq_deleteAt_of_adj_eq)

section BlockNumRuns

/-- The contiguous run count $\rho(x)$ of a fixed-length block word $x \in \alpha^n$. -/
@[expose]
def numRuns {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) : ℕ :=
  (List.ofFn x).numRuns

/-- Definitional unfolding of `Coding.numRuns`. -/
theorem numRuns_def {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    numRuns x = (List.ofFn x).numRuns :=
  rfl

/-- Upper bound $\rho(x) \le n$ on the contiguous run count of a block word $x \in \alpha^n$. -/
theorem numRuns_le_length {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    numRuns x ≤ n := by
  simpa [numRuns_def] using List.numRuns_le_length (List.ofFn x)

/-- For $1 \le n$, every block word $x \in \alpha^n$ satisfies $1 \le \rho(x)$. -/
theorem one_le_numRuns {n : ℕ} {α : Type*} [DecidableEq α] (hn : 1 ≤ n) (x : Fin n → α) :
    1 ≤ numRuns x := by
  apply List.one_le_numRuns_of_ne_nil
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_ofFn, List.length_nil] at hlen
  omega

/-- Separation criterion for single deletions: if there exists an index $k$ with
$d_1 \le k < d_2$ and $x_k \neq x_{k+1}$, then $\mathrm{del}(x, d_1) \neq \mathrm{del}(x, d_2)$. -/
theorem deleteAt_ne_deleteAt_of_exists_adj_ne {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    {d₁ d₂ : Fin (n + 1)}
    (hex : ∃ k : Fin n, d₁.val ≤ k.val ∧ k.val < d₂.val ∧ x k.castSucc ≠ x k.succ) :
    deleteAt x d₁ ≠ deleteAt x d₂ := by
  obtain ⟨k, hk₁, hk₂, hne⟩ := hex
  intro heq
  have hk_eq := congrFun heq k
  simp only [deleteAt_apply, Fin.deleteIdx_succ] at hk_eq
  have hd₁ : d₁ ≤ k.castSucc := Fin.le_def.mpr hk₁
  have hd₂ : k.castSucc < d₂ := Fin.lt_def.mpr hk₂
  rw [Fin.succAbove_of_le_castSucc d₁ k hd₁, Fin.succAbove_of_castSucc_lt d₂ k hd₂] at hk_eq
  exact hne hk_eq.symm

/-- Necessary and sufficient condition for two single deletions $\mathrm{del}(x, d_1)$ and
$\mathrm{del}(x, d_2)$ ($d_1 \le d_2$) to coincide: all adjacent pairs between $d_1$ and $d_2$
must be equal. -/
theorem deleteAt_eq_deleteAt_iff {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    {d₁ d₂ : Fin (n + 1)} (hd : d₁ ≤ d₂) :
    deleteAt x d₁ = deleteAt x d₂ ↔
      ∀ k : Fin n, d₁.val ≤ k.val → k.val < d₂.val → x k.castSucc = x k.succ := by
  constructor
  · intro heq k hk₁ hk₂
    by_contra hne
    exact deleteAt_ne_deleteAt_of_exists_adj_ne x ⟨k, hk₁, hk₂, hne⟩ heq
  · intro hconst
    obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le hd
    induction d generalizing d₁ with
    | zero =>
      have : d₁ = d₂ := Fin.ext (by omega)
      subst this
      rfl
    | succ d ih =>
      have ha_lt : d₁.val < n := by omega
      let k : Fin n := ⟨d₁.val, ha_lt⟩
      have hka : k.castSucc = d₁ := Fin.ext rfl
      have hks_val : k.succ.val = d₁.val + 1 := rfl
      have hks_le : k.succ ≤ d₂ := Fin.le_def.mpr (by rw [hks_val]; omega)
      have hbd : d₂.val = k.succ.val + d := by rw [hks_val]; omega
      have hxk : x k.castSucc = x k.succ := hconst k (by simp [k]) (by simp [k]; omega)
      rw [← hka, deleteAt_eq_deleteAt_of_adj_eq x k hxk]
      exact ih hks_le (fun j hj1 hj2 ↦ hconst j (by rw [hks_val] at hj1; omega) hj2) hbd

private lemma orderEmb_succ_eq_succAbove_runCount {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.succAboveOrderEmb_apply] at hi
  exact hi

private lemma ofFn_comp_orderEmb_sublist_runCount {n m : ℕ} {α : Type*}
    (x : Fin n → α) (f : Fin m ↪o Fin n) :
    List.ofFn (x ∘ f) <+ List.ofFn x := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso (List.length_ofFn (f := x ∘ f))).toOrderEmbedding.trans
    (f.trans (Fin.castOrderIso (List.length_ofFn (f := x)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg (fun k : Fin m ↦ x (f k)) (Fin.ext rfl)

private lemma exists_orderEmb_of_sublist_ofFn_runCount {n m : ℕ} {α : Type*}
    {w : List α} {x : Fin n → α} (hw : w <+ List.ofFn x) (hm : m ≤ w.length) :
    ∃ ι : Fin m ↪o Fin n, ∀ r : Fin m, x (ι r) = w[r.val] := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  let ι : Fin m ↪o Fin n :=
    (Fin.castLEOrderEmb hm).trans
      (e.trans (Fin.castOrderIso List.length_ofFn).toOrderEmbedding)
  refine ⟨ι, fun r ↦ ?_⟩
  have hget := he (Fin.castLE hm r)
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at hget
  have hidx : ι r = ⟨(e (Fin.castLE hm r)).val,
      Nat.lt_of_lt_of_eq (e (Fin.castLE hm r)).isLt List.length_ofFn⟩ :=
    Fin.ext rfl
  rw [hidx]
  exact hget.symm

/-- **Levenshtein's single-deletion ball cardinality theorem on block words**: for any
$x \in \alpha^n$, the $(1, 0)$-deletion--substitution ball `delSubBall x 1 0` has exact
cardinality `Coding.numRuns x`. -/
theorem ncard_delSubBall_one_zero_eq_numRuns {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) :
    (delSubBall x 1 0).ncard = numRuns x := by
  cases n with
  | zero =>
    have hempty : delSubBall x 1 0 = ∅ := by
      ext y
      rw [mem_delSubBall_def]
      simp
    simp [hempty, numRuns_def]
  | succ m =>
    have himg : List.ofFn '' delSubBall x 1 0 =
        {v : List α | v <+ List.ofFn x ∧ v.length + 1 = (List.ofFn x).length} := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_delSubBall_def] at hz
        obtain ⟨_, ι, hdist⟩ := hz
        have hcomp : x ∘ ι = z := hammingDist_eq_zero.mp (Nat.le_zero.mp hdist)
        exact ⟨hcomp ▸ ofFn_comp_orderEmb_sublist_runCount x ι, by simp⟩
      · rintro ⟨hsub, hlen⟩
        rw [List.length_ofFn, Nat.add_right_cancel_iff] at hlen
        obtain ⟨ι, hι⟩ := exists_orderEmb_of_sublist_ofFn_runCount (m := m) hsub (by omega)
        let z : Fin m → α := fun r ↦ v[r.val]'(by omega)
        have hzv : List.ofFn z = v := List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ by
          simp [z]
        have hcomp : x ∘ ι = z := funext fun r ↦ (hι r).trans rfl
        refine ⟨z, ?_, hzv⟩
        rw [mem_delSubBall_def]
        exact ⟨Nat.succ_pos m, ι, by simp [hcomp]⟩
    rw [← Set.ncard_image_of_injective (delSubBall x 1 0) (fun _ _ ↦ List.ofFn_inj.mp), himg,
      List.ncard_singleDel_eq_numRuns, numRuns_def]

/-- For $x \in \alpha^{n+1}$, the image of `deleteAt x` over all $n + 1$ deletion coordinates
coincides with `delSubBall x 1 0` as a set. -/
theorem coe_image_deleteAt_eq_delSubBall {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin (n + 1) → α) :
    ((Finset.univ.image (deleteAt x) : Finset (Fin n → α)) : Set (Fin n → α)) =
      delSubBall x 1 0 := by
  ext z
  rw [Finset.mem_coe, Finset.mem_image, mem_delSubBall_def]
  constructor
  · rintro ⟨d, _, rfl⟩
    refine ⟨Nat.succ_pos n, d.succAboveOrderEmb, ?_⟩
    have hcomp : x ∘ d.succAboveOrderEmb = deleteAt x d := rfl
    rw [hcomp, hammingDist_self]
  · rintro ⟨_, ι, hdist⟩
    obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove_runCount ι
    have hcomp : deleteAt x d = z := by
      have h1 : deleteAt x d = x ∘ ι := funext fun i ↦ congrArg x (hd i).symm
      exact h1.trans (hammingDist_eq_zero.mp (Nat.le_zero.mp hdist))
    exact ⟨d, Finset.mem_univ d, hcomp⟩

/-- **Levenshtein's single-deletion ball cardinality theorem (`Finset.image` form)**: for any
$x \in \alpha^{n+1}$, `(Finset.univ.image (deleteAt x)).card = Coding.numRuns x`. -/
theorem card_image_deleteAt_eq_numRuns {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin (n + 1) → α) :
    (Finset.univ.image (deleteAt x)).card = numRuns x := by
  rw [← Set.ncard_coe_finset, coe_image_deleteAt_eq_delSubBall,
    ncard_delSubBall_one_zero_eq_numRuns]

/-- For $1 \le n$, every block word $x \in \alpha^n$ has at least $1$ single-deletion
descendant. -/
theorem one_le_ncard_delSubBall_one_zero {n : ℕ} {α : Type*} [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    1 ≤ (delSubBall x 1 0).ncard := by
  rw [ncard_delSubBall_one_zero_eq_numRuns]
  exact one_le_numRuns hn x

/-- Every block word $x \in \alpha^n$ has at most $n$ single-deletion descendants. -/
theorem ncard_delSubBall_one_zero_le {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    (delSubBall x 1 0).ncard ≤ n := by
  rw [ncard_delSubBall_one_zero_eq_numRuns]
  exact numRuns_le_length x

/-- For $1 \le n$, a block word $x \in \alpha^n$ has run count $1$ if and only if $x$ is
constant. -/
theorem numRuns_eq_one_iff {n : ℕ} {α : Type*} [DecidableEq α] (hn : 1 ≤ n) (x : Fin n → α) :
    numRuns x = 1 ↔ ∃ a : α, ∀ i : Fin n, x i = a := by
  rw [numRuns_def, List.numRuns_eq_one_iff]
  constructor
  · rintro ⟨a, ha, _⟩
    refine ⟨a, fun i ↦ ?_⟩
    have hget := congrArg (·[i.val]?) ha
    simpa [List.getElem?_ofFn, i.isLt] using hget
  · rintro ⟨a, ha⟩
    refine ⟨a, List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_, by simpa using hn⟩
    simpa [List.getElem_ofFn, List.getElem_replicate] using ha ⟨i, by simpa using hi₁⟩

/-- A block word $x \in \alpha^n$ has run count $n$ if and only if all adjacent coordinates are
distinct. -/
theorem numRuns_eq_length_iff {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) :
    numRuns x = n ↔ ∀ i : ℕ, (hi : i + 1 < n) → x ⟨i, by omega⟩ ≠ x ⟨i + 1, hi⟩ := by
  rw [numRuns_def]
  simpa [List.length_ofFn, List.getElem_ofFn] using List.numRuns_eq_length_iff (List.ofFn x)

/-- For $1 \le n$, a block word $x \in \alpha^n$ has $|\mathcal{D}_1(x)| = 1$ if and only if $x$
is constant. -/
theorem ncard_delSubBall_one_zero_eq_one_iff {n : ℕ} {α : Type*} [DecidableEq α]
    (hn : 1 ≤ n) (x : Fin n → α) :
    (delSubBall x 1 0).ncard = 1 ↔ ∃ a : α, ∀ i : Fin n, x i = a := by
  rw [ncard_delSubBall_one_zero_eq_numRuns]
  exact numRuns_eq_one_iff hn x

/-- A block word $x \in \alpha^n$ has $|\mathcal{D}_1(x)| = n$ if and only if all adjacent
coordinates are distinct. -/
theorem ncard_delSubBall_one_zero_eq_length_iff {n : ℕ} {α : Type*} [DecidableEq α]
    (x : Fin n → α) :
    (delSubBall x 1 0).ncard = n ↔
      ∀ i : ℕ, (hi : i + 1 < n) → x ⟨i, by omega⟩ ≠ x ⟨i + 1, hi⟩ := by
  rw [ncard_delSubBall_one_zero_eq_numRuns]
  exact numRuns_eq_length_iff x

end BlockNumRuns

/-! ### Concrete run-count and single-deletion ball witnesses -/

section ConcreteRunCountWitnesses

/-- Concrete witness: the binary word $[0, 0, 1, 1, 1, 0]$ has $3$ contiguous runs. -/
theorem numRuns_example_six :
    ([0, 0, 1, 1, 1, 0] : List (ZMod 2)).numRuns = 3 := by
  decide

/-- Concrete single-deletion ball witness: the length-$6$ word $(0, 0, 1, 1, 1, 0)$ has
$3$ distinct single-deletion descendants. -/
theorem card_image_deleteAt_example_six :
    (Finset.univ.image (deleteAt (![0, 0, 1, 1, 1, 0] : Fin 6 → ZMod 2))).card = 3 := by
  rw [card_image_deleteAt_eq_numRuns, numRuns_def]
  decide

/-- Minimum run-count witness at length $4$: the constant word $(0, 0, 0, 0)$ has run count
$1$. -/
theorem numRuns_const_four :
    numRuns (fun _ : Fin 4 ↦ (0 : ZMod 2)) = 1 := by
  rw [numRuns_def]
  decide

/-- Maximum run-count witness at length $4$: the alternating word $(0, 1, 0, 1)$ has run
count $4$. -/
theorem numRuns_alt_four :
    numRuns (![0, 1, 0, 1] : Fin 4 → ZMod 2) = 4 := by
  rw [numRuns_def]
  decide

end ConcreteRunCountWitnesses

end Coding
