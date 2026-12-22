/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fintype.Shrink

/-!
# Word Repetitions, Ordered Finite Automata, and Subregular Language Predicates

This module defines `k`-fold word concatenation (`PaperLib.List.repeatWord`), monotone-transition
deterministic finite automata (`PaperLib.DFA.IsMonotone`), union-free regular expressions
(`PaperLib.RegularExpression.IsUnionFree`), and the eleven classical structural subregular language
predicates on `Language α` (`IsMonoidal`, `IsNilpotent`, `IsCombinational`, `IsDefinite`,
`IsSuffixClosed`, `IsOrdered`, `IsCommutative`, `IsCircular`, `IsNonCounting`,
`IsPowerSeparating`, `IsUnionFree`), together with their Boolean closure and elementary bridge
properties under standard Lean axioms.

## Main definitions

* `PaperLib.List.repeatWord`: `k`-fold concatenation of a word `w : List α`.
* `PaperLib.DFA.IsMonotone`: monotone transition predicate on `DFA α σ` with respect to a preorder
  on `σ`.
* `PaperLib.RegularExpression.IsUnionFree`: inductive predicate characterizing regular expressions
  built from `0`, `1`, `char`, `*`, and `star` without `+`.
* `PaperLib.Language.IsMonoidal`, `IsNilpotent`, `IsCombinational`, `IsDefinite`, `IsSuffixClosed`,
  `IsOrdered`, `IsCommutative`, `IsCircular`, `IsNonCounting`, `IsPowerSeparating`, `IsUnionFree`:
  structural subregular language predicates on `Language α`.

## Main results

* `PaperLib.DFA.evalFrom_monotone`, `PaperLib.DFA.evalFrom_repeatWord`: monotonicity of multi-step
  word evaluation and iterated evaluation on `repeatWord`.
* `PaperLib.Language.IsCommutative.isCircular`,
  `PaperLib.Language.IsNonCounting.iff_of_ge`,
  `PaperLib.Language.IsNonCounting.isPowerSeparating`: permutation-to-cyclic-shift implication,
  aperiodic stabilization above the non-counting threshold, and power-separation of non-counting
  languages.

## References

* J. A. Brzozowski, *Regular expressions from sequential circuits*, IEEE Trans. Electron. Comput.
  11 (1962), 324–335, doi:10.1109/TEC.1962.5219368.
* M. Perles, M. O. Rabin, and E. Shamir, *The theory of definite automata*, IEEE Trans. Electron.
  Comput. 12 (1963), 233–243, doi:10.1109/PGEC.1963.263534.
* R. McNaughton and S. Papert, *Counter-Free Automata*, MIT Press (1971), ISBN 0-262-13076-9.
* H. J. Shyr and G. Thierrin, *Ordered automata and associated languages*, Tamkang J. Math. 5
  (1974), 9–20; *Power-separating regular languages*, Math. Systems Theory 8 (1974), 90–95,
  doi:10.1007/BF01761710.
* Bianca Truthe, *Merging two Hierarchies of Internal Contextual Grammars with Subregular
  Selection*, arXiv:2309.08724 (2023) (source licensed under CC BY 4.0).

## Tags

subregular languages, ordered automata, non-counting languages, union-free regular expressions
-/

public section

universe u v

namespace PaperLib

section WordRepetition

namespace List

variable {α : Type*}

/-- Concatenates `k` copies of the word `w : List α`. -/
def repeatWord (w : _root_.List α) (k : ℕ) : _root_.List α :=
  (_root_.List.replicate k w).flatten

@[simp, grind =]
theorem repeatWord_zero (w : _root_.List α) : repeatWord w 0 = [] := by
  rfl

@[simp, grind =]
theorem repeatWord_succ (w : _root_.List α) (k : ℕ) :
    repeatWord w (k + 1) = w ++ repeatWord w k := by
  simp [repeatWord, _root_.List.replicate_succ]

/-- Right-appending step equation for `PaperLib.List.repeatWord`. -/
theorem repeatWord_succ' (w : _root_.List α) (k : ℕ) :
    repeatWord w (k + 1) = repeatWord w k ++ w := by
  simp [repeatWord, _root_.List.replicate_succ']

/-- Repeating `w` once yields `w`. -/
theorem repeatWord_one (w : _root_.List α) : repeatWord w 1 = w := by
  simp [repeatWord]

@[simp, grind =]
theorem nil_repeatWord (k : ℕ) : repeatWord ([] : _root_.List α) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Addition law for `PaperLib.List.repeatWord`. -/
theorem repeatWord_add (w : _root_.List α) (m n : ℕ) :
    repeatWord w (m + n) = repeatWord w m ++ repeatWord w n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, _root_.List.append_assoc]

@[simp, grind =]
theorem length_repeatWord (w : _root_.List α) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [Nat.succ_mul, Nat.add_comm, ih]

/-- Repeating a single-letter word `[a]` `k` times yields `List.replicate k a`. -/
theorem repeatWord_singleton (a : α) (k : ℕ) :
    repeatWord [a] k = _root_.List.replicate k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [_root_.List.replicate_succ, ih]

/-- Smaller powers of `w` are suffixes of larger powers of `w`. -/
theorem isSuffix_repeatWord_of_le (w : _root_.List α) {m n : ℕ} (h : m ≤ n) :
    repeatWord w m <:+ repeatWord w n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [repeatWord_add]
  exact _root_.List.suffix_append _ _

/-- Mapping `f` across `repeatWord w k` equals `repeatWord (w.map f) k`. -/
theorem map_repeatWord {β : Type*} (f : α → β) (w : _root_.List α) (k : ℕ) :
    (repeatWord w k).map f = repeatWord (w.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeatWord_succ, ih]

/-- Membership of letters in `repeatWord w k` for `1 ≤ k`. -/
theorem mem_repeatWord_iff {a : α} {w : _root_.List α} {k : ℕ} (hk : 1 ≤ k) :
    a ∈ repeatWord w k ↔ a ∈ w := by
  induction k with
  | zero => cases hk
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [repeatWord_succ, _root_.List.mem_append, ih (Nat.succ_pos k), or_self]

/-- Letter count in `repeatWord w k` scales by `k`. -/
theorem count_repeatWord (w : _root_.List α) [DecidableEq α] (a : α) (k : ℕ) :
    (repeatWord w k).count a = k * w.count a := by
  induction k with
  | zero => simp
  | succ k ih => simp [_root_.List.count_append, Nat.succ_mul, Nat.add_comm, ih]

end List

end WordRepetition

section SubregularPredicates

namespace DFA

variable {α : Type u} {σ : Type v}

/-- A DFA `M` has monotone transitions with respect to a preorder on `σ` when `s ↦ M.step s a`
is monotone for every input symbol `a : α`. -/
def IsMonotone [Preorder σ] (M : _root_.DFA α σ) : Prop :=
  ∀ a : α, Monotone (fun s ↦ M.step s a)

/-- Characterization of `PaperLib.DFA.IsMonotone`. -/
theorem isMonotone_iff [Preorder σ] (M : _root_.DFA α σ) :
    IsMonotone M ↔ ∀ a : α, Monotone (fun s ↦ M.step s a) := Iff.rfl

/-- Word evaluation `s ↦ M.evalFrom s w` is monotone whenever every single-letter transition of
`M` is monotone. -/
theorem evalFrom_monotone [Preorder σ] (M : _root_.DFA α σ) (hm : IsMonotone M)
    (w : _root_.List α) : Monotone (fun s ↦ M.evalFrom s w) := by
  induction w with
  | nil => exact monotone_id
  | cons a w ih =>
    intro s₁ s₂ hs
    simp only [_root_.DFA.evalFrom_cons]
    exact ih (hm a hs)

/-- Evaluating `M` on `PaperLib.List.repeatWord w k` iterates `s ↦ M.evalFrom s w` `k` times. -/
theorem evalFrom_repeatWord (M : _root_.DFA α σ) (s : σ) (w : _root_.List α) (k : ℕ) :
    M.evalFrom s (List.repeatWord w k) = (fun t ↦ M.evalFrom t w)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.repeatWord_succ, _root_.DFA.evalFrom_of_append, ih (M.evalFrom s w),
      ← Function.iterate_succ_apply]

end DFA

namespace RegularExpression

/-- A regular expression is union-free if it is built without `+` (`plus`), using only `0`, `1`,
`char`, `*`, and `star`. -/
inductive IsUnionFree {α : Type*} : _root_.RegularExpression α → Prop
  | zero : IsUnionFree 0
  | epsilon : IsUnionFree 1
  | char (a : α) : IsUnionFree (_root_.RegularExpression.char a)
  | comp {P Q : _root_.RegularExpression α} :
      IsUnionFree P → IsUnionFree Q → IsUnionFree (P * Q)
  | star {P : _root_.RegularExpression α} :
      IsUnionFree P → IsUnionFree (_root_.RegularExpression.star P)

section IsUnionFreeAPI

variable {α : Type*}

@[simp]
theorem isUnionFree_zero : IsUnionFree (0 : _root_.RegularExpression α) :=
  IsUnionFree.zero

@[simp]
theorem isUnionFree_one : IsUnionFree (1 : _root_.RegularExpression α) :=
  IsUnionFree.epsilon

@[simp]
theorem isUnionFree_char (a : α) : IsUnionFree (_root_.RegularExpression.char a) :=
  IsUnionFree.char a

@[simp]
theorem isUnionFree_plus_iff (P Q : _root_.RegularExpression α) :
    IsUnionFree (P + Q) ↔ False :=
  ⟨(fun h ↦ by cases h), False.elim⟩

theorem isUnionFree_mul_iff (P Q : _root_.RegularExpression α) :
    IsUnionFree (P * Q) ↔ IsUnionFree P ∧ IsUnionFree Q :=
  ⟨fun h ↦ by cases h with | comp hP hQ => exact ⟨hP, hQ⟩,
   fun ⟨hP, hQ⟩ ↦ IsUnionFree.comp hP hQ⟩

@[simp]
theorem isUnionFree_star_iff (P : _root_.RegularExpression α) :
    IsUnionFree P.star ↔ IsUnionFree P :=
  ⟨fun h ↦ by cases h with | star hP => exact hP, IsUnionFree.star⟩

end IsUnionFreeAPI

end RegularExpression

namespace Language

open scoped Computability _root_.List

variable {α : Type u}

/-- A language `L : Language α` is monoidal (`MON`) if `L = ⊤`. -/
@[expose]
def IsMonoidal (L : _root_.Language α) : Prop :=
  L = ⊤

/-- Characterization of `PaperLib.Language.IsMonoidal`. -/
theorem isMonoidal_iff (L : _root_.Language α) : IsMonoidal L ↔ L = ⊤ := Iff.rfl

/-- The universal language `⊤` is monoidal. -/
theorem isMonoidal_top : IsMonoidal (⊤ : _root_.Language α) := by
  rfl

/-- A language `L : Language α` is nilpotent (`NIL`) if `L` is finite or `Lᶜ` is finite. -/
@[expose]
def IsNilpotent (L : _root_.Language α) : Prop :=
  (L : Set (_root_.List α)).Finite ∨ (Lᶜ : Set (_root_.List α)).Finite

/-- Characterization of `PaperLib.Language.IsNilpotent`. -/
theorem isNilpotent_iff (L : _root_.Language α) :
    IsNilpotent L ↔ (L : Set (_root_.List α)).Finite ∨ (Lᶜ : Set (_root_.List α)).Finite :=
  Iff.rfl

/-- The empty language `0` is nilpotent. -/
theorem isNilpotent_zero : IsNilpotent (0 : _root_.Language α) :=
  Or.inl Set.finite_empty

/-- The universal language `⊤` is nilpotent. -/
theorem isNilpotent_top : IsNilpotent (⊤ : _root_.Language α) :=
  Or.inr (Set.finite_empty.subset fun w hw ↦ absurd (Set.mem_univ w) hw)

/-- Every finite language is nilpotent. -/
theorem IsNilpotent.of_finite {L : _root_.Language α}
    (h : (L : Set (_root_.List α)).Finite) : IsNilpotent L := Or.inl h

/-- Every cofinite language is nilpotent. -/
theorem IsNilpotent.of_compl_finite {L : _root_.Language α}
    (h : (Lᶜ : Set (_root_.List α)).Finite) : IsNilpotent L := Or.inr h

/-- Nilpotent languages are closed under complementation. -/
protected theorem IsNilpotent.compl {L : _root_.Language α} (h : IsNilpotent L) :
    IsNilpotent Lᶜ := by
  rcases h with hL | hLc
  · exact Or.inr (hL.subset fun _ hw ↦ not_not.mp hw)
  · exact Or.inl hLc

@[simp]
theorem isNilpotent_compl_iff {L : _root_.Language α} : IsNilpotent Lᶜ ↔ IsNilpotent L :=
  ⟨fun h ↦ compl_compl L ▸ h.compl, IsNilpotent.compl⟩

/-- A language `L : Language α` is combinational (`COMB`) if `L = ⊤ * { [a] | a ∈ X }` for some
subset `X : Set α`. -/
@[expose]
def IsCombinational (L : _root_.Language α) : Prop :=
  ∃ X : Set α, L = ⊤ * (show _root_.Language α from { w | ∃ a ∈ X, w = [a] })

/-- Characterization of `PaperLib.Language.IsCombinational`. -/
theorem isCombinational_iff (L : _root_.Language α) :
    IsCombinational L ↔
      ∃ X : Set α, L = ⊤ * (show _root_.Language α from { w | ∃ a ∈ X, w = [a] }) := Iff.rfl

/-- Membership in `⊤ * { [a] | a ∈ X }`. -/
theorem mem_univ_mul_singletons_iff (X : Set α) (w : _root_.List α) :
    w ∈ (⊤ * (show _root_.Language α from { v | ∃ a ∈ X, v = [a] })) ↔
      ∃ u : _root_.List α, ∃ a ∈ X, w = u ++ [a] := by
  rw [_root_.Language.mem_mul]
  constructor
  · rintro ⟨u, _, v, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨u, a, ha, rfl⟩
  · rintro ⟨u, a, ha, rfl⟩
    exact ⟨u, trivial, [a], ⟨a, ha, rfl⟩, rfl⟩

/-- Extensional characterization of `IsCombinational` by final-letter membership in `X`. -/
theorem isCombinational_iff_exists_set (L : _root_.Language α) :
    IsCombinational L ↔
      ∃ X : Set α, ∀ w : _root_.List α, w ∈ L ↔ ∃ u : _root_.List α, ∃ a ∈ X, w = u ++ [a] := by
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨X, fun w ↦ mem_univ_mul_singletons_iff X w⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, _root_.Language.ext fun w ↦ (hX w).trans (mem_univ_mul_singletons_iff X w).symm⟩

/-- No combinational language contains the empty word `[]`. -/
theorem IsCombinational.nil_notMem {L : _root_.Language α} (h : IsCombinational L) : [] ∉ L := by
  obtain ⟨X, hX⟩ := (isCombinational_iff_exists_set L).mp h
  intro hnil
  obtain ⟨u, a, _, hbad⟩ := (hX []).mp hnil
  simp at hbad

/-- The empty language `0` is combinational. -/
theorem isCombinational_zero : IsCombinational (0 : _root_.Language α) := by
  refine ⟨∅, ?_⟩
  ext w; rw [mem_univ_mul_singletons_iff]; simp

/-- A language `L : Language α` is definite (`DEF`) if `L = A + ⊤ * B` for finite `A` and `B`. -/
@[expose]
def IsDefinite (L : _root_.Language α) : Prop :=
  ∃ A B : _root_.Language α,
    (A : Set (_root_.List α)).Finite ∧ (B : Set (_root_.List α)).Finite ∧ L = A + ⊤ * B

/-- Characterization of `PaperLib.Language.IsDefinite`. -/
theorem isDefinite_iff (L : _root_.Language α) :
    IsDefinite L ↔
      ∃ A B : _root_.Language α,
        (A : Set (_root_.List α)).Finite ∧ (B : Set (_root_.List α)).Finite ∧ L = A + ⊤ * B :=
  Iff.rfl

/-- Every finite language is definite. -/
theorem IsDefinite.of_finite {L : _root_.Language α} (hL : (L : Set (_root_.List α)).Finite) :
    IsDefinite L :=
  ⟨L, 0, hL, Set.finite_empty, by simp⟩

/-- A language `L : Language α` is suffix-closed if every suffix of a word in `L` lies in `L`. -/
@[expose]
def IsSuffixClosed (L : _root_.Language α) : Prop :=
  ∀ x y : _root_.List α, x ++ y ∈ L → y ∈ L

/-- Characterization of `PaperLib.Language.IsSuffixClosed`. -/
theorem isSuffixClosed_iff (L : _root_.Language α) :
    IsSuffixClosed L ↔ ∀ x y : _root_.List α, x ++ y ∈ L → y ∈ L := Iff.rfl

/-- Suffix-relation characterization of `PaperLib.Language.IsSuffixClosed`. -/
theorem isSuffixClosed_iff_isSuffix (L : _root_.Language α) :
    IsSuffixClosed L ↔ ∀ x y : _root_.List α, y <:+ x → x ∈ L → y ∈ L := by
  constructor
  · intro h x y ⟨t, ht⟩ hx
    exact h t y (ht ▸ hx)
  · intro h x y hxy
    exact h (x ++ y) y (_root_.List.suffix_append x y) hxy

/-- Every nonempty suffix-closed language contains the empty word `[]`. -/
theorem nil_mem_of_isSuffixClosed_of_nonempty {L : _root_.Language α}
    (hL : IsSuffixClosed L) (hne : (L : Set (_root_.List α)).Nonempty) : [] ∈ L := by
  obtain ⟨x, hx⟩ := hne
  change x ∈ L at hx
  exact hL x [] (by simpa using hx)

/-- The empty language `0` is suffix-closed. -/
theorem isSuffixClosed_zero : IsSuffixClosed (0 : _root_.Language α) :=
  fun _ _ h ↦ h

/-- The unit language `1 = {[]}` is suffix-closed. -/
theorem isSuffixClosed_one : IsSuffixClosed (1 : _root_.Language α) := by
  intro x y h
  rw [_root_.Language.mem_one, _root_.List.append_eq_nil_iff] at h
  exact (_root_.Language.mem_one y).mpr h.2

/-- The universal language `⊤` is suffix-closed. -/
theorem isSuffixClosed_top : IsSuffixClosed (⊤ : _root_.Language α) :=
  fun _ _ _ ↦ trivial

/-- Suffix-closed languages are closed under intersection. -/
theorem IsSuffixClosed.inter {L₁ L₂ : _root_.Language α} (h₁ : IsSuffixClosed L₁)
    (h₂ : IsSuffixClosed L₂) : IsSuffixClosed (L₁ ⊓ L₂) :=
  fun x y ⟨hx₁, hx₂⟩ ↦ ⟨h₁ x y hx₁, h₂ x y hx₂⟩

/-- Suffix-closed languages are closed under union. -/
theorem IsSuffixClosed.add {L₁ L₂ : _root_.Language α} (h₁ : IsSuffixClosed L₁)
    (h₂ : IsSuffixClosed L₂) : IsSuffixClosed (L₁ + L₂) :=
  fun x y h ↦ h.imp (h₁ x y) (h₂ x y)

/-- A language `L : Language α` is ordered (`ORD`) if it is accepted by a finite DFA whose
state space carries a linear order making every single-letter transition monotone. -/
def IsOrdered (L : _root_.Language α) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (_ : LinearOrder σ) (M : _root_.DFA α σ),
    M.accepts = L ∧ ∀ a : α, Monotone (fun s ↦ M.step s a)

private lemma isOrdered_helper.{w, w', u'} {α : Type u'} {L : _root_.Language α}
    (hL : ∃ (σ : Type w) (_ : Fintype σ) (_ : LinearOrder σ) (M : _root_.DFA α σ),
      M.accepts = L ∧ ∀ a : α, Monotone (fun s ↦ M.step s a)) :
    ∃ (σ' : Type w') (_ : Fintype σ') (_ : LinearOrder σ') (M' : _root_.DFA α σ'),
      M'.accepts = L ∧ ∀ a : α, Monotone (fun s ↦ M'.step s a) := by
  obtain ⟨σ, _, _, M, hacc, hm⟩ := hL
  obtain ⟨σ', ⟨f⟩⟩ := Small.equiv_small.{w', w} (α := σ)
  let _ : LinearOrder σ' := LinearOrder.lift' f.symm f.symm.injective
  refine ⟨σ', Fintype.ofEquiv σ f, inferInstance, M.reindex f,
    hacc ▸ _root_.DFA.accepts_reindex M f, fun a s₁ s₂ hs ↦ ?_⟩
  change f.symm ((M.reindex f).step s₁ a) ≤ f.symm ((M.reindex f).step s₂ a)
  simpa using hm a (show f.symm s₁ ≤ f.symm s₂ from hs)

/-- Universe-polymorphic characterization of `PaperLib.Language.IsOrdered`. -/
theorem isOrdered_iff {L : _root_.Language α} :
    IsOrdered L ↔
      ∃ (σ : Type v) (_ : Fintype σ) (_ : LinearOrder σ) (M : _root_.DFA α σ),
        M.accepts = L ∧ ∀ a : α, Monotone (fun s ↦ M.step s a) := by
  unfold IsOrdered
  exact ⟨isOrdered_helper.{0, v, u}, isOrdered_helper.{v, 0, u}⟩

/-- A language `L : Language α` is commutative if it is closed under word permutation. -/
@[expose]
def IsCommutative (L : _root_.Language α) : Prop :=
  ∀ x y : _root_.List α, x ∈ L → x ~ y → y ∈ L

/-- Characterization of `PaperLib.Language.IsCommutative`. -/
theorem isCommutative_iff (L : _root_.Language α) :
    IsCommutative L ↔ ∀ x y : _root_.List α, x ∈ L → x ~ y → y ∈ L := Iff.rfl

/-- Equivalence form of `PaperLib.Language.IsCommutative`. -/
theorem isCommutative_iff_forall_perm (L : _root_.Language α) :
    IsCommutative L ↔ ∀ x y : _root_.List α, x ~ y → (x ∈ L ↔ y ∈ L) :=
  ⟨fun h x y hp ↦ ⟨fun hx ↦ h x y hx hp, fun hy ↦ h y x hy hp.symm⟩,
   fun h x y hx hp ↦ (h x y hp).mp hx⟩

/-- The empty language `0` is commutative. -/
theorem isCommutative_zero : IsCommutative (0 : _root_.Language α) :=
  fun _ _ h _ ↦ h

/-- The universal language `⊤` is commutative. -/
theorem isCommutative_top : IsCommutative (⊤ : _root_.Language α) :=
  fun _ _ _ _ ↦ trivial

/-- Commutative languages are closed under complementation. -/
protected theorem IsCommutative.compl {L : _root_.Language α} (h : IsCommutative L) :
    IsCommutative Lᶜ :=
  fun x y hx hp hy ↦ hx (h y x hy hp.symm)

/-- A language `L : Language α` is circular if it is closed under cyclic shifts. -/
@[expose]
def IsCircular (L : _root_.Language α) : Prop :=
  ∀ u v : _root_.List α, u ++ v ∈ L → v ++ u ∈ L

/-- Characterization of `PaperLib.Language.IsCircular`. -/
theorem isCircular_iff (L : _root_.Language α) :
    IsCircular L ↔ ∀ u v : _root_.List α, u ++ v ∈ L → v ++ u ∈ L := Iff.rfl

/-- Symmetric characterization of `PaperLib.Language.IsCircular`. -/
theorem isCircular_iff_comm (L : _root_.Language α) :
    IsCircular L ↔ ∀ u v : _root_.List α, u ++ v ∈ L ↔ v ++ u ∈ L :=
  ⟨fun h u v ↦ ⟨h u v, h v u⟩, fun h u v ↦ (h u v).mp⟩

/-- The empty language `0` is circular. -/
theorem isCircular_zero : IsCircular (0 : _root_.Language α) :=
  fun _ _ h ↦ h

/-- The universal language `⊤` is circular. -/
theorem isCircular_top : IsCircular (⊤ : _root_.Language α) :=
  fun _ _ _ ↦ trivial

/-- Circular languages are closed under complementation. -/
protected theorem IsCircular.compl {L : _root_.Language α} (h : IsCircular L) : IsCircular Lᶜ :=
  fun u v huv hvu ↦ huv (h v u hvu)

/-- Every commutative language is circular. -/
theorem IsCommutative.isCircular {L : _root_.Language α} (h : IsCommutative L) : IsCircular L :=
  fun u v huv ↦ h (u ++ v) (v ++ u) huv _root_.List.perm_append_comm

/-- A language `L : Language α` is non-counting if there exists `k ≥ 1` such that
`x ++ y^k ++ z ∈ L ↔ x ++ y^(k+1) ++ z ∈ L` for all `x, y, z : List α`. -/
@[expose]
def IsNonCounting (L : _root_.Language α) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ x y z : _root_.List α,
    x ++ List.repeatWord y k ++ z ∈ L ↔ x ++ List.repeatWord y (k + 1) ++ z ∈ L

/-- Characterization of `PaperLib.Language.IsNonCounting`. -/
theorem isNonCounting_iff (L : _root_.Language α) :
    IsNonCounting L ↔
      ∃ k : ℕ, 1 ≤ k ∧ ∀ x y z : _root_.List α,
        x ++ List.repeatWord y k ++ z ∈ L ↔ x ++ List.repeatWord y (k + 1) ++ z ∈ L := Iff.rfl

/-- Non-counting stabilization above threshold `k`: if `x ++ y^k ++ z ∈ L ↔ x ++ y^(k+1) ++ z ∈ L`
for all `x, y, z`, then `x ++ y^m ++ z ∈ L ↔ x ++ y^(m+d) ++ z ∈ L` for all `m ≥ k` and `d : ℕ`.
-/
theorem IsNonCounting.iff_of_ge {L : _root_.Language α} {k : ℕ}
    (hnc : ∀ x y z : _root_.List α,
      x ++ List.repeatWord y k ++ z ∈ L ↔ x ++ List.repeatWord y (k + 1) ++ z ∈ L)
    {m : ℕ} (hm : k ≤ m) (d : ℕ) (x y z : _root_.List α) :
    x ++ List.repeatWord y m ++ z ∈ L ↔ x ++ List.repeatWord y (m + d) ++ z ∈ L := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := hnc x y (List.repeatWord y (r + d) ++ z)
    have h1 : x ++ List.repeatWord y k ++ (List.repeatWord y (r + d) ++ z) =
        x ++ List.repeatWord y (k + r + d) ++ z := by
      rw [_root_.List.append_assoc x (List.repeatWord y k),
        ← _root_.List.append_assoc (List.repeatWord y k), ← List.repeatWord_add,
        ← _root_.List.append_assoc x, ← Nat.add_assoc]
    have h2 : x ++ List.repeatWord y (k + 1) ++ (List.repeatWord y (r + d) ++ z) =
        x ++ List.repeatWord y (k + r + (d + 1)) ++ z := by
      rw [_root_.List.append_assoc x (List.repeatWord y (k + 1)),
        ← _root_.List.append_assoc (List.repeatWord y (k + 1)), ← List.repeatWord_add,
        ← _root_.List.append_assoc x, show k + 1 + (r + d) = k + r + (d + 1) from by omega]
    rw [h1, h2] at hstep
    exact ih.trans hstep

/-- Non-counting languages are closed under complementation. -/
protected theorem IsNonCounting.compl {L : _root_.Language α} (h : IsNonCounting L) :
    IsNonCounting Lᶜ := by
  obtain ⟨k, hk, hnc⟩ := h
  exact ⟨k, hk, fun x y z ↦ not_congr (hnc x y z)⟩

/-- A language `L : Language α` is power-separating if there exists `m ≥ 1` such that for every
word `x`, all powers `x^n` (`n ≥ m`) lie outside `L` or all lie inside `L`. -/
@[expose]
def IsPowerSeparating (L : _root_.Language α) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ x : _root_.List α,
    (∀ n : ℕ, m ≤ n → List.repeatWord x n ∉ L) ∨ (∀ n : ℕ, m ≤ n → List.repeatWord x n ∈ L)

/-- Characterization of `PaperLib.Language.IsPowerSeparating`. -/
theorem isPowerSeparating_iff (L : _root_.Language α) :
    IsPowerSeparating L ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∀ x : _root_.List α,
        (∀ n : ℕ, m ≤ n → List.repeatWord x n ∉ L) ∨
          (∀ n : ℕ, m ≤ n → List.repeatWord x n ∈ L) := Iff.rfl

/-- Power-separating languages are closed under complementation. -/
protected theorem IsPowerSeparating.compl {L : _root_.Language α} (h : IsPowerSeparating L) :
    IsPowerSeparating Lᶜ := by
  obtain ⟨m, hm, hps⟩ := h
  refine ⟨m, hm, fun x ↦ ?_⟩
  rcases hps x with hx | hx
  · right; intro n hn; exact hx n hn
  · left; intro n hn hmem; exact hmem (hx n hn)

/-- Every non-counting language is power-separating. -/
theorem IsNonCounting.isPowerSeparating {L : _root_.Language α} (h : IsNonCounting L) :
    IsPowerSeparating L := by
  obtain ⟨k, hk, hnc⟩ := h
  refine ⟨k, hk, fun x ↦ ?_⟩
  by_cases hmem : List.repeatWord x k ∈ L
  · right
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hiff := IsNonCounting.iff_of_ge hnc le_rfl d [] x []
    simpa using hiff.mp (by simpa using hmem)
  · left
    intro n hn hmem'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hiff := IsNonCounting.iff_of_ge hnc le_rfl d [] x []
    exact hmem (by simpa using hiff.mpr (by simpa using hmem'))

/-- A language `L : Language α` is union-free (`UF`) if it is matched by a union-free regular
expression. -/
@[expose]
def IsUnionFree (L : _root_.Language α) : Prop :=
  ∃ r : _root_.RegularExpression α, RegularExpression.IsUnionFree r ∧ r.matches' = L

/-- Characterization of `PaperLib.Language.IsUnionFree`. -/
theorem isUnionFree_iff (L : _root_.Language α) :
    IsUnionFree L ↔
      ∃ r : _root_.RegularExpression α, RegularExpression.IsUnionFree r ∧ r.matches' = L := Iff.rfl

/-- The empty language `0` is union-free. -/
theorem isUnionFree_zero : IsUnionFree (0 : _root_.Language α) :=
  ⟨0, .zero, rfl⟩

/-- The unit language `1 = {[]}` is union-free. -/
theorem isUnionFree_one : IsUnionFree (1 : _root_.Language α) :=
  ⟨1, .epsilon, rfl⟩

/-- Every single-letter language `{[a]}` is union-free. -/
theorem isUnionFree_char (a : α) : IsUnionFree ({[a]} : _root_.Language α) :=
  ⟨_root_.RegularExpression.char a, .char a, rfl⟩

/-- Union-free languages are closed under concatenation (`*`). -/
theorem IsUnionFree.mul {L₁ L₂ : _root_.Language α} (h₁ : IsUnionFree L₁) (h₂ : IsUnionFree L₂) :
    IsUnionFree (L₁ * L₂) := by
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  exact ⟨r₁ * r₂, .comp hr₁ hr₂, rfl⟩

/-- Union-free languages are closed under Kleene star (`∗`). -/
theorem IsUnionFree.kstar {L : _root_.Language α} (h : IsUnionFree L) : IsUnionFree (L∗) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r.star, .star hr, rfl⟩

end Language

end SubregularPredicates

end PaperLib
