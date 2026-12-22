/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.Subregular.RegularExpressions

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Finite.List

/-!
# Structural and Resource Inclusions in the Subregular Hierarchy

This module proves inclusion theorems connecting structural subregular predicates (`IsMonoidal`,
`IsNilpotent`, `IsCombinational`, `IsDefinite`, `IsSuffixClosed`, `IsOrdered`, `IsCommutative`,
`IsNonCounting`, `IsPowerSeparating`, `IsUnionFree`) and descriptional resource bounds
(`HasRightLinearVarBound`, `HasRightLinearRuleBound`, `HasDFAStateBound`), under standard Lean
axioms.

## Main results

* `PaperLib.Language.IsMonoidal.isUnionFree`, `IsMonoidal.hasDFAStateBound_one`,
  `HasDFAStateBound.isNilpotent_of_le_one`, `HasDFAStateBound.isSuffixClosed_of_le_one`,
  `HasDFAStateBound.isCommutative_of_le_one`, `HasDFAStateBound.isUnionFree_of_le_one`:
  `MON ⊆ REG_1^Z ⊆ NIL ∩ SUF ∩ COMM ∩ UF`.
* `PaperLib.Language.IsUnionFree.of_singleton`,
  `PaperLib.Language.HasRightLinearRuleBound.isUnionFree_of_le_one`: `RL_1^P ⊆ UF`.
* `PaperLib.Language.IsNilpotent.isDefinite`,
  `PaperLib.Language.IsNilpotent.hasRightLinearVarBound_one`,
  `PaperLib.Language.IsCombinational.isDefinite`,
  `PaperLib.Language.IsCombinational.hasRightLinearVarBound_one`,
  `PaperLib.Language.IsDefinite.hasRightLinearVarBound_two`:
  `NIL ⊆ DEF ∩ RL_1^V`, `COMB ⊆ DEF ∩ RL_1^V`, and `DEF ⊆ RL_2^V`.
* `PaperLib.Language.IsDefinite.isOrdered`, `PaperLib.Language.IsOrdered.isRegular`,
  `PaperLib.Language.IsOrdered.isNonCounting`,
  `PaperLib.Language.IsSuffixClosed.isPowerSeparating_of_isRegular`:
  `DEF ⊆ ORD ⊆ NC`, `ORD ⊆ REG`, and `SUF ∩ REG ⊆ PS`.

## References

* M. Perles, M. O. Rabin, and E. Shamir, *The theory of definite automata*, IEEE Trans. Electron.
  Comput. 12 (1963), 233–243, doi:10.1109/PGEC.1963.263534.
* H. J. Shyr and G. Thierrin, *Ordered automata and associated languages*, Tamkang J. Math. 5
  (1974), 9–20; *Power-separating regular languages*, Math. Systems Theory 8 (1974), 90–95,
  doi:10.1007/BF01761710.
* M. Holzer and B. Truthe, *Subregular language families*, Developments in Language Theory (2015),
  LNCS 9168, Springer, doi:10.1007/978-3-319-21500-6.

## Tags

subregular hierarchy, definite languages, ordered languages, power-separating languages
-/

public section

open scoped Computability

namespace PaperLib

namespace Language

private def starList {α : Type*} : _root_.List α → _root_.RegularExpression α
  | [] => 1
  | a :: as => ((_root_.RegularExpression.char a).star * starList as).star

private lemma isUnionFree_starList {α : Type*} (l : _root_.List α) :
    RegularExpression.IsUnionFree (starList l) := by
  induction l with
  | nil => exact .epsilon
  | cons a as ih => exact .star (.comp (.star (.char a)) ih)

private lemma nil_mem_starList {α : Type*} (l : _root_.List α) :
    [] ∈ (starList l).matches' := by
  cases l with
  | nil => exact _root_.Language.nil_mem_one
  | cons _ _ => exact _root_.Language.nil_mem_kstar _

private lemma mem_starList_char {α : Type*} (l : _root_.List α) (a : α) (ha : a ∈ l) :
    [a] ∈ (starList l).matches' := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [starList, _root_.RegularExpression.matches'_star,
      _root_.RegularExpression.matches'_mul, _root_.RegularExpression.matches'_char]
    refine _root_.Language.mem_kstar.mpr ⟨[[a]], by simp, fun y hy ↦ ?_⟩
    simp only [_root_.List.mem_singleton] at hy
    subst hy
    rcases _root_.List.mem_cons.mp ha with rfl | ha'
    · rw [← _root_.List.append_nil [a]]
      refine _root_.Language.append_mem_mul ?_ (nil_mem_starList bs)
      exact _root_.Language.mem_kstar.mpr ⟨[[a]], by simp, fun z hz ↦ by
        simp only [_root_.List.mem_singleton] at hz; subst hz; rfl⟩
    · rw [← _root_.List.nil_append [a]]
      exact _root_.Language.append_mem_mul (_root_.Language.nil_mem_kstar _) (ih ha')

private lemma univ_isUnionFree_of_finite {α : Type*} [Finite α] :
    IsUnionFree (⊤ : _root_.Language α) := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  refine ⟨starList (Finset.univ : Finset α).toList, isUnionFree_starList _,
    _root_.Language.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩⟩
  induction w with
  | nil => exact nil_mem_starList _
  | cons a w ih =>
    have hcons : (Finset.univ : Finset α).toList ≠ [] := by
      intro hemp
      have : a ∈ ([] : _root_.List α) := hemp ▸ Finset.mem_toList.mpr (Finset.mem_univ a)
      simp at this
    obtain ⟨b, bs, hbs⟩ := _root_.List.exists_cons_of_ne_nil hcons
    have ha_mem : [a] ∈ (starList (Finset.univ : Finset α).toList).matches' :=
      mem_starList_char _ a (Finset.mem_toList.mpr (Finset.mem_univ a))
    have hw_mem := ih trivial
    rw [hbs] at ha_mem hw_mem ⊢
    simp only [starList, _root_.RegularExpression.matches'_star] at ha_mem hw_mem ⊢
    obtain ⟨Sa, hSa_eq, hSa⟩ := _root_.Language.mem_kstar.mp ha_mem
    obtain ⟨Sw, hSw_eq, hSw⟩ := _root_.Language.mem_kstar.mp hw_mem
    refine _root_.Language.mem_kstar.mpr ⟨Sa ++ Sw, by simp [← hSa_eq, ← hSw_eq], fun y hy ↦ ?_⟩
    rcases _root_.List.mem_append.mp hy with hy1 | hy2
    · exact hSa y hy1
    · exact hSw y hy2

/-- Over a finite alphabet `α`, every monoidal language is union-free. -/
theorem IsMonoidal.isUnionFree {α : Type*} [Finite α] {L : _root_.Language α}
    (h : IsMonoidal L) : IsUnionFree L :=
  h.symm ▸ univ_isUnionFree_of_finite

/-- Every monoidal language is accepted by a 1-state DFA (`REG_1^Z`). -/
theorem IsMonoidal.hasDFAStateBound_one {α : Type*} {L : _root_.Language α}
    (h : IsMonoidal L) : HasDFAStateBound 1 L := by
  rw [h]
  exact hasDFAStateBound_iff.mpr
    ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, Fintype.card_unit.le,
      by ext w; simp only [_root_.DFA.mem_accepts, Set.mem_univ]; trivial⟩

/-- Every language in `REG_1^Z` is nilpotent. -/
theorem HasDFAStateBound.isNilpotent_of_le_one {α : Type*} {L : _root_.Language α}
    (h : HasDFAStateBound 1 L) : IsNilpotent L := by
  rcases h.eq_zero_or_univ_of_le_one with rfl | rfl
  · exact isNilpotent_zero
  · exact isNilpotent_top

/-- Every language in `REG_1^Z` is suffix-closed. -/
theorem HasDFAStateBound.isSuffixClosed_of_le_one {α : Type*} {L : _root_.Language α}
    (h : HasDFAStateBound 1 L) : IsSuffixClosed L := by
  rcases h.eq_zero_or_univ_of_le_one with rfl | rfl
  · exact isSuffixClosed_zero
  · exact isSuffixClosed_top

/-- Every language in `REG_1^Z` is commutative. -/
theorem HasDFAStateBound.isCommutative_of_le_one {α : Type*} {L : _root_.Language α}
    (h : HasDFAStateBound 1 L) : IsCommutative L := by
  rcases h.eq_zero_or_univ_of_le_one with rfl | rfl
  · exact isCommutative_zero
  · exact isCommutative_top

/-- Over a finite alphabet `α`, every language in `REG_1^Z` is union-free. -/
theorem HasDFAStateBound.isUnionFree_of_le_one {α : Type*} [Finite α] {L : _root_.Language α}
    (h : HasDFAStateBound 1 L) : IsUnionFree L := by
  rcases h.eq_zero_or_univ_of_le_one with rfl | rfl
  · exact isUnionFree_zero
  · exact univ_isUnionFree_of_finite

private def regexOfWord {α : Type*} : _root_.List α → _root_.RegularExpression α
  | [] => 1
  | a :: w => _root_.RegularExpression.char a * regexOfWord w

private lemma isUnionFree_regexOfWord {α : Type*} (w : _root_.List α) :
    RegularExpression.IsUnionFree (regexOfWord w) := by
  induction w with
  | nil => exact .epsilon
  | cons a _ ih => exact .comp (.char a) ih

private lemma matches'_regexOfWord {α : Type*} (w : _root_.List α) :
    (regexOfWord w).matches' = {w} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [regexOfWord, _root_.RegularExpression.matches'_mul,
      _root_.RegularExpression.matches'_char, ih]
    ext x
    rw [_root_.Language.mem_mul]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      change u = [a] at hu; change v = w at hv; subst hu hv; rfl
    · intro hx; change x = a :: w at hx; subst hx
      exact ⟨[a], rfl, w, rfl, rfl⟩

/-- Every singleton language `{w}` is union-free. -/
theorem IsUnionFree.of_singleton {α : Type*} (w : _root_.List α) :
    IsUnionFree ({w} : _root_.Language α) :=
  ⟨regexOfWord w, isUnionFree_regexOfWord w, matches'_regexOfWord w⟩

/-- Every language in `RL_1^P` is union-free. -/
theorem HasRightLinearRuleBound.isUnionFree_of_le_one {α : Type*} {L : _root_.Language α}
    (h : HasRightLinearRuleBound 1 L) : IsUnionFree L := by
  rcases h.subsingleton_of_le_one.eq_empty_or_singleton with h0 | ⟨w, hw⟩
  · have : L = 0 := _root_.Language.ext fun x ↦
      ⟨fun hx ↦ by change x ∈ (L : Set (_root_.List α)) at hx; rw [h0] at hx; exact hx, False.elim⟩
    exact this ▸ isUnionFree_zero
  · have : L = {w} := _root_.Language.ext fun x ↦ hw ▸ Iff.rfl
    exact this ▸ IsUnionFree.of_singleton w

/-- Over a finite alphabet `α`, every nilpotent language is definite (`NIL ⊆ DEF`). -/
theorem IsNilpotent.isDefinite {α : Type*} [Finite α] {L : _root_.Language α}
    (h : IsNilpotent L) : IsDefinite L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rcases h with hL | hLc
  · exact IsDefinite.of_finite hL
  · let k : ℕ := hLc.toFinset.sup _root_.List.length + 1
    have hlt_k : ∀ w ∈ Lᶜ, w.length < k := fun w hw ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := _root_.List.length) (hLc.mem_toFinset.mpr hw))
    have hge_k : ∀ w : _root_.List α, k ≤ w.length → w ∈ L := fun w hw ↦ by
      by_contra hnot
      exact absurd (hlt_k w hnot) (Nat.not_lt.mpr hw)
    let A : _root_.Language α := { w : _root_.List α | w ∈ L ∧ w.length < k }
    let B : _root_.Language α := { w : _root_.List α | w.length = k }
    have hAfin : (A : Set (_root_.List α)).Finite :=
      (_root_.List.finite_length_lt α k).subset fun _ hw ↦ hw.2
    have hBfin : (B : Set (_root_.List α)).Finite := _root_.List.finite_length_eq α k
    refine ⟨A, B, hAfin, hBfin, ?_⟩
    ext w
    rw [_root_.Language.mem_add, _root_.Language.mem_mul]
    constructor
    · intro hw
      by_cases hwlen : w.length < k
      · exact Or.inl ⟨hw, hwlen⟩
      · right
        have hkw : k ≤ w.length := Nat.le_of_not_lt hwlen
        refine ⟨w.take (w.length - k), trivial, w.drop (w.length - k), ?_,
          _root_.List.take_append_drop _ _⟩
        change (w.drop (w.length - k)).length = k
        rw [_root_.List.length_drop]; omega
    · rintro (⟨hw, _⟩ | ⟨u, _, b, hb, rfl⟩)
      · exact hw
      · apply hge_k
        change b.length = k at hb
        rw [_root_.List.length_append, hb]; omega

/-- Over a finite alphabet `α`, every nilpotent language lies in `RL_1^V`. -/
theorem IsNilpotent.hasRightLinearVarBound_one {α : Type*} [Finite α] {L : _root_.Language α}
    (h : IsNilpotent L) : HasRightLinearVarBound 1 L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  rcases h with hL | hLc
  · exact HasRightLinearVarBound.of_finite hL
  · let k : ℕ := hLc.toFinset.sup _root_.List.length + 1
    have hlt_k : ∀ w ∈ Lᶜ, w.length < k := fun w hw ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := _root_.List.length) (hLc.mem_toFinset.mpr hw))
    have hge_k : ∀ w : _root_.List α, k ≤ w.length → w ∈ L := fun w hw ↦ by
      by_contra hnot
      exact absurd (hlt_k w hnot) (Nat.not_lt.mpr hw)
    let fNonterm : _root_.List α ↪ RightLinearRule α Unit :=
      ⟨fun p ↦ ⟨(), p, some ()⟩, fun _ _ h ↦ congrArg RightLinearRule.prefixWord h⟩
    let fTerm : _root_.List α ↪ RightLinearRule α Unit :=
      ⟨fun w ↦ ⟨(), w, none⟩, fun _ _ h ↦ congrArg RightLinearRule.prefixWord h⟩
    let nonterms := (_root_.List.finite_length_eq α k).toFinset.map fNonterm
    let hSubFin : Set.Finite { w : _root_.List α | w ∈ L ∧ w.length < 2 * k } :=
      (_root_.List.finite_length_lt α (2 * k)).subset fun _ hw ↦ hw.2
    let terms := hSubFin.toFinset.map fTerm
    let G : RightLinearGrammar α := ⟨Unit, inferInstance, (), nonterms ∪ terms⟩
    refine ⟨G, Fintype.card_unit.le, ?_⟩
    ext w
    rw [RightLinearGrammar.mem_language_iff]
    constructor
    · intro hg
      cases hg with
      | term hr =>
        rcases Finset.mem_union.mp hr with hr1 | hr2
        · obtain ⟨_, _, hbad⟩ := Finset.mem_map.mp hr1
          cases congrArg RightLinearRule.rhs hbad
        · obtain ⟨w', hw', hweq⟩ := Finset.mem_map.mp hr2
          have hmem : w' ∈ L ∧ w'.length < 2 * k := hSubFin.mem_toFinset.mp hw'
          have : w' = w := congrArg RightLinearRule.prefixWord hweq
          exact this ▸ hmem.1
      | @nonterm _ _ p u hr _ =>
        rcases Finset.mem_union.mp hr with hr1 | hr2
        · obtain ⟨p', hp', hpeq⟩ := Finset.mem_map.mp hr1
          have hplen : p'.length = k := (_root_.List.finite_length_eq α k).mem_toFinset.mp hp'
          have hpeq' : p' = p := congrArg RightLinearRule.prefixWord hpeq
          apply hge_k
          rw [_root_.List.length_append, ← hpeq', hplen]
          omega
        · obtain ⟨_, _, hbad⟩ := Finset.mem_map.mp hr2
          cases congrArg RightLinearRule.rhs hbad
    · intro hw
      induction hlen : w.length using Nat.strong_induction_on generalizing w with
      | ind n ih =>
        by_cases hlt : w.length < 2 * k
        · refine RightLinearGrammar.Generates.term (Finset.mem_union_right _ ?_)
          exact Finset.mem_map.mpr ⟨w, hSubFin.mem_toFinset.mpr ⟨hw, hlt⟩, rfl⟩
        · have h2k : 2 * k ≤ w.length := Nat.le_of_not_lt hlt
          let p := w.take k
          let u := w.drop k
          have hpu : p ++ u = w := _root_.List.take_append_drop k w
          have hplen : p.length = k := _root_.List.length_take_of_le (by omega)
          have hulen : u.length = w.length - k := _root_.List.length_drop
          have hu_ge : k ≤ u.length := by omega
          have hu_lt : u.length < n := by omega
          have hu_gen : G.Generates () u := ih u.length hu_lt u (hge_k u hu_ge) rfl
          have hp_rule : (⟨(), p, some ()⟩ : RightLinearRule α Unit) ∈ G.rules := by
            refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨p, ?_, rfl⟩)
            exact (_root_.List.finite_length_eq α k).mem_toFinset.mpr hplen
          rw [← hpu]
          exact RightLinearGrammar.Generates.nonterm hp_rule hu_gen

/-- Over a finite alphabet `α`, every combinational language is definite (`COMB ⊆ DEF`). -/
theorem IsCombinational.isDefinite {α : Type*} [Finite α] {L : _root_.Language α}
    (h : IsCombinational L) : IsDefinite L := by
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨X, rfl⟩ := h
  have hB : ({ w : _root_.List α | ∃ a ∈ X, w = [a] } : Set (_root_.List α)).Finite :=
    (_root_.List.finite_length_eq α 1).subset fun w ⟨a, _, hw⟩ ↦ by simp [hw]
  exact ⟨0, show _root_.Language α from { w | ∃ a ∈ X, w = [a] }, Set.finite_empty, hB, by simp⟩

/-- Over a finite alphabet `α`, every combinational language lies in `RL_1^V`. -/
theorem IsCombinational.hasRightLinearVarBound_one {α : Type*} [Finite α]
    {L : _root_.Language α} (h : IsCombinational L) : HasRightLinearVarBound 1 L := by
  have _ : Fintype α := Fintype.ofFinite α
  obtain ⟨X, rfl⟩ := h
  have hB : ({ w : _root_.List α | ∃ a ∈ X, w = [a] } : Set (_root_.List α)).Finite :=
    (_root_.List.finite_length_eq α 1).subset fun w ⟨a, _, hw⟩ ↦ by simp [hw]
  exact HasRightLinearVarBound.of_univ_mul_finite hB

/-- Over a finite alphabet `α`, every definite language lies in `RL_2^V`. -/
theorem IsDefinite.hasRightLinearVarBound_two {α : Type*} [Finite α]
    {L : _root_.Language α} (h : IsDefinite L) : HasRightLinearVarBound 2 L := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  exact HasRightLinearVarBound.of_finite_union_univ_mul_finite hA hB

private lemma take_le_take_lex {α : Type*} [LinearOrder α] (k : ℕ) {l₁ l₂ : _root_.List α}
    (h : l₁ ≤ l₂) : l₁.take k ≤ l₂.take k := by
  induction k generalizing l₁ l₂ with
  | zero => simp
  | succ k ih =>
    rcases l₁ with _ | ⟨a, l₁⟩ <;> rcases l₂ with _ | ⟨b, l₂⟩
    · exact le_rfl
    · simp only [_root_.List.take_nil, _root_.List.take_succ_cons]
      exact le_of_lt _root_.List.Lex.nil
    · rcases lt_or_eq_of_le h with hlt | heq
      · cases hlt
      · cases heq
    · rw [_root_.List.take_succ_cons, _root_.List.take_succ_cons]
      rw [le_iff_lt_or_eq] at h
      rcases h with hlt | heq
      · replace hlt : _root_.List.Lex (· < ·) (a :: l₁) (b :: l₂) := hlt
        cases hlt with
        | rel hab => exact le_of_lt (_root_.List.Lex.rel hab)
        | cons hrest => exact _root_.List.cons_le_cons a (ih (le_of_lt hrest))
      · cases heq; exact le_rfl

private lemma reverse_prefix_iff_isSuffix {α : Type*} (u v : _root_.List α) :
    u.reverse <+: v.reverse ↔ u <:+ v := by
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t.reverse, ?_⟩ <;>
    simpa [_root_.List.reverse_append] using congrArg _root_.List.reverse ht

private lemma prefix_take_iff_of_length_le {α : Type*} {p l : _root_.List α} {k : ℕ}
    (hp : p.length ≤ k) : p <+: l.take k ↔ p <+: l := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t ++ l.drop k, ?_⟩
    rw [← _root_.List.append_assoc, ht, _root_.List.take_append_drop]
  · rintro ⟨t, ht⟩
    have htake := congrArg (_root_.List.take k) ht
    rw [_root_.List.take_append, _root_.List.take_of_length_le hp] at htake
    exact ⟨t.take (k - p.length), htake⟩

/-- Over a finite alphabet `α`, every definite language is ordered (`DEF ⊆ ORD`). -/
theorem IsDefinite.isOrdered {α : Type*} [Finite α] {L : _root_.Language α}
    (h : IsDefinite L) : IsOrdered L := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Equiv.injective _)
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  let k : ℕ :=
    max (hA.toFinset.sup _root_.List.length) (hB.toFinset.sup _root_.List.length) + 1
  have hAlt : ∀ a ∈ A, a.length < k := fun a ha ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := _root_.List.length) (hA.mem_toFinset.mpr ha)).trans
      (le_max_left _ _))
  have hBlt : ∀ b ∈ B, b.length < k := fun b hb ↦
    Nat.lt_succ_of_le ((Finset.le_sup (f := _root_.List.length) (hB.mem_toFinset.mpr hb)).trans
      (le_max_right _ _))
  let σ := { r : _root_.List α // r.length ≤ k }
  have hσfin : Finite σ := (_root_.List.finite_length_le α k).to_subtype
  have hσft : Fintype σ := Fintype.ofFinite σ
  let M : _root_.DFA α σ :=
    { step := fun r a ↦ ⟨(a :: r.val).take k, by simp [_root_.List.length_take]⟩
      start := ⟨[], Nat.zero_le k⟩
      accept :=
        { r : σ | (r.val.length < k ∧ r.val.reverse ∈ A) ∨ (∃ b ∈ B, b <:+ r.val.reverse) } }
  refine isOrdered_iff.mpr ⟨σ, hσft, inferInstance, M, ?_, fun a _ _ hr ↦ ?_⟩
  · ext w
    have heval : M.eval w = ⟨w.reverse.take k, by simp [_root_.List.length_take]⟩ := by
      induction w using _root_.List.reverseRecOn with
      | nil => rfl
      | append_singleton w a ih =>
        rw [_root_.DFA.eval_append_singleton, ih]
        apply Subtype.ext
        change (a :: w.reverse.take k).take k = (w ++ [a]).reverse.take k
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hk', _root_.List.reverse_append, _root_.List.reverse_singleton,
          _root_.List.singleton_append, _root_.List.take_succ_cons, _root_.List.take_succ_cons,
          _root_.List.take_take, min_eq_left (Nat.le_succ k')]
    rw [_root_.DFA.mem_accepts, heval, _root_.Language.mem_add, _root_.Language.mem_mul]
    simp only [M, Set.mem_ofPred_eq]
    by_cases hw : w.length < k
    · have htake : w.reverse.take k = w.reverse :=
        _root_.List.take_of_length_le (by simpa [_root_.List.length_reverse] using hw.le)
      simp only [htake, _root_.List.length_reverse, hw, true_and, _root_.List.reverse_reverse]
      constructor
      · rintro (hmem | ⟨b, hb, u, rfl⟩)
        · exact Or.inl hmem
        · exact Or.inr ⟨u, trivial, b, hb, rfl⟩
      · rintro (hmem | ⟨u, _, b, hb, heq⟩)
        · exact Or.inl hmem
        · exact Or.inr ⟨b, hb, ⟨u, heq⟩⟩
    · have hkw : k ≤ w.length := Nat.le_of_not_lt hw
      have hlen_take : (w.reverse.take k).length = k :=
        _root_.List.length_take_of_le (by simpa [_root_.List.length_reverse] using hkw)
      simp only [hlen_take, lt_self_iff_false, false_and, false_or]
      constructor
      · rintro ⟨b, hb, hsub⟩
        have hpref : b.reverse <+: w.reverse.take k := by
          rw [← reverse_prefix_iff_isSuffix, _root_.List.reverse_reverse] at hsub
          exact hsub
        have hpref' : b.reverse <+: w.reverse :=
          (prefix_take_iff_of_length_le (by simpa using (hBlt b hb).le)).mp hpref
        obtain ⟨u, hu⟩ := (reverse_prefix_iff_isSuffix b w).mp hpref'
        exact Or.inr ⟨u, trivial, b, hb, hu⟩
      · rintro (hwA | ⟨u, _, b, hb, rfl⟩)
        · exact absurd (hAlt w hwA) hw
        · refine ⟨b, hb, ?_⟩
          rw [← reverse_prefix_iff_isSuffix, _root_.List.reverse_reverse,
            prefix_take_iff_of_length_le (by simpa using (hBlt b hb).le),
            reverse_prefix_iff_isSuffix]
          exact _root_.List.suffix_append u b
  · exact take_le_take_lex k (_root_.List.cons_le_cons a hr)

private lemma monotone_iterate_card_eq_succ {σ : Type*} [Fintype σ] [LinearOrder σ]
    (f : σ → σ) (hf : Monotone f) (s : σ) :
    f^[Fintype.card σ] s = f^[Fintype.card σ + 1] s := by
  let m := Fintype.card σ
  obtain ⟨i, j, hne, hij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (m + 1) ↦ f^[i.val] s) (by simp [m])
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm hij.symm
      (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm)
  have hstep : ∀ k : ℕ, (s ≤ f s → f^[k] s ≤ f^[k + 1] s) ∧ (f s ≤ s → f^[k + 1] s ≤ f^[k] s) := by
    intro k
    induction k with
    | zero => exact ⟨id, id⟩
    | succ k ih =>
      exact ⟨fun hs ↦ by simpa only [Function.iterate_succ_apply'] using hf (ih.1 hs),
        fun hs ↦ by simpa only [Function.iterate_succ_apply'] using hf (ih.2 hs)⟩
  have htrans : ∀ a b : ℕ, a ≤ b →
      (s ≤ f s → f^[a] s ≤ f^[b] s) ∧ (f s ≤ s → f^[b] s ≤ f^[a] s) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ihd =>
      have hab' : a ≤ a + d := Nat.le_add_right a d
      exact ⟨fun hs ↦ ((ihd hab').1 hs).trans ((hstep (a + d)).1 hs),
        fun hs ↦ ((hstep (a + d)).2 hs).trans ((ihd hab').2 hs)⟩
  have h1 : f^[i.val] s = f^[i.val + 1] s := by
    rcases le_total s (f s) with hs | hs
    · exact le_antisymm ((hstep i.val).1 hs) (hij ▸ (htrans (i.val + 1) j.val hlt).1 hs)
    · exact le_antisymm (hij ▸ (htrans (i.val + 1) j.val hlt).2 hs) ((hstep i.val).2 hs)
  have him : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le him
  have hd' : Fintype.card σ = i.val + d := hd
  rw [hd']
  clear hd hd' him
  induction d with
  | zero => exact h1
  | succ d ihd =>
    rw [show i.val + (d + 1) = (i.val + d) + 1 from by omega]
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihd]

/-- Every ordered language is regular (`ORD ⊆ REG`). -/
theorem IsOrdered.isRegular {α : Type*} {L : _root_.Language α} (h : IsOrdered L) :
    L.IsRegular := by
  obtain ⟨σ, _, _, M, rfl, _⟩ := isOrdered_iff.{_, 0}.mp h
  exact ⟨σ, inferInstance, M, rfl⟩

/-- Every ordered language is non-counting (`ORD ⊆ NC`). -/
theorem IsOrdered.isNonCounting {α : Type*} {L : _root_.Language α} (h : IsOrdered L) :
    IsNonCounting L := by
  obtain ⟨σ, _, _, M, rfl, hm⟩ := isOrdered_iff.{_, 0}.mp h
  have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  refine ⟨Fintype.card σ, hpos, fun x y z ↦ ?_⟩
  simp only [_root_.DFA.mem_accepts, _root_.DFA.eval, _root_.DFA.evalFrom_of_append,
    DFA.evalFrom_repeatWord]
  rw [monotone_iterate_card_eq_succ _
    (DFA.evalFrom_monotone M ((DFA.isMonotone_iff M).mpr hm) y) (M.evalFrom M.start x)]

/-- Every regular suffix-closed language is power-separating (`SUF ∩ REG ⊆ PS`). -/
theorem IsSuffixClosed.isPowerSeparating_of_isRegular {α : Type*} {L : _root_.Language α}
    (hreg : L.IsRegular) (hsuf : IsSuffixClosed L) : IsPowerSeparating L := by
  obtain ⟨σ, _, M, rfl⟩ := hreg
  have hpos : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨M.start⟩
  refine ⟨Fintype.card σ, hpos, fun x ↦ ?_⟩
  by_cases hmem : List.repeatWord x (Fintype.card σ) ∈ M.accepts
  · right
    obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card σ + 1) ↦ M.eval (List.repeatWord x i.val)) (by simp)
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hne.symm hij.symm
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_iff.mpr hne).symm)
    have hsi : List.repeatWord x i.val <:+ List.repeatWord x (Fintype.card σ) :=
      List.isSuffix_repeatWord_of_le x (Nat.le_of_lt_succ i.isLt)
    let d := j.val - i.val
    have hd_pos : 1 ≤ d := by omega
    have hj_eq : i.val + d = j.val := by omega
    have hstep : ∀ q : ℕ,
        M.eval (List.repeatWord x (i.val + q * d)) = M.eval (List.repeatWord x i.val) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, List.repeatWord_add]
        dsimp only [_root_.DFA.eval]
        rw [_root_.DFA.evalFrom_of_append]
        change M.evalFrom (M.eval (List.repeatWord x (i.val + q * d))) (List.repeatWord x d) =
          M.eval (List.repeatWord x i.val)
        rw [ih]
        dsimp only [_root_.DFA.eval]
        rw [← _root_.DFA.evalFrom_of_append, ← List.repeatWord_add, hj_eq]
        exact hij.symm
    have hi_mem : List.repeatWord x i.val ∈ M.accepts :=
      (isSuffixClosed_iff_isSuffix _).mp hsuf _ _ hsi hmem
    intro n hn
    have hle_mul : n ≤ i.val + n * d :=
      (Nat.le_mul_of_pos_right n hd_pos).trans (Nat.le_add_left _ _)
    have hsuf_n : List.repeatWord x n <:+ List.repeatWord x (i.val + n * d) :=
      List.isSuffix_repeatWord_of_le x hle_mul
    have hmul_mem : List.repeatWord x (i.val + n * d) ∈ M.accepts := by
      rwa [_root_.DFA.mem_accepts, hstep n, ← _root_.DFA.mem_accepts]
    exact (isSuffixClosed_iff_isSuffix _).mp hsuf _ _ hsuf_n hmul_mem
  · left
    intro n hn hmem_n
    exact hmem ((isSuffixClosed_iff_isSuffix _).mp hsuf _ _
      (List.isSuffix_repeatWord_of_le x hn) hmem_n)

end Language

end PaperLib
