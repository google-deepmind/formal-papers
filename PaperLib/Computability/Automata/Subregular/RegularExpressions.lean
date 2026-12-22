/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.RightLinearBounds
public import PaperLib.Computability.Automata.Subregular.Defs

import Mathlib.Computability.NFA
import Mathlib.Data.Fintype.Option

/-!
# Regularity of Subregular Classes, Union-Free Decomposition, and Minimal-Word Uniqueness

Building on Mathlib's `DFA`, `NFA`, and `RegularExpression` API (regularity closure and
McNaughton–Yamada state elimination), this module establishes regularity of structural subregular
classes, finite union-free decompositions of arbitrary regular expressions and regular languages via
the Kleene algebra identity `(L₁ + L₂)∗ = (L₁∗ * L₂∗)∗`, and uniqueness of minimal-length words in
union-free languages (whence every finite union-free language has cardinality at most `1`), proved
unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Language.IsUnionFree.isRegular`, `IsMonoidal.isRegular`, `IsNilpotent.isRegular`,
  `IsCombinational.hasDFAStateBound_two`, `IsCombinational.isRegular`, `IsDefinite.isRegular`:
  regularity of structural subregular language classes.
* `PaperLib.RegularExpression.exists_unionFree_list`,
  `PaperLib.Language.exists_unionFree_list_of_isRegular`: every regular expression and every
  regular language over a finite alphabet decomposes into a finite sum of union-free languages.
* `PaperLib.Language.IsUnionFree.eq_of_min_length`,
  `PaperLib.Language.IsUnionFree.subsingleton_of_finite`: every union-free language has at most one
  word of minimal length, and every finite union-free language is a subsingleton.

## References

* J. A. Brzozowski, *Regular expressions from sequential circuits*, IEEE Trans. Electron. Comput.
  11 (1962), 324–335, doi:10.1109/TEC.1962.5219368.
* S. Cole Kleene, *Representation of events in nerve nets and finite automata*, Automata Studies,
  Princeton Univ. Press (1956), 3–41.

## Tags

union-free regular expressions, regular languages, Kleene star, subregular classes
-/

public section

open scoped Computability

universe u

namespace PaperLib

namespace Language

variable {α : Type u}

private theorem isRegular_top : (⊤ : _root_.Language α).IsRegular :=
  ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, by
    ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩

private theorem isRegular_zero : (0 : _root_.Language α).IsRegular :=
  ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩, by ext w; simp [_root_.DFA.mem_accepts]⟩

private theorem isRegular_one : (1 : _root_.Language α).IsRegular := by
  refine ⟨Bool, inferInstance, ⟨fun _ _ ↦ false, true, {true}⟩, ?_⟩
  ext w
  cases w with
  | nil => simp [_root_.DFA.mem_accepts]
  | cons a w =>
    have hfalse : ∀ u : _root_.List α,
        (_root_.DFA.mk (fun _ _ ↦ false) true {true}).evalFrom false u = false :=
      fun u ↦ by induction u with | nil => rfl | cons b u ih => simpa using ih
    simp [_root_.DFA.mem_accepts, _root_.DFA.eval, hfalse]

private theorem isRegular_singleton_char (a : α) : ({[a]} : _root_.Language α).IsRegular := by
  classical
  let M : _root_.DFA α (Fin 3) :=
    { step := fun s b ↦ if s = 0 ∧ b = a then 1 else 2
      start := 0
      accept := {1} }
  have htwo : ∀ u : _root_.List α, M.evalFrom 2 u = 2 := fun u ↦ by
    induction u with
    | nil => rfl
    | cons b u ih =>
      have hstep : M.step 2 b = 2 := by simp [M]
      simpa [_root_.DFA.evalFrom_cons, hstep] using ih
  have hone : ∀ u : _root_.List α, u ≠ [] → M.evalFrom 1 u = 2 := fun u hu ↦ by
    cases u with
    | nil => exact (hu rfl).elim
    | cons b u =>
      have hstep : M.step 1 b = 2 := by simp [M]
      simpa [_root_.DFA.evalFrom_cons, hstep] using htwo u
  have hmem : ∀ x : _root_.List α, x ∈ ({[a]} : _root_.Language α) ↔ x = [a] := fun _ ↦ Iff.rfl
  refine ⟨Fin 3, inferInstance, M, ?_⟩
  ext w
  rcases w with _ | ⟨b, _ | ⟨c, u⟩⟩
  · simp [_root_.DFA.mem_accepts, _root_.DFA.eval, hmem, M]
  · simp only [_root_.DFA.mem_accepts, _root_.DFA.eval, _root_.DFA.evalFrom_singleton, hmem,
      _root_.List.cons.injEq, and_true, M, Set.mem_singleton_iff]
    by_cases hba : b = a <;> simp [hba]
  · have hstep : M.step 0 b = 1 ∨ M.step 0 b = 2 := by
      by_cases hba : b = a <;> simp [M, hba]
    have hnot : M.eval (b :: c :: u) ≠ 1 := by
      rcases hstep with h1 | h2
      · rw [_root_.DFA.eval, _root_.DFA.evalFrom_cons, h1,
          hone (c :: u) (_root_.List.cons_ne_nil _ _)]
        decide
      · rw [_root_.DFA.eval, _root_.DFA.evalFrom_cons, h2, htwo (c :: u)]
        decide
    have hnot_acc : M.eval (b :: c :: u) ∉ M.accept := by simpa [M] using hnot
    simp [_root_.DFA.mem_accepts, hnot_acc, hmem]

private lemma evalFrom_empty_nfa {σ : Type*} {N : _root_.NFA α σ} (w : _root_.List α) :
    N.evalFrom ∅ w = ∅ := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa using ih

private noncomputable def mulNFA {σ₁ σ₂ : Type*} (M₁ : _root_.DFA α σ₁) (M₂ : _root_.DFA α σ₂) :
    _root_.NFA α (σ₁ ⊕ σ₂) where
  step s a :=
    match s with
    | Sum.inl s₁ =>
      {Sum.inl (M₁.step s₁ a)} ∪
        (@ite _ (M₁.step s₁ a ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
    | Sum.inr s₂ => {Sum.inr (M₂.step s₂ a)}
  start :=
    {Sum.inl M₁.start} ∪
      (@ite _ (M₁.start ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅)
  accept := {s | ∃ s₂ ∈ M₂.accept, s = Sum.inr s₂}

private lemma mulNFA_evalFrom_inr {σ₁ σ₂ : Type*} (M₁ : _root_.DFA α σ₁) (M₂ : _root_.DFA α σ₂)
    (q₂ : σ₂) (w : _root_.List α) :
    (mulNFA M₁ M₂).evalFrom {Sum.inr q₂} w = {Sum.inr (M₂.evalFrom q₂ w)} := by
  induction w generalizing q₂ with
  | nil => rfl
  | cons a w ih =>
    have hstep : (mulNFA M₁ M₂).stepSet {Sum.inr q₂} a = {Sum.inr (M₂.step q₂ a)} := by
      simp [_root_.NFA.stepSet, mulNFA]
    rw [_root_.NFA.evalFrom_cons, hstep, ih, _root_.DFA.evalFrom_cons]

private lemma mem_mulNFA_evalFrom_inl_inr {σ₁ σ₂ : Type*} (M₁ : _root_.DFA α σ₁)
    (M₂ : _root_.DFA α σ₂) (q₁ : σ₁) (s₂ : σ₂) (w : _root_.List α) :
    Sum.inr s₂ ∈ (mulNFA M₁ M₂).evalFrom {Sum.inl q₁} w ↔
      ∃ u v : _root_.List α, u ++ v = w ∧ u ≠ [] ∧ M₁.evalFrom q₁ u ∈ M₁.accept ∧
        s₂ = M₂.evalFrom M₂.start v := by
  classical
  induction w generalizing q₁ with
  | nil =>
    simp only [_root_.NFA.evalFrom_nil, Set.mem_singleton_iff, reduceCtorEq, false_iff,
      not_exists, not_and]
    intro u v huv hu _ _
    exact hu (_root_.List.append_eq_nil_iff.mp huv).1
  | cons a w ih =>
    have hstep : (mulNFA M₁ M₂).stepSet {Sum.inl q₁} a =
        {Sum.inl (M₁.step q₁ a)} ∪
          (@ite _ (M₁.step q₁ a ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅) := by
      rw [_root_.NFA.stepSet_singleton]; rfl
    rw [_root_.NFA.evalFrom_cons, hstep, _root_.NFA.evalFrom_union, Set.mem_union]
    constructor
    · intro hx
      rcases hx with hx1 | hx2
      · obtain ⟨u, v, huv, hu, hacc, hs₂⟩ := (ih (M₁.step q₁ a)).mp hx1
        exact ⟨a :: u, v, by simp [huv], _root_.List.cons_ne_nil _ _, hacc, hs₂⟩
      · by_cases hacc : M₁.step q₁ a ∈ M₁.accept
        · simp only [hacc, ↓reduceIte, mulNFA_evalFrom_inr, Set.mem_singleton_iff,
            Sum.inr.injEq] at hx2
          exact ⟨[a], w, rfl, _root_.List.cons_ne_nil _ _, hacc, hx2⟩
        · simp [hacc, evalFrom_empty_nfa] at hx2
    · rintro ⟨u, v, huv, hu, hacc, hs₂⟩
      cases u with
      | nil => exact (hu rfl).elim
      | cons b u' =>
        simp only [_root_.List.cons_append, _root_.List.cons.injEq] at huv
        rcases huv with ⟨rfl, hu'v⟩
        cases u' with
        | nil =>
          simp only [_root_.List.nil_append] at hu'v
          subst hu'v
          right
          simp only [_root_.DFA.evalFrom_singleton] at hacc
          simp [hacc, mulNFA_evalFrom_inr, hs₂]
        | cons c u'' =>
          left
          exact (ih (M₁.step q₁ b)).mpr
            ⟨c :: u'', v, hu'v, _root_.List.cons_ne_nil _ _, hacc, hs₂⟩

private theorem accepts_mulNFA {σ₁ σ₂ : Type*} (M₁ : _root_.DFA α σ₁) (M₂ : _root_.DFA α σ₂) :
    (mulNFA M₁ M₂).accepts = M₁.accepts * M₂.accepts := by
  classical
  ext w
  rw [_root_.NFA.mem_accepts, _root_.Language.mem_mul]
  have hstart : (mulNFA M₁ M₂).start =
      {Sum.inl M₁.start} ∪
        (@ite _ (M₁.start ∈ M₁.accept) (Classical.propDecidable _) {Sum.inr M₂.start} ∅) := rfl
  simp only [hstart, _root_.NFA.evalFrom_union]
  constructor
  · rintro ⟨s, ⟨s₂, hs₂, rfl⟩, hs⟩
    rcases hs with hs1 | hs2
    · obtain ⟨u, v, huv, -, hacc, hvs⟩ :=
        (mem_mulNFA_evalFrom_inl_inr M₁ M₂ M₁.start s₂ w).mp hs1
      refine ⟨u, hacc, v, ?_, huv⟩
      simpa [_root_.DFA.mem_accepts, _root_.DFA.eval, ← hvs] using hs₂
    · by_cases hacc : M₁.start ∈ M₁.accept
      · simp only [hacc, ↓reduceIte, mulNFA_evalFrom_inr, Set.mem_singleton_iff,
          Sum.inr.injEq] at hs2
        refine ⟨[], hacc, w, ?_, rfl⟩
        simpa [_root_.DFA.mem_accepts, _root_.DFA.eval, ← hs2] using hs₂
      · simp [hacc, evalFrom_empty_nfa] at hs2
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨Sum.inr (M₂.eval v), ⟨M₂.eval v, hv, rfl⟩, ?_⟩
    cases u with
    | nil =>
      right
      have hstart_acc : M₁.start ∈ M₁.accept := hu
      simp [hstart_acc, mulNFA_evalFrom_inr, _root_.DFA.eval]
    | cons a u' =>
      left
      exact (mem_mulNFA_evalFrom_inl_inr M₁ M₂ M₁.start (M₂.eval v) (a :: u' ++ v)).mpr
        ⟨a :: u', v, rfl, _root_.List.cons_ne_nil _ _, hu, rfl⟩

private noncomputable def kstarNFA {σ : Type*} (M : _root_.DFA α σ) : _root_.NFA α (Option σ) where
  step q a :=
    let s' := M.step (q.getD M.start) a
    {some s'} ∪ (@ite _ (s' ∈ M.accept) (Classical.propDecidable _) {none} ∅)
  start := {none}
  accept := {none}

private lemma kstarNFA_evalFrom_word {σ : Type*} (M : _root_.DFA α σ) (q : Option σ)
    (y : _root_.List α) (hy : y ≠ []) :
    some (M.evalFrom (q.getD M.start) y) ∈ (kstarNFA M).evalFrom {q} y ∧
      (M.evalFrom (q.getD M.start) y ∈ M.accept → none ∈ (kstarNFA M).evalFrom {q} y) := by
  classical
  induction y generalizing q with
  | nil => exact (hy rfl).elim
  | cons a y ih =>
    have hstep : (kstarNFA M).stepSet {q} a =
        {some (M.step (q.getD M.start) a)} ∪
          (@ite _ (M.step (q.getD M.start) a ∈ M.accept)
            (Classical.propDecidable _) {none} ∅) := by
      rw [_root_.NFA.stepSet_singleton]; rfl
    rw [_root_.NFA.evalFrom_cons, hstep, _root_.NFA.evalFrom_union]
    cases y with
    | nil =>
      simp only [_root_.NFA.evalFrom_nil, _root_.DFA.evalFrom_singleton, Set.mem_union]
      refine ⟨Or.inl (Set.mem_singleton _), fun hacc ↦ Or.inr ?_⟩
      simp [hacc]
    | cons b y' =>
      obtain ⟨hsome, hnone⟩ := ih (some (M.step (q.getD M.start) a)) (_root_.List.cons_ne_nil _ _)
      simp only [Option.getD_some] at hsome hnone
      refine ⟨Set.mem_union_left _ hsome, fun hacc ↦ Set.mem_union_left _ (hnone hacc)⟩

private lemma mem_kstarNFA_evalFrom_cases {σ : Type*} (M : _root_.DFA α σ) (q t : Option σ)
    (w : _root_.List α) (ht : t ∈ (kstarNFA M).evalFrom {q} w) :
    (w = [] ∧ t = q) ∨
    t = some (M.evalFrom (q.getD M.start) w) ∨
    (∃ u v : _root_.List α, u ++ v = w ∧ u ≠ [] ∧ M.evalFrom (q.getD M.start) u ∈ M.accept ∧
      t ∈ (kstarNFA M).evalFrom {none} v) := by
  classical
  induction w generalizing q with
  | nil =>
    rw [_root_.NFA.evalFrom_nil, Set.mem_singleton_iff] at ht
    exact Or.inl ⟨rfl, ht⟩
  | cons a w ih =>
    have hstep : (kstarNFA M).stepSet {q} a =
        {some (M.step (q.getD M.start) a)} ∪
          (@ite _ (M.step (q.getD M.start) a ∈ M.accept)
            (Classical.propDecidable _) {none} ∅) := by
      rw [_root_.NFA.stepSet_singleton]; rfl
    rw [_root_.NFA.evalFrom_cons, hstep, _root_.NFA.evalFrom_union, Set.mem_union] at ht
    rcases ht with ht1 | ht2
    · rcases ih (some (M.step (q.getD M.start) a)) ht1 with ⟨rfl, rfl⟩ | h2 | h3
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl (by simpa [_root_.DFA.evalFrom_cons] using h2))
      · obtain ⟨u, v, huv, hu, hacc, htv⟩ := h3
        exact Or.inr (Or.inr ⟨a :: u, v, by simp [huv], _root_.List.cons_ne_nil _ _, hacc, htv⟩)
    · by_cases hacc : M.step (q.getD M.start) a ∈ M.accept
      · simp only [hacc, ↓reduceIte] at ht2
        exact Or.inr (Or.inr ⟨[a], w, rfl, _root_.List.cons_ne_nil _ _, hacc, ht2⟩)
      · simp [hacc, evalFrom_empty_nfa] at ht2

private theorem accepts_kstarNFA {σ : Type*} (M : _root_.DFA α σ) :
    (kstarNFA M).accepts = M.accepts∗ := by
  ext w
  rw [_root_.NFA.mem_accepts]
  have hstart : (kstarNFA M).start = {none} := rfl
  have hacc : (kstarNFA M).accept = {none} := rfl
  simp only [hstart, hacc, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro hw
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst hlen
      rcases mem_kstarNFA_evalFrom_cases M none none w hw with
        ⟨rfl, -⟩ | hsome | ⟨u, v, rfl, hu, hacc_u, hv⟩
      · exact _root_.Language.nil_mem_kstar _
      · simp at hsome
      · have hv_lt : v.length < (u ++ v).length := by
          rw [_root_.List.length_append]
          have : 0 < u.length := _root_.List.length_pos_iff.mpr hu
          omega
        obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar.mp (ih v.length hv_lt v hv rfl)
        exact ⟨u :: S, rfl, _root_.List.forall_mem_cons.mpr ⟨hacc_u, hS⟩⟩
  · rw [_root_.Language.mem_kstar_iff_exists_nonempty]
    rintro ⟨S, rfl, hS⟩
    induction S with
    | nil => simp
    | cons y S ih =>
      have hy_mem : y ∈ M.accepts := (hS y _root_.List.mem_cons_self).1
      have hy_ne : y ≠ [] := (hS y _root_.List.mem_cons_self).2
      have hnone_y : none ∈ (kstarNFA M).evalFrom {none} y :=
        (kstarNFA_evalFrom_word M none y hy_ne).2 hy_mem
      have hnone_S : none ∈ (kstarNFA M).evalFrom {none} S.flatten :=
        ih fun z hz ↦ hS z (_root_.List.mem_cons_of_mem y hz)
      rw [_root_.List.flatten_cons, _root_.NFA.evalFrom_append, _root_.NFA.mem_evalFrom_iff_exists]
      exact ⟨none, hnone_y, hnone_S⟩

private theorem isRegular_mul {L₁ L₂ : _root_.Language α} (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) :
    (L₁ * L₂).IsRegular := by
  classical
  obtain ⟨σ₁, _, M₁, rfl⟩ := h₁
  obtain ⟨σ₂, _, M₂, rfl⟩ := h₂
  exact ⟨Set (σ₁ ⊕ σ₂), inferInstance, (mulNFA M₁ M₂).toDFA, by
    rw [_root_.NFA.toDFA_correct, accepts_mulNFA]⟩

private theorem isRegular_kstar {L : _root_.Language α} (h : L.IsRegular) : L∗.IsRegular := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := h
  exact ⟨Set (Option σ), inferInstance, (kstarNFA M).toDFA, by
    rw [_root_.NFA.toDFA_correct, accepts_kstarNFA]⟩

private theorem matches'_isRegular (P : _root_.RegularExpression α) : P.matches'.IsRegular := by
  induction P with
  | zero => exact isRegular_zero
  | epsilon => exact isRegular_one
  | char a => exact isRegular_singleton_char a
  | plus P Q ihP ihQ => exact ihP.add ihQ
  | comp P Q ihP ihQ => exact isRegular_mul ihP ihQ
  | star P ihP => exact isRegular_kstar ihP

/-- Every union-free language is regular. -/
theorem IsUnionFree.isRegular {L : _root_.Language α} (h : IsUnionFree L) : L.IsRegular := by
  obtain ⟨r, _, rfl⟩ := h
  exact matches'_isRegular r

/-- Every monoidal language is regular. -/
theorem IsMonoidal.isRegular {L : _root_.Language α} (h : IsMonoidal L) : L.IsRegular :=
  h.symm ▸ isRegular_top

/-- Every nilpotent language is regular. -/
theorem IsNilpotent.isRegular {L : _root_.Language α} (h : IsNilpotent L) : L.IsRegular := by
  rcases h with hfin | hfin
  · exact (HasRightLinearVarBound.of_finite hfin).isRegular
  · exact ((HasRightLinearVarBound.of_finite hfin).isRegular).of_compl

/-- Every combinational language is accepted by a 2-state DFA (`REG_2^Z`). -/
theorem IsCombinational.hasDFAStateBound_two {L : _root_.Language α} (h : IsCombinational L) :
    HasDFAStateBound 2 L := by
  classical
  rw [isCombinational_iff_exists_set] at h
  obtain ⟨X, hX⟩ := h
  let M : _root_.DFA α Bool :=
    { step := fun _ a ↦ decide (a ∈ X)
      start := false
      accept := {true} }
  refine hasDFAStateBound_iff.mpr ⟨Bool, inferInstance, M, Fintype.card_bool.le, ?_⟩
  ext w
  rw [_root_.DFA.mem_accepts, hX]
  induction w using _root_.List.reverseRecOn with
  | nil => simp [M, _root_.DFA.eval]
  | append_singleton u a _ =>
    simp only [_root_.DFA.eval_append_singleton, Set.mem_singleton_iff, M, decide_eq_true_eq]
    constructor
    · intro ha; exact ⟨u, a, ha, rfl⟩
    · rintro ⟨v, b, hb, heq⟩
      have hlast := congrArg _root_.List.getLast? heq
      simp only [_root_.List.getLast?_concat] at hlast
      have hab : a = b := Option.some.inj hlast
      exact hab ▸ hb

/-- Every combinational language is regular. -/
theorem IsCombinational.isRegular {L : _root_.Language α} (h : IsCombinational L) : L.IsRegular :=
  h.hasDFAStateBound_two.isRegular

/-- Every definite language is regular. -/
theorem IsDefinite.isRegular {L : _root_.Language α} (h : IsDefinite L) : L.IsRegular := by
  obtain ⟨A, B, hA, hB, rfl⟩ := h
  have hBreg : (B : _root_.Language α).IsRegular := (HasRightLinearVarBound.of_finite hB).isRegular
  exact (HasRightLinearVarBound.of_finite hA).isRegular.add
    (isRegular_mul isRegular_top hBreg)

end Language

namespace RegularExpression

variable {α : Type u}

private lemma mem_list_sum_iff {β : Type*} (Ls : _root_.List (_root_.Language β))
    (w : _root_.List β) :
    w ∈ Ls.sum ↔ ∃ L ∈ Ls, w ∈ L := by
  induction Ls with
  | nil => simp [_root_.Language.notMem_zero]
  | cons L Ls ih =>
    simp only [_root_.List.sum_cons, _root_.Language.mem_add, _root_.List.mem_cons, ih]
    exact ⟨by rintro (hw | ⟨L', hL', hw⟩); exacts [⟨L, Or.inl rfl, hw⟩, ⟨L', Or.inr hL', hw⟩],
           by rintro ⟨L', rfl | hL', hw⟩; exacts [Or.inl hw, Or.inr ⟨L', hL', hw⟩]⟩

private lemma kstar_add_eq (L₁ L₂ : _root_.Language α) : (L₁ + L₂)∗ = (L₁∗ * L₂∗)∗ := by
  apply le_antisymm
  · apply kstar_mono
    refine sup_le ?_ ?_
    · calc L₁ = L₁ * 1 := (mul_one L₁).symm
        _ ≤ L₁∗ * 1 := mul_le_mul' le_kstar le_rfl
        _ ≤ L₁∗ * L₂∗ := mul_le_mul' le_rfl one_le_kstar
    · calc L₂ = 1 * L₂ := (one_mul L₂).symm
        _ ≤ 1 * L₂∗ := mul_le_mul' le_rfl le_kstar
        _ ≤ L₁∗ * L₂∗ := mul_le_mul' one_le_kstar le_rfl
  · have h1 : L₁∗ ≤ (L₁ + L₂)∗ := kstar_mono le_sup_left
    have h2 : L₂∗ ≤ (L₁ + L₂)∗ := kstar_mono le_sup_right
    calc (L₁∗ * L₂∗)∗ ≤ ((L₁ + L₂)∗ * (L₁ + L₂)∗)∗ :=
          kstar_mono (mul_le_mul' h1 h2)
      _ = ((L₁ + L₂)∗)∗ := by rw [kstar_mul_kstar]
      _ = (L₁ + L₂)∗ := kstar_idem _

private def ufStarOfList : _root_.List (_root_.RegularExpression α) → _root_.RegularExpression α
  | [] => 1
  | r :: rs => (r.star * ufStarOfList rs).star

private lemma isUnionFree_ufStarOfList {rs : _root_.List (_root_.RegularExpression α)}
    (hrs : ∀ r ∈ rs, IsUnionFree r) : IsUnionFree (ufStarOfList rs) := by
  induction rs with
  | nil => exact .epsilon
  | cons r rs ih =>
    refine .star (.comp (.star (hrs r _root_.List.mem_cons_self)) ?_)
    exact ih fun q hq ↦ hrs q (_root_.List.mem_cons_of_mem _ hq)

private lemma matches'_ufStarOfList (rs : _root_.List (_root_.RegularExpression α)) :
    (ufStarOfList rs).matches' = ((rs.map _root_.RegularExpression.matches').sum)∗ := by
  induction rs with
  | nil =>
    simp only [ufStarOfList, _root_.RegularExpression.matches'_epsilon, _root_.List.map_nil,
      _root_.List.sum_nil]
    ext w
    rw [_root_.Language.mem_one, _root_.Language.mem_kstar]
    constructor
    · rintro rfl; exact ⟨[], rfl, fun _ h ↦ by simp at h⟩
    · rintro ⟨S, rfl, hS⟩
      induction S with
      | nil => rfl
      | cons y _ _ =>
        exact absurd (hS y _root_.List.mem_cons_self) (_root_.Language.notMem_zero y)
  | cons r rs ih =>
    simp only [ufStarOfList, _root_.RegularExpression.matches'_star,
      _root_.RegularExpression.matches'_mul, _root_.List.map_cons, _root_.List.sum_cons]
    rw [ih, ← kstar_add_eq]

private def toUnionFreeList :
    _root_.RegularExpression α → _root_.List (_root_.RegularExpression α)
  | 0 => [0]
  | 1 => [1]
  | _root_.RegularExpression.char a => [_root_.RegularExpression.char a]
  | P + Q => toUnionFreeList P ++ toUnionFreeList Q
  | P * Q => (toUnionFreeList P).flatMap fun p ↦ (toUnionFreeList Q).map fun q ↦ p * q
  | _root_.RegularExpression.star P => [ufStarOfList (toUnionFreeList P)]

private lemma isUnionFree_mem_toUnionFreeList (r : _root_.RegularExpression α) :
    ∀ u ∈ toUnionFreeList r, IsUnionFree u := by
  induction r with
  | zero =>
    intro u hu; simp only [toUnionFreeList, _root_.List.mem_singleton] at hu; subst hu; exact .zero
  | epsilon =>
    intro u hu; simp only [toUnionFreeList, _root_.List.mem_singleton] at hu
    subst hu; exact .epsilon
  | char a =>
    intro u hu; simp only [toUnionFreeList, _root_.List.mem_singleton] at hu
    subst hu; exact .char a
  | plus P Q ihP ihQ =>
    intro u hu
    rcases _root_.List.mem_append.mp (by simpa [toUnionFreeList] using hu) with hP | hQ
    · exact ihP u hP
    · exact ihQ u hQ
  | comp P Q ihP ihQ =>
    intro u hu
    simp only [toUnionFreeList, _root_.List.mem_flatMap, _root_.List.mem_map] at hu
    obtain ⟨p, hp, q, hq, rfl⟩ := hu
    exact .comp (ihP p hp) (ihQ q hq)
  | star P ihP =>
    intro u hu
    simp only [toUnionFreeList, _root_.List.mem_singleton] at hu
    subst hu
    exact isUnionFree_ufStarOfList ihP

private lemma matches'_toUnionFreeList (r : _root_.RegularExpression α) :
    ((toUnionFreeList r).map _root_.RegularExpression.matches').sum = r.matches' := by
  induction r with
  | zero => simp [toUnionFreeList]
  | epsilon => simp [toUnionFreeList]
  | char a => simp [toUnionFreeList]
  | plus P Q ihP ihQ =>
    simp only [toUnionFreeList, _root_.List.map_append, _root_.List.sum_append, ihP, ihQ]
    rfl
  | comp P Q ihP ihQ =>
    ext w
    simp only [toUnionFreeList, mem_list_sum_iff, _root_.List.mem_map, _root_.List.mem_flatMap]
    constructor
    · rintro ⟨L, ⟨u, ⟨p, hp, q, hq, rfl⟩, rfl⟩, hw⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Language.mem_mul.mp hw
      have ha' : a ∈ ((toUnionFreeList P).map _root_.RegularExpression.matches').sum :=
        (mem_list_sum_iff _ a).mpr ⟨p.matches', _root_.List.mem_map.mpr ⟨p, hp, rfl⟩, ha⟩
      have hb' : b ∈ ((toUnionFreeList Q).map _root_.RegularExpression.matches').sum :=
        (mem_list_sum_iff _ b).mpr ⟨q.matches', _root_.List.mem_map.mpr ⟨q, hq, rfl⟩, hb⟩
      exact _root_.Language.append_mem_mul (ihP ▸ ha') (ihQ ▸ hb')
    · intro hw
      obtain ⟨a, ha, b, hb, rfl⟩ := _root_.Language.mem_mul.mp hw
      have ha' : a ∈ ((toUnionFreeList P).map _root_.RegularExpression.matches').sum :=
        ihP.symm ▸ ha
      have hb' : b ∈ ((toUnionFreeList Q).map _root_.RegularExpression.matches').sum :=
        ihQ.symm ▸ hb
      obtain ⟨La, hLa, ha''⟩ := (mem_list_sum_iff _ a).mp ha'
      obtain ⟨p, hp, rfl⟩ := _root_.List.mem_map.mp hLa
      obtain ⟨Lb, hLb, hb''⟩ := (mem_list_sum_iff _ b).mp hb'
      obtain ⟨q, hq, rfl⟩ := _root_.List.mem_map.mp hLb
      exact ⟨(p * q).matches', ⟨p * q, ⟨p, hp, q, hq, rfl⟩, rfl⟩,
        _root_.Language.append_mem_mul ha'' hb''⟩
  | star P ihP =>
    simp [toUnionFreeList, matches'_ufStarOfList, ihP]

/-- Every regular expression `r` splits as a finite sum of union-free regular expressions. -/
theorem exists_unionFree_list (r : _root_.RegularExpression α) :
    ∃ rs : _root_.List (_root_.RegularExpression α),
      (∀ u ∈ rs, IsUnionFree u) ∧
      ((rs.map _root_.RegularExpression.matches').sum = r.matches') :=
  ⟨toUnionFreeList r, isUnionFree_mem_toUnionFreeList r, matches'_toUnionFreeList r⟩

/-- Uniqueness of minimal-length words in `r.matches'` for any union-free regular expression `r`.
-/
theorem IsUnionFree.eq_of_min_length {r : _root_.RegularExpression α} (hr : IsUnionFree r)
    {u v : _root_.List α} (hu : u ∈ r.matches') (hv : v ∈ r.matches')
    (hmin_u : ∀ w ∈ r.matches', u.length ≤ w.length)
    (hmin_v : ∀ w ∈ r.matches', v.length ≤ w.length) : u = v := by
  induction hr generalizing u v with
  | zero => exact False.elim hu
  | epsilon =>
    change u = [] at hu; change v = [] at hv; exact hu.trans hv.symm
  | char a =>
    change u = [a] at hu; change v = [a] at hv; exact hu.trans hv.symm
  | @comp P Q _ _ ihP ihQ =>
    simp only [_root_.RegularExpression.matches'_mul] at hu hv hmin_u hmin_v
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := _root_.Language.mem_mul.mp hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := _root_.Language.mem_mul.mp hv
    have hu₁_min : ∀ p ∈ P.matches', u₁.length ≤ p.length := fun p hp ↦ by
      have hle := hmin_u (p ++ u₂) (_root_.Language.append_mem_mul hp hu₂)
      simp only [_root_.List.length_append] at hle; omega
    have hv₁_min : ∀ p ∈ P.matches', v₁.length ≤ p.length := fun p hp ↦ by
      have hle := hmin_v (p ++ v₂) (_root_.Language.append_mem_mul hp hv₂)
      simp only [_root_.List.length_append] at hle; omega
    have hu₂_min : ∀ q ∈ Q.matches', u₂.length ≤ q.length := fun q hq ↦ by
      have hle := hmin_u (u₁ ++ q) (_root_.Language.append_mem_mul hu₁ hq)
      simp only [_root_.List.length_append] at hle; omega
    have hv₂_min : ∀ q ∈ Q.matches', v₂.length ≤ q.length := fun q hq ↦ by
      have hle := hmin_v (v₁ ++ q) (_root_.Language.append_mem_mul hv₁ hq)
      simp only [_root_.List.length_append] at hle; omega
    rw [ihP hu₁ hv₁ hu₁_min hv₁_min, ihQ hu₂ hv₂ hu₂_min hv₂_min]
  | @star P _ _ =>
    simp only [_root_.RegularExpression.matches'_star] at hmin_u hmin_v
    have hu0 : u.length ≤ 0 := hmin_u [] (_root_.Language.nil_mem_kstar _)
    have hv0 : v.length ≤ 0 := hmin_v [] (_root_.Language.nil_mem_kstar _)
    rw [_root_.List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu0),
      _root_.List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv0)]

end RegularExpression

namespace Language

variable {α : Type u}

private def interStates {σ : Type*} (step : σ → α → σ) : σ → _root_.List α → _root_.List σ
  | _, [] => []
  | _, [_] => []
  | i, a :: b :: rest => step i a :: interStates step (step i a) (b :: rest)

private lemma interStates_append_of_ne_nil {σ : Type*} (step : σ → α → σ) (i : σ)
    {u v : _root_.List α} (hu : u ≠ []) (hv : v ≠ []) :
    interStates step i (u ++ v) =
      interStates step i u ++ [_root_.List.foldl step i u] ++
        interStates step (_root_.List.foldl step i u) v := by
  induction u generalizing i with
  | nil => exact (hu rfl).elim
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => exact (hv rfl).elim
      | cons b v' => simp [interStates]
    | cons b u' =>
      have ih' := ih (step i a) (_root_.List.cons_ne_nil b u')
      change interStates step i (a :: b :: (u' ++ v)) = _
      rw [show interStates step i (a :: b :: (u' ++ v)) =
            step i a :: interStates step (step i a) ((b :: u') ++ v) from rfl, ih']
      simp [interStates, _root_.List.foldl_cons, _root_.List.cons_append, _root_.List.append_assoc]

private lemma interStates_split_of_mem {σ : Type*} {step : σ → α → σ} {q i : σ}
    {w : _root_.List α} (hq : q ∈ interStates step i w) :
    ∃ u v : _root_.List α, u ++ v = w ∧ u ≠ [] ∧ v ≠ [] ∧ _root_.List.foldl step i u = q ∧
      q ∉ interStates step i u ∧
      interStates step i w = interStates step i u ++ [q] ++ interStates step q v := by
  induction w generalizing i with
  | nil => simp [interStates] at hq
  | cons a w ih =>
    cases w with
    | nil => simp [interStates] at hq
    | cons b rest =>
      rw [show interStates step i (a :: b :: rest) =
            step i a :: interStates step (step i a) (b :: rest) from rfl,
        _root_.List.mem_cons] at hq
      rcases hq with rfl | hq'
      · exact ⟨[a], b :: rest, rfl, _root_.List.cons_ne_nil _ _, _root_.List.cons_ne_nil _ _, rfl,
          by simp [interStates], by simp [interStates]⟩
      · by_cases hstep : step i a = q
        · exact ⟨[a], b :: rest, rfl, _root_.List.cons_ne_nil _ _, _root_.List.cons_ne_nil _ _,
            hstep, by simp [interStates], by simp [interStates, hstep]⟩
        · obtain ⟨u', v, huv, hu', hv, hfold, hnotin, -⟩ := ih hq'
          have hfu : _root_.List.foldl step i (a :: u') = q := by simpa using hfold
          refine ⟨a :: u', v, by simp [huv], _root_.List.cons_ne_nil _ _, hv, hfu, ?_, ?_⟩
          · cases u' with
            | nil => exact (hu' rfl).elim
            | cons c u'' =>
              rw [show interStates step i (a :: c :: u'') =
                    step i a :: interStates step (step i a) (c :: u'') from rfl,
                _root_.List.mem_cons]
              rintro (h | h)
              · exact hstep h.symm
              · exact hnotin h
          · rw [← huv, ← _root_.List.cons_append,
              interStates_append_of_ne_nil step i (_root_.List.cons_ne_nil a u') hv, hfu]

private lemma mem_matches'_foldr_add {ι : Type*} (l : _root_.List ι)
    (f : ι → _root_.RegularExpression α) (w : _root_.List α) :
    w ∈ (l.foldr (fun x acc ↦ f x + acc) 0).matches' ↔ ∃ x ∈ l, w ∈ (f x).matches' := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [_root_.List.foldr_cons, _root_.RegularExpression.matches'_add,
      _root_.Language.mem_add, ih, _root_.List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hxw⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨x, Or.inr hx, hxw⟩
    · rintro ⟨x, rfl | hx, hxw⟩
      · exact Or.inl hxw
      · exact Or.inr ⟨x, hx, hxw⟩

private noncomputable def elimPath {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) :
    ℕ → Fin m → Fin m → _root_.RegularExpression α
  | 0, i, j =>
    ((Finset.univ : Finset α).toList.filter (fun a ↦ decide (step i a = j))).foldr
      (fun a acc ↦ _root_.RegularExpression.char a + acc) 0 + (if i = j then 1 else 0)
  | h + 1, i, j =>
    if hh : h < m then
      let q : Fin m := ⟨h, hh⟩
      elimPath step h i j +
        elimPath step h i q * (elimPath step h q q).star * elimPath step h q j
    else elimPath step h i j

private lemma mem_elimPath_zero_matches'_iff {m : ℕ} [Fintype α] (step : Fin m → α → Fin m)
    (i j : Fin m) (w : _root_.List α) :
    w ∈ (elimPath step 0 i j).matches' ↔
      _root_.List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < 0 := by
  rw [show elimPath step 0 i j =
        ((Finset.univ : Finset α).toList.filter (fun a ↦ decide (step i a = j))).foldr
          (fun a acc ↦ _root_.RegularExpression.char a + acc) 0 + (if i = j then 1 else 0) from rfl,
    _root_.RegularExpression.matches'_add, _root_.Language.mem_add, mem_matches'_foldr_add]
  simp only [_root_.List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
    decide_eq_true_eq, _root_.RegularExpression.matches'_char]
  have hmem (a : α) : w ∈ ({[a]} : _root_.Language α) ↔ w = [a] := Iff.rfl
  constructor
  · rintro (⟨a, ha, hw⟩ | hite)
    · rw [hmem] at hw; subst hw; exact ⟨ha, by simp [interStates]⟩
    · split_ifs at hite with hij
      · subst hij
        rw [_root_.RegularExpression.matches'_epsilon, _root_.Language.mem_one] at hite
        subst hite; exact ⟨rfl, by simp [interStates]⟩
      · simp at hite
  · rintro ⟨hfold, hinter⟩
    cases w with
    | nil =>
      right
      have hij : i = j := by simpa using hfold
      simp [hij]
    | cons a w =>
      cases w with
      | nil =>
        left
        exact ⟨a, by simpa using hfold, (hmem a).mpr rfl⟩
      | cons b rest =>
        exfalso
        have hlt := hinter (step i a) (by simp [interStates])
        omega

private lemma foldl_interStates_append_lt {m : ℕ} (step : Fin m → α → Fin m) {h : ℕ}
    {a b c : Fin m} {x y : _root_.List α} (hbx : _root_.List.foldl step a x = b)
    (hx : ∀ s ∈ interStates step a x, s.val < h + 1) (hcy : _root_.List.foldl step b y = c)
    (hy : ∀ s ∈ interStates step b y, s.val < h + 1) (hb : b.val < h + 1) :
    _root_.List.foldl step a (x ++ y) = c ∧
      ∀ s ∈ interStates step a (x ++ y), s.val < h + 1 := by
  refine ⟨by rw [_root_.List.foldl_append, hbx, hcy], fun s hs ↦ ?_⟩
  cases x with
  | nil =>
    have hab : a = b := by simpa using hbx
    subst hab; exact hy s hs
  | cons u us =>
    cases y with
    | nil =>
      rw [_root_.List.append_nil] at hs
      exact hx s hs
    | cons v vs =>
      rw [interStates_append_of_ne_nil step a
        (_root_.List.cons_ne_nil _ _) (_root_.List.cons_ne_nil _ _), hbx] at hs
      simp only [_root_.List.mem_append, _root_.List.mem_singleton] at hs
      rcases hs with (hsx | rfl) | hsy
      · exact hx s hsx
      · exact hb
      · exact hy s hsy

private lemma elimPath_kstar_sound {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (q : Fin m) (hq : q.val < h + 1)
    (ih : ∀ i j w, w ∈ (elimPath step h i j).matches' ↔
      _root_.List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h)
    {x : _root_.List α} (hx : x ∈ (elimPath step h q q).matches'∗) :
    _root_.List.foldl step q x = q ∧ ∀ s ∈ interStates step q x, s.val < h + 1 := by
  rw [_root_.Language.mem_kstar] at hx
  rcases hx with ⟨S, rfl, hS⟩
  induction S with
  | nil => exact ⟨rfl, by simp [interStates]⟩
  | cons y S ihS =>
    obtain ⟨hfy, hiy⟩ := (ih q q y).mp (hS y _root_.List.mem_cons_self)
    obtain ⟨hfS, hiS⟩ := ihS fun z hz ↦ hS z (_root_.List.mem_cons_of_mem y hz)
    exact foldl_interStates_append_lt step hfy (fun s hs ↦ Nat.lt_succ_of_lt (hiy s hs))
      hfS hiS hq

private lemma elimPath_complete_from_q {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (hh : h < m) (j : Fin m)
    (ih : ∀ i j w, w ∈ (elimPath step h i j).matches' ↔
      _root_.List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h)
    (r : _root_.List α) (hr_fold : _root_.List.foldl step ⟨h, hh⟩ r = j)
    (hr_inter : ∀ s ∈ interStates step ⟨h, hh⟩ r, s.val < h + 1) :
    r ∈ (elimPath step h ⟨h, hh⟩ ⟨h, hh⟩).matches'∗ * (elimPath step h ⟨h, hh⟩ j).matches' := by
  let q : Fin m := ⟨h, hh⟩
  induction hlen : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih_len =>
    subst hlen
    by_cases hq : q ∈ interStates step q r
    · obtain ⟨u, r', rfl, hu, hr', hfu, hnotin, hinter⟩ := interStates_split_of_mem hq
      have hu_lt : ∀ s ∈ interStates step q u, s.val < h := fun s hs ↦ by
        have hs1 : s.val < h + 1 := hr_inter s (by rw [hinter]; simp [hs])
        have hne : s ≠ q := fun heq ↦ hnotin (heq ▸ hs)
        have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
        omega
      have hu_mem : u ∈ (elimPath step h q q).matches' := (ih q q u).mpr ⟨hfu, hu_lt⟩
      have hr'_fold : _root_.List.foldl step q r' = j := by
        have hfold' : _root_.List.foldl step (_root_.List.foldl step q u) r' = j := by
          simpa [_root_.List.foldl_append] using hr_fold
        simpa [hfu] using hfold'
      have hr'_inter : ∀ s ∈ interStates step q r', s.val < h + 1 := fun s hs ↦
        hr_inter s (by rw [hinter]; simp [hs])
      have hlt_len : r'.length < (u ++ r').length := by
        rw [_root_.List.length_append]
        have : 0 < u.length := _root_.List.length_pos_iff.mpr hu
        omega
      obtain ⟨m', hm', v, hv, rfl⟩ := _root_.Language.mem_mul.mp (ih_len r'.length hlt_len r'
        hr'_fold hr'_inter rfl)
      obtain ⟨S, rfl, hS⟩ := _root_.Language.mem_kstar.mp hm'
      have hum : u ++ S.flatten ∈ (elimPath step h q q).matches'∗ :=
        ⟨u :: S, rfl, _root_.List.forall_mem_cons.mpr ⟨hu_mem, hS⟩⟩
      exact ⟨u ++ S.flatten, hum, v, hv, _root_.List.append_assoc u S.flatten v⟩
    · have hr_lt : ∀ s ∈ interStates step q r, s.val < h := fun s hs ↦ by
        have hs1 : s.val < h + 1 := hr_inter s hs
        have hne : s ≠ q := fun heq ↦ hq (heq ▸ hs)
        have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
        omega
      exact ⟨[], _root_.Language.nil_mem_kstar _, r, (ih q j r).mpr ⟨hr_fold, hr_lt⟩,
        _root_.List.nil_append r⟩

private theorem mem_elimPath_matches'_iff {m : ℕ} [Fintype α] (step : Fin m → α → Fin m) (h : ℕ)
    (i j : Fin m) (w : _root_.List α) :
    w ∈ (elimPath step h i j).matches' ↔
      _root_.List.foldl step i w = j ∧ ∀ s ∈ interStates step i w, s.val < h := by
  induction h generalizing i j w with
  | zero => exact mem_elimPath_zero_matches'_iff step i j w
  | succ h ih =>
    change w ∈ (if hh : h < m then
      elimPath step h i j +
        elimPath step h i ⟨h, hh⟩ * (elimPath step h ⟨h, hh⟩ ⟨h, hh⟩).star *
          elimPath step h ⟨h, hh⟩ j
      else elimPath step h i j).matches' ↔ _
    by_cases hh : h < m
    · rw [dite_eq_left hh]
      let q : Fin m := ⟨h, hh⟩
      have hq : q.val < h + 1 := Nat.lt_succ_self h
      rw [_root_.RegularExpression.matches'_add, _root_.Language.mem_add]
      constructor
      · rintro (hw | hw)
        · obtain ⟨hfold, hinter⟩ := (ih i j w).mp hw
          exact ⟨hfold, fun s hs ↦ Nat.lt_succ_of_lt (hinter s hs)⟩
        · simp only [_root_.RegularExpression.matches'_mul,
            _root_.RegularExpression.matches'_star, _root_.Language.mem_mul] at hw
          rcases hw with ⟨um, ⟨u, hu, m', hm', rfl⟩, v, hv, rfl⟩
          obtain ⟨hfu, hiu⟩ := (ih i q u).mp hu
          obtain ⟨hfm, him⟩ := elimPath_kstar_sound step h q hq ih hm'
          obtain ⟨hfv, hiv⟩ := (ih q j v).mp hv
          obtain ⟨hfum, hium⟩ := foldl_interStates_append_lt step hfu
            (fun s hs ↦ Nat.lt_succ_of_lt (hiu s hs)) hfm him hq
          exact foldl_interStates_append_lt step hfum hium hfv
            (fun s hs ↦ Nat.lt_succ_of_lt (hiv s hs)) hq
      · rintro ⟨hfold, hinter⟩
        by_cases hq_mem : q ∈ interStates step i w
        · right
          obtain ⟨u, r, rfl, -, -, hfu, hnotin, hinter_eq⟩ := interStates_split_of_mem hq_mem
          have hu_lt : ∀ s ∈ interStates step i u, s.val < h := fun s hs ↦ by
            have hs1 : s.val < h + 1 := hinter s (by rw [hinter_eq]; simp [hs])
            have hne : s ≠ q := fun heq ↦ hnotin (heq ▸ hs)
            have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
            omega
          have hu_mem : u ∈ (elimPath step h i q).matches' := (ih i q u).mpr ⟨hfu, hu_lt⟩
          have hr_fold : _root_.List.foldl step q r = j := by
            simpa [_root_.List.foldl_append, hfu] using hfold
          have hr_inter : ∀ s ∈ interStates step q r, s.val < h + 1 := fun s hs ↦
            hinter s (by rw [hinter_eq]; simp [hs])
          have hr_mem := elimPath_complete_from_q step h hh j ih r hr_fold hr_inter
          rw [_root_.RegularExpression.matches'_mul, _root_.RegularExpression.matches'_mul,
            _root_.RegularExpression.matches'_star, mul_assoc]
          exact _root_.Language.append_mem_mul hu_mem hr_mem
        · left
          refine (ih i j w).mpr ⟨hfold, fun s hs ↦ ?_⟩
          have hs1 : s.val < h + 1 := hinter s hs
          have hne : s ≠ q := fun heq ↦ hq_mem (heq ▸ hs)
          have hval : s.val ≠ h := fun hv ↦ hne (Fin.ext hv)
          omega
    · rw [dite_eq_right hh, ih]
      refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
      have hsm : s.val < m := s.isLt
      omega

private theorem exists_regularExpression_of_isRegular [Finite α] {L : _root_.Language α}
    (hL : L.IsRegular) : ∃ P : _root_.RegularExpression α, P.matches' = L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨σ, _, M, rfl⟩ := hL
  let m := Fintype.card σ
  let e := Fintype.equivFin σ
  let stepFin : Fin m → α → Fin m := fun q a ↦ e (M.step (e.symm q) a)
  let accFilter :=
    (_root_.List.finRange m).filter (fun q ↦ decide (e.symm q ∈ M.accept))
  refine ⟨accFilter.foldr (fun q acc ↦ elimPath stepFin m (e M.start) q + acc) 0, ?_⟩
  have hfold_eval : ∀ (s : σ) (w : _root_.List α),
      _root_.List.foldl stepFin (e s) w = e (M.evalFrom s w) := fun s w ↦ by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => simpa [stepFin, _root_.DFA.evalFrom_cons] using ih (M.step s a)
  ext w
  rw [mem_matches'_foldr_add]
  simp only [accFilter, _root_.List.mem_filter, _root_.List.mem_finRange, true_and,
    decide_eq_true_eq, mem_elimPath_matches'_iff, _root_.DFA.mem_accepts, _root_.DFA.eval]
  constructor
  · rintro ⟨q, hq, hEq, -⟩
    have heq' : e (M.evalFrom M.start w) = q := (hfold_eval M.start w).symm.trans hEq
    rw [← heq', Equiv.symm_apply_apply] at hq
    exact hq
  · intro hw
    refine ⟨e (M.evalFrom M.start w), ?_, hfold_eval M.start w, fun s _ ↦ s.isLt⟩
    rwa [Equiv.symm_apply_apply]

/-- Every regular language over a finite alphabet is a finite union (`List.sum`) of union-free
languages. -/
theorem exists_unionFree_list_of_isRegular [Finite α] {L : _root_.Language α}
    (hL : L.IsRegular) :
    ∃ Ls : _root_.List (_root_.Language α),
      (∀ S ∈ Ls, IsUnionFree S) ∧ L = Ls.sum := by
  obtain ⟨r, rfl⟩ := exists_regularExpression_of_isRegular hL
  obtain ⟨rs, hrs, hsum⟩ := RegularExpression.exists_unionFree_list r
  refine ⟨rs.map _root_.RegularExpression.matches', ?_, hsum.symm⟩
  intro S hS
  obtain ⟨u, hu, rfl⟩ := _root_.List.mem_map.mp hS
  exact ⟨u, hrs u hu, rfl⟩

/-- Any two words of minimal length in a union-free language are equal. -/
theorem IsUnionFree.eq_of_min_length {L : _root_.Language α} (hL : IsUnionFree L)
    {u v : _root_.List α} (hu : u ∈ L) (hv : v ∈ L)
    (hmin_u : ∀ w ∈ L, u.length ≤ w.length)
    (hmin_v : ∀ w ∈ L, v.length ≤ w.length) : u = v := by
  obtain ⟨r, hr, rfl⟩ := hL
  exact hr.eq_of_min_length hu hv hmin_u hmin_v

private lemma repeatWord_mem_kstar {L : _root_.Language α} {x : _root_.List α} (hx : x ∈ L)
    (k : ℕ) : List.repeatWord x k ∈ L∗ := by
  induction k with
  | zero => simpa using _root_.Language.nil_mem_kstar L
  | succ k ih =>
    rw [List.repeatWord_succ]
    obtain ⟨S, hS_eq, hS⟩ := _root_.Language.mem_kstar.mp ih
    exact _root_.Language.mem_kstar.mpr ⟨x :: S, by simp [hS_eq], fun y hy ↦ by
      rcases _root_.List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hS y hy'⟩

/-- Every finite union-free language is a subsingleton (contains at most one word). -/
theorem IsUnionFree.subsingleton_of_finite {L : _root_.Language α} (hL : IsUnionFree L)
    (hfin : (L : Set (_root_.List α)).Finite) : (L : Set (_root_.List α)).Subsingleton := by
  obtain ⟨r, hr, rfl⟩ := hL
  induction hr with
  | zero => exact Set.subsingleton_empty
  | epsilon => exact Set.subsingleton_singleton
  | char a => exact Set.subsingleton_singleton
  | @comp P Q _ _ ihP ihQ =>
    simp only [_root_.RegularExpression.matches'_mul] at hfin ⊢
    intro u hu v hv
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := _root_.Language.mem_mul.mp hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := _root_.Language.mem_mul.mp hv
    have hPfin : (P.matches' : Set (_root_.List α)).Finite := by
      have hinj : Function.Injective (fun p : _root_.List α ↦ p ++ u₂) :=
        fun _ _ h ↦ _root_.List.append_cancel_right h
      exact Set.Finite.of_finite_image (f := fun p : _root_.List α ↦ p ++ u₂)
        (hfin.subset (by rintro _ ⟨p, hp, rfl⟩; exact _root_.Language.append_mem_mul hp hu₂))
        hinj.injOn
    have hQfin : (Q.matches' : Set (_root_.List α)).Finite := by
      have hinj : Function.Injective (fun q : _root_.List α ↦ u₁ ++ q) :=
        fun _ _ h ↦ _root_.List.append_cancel_left h
      exact Set.Finite.of_finite_image (f := fun q : _root_.List α ↦ u₁ ++ q)
        (hfin.subset (by rintro _ ⟨q, hq, rfl⟩; exact _root_.Language.append_mem_mul hu₁ hq))
        hinj.injOn
    rw [ihP hPfin hu₁ hv₁, ihQ hQfin hu₂ hv₂]
  | @star P _ _ =>
    simp only [_root_.RegularExpression.matches'_star] at hfin ⊢
    have hno_ne : ∀ x ∈ P.matches', x = [] := by
      intro x hx
      by_contra hne
      have hxlen : 1 ≤ x.length := _root_.List.length_pos_iff.mpr hne
      have hinj : Function.Injective (fun k : ℕ ↦ List.repeatWord x k) := fun m n hmn ↦ by
        have hlen := congrArg _root_.List.length hmn
        simp only [List.length_repeatWord] at hlen
        exact Nat.eq_of_mul_eq_mul_right hxlen hlen
      have hsub : Set.range (fun k : ℕ ↦ List.repeatWord x k) ⊆
          (((P.matches')∗ : _root_.Language α) : Set (_root_.List α)) := by
        rintro _ ⟨k, rfl⟩
        exact repeatWord_mem_kstar hx k
      exact Set.infinite_range_of_injective hinj (hfin.subset hsub)
    intro u hu v hv
    obtain ⟨Su, rfl, hSu⟩ := _root_.Language.mem_kstar.mp hu
    obtain ⟨Sv, rfl, hSv⟩ := _root_.Language.mem_kstar.mp hv
    have hflat : ∀ S : _root_.List (_root_.List α), (∀ y ∈ S, y ∈ P.matches') → S.flatten = [] := by
      intro S hS; induction S with
      | nil => rfl
      | cons y S ih =>
        rw [_root_.List.flatten_cons, hno_ne y (hS y _root_.List.mem_cons_self),
          _root_.List.nil_append]
        exact ih fun z hz ↦ hS z (_root_.List.mem_cons_of_mem _ hz)
    rw [hflat Su hSu, hflat Sv hSv]

end Language

end PaperLib
