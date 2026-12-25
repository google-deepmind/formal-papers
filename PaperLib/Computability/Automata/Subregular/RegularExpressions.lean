/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.RightLinearBounds
public import PaperLib.Computability.Automata.Subregular.Defs

import PaperLib.Computability.Automata.StateElimination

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

/-- Every union-free language is regular. -/
theorem IsUnionFree.isRegular {L : _root_.Language α} (h : IsUnionFree L) : L.IsRegular := by
  obtain ⟨r, _, rfl⟩ := h
  exact _root_.RegularExpression.matches'_isRegular r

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
    (_root_.Language.IsRegular.mul isRegular_top hBreg)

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

/-- Every regular language over a finite alphabet is a finite union (`List.sum`) of union-free
languages. -/
theorem exists_unionFree_list_of_isRegular [Finite α] {L : _root_.Language α}
    (hL : L.IsRegular) :
    ∃ Ls : _root_.List (_root_.Language α),
      (∀ S ∈ Ls, IsUnionFree S) ∧ L = Ls.sum := by
  obtain ⟨r, rfl⟩ := _root_.Language.isRegular_iff_exists_regularExpression.mp hL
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
