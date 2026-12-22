/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.TemperleyLieb.Basic
public import PaperLib.Algebra.TemperleyLieb.CellModule
public import PaperLib.Algebra.TemperleyLieb.JonesWenzlExpansion
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.TemperleyLieb.Tower

/-!
# Catalan Dimension Bound and Boundary Corner Idempotents of Temperley–Lieb Algebras

This module establishes the Catalan ballot count for standard reduced monomials, the dimension
upper bound `Module.finrank K (TemperleyLieb K δ n) ≤ catalan n`, two-sided ideal generation by
the last generator `e δ (Fin.last m)`, and surjective algebra homomorphisms from
`TemperleyLieb R δ m` onto the boundary corner algebras `pLast * TemperleyLieb R δ (m + 2) * pLast`
and `pZero * TemperleyLieb R δ (m + 2) * pZero`.

## Main declarations

* `TemperleyLiebRep.BoundedIntervalList`, `TemperleyLiebRep.card_boundedIntervalList`,
  `TemperleyLiebRep.reducedMonomialEquivBounded`, `TemperleyLiebRep.card_reducedMonomial`,
  `TemperleyLiebRep.finrank_temperleyLieb_le_catalan`: Catalan ballot counting of standard reduced
  monomials and the upper bound `Module.finrank K (TemperleyLieb K δ n) ≤ catalan n`.
* `TemperleyLiebRep.pLast`, `TemperleyLiebRep.pZero`, `TemperleyLiebRep.isIdempotentElem_pLast`,
  `TemperleyLiebRep.isIdempotentElem_pZero`, `TemperleyLiebRep.e_mem_twoSidedIdeal_e_last`,
  `TemperleyLiebRep.sub_aug_mem_twoSidedIdeal_e_last`,
  `TemperleyLiebRep.sub_jonesWenzl_mem_twoSidedIdeal_e_last`, `TemperleyLiebRep.strandInclTwo`,
  `TemperleyLiebRep.cornerHomLast`, `TemperleyLiebRep.cornerHomLast_surjective`,
  `TemperleyLiebRep.cornerHomZero`, `TemperleyLiebRep.cornerHomZero_surjective`: boundary
  idempotents, two-sided ideal generation by the last generator, and surjective corner algebra
  homomorphisms.

## References

* Jarmo Hietarinta, Paul Martin, Eric C. Rowell, *Solutions to the constant Yang-Baxter
  equation: additive charge conservation in three dimensions*, arXiv:2310.03816 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace TemperleyLiebRep

open Equiv Finset Matrix Module TauCeti TauCeti.TemperleyLieb

universe u

/-! ### 1. Catalan ballot counting of reduced monomials and dimension upper bound -/

section CatalanBound

private instance instIsTransNatGt : IsTrans ℕ (· > ·) := ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₂ h₁⟩

/-- Strictly decreasing lists of intervals `(r_j, s_j)` satisfying `1 ≤ r_j ≤ s_j`, `r_1 ≤ a`,
and `s_1 ≤ b`. -/
abbrev BoundedIntervalList (a b : ℕ) : Type :=
  {L : List (ℕ × ℕ) //
    (∀ p ∈ L, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ≤ a ∧ p.2 ≤ b) ∧
    List.IsChain (· > ·) (L.map Prod.fst) ∧
    List.IsChain (· > ·) (L.map Prod.snd)}

/-- Extensionality for `BoundedIntervalList a b`. -/
@[ext]
theorem BoundedIntervalList.ext {a b : ℕ} {L₁ L₂ : BoundedIntervalList a b} (h : L₁.val = L₂.val) :
    L₁ = L₂ :=
  Subtype.ext h

/-- Unique `BoundedIntervalList 0 b` instance scoped to `TemperleyLiebRep`. -/
scoped instance instUniqueBoundedIntervalListZero (b : ℕ) : Unique (BoundedIntervalList 0 b) where
  default := ⟨[], by simp, .nil, .nil⟩
  uniq := fun ⟨L, hL, _, _⟩ ↦ BoundedIntervalList.ext <| by
    cases L with
    | nil => rfl
    | cons p ps =>
      have hp := hL p List.mem_cons_self
      omega

private theorem pairwise_fst_of_bounded {a b : ℕ} (L : BoundedIntervalList a b) :
    L.val.Pairwise fun p q ↦ q.1 < p.1 :=
  List.pairwise_map.mp (List.isChain_iff_pairwise.mp L.property.2.1)

private theorem pairwise_snd_of_bounded {a b : ℕ} (L : BoundedIntervalList a b) :
    L.val.Pairwise fun p q ↦ q.2 < p.2 :=
  List.pairwise_map.mp (List.isChain_iff_pairwise.mp L.property.2.2)

/-- Diagonal Catalan triangle branching `BoundedIntervalList (a + 1) (a + 1) ≃
BoundedIntervalList a (a + 1) ⊕ BoundedIntervalList a a`. -/
def boundedIntervalListSelfEquiv (a : ℕ) :
    BoundedIntervalList (a + 1) (a + 1) ≃
      BoundedIntervalList a (a + 1) ⊕ BoundedIntervalList a a where
  toFun L :=
    if h : ∀ p ∈ L.val, p.1 ≤ a then
      Sum.inl ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1, h p hp,
          (L.property.1 p hp).2.2.2⟩,
        L.property.2.1, L.property.2.2⟩
    else
      Sum.inr ⟨L.val.tail, fun p hp ↦ by
        cases hL : L.val with
        | nil => simp [hL] at hp
        | cons q qs =>
          rw [hL, List.tail_cons] at hp
          have hmem : p ∈ L.val := by simp [hL, hp]
          have hpf := pairwise_fst_of_bounded L; have hps := pairwise_snd_of_bounded L
          rw [hL, List.pairwise_cons] at hpf hps
          obtain ⟨_, _, hqa, hqb⟩ := L.property.1 q (by simp [hL])
          obtain ⟨hp1, hp12, _, _⟩ := L.property.1 p hmem
          have h1 := hpf.1 p hp; have h2 := hps.1 p hp
          exact ⟨hp1, hp12, by omega, by omega⟩,
        by
          cases hL : L.val with
          | nil => simp
          | cons q qs =>
            have h := L.property.2.1; rw [hL, List.map_cons, List.isChain_cons] at h; exact h.2,
        by
          cases hL : L.val with
          | nil => simp
          | cons q qs =>
            have h := L.property.2.2; rw [hL, List.map_cons, List.isChain_cons] at h; exact h.2⟩
  invFun
    | Sum.inl L =>
      ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1,
        (by have := (L.property.1 p hp).2.2.1; omega),
        (L.property.1 p hp).2.2.2⟩, L.property.2.1, L.property.2.2⟩
    | Sum.inr L =>
      ⟨(a + 1, a + 1) :: L.val, fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ by subst h; exact ⟨by omega, le_rfl, le_rfl, le_rfl⟩)
          (fun hp' ↦ ⟨(L.property.1 p hp').1, (L.property.1 p hp').2.1,
            (by have := (L.property.1 p hp').2.2.1; omega),
            (by have := (L.property.1 p hp').2.2.2; omega)⟩),
        List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
          List.pairwise_cons.mpr ⟨fun p hp ↦ by have := (L.property.1 p hp).2.2.1; omega,
            pairwise_fst_of_bounded L⟩,
        List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
          List.pairwise_cons.mpr ⟨fun p hp ↦ by have := (L.property.1 p hp).2.2.2; omega,
            pairwise_snd_of_bounded L⟩⟩
  left_inv := fun ⟨L, hL, hcf, hcs⟩ ↦ by
    dsimp only; split_ifs with h
    · rfl
    · apply BoundedIntervalList.ext
      cases L with
      | nil => exact False.elim (h (by simp))
      | cons q qs =>
        obtain ⟨_, hq12, hqa, hqb⟩ := hL q List.mem_cons_self
        have hpf := List.pairwise_map.mp (List.isChain_iff_pairwise.mp hcf)
        rw [List.pairwise_cons] at hpf
        have hq1 : q.1 = a + 1 := by
          by_contra hne; apply h; intro p hp; rw [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · omega
          · have := hpf.1 p hp'; omega
        have hq2 : q.2 = a + 1 := by omega
        exact congrArg (· :: qs) (Prod.ext hq1.symm hq2.symm)
  right_inv x := by
    cases x with
    | inl L =>
      have h : ∀ p ∈ L.val, p.1 ≤ a := fun p hp ↦ (L.property.1 p hp).2.2.1
      dsimp only; rw [dite_eq_left h]
    | inr L =>
      have h : ¬ ∀ p ∈ (a + 1, a + 1) :: L.val, p.1 ≤ a := fun h' ↦ by
        have := h' (a + 1, a + 1) List.mem_cons_self; omega
      dsimp only; rw [dite_eq_right h]; rfl

private def succRightToFun {a b : ℕ} (L : BoundedIntervalList (a + 1) (b + 1)) :
    BoundedIntervalList a (b + 1) ⊕ BoundedIntervalList (a + 1) b :=
  if h1 : ∀ p ∈ L.val, p.1 ≤ a then
    Sum.inl ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1, h1 p hp,
        (L.property.1 p hp).2.2.2⟩,
      L.property.2.1, L.property.2.2⟩
  else if h2 : ∀ p ∈ L.val, p.2 ≤ b then
    Sum.inr ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1,
        (L.property.1 p hp).2.2.1, h2 p hp⟩,
      L.property.2.1, L.property.2.2⟩
  else
    Sum.inr ⟨L.val.tail, fun p hp ↦ by
      cases hL : L.val with
      | nil => simp [hL] at hp
      | cons q qs =>
        rw [hL, List.tail_cons] at hp
        have hmem : p ∈ L.val := by simp [hL, hp]
        have hpf := pairwise_fst_of_bounded L; have hps := pairwise_snd_of_bounded L
        rw [hL, List.pairwise_cons] at hpf hps
        obtain ⟨_, _, hqa, hqb⟩ := L.property.1 q (by simp [hL])
        obtain ⟨hp1, hp12, _, _⟩ := L.property.1 p hmem
        have h1' := hpf.1 p hp; have h2' := hps.1 p hp
        exact ⟨hp1, hp12, by omega, by omega⟩,
      by
        cases hL : L.val with
        | nil => simp
        | cons q qs =>
          have h := L.property.2.1; rw [hL, List.map_cons, List.isChain_cons] at h; exact h.2,
      by
        cases hL : L.val with
        | nil => simp
        | cons q qs =>
          have h := L.property.2.2; rw [hL, List.map_cons, List.isChain_cons] at h; exact h.2⟩

private def succRightInvFun {a b : ℕ} (hab : a ≤ b) :
    BoundedIntervalList a (b + 1) ⊕ BoundedIntervalList (a + 1) b →
      BoundedIntervalList (a + 1) (b + 1)
  | Sum.inl L =>
    ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1,
      (by have := (L.property.1 p hp).2.2.1; omega),
      (L.property.1 p hp).2.2.2⟩, L.property.2.1, L.property.2.2⟩
  | Sum.inr L =>
    if h : ∀ p ∈ L.val, p.1 ≤ a then
      ⟨(a + 1, b + 1) :: L.val, fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun heq ↦ by subst heq; exact ⟨by omega, by omega, le_rfl, le_rfl⟩)
          (fun hp' ↦ ⟨(L.property.1 p hp').1, (L.property.1 p hp').2.1,
            by have := (L.property.1 p hp').2.2.1; omega,
            by have := (L.property.1 p hp').2.2.2; omega⟩),
        List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
          List.pairwise_cons.mpr ⟨fun p hp ↦ by have := h p hp; omega,
            pairwise_fst_of_bounded L⟩,
        List.isChain_iff_pairwise.mpr <| List.pairwise_map.mpr <|
          List.pairwise_cons.mpr ⟨fun p hp ↦ by have := (L.property.1 p hp).2.2.2; omega,
            pairwise_snd_of_bounded L⟩⟩
    else
      ⟨L.val, fun p hp ↦ ⟨(L.property.1 p hp).1, (L.property.1 p hp).2.1, (L.property.1 p hp).2.2.1,
        by have := (L.property.1 p hp).2.2.2; omega⟩, L.property.2.1, L.property.2.2⟩

private theorem succRightInvFun_inr_val {a b : ℕ} (hab : a ≤ b)
    (L : BoundedIntervalList (a + 1) b) :
    (succRightInvFun hab (Sum.inr L)).val =
      if ∀ p ∈ L.val, p.1 ≤ a then (a + 1, b + 1) :: L.val else L.val := by
  by_cases h : ∀ p ∈ L.val, p.1 ≤ a
  · dsimp only [succRightInvFun]; rw [dite_eq_left h, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
  · dsimp only [succRightInvFun]; rw [dite_eq_right h, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]

/-- Off-diagonal Catalan triangle branching `BoundedIntervalList (a + 1) (b + 1) ≃
BoundedIntervalList a (b + 1) ⊕ BoundedIntervalList (a + 1) b` for `a ≤ b`. -/
def boundedIntervalListSuccRightEquiv {a b : ℕ} (hab : a ≤ b) :
    BoundedIntervalList (a + 1) (b + 1) ≃
      BoundedIntervalList a (b + 1) ⊕ BoundedIntervalList (a + 1) b where
  toFun := succRightToFun
  invFun := succRightInvFun hab
  left_inv L := by
    apply BoundedIntervalList.ext
    rcases L with ⟨L, hL, hcf, hcs⟩
    dsimp only [succRightToFun]; split_ifs with h1 h2
    · rfl
    · rw [succRightInvFun_inr_val, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]
    · cases L with
      | nil => exact False.elim (h1 (by simp))
      | cons q qs =>
        obtain ⟨_, _, hqa, hqb⟩ := hL q List.mem_cons_self
        have hpf := List.pairwise_map.mp (List.isChain_iff_pairwise.mp hcf)
        have hps := List.pairwise_map.mp (List.isChain_iff_pairwise.mp hcs)
        rw [List.pairwise_cons] at hpf hps
        have hq1 : q.1 = a + 1 := by
          by_contra hne; apply h1; intro p hp; rw [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · omega
          · have := hpf.1 p hp'; omega
        have hq2 : q.2 = b + 1 := by
          by_contra hne; apply h2; intro p hp; rw [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · omega
          · have := hps.1 p hp'; omega
        have hqs : ∀ p ∈ qs, p.1 ≤ a := fun p hp ↦ by have := hpf.1 p hp; omega
        simp only [List.tail_cons]
        rw [succRightInvFun_inr_val, ite_eq_left_iff.mpr (fun h' ↦ absurd hqs h')]
        exact congrArg (· :: qs) (Prod.ext hq1.symm hq2.symm : (a + 1, b + 1) = q)
  right_inv x := by
    cases x with
    | inl L =>
      dsimp only [succRightInvFun, succRightToFun]; split_ifs with h1 h2
      · rfl
      · exact False.elim (h1 fun p hp ↦ (L.property.1 p hp).2.2.1)
      · exact False.elim (h1 fun p hp ↦ (L.property.1 p hp).2.2.1)
    | inr L =>
      by_cases h : ∀ p ∈ L.val, p.1 ≤ a
      · have hval : (succRightInvFun hab (Sum.inr L)).val = (a + 1, b + 1) :: L.val := by
          rw [succRightInvFun_inr_val, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
        dsimp only [succRightToFun]; split_ifs with h1 h2
        · exfalso; have := h1 (a + 1, b + 1) (by simp [hval]); omega
        · exfalso; have := h2 (a + 1, b + 1) (by simp [hval]); omega
        · congr 1; apply BoundedIntervalList.ext; simp [hval]
      · have hval : (succRightInvFun hab (Sum.inr L)).val = L.val := by
          rw [succRightInvFun_inr_val, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
        have h2 : ∀ p ∈ L.val, p.2 ≤ b := fun p hp ↦ (L.property.1 p hp).2.2.2
        dsimp only [succRightToFun]; split_ifs with h1 h2'
        · exact False.elim (h (by simpa [hval] using h1))
        · congr 1; apply BoundedIntervalList.ext; exact hval
        · exact False.elim (h2' (by simpa [hval] using h2))

/-- Finiteness of `BoundedIntervalList a b` for `a ≤ b`. -/
theorem finite_boundedIntervalList : ∀ {a b : ℕ}, a ≤ b → Finite (BoundedIntervalList a b)
  | 0, b, _ => by
    let _ := instUniqueBoundedIntervalListZero b
    exact Finite.of_subsingleton
  | a + 1, 0, hab => absurd hab (by omega)
  | a + 1, b + 1, hab => by
    by_cases heq : a = b
    · subst heq
      have _ := finite_boundedIntervalList (a := a) (b := a + 1) (by omega)
      have _ := finite_boundedIntervalList (a := a) (b := a) le_rfl
      exact Finite.of_equiv _ (boundedIntervalListSelfEquiv a).symm
    · have _ := finite_boundedIntervalList (a := a) (b := b + 1) (by omega)
      have _ := finite_boundedIntervalList (a := a + 1) (b := b) (by omega)
      exact Finite.of_equiv _ (boundedIntervalListSuccRightEquiv (by omega)).symm
termination_by a b => a + b

/-- Exact ballot count of `BoundedIntervalList a b` for `a ≤ b`:
`|BoundedIntervalList a b| = halfCount (a + b + 1) (b + 1 - a)`. -/
theorem card_boundedIntervalList :
    ∀ {a b : ℕ} (hab : a ≤ b),
      @Fintype.card (BoundedIntervalList a b)
          (@Fintype.ofFinite _ (finite_boundedIntervalList hab)) =
        halfCount (a + b + 1) (b + 1 - a)
  | 0, b, _ => by
    let _ := instUniqueBoundedIntervalListZero b
    rw [@Fintype.card_unique _ _ (@Fintype.ofFinite _ (finite_boundedIntervalList (Nat.zero_le b))),
      show 0 + b + 1 = b + 1 by omega, show b + 1 - 0 = b + 1 by omega, halfCount_self]
  | a + 1, 0, hab => absurd hab (by omega)
  | a + 1, b + 1, hab => by
    by_cases heq : a = b
    · subst heq
      let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a) (b := a + 1) (by omega))
      let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a) (b := a) le_rfl)
      let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a + 1) (b := a + 1) le_rfl)
      rw [Fintype.card_congr (boundedIntervalListSelfEquiv a), Fintype.card_sum,
        card_boundedIntervalList (by omega), card_boundedIntervalList le_rfl,
        show a + (a + 1) + 1 = 2 * a + 2 by omega, show a + 1 + 1 - a = 2 by omega,
        show a + a + 1 = 2 * a + 1 by omega, show a + 1 - a = 1 by omega,
        show a + 1 + (a + 1) + 1 = (2 * a + 2) + 1 by omega, show a + 1 + 1 - (a + 1) = 1 by omega,
        ← halfCount_succ_zero (2 * a + 1), halfCount_succ_succ (2 * a + 2) 0, add_comm]
    · let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a) (b := b + 1) (by omega))
      let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a + 1) (b := b) (by omega))
      let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := a + 1) (b := b + 1) hab)
      rw [Fintype.card_congr (boundedIntervalListSuccRightEquiv (by omega)), Fintype.card_sum,
        card_boundedIntervalList (by omega), card_boundedIntervalList (by omega)]
      set d := b - a
      have hd1 : b + 1 + 1 - a = d + 2 := by omega
      have hd2 : b + 1 - (a + 1) = d := by omega
      have hd3 : b + 1 + 1 - (a + 1) = d + 1 := by omega
      rw [hd1, hd2, hd3, show a + (b + 1) + 1 = a + b + 2 by omega,
        show a + 1 + b + 1 = a + b + 2 by omega,
        show a + 1 + (b + 1) + 1 = (a + b + 2) + 1 by omega,
        halfCount_succ_succ (a + b + 2) d, add_comm]
termination_by a b => a + b

/-- Canonical bijection between `ReducedMonomial m` and `BoundedIntervalList m m`. -/
def reducedMonomialEquivBounded (m : ℕ) : ReducedMonomial m ≃ BoundedIntervalList m m where
  toFun w := ⟨w.intervals, fun p hp ↦
    let ⟨h1, h2, h3⟩ := w.bounds_mem p hp; ⟨h1, h2, le_trans h2 h3, h3⟩,
    w.isChain_fst, w.isChain_snd⟩
  invFun L := ⟨L.val, fun p hp ↦
    let ⟨h1, h2, _, h4⟩ := L.property.1 p hp; ⟨h1, h2, h4⟩, L.property.2.1, L.property.2.2⟩
  left_inv _ := ReducedMonomial.ext rfl
  right_inv _ := BoundedIntervalList.ext rfl

/-- The standard reduced monomials in `m` generators are counted by the `(m + 1)`-st Catalan
number `catalan (m + 1)`. -/
theorem card_reducedMonomial (m : ℕ) : Fintype.card (ReducedMonomial m) = catalan (m + 1) := by
  let _ := @Fintype.ofFinite _ (finite_boundedIntervalList (a := m) (b := m) le_rfl)
  rw [Fintype.card_congr (reducedMonomialEquivBounded m), card_boundedIntervalList le_rfl,
    show m + m + 1 = 2 * m + 1 by omega, show m + 1 - m = 1 by omega,
    ← halfCount_succ_zero (2 * m + 1), show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
    halfCount_two_mul_zero (m + 1)]

/-- `TemperleyLieb R δ n` is finitely generated as an `R`-module for every commutative semiring `R`
and every `n : ℕ`. -/
theorem moduleFinite_temperleyLieb (R : Type*) [CommSemiring R] (δ : R) (n : ℕ) :
    Module.Finite R (TemperleyLieb R δ n) := by
  cases n with
  | zero =>
    exact Module.Finite.equiv (algEquivOfLeOne (n := 0) δ (by omega)).symm.toLinearEquiv
  | succ m =>
    have hrange : LinearMap.range
        (Finsupp.linearCombination R fun w : ReducedMonomial m ↦ w.toTL δ) = ⊤ := by
      rw [Finsupp.range_linearCombination, span_range_toTL]
    have hsurj : Function.Surjective
        (Finsupp.linearCombination R fun w : ReducedMonomial m ↦ w.toTL δ) :=
      LinearMap.range_eq_top.mp hrange
    have : Module.Finite R (ReducedMonomial m →₀ R) :=
      Module.Finite.equiv (Finsupp.linearEquivFunOnFinite R R (ReducedMonomial m)).symm
    exact Module.Finite.of_surjective _ hsurj

/-- Over any field `K` and any loop parameter `δ : K`, the dimension of `TemperleyLieb K δ n` is at
most the `n`-th Catalan number `catalan n`. -/
theorem finrank_temperleyLieb_le_catalan (K : Type u) [Field K] (δ : K) (n : ℕ) :
    Module.finrank K (TemperleyLieb K δ n) ≤ catalan n := by
  cases n with
  | zero =>
    rw [(algEquivOfLeOne (n := 0) δ (by omega)).toLinearEquiv.finrank_eq,
      Module.finrank_self, catalan_zero]
  | succ m =>
    have hrange : LinearMap.range
        (Finsupp.linearCombination K fun w : ReducedMonomial m ↦ w.toTL δ) = ⊤ := by
      rw [Finsupp.range_linearCombination, span_range_toTL]
    have hle := LinearMap.finrank_range_le
      (Finsupp.linearCombination K fun w : ReducedMonomial m ↦ w.toTL δ)
    rw [hrange, finrank_top,
      (Finsupp.linearEquivFunOnFinite K K (ReducedMonomial m)).finrank_eq,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one, card_reducedMonomial] at hle
    exact hle

end CatalanBound

/-! ### 2. Boundary idempotents, two-sided ideal span, and corner homomorphisms -/

section CornerIdempotents

/-- The normalized last-generator idempotent `(Ring.inverse δ) • e δ (Fin.last m)` in
`TemperleyLieb R δ (m + 2)`. -/
noncomputable def pLast (R : Type u) [CommRing R] (δ : R) (m : ℕ) : TemperleyLieb R δ (m + 2) :=
  Ring.inverse δ • e δ (Fin.last m)

/-- Definitional unfolding of `pLast`. -/
theorem pLast_def (R : Type u) [CommRing R] (δ : R) (m : ℕ) :
    pLast R δ m = Ring.inverse δ • e δ (Fin.last m) := by
  rw [pLast]

/-- Over a field `K`, `pLast K δ m` equals `δ⁻¹ • e δ (Fin.last m)`. -/
@[simp]
theorem pLast_field (K : Type u) [Field K] (δ : K) (m : ℕ) :
    pLast K δ m = δ⁻¹ • e δ (Fin.last m) := by
  rw [pLast_def, Ring.inverse_eq_inv]

/-- The normalized first-generator idempotent `(Ring.inverse δ) • e δ ⟨0, _⟩` in
`TemperleyLieb R δ (m + 2)`. -/
noncomputable def pZero (R : Type u) [CommRing R] (δ : R) (m : ℕ) : TemperleyLieb R δ (m + 2) :=
  Ring.inverse δ • e δ ⟨0, by omega⟩

/-- Definitional unfolding of `pZero`. -/
theorem pZero_def (R : Type u) [CommRing R] (δ : R) (m : ℕ) :
    pZero R δ m = Ring.inverse δ • e δ ⟨0, by omega⟩ := by
  rw [pZero]

/-- Over a field `K`, `pZero K δ m` equals `δ⁻¹ • e δ ⟨0, _⟩`. -/
@[simp]
theorem pZero_field (K : Type u) [Field K] (δ : K) (m : ℕ) :
    pZero K δ m = δ⁻¹ • e δ ⟨0, by omega⟩ := by
  rw [pZero_def, Ring.inverse_eq_inv]

/-- Horizontal strand reflection exchanges `pLast` and `pZero`. -/
@[simp]
theorem strandReflect_pLast (R : Type u) [CommRing R] (δ : R) (m : ℕ) :
    strandReflect R δ (m + 2) (pLast R δ m) = pZero R δ m := by
  rw [pLast_def, pZero_def, map_smul, strandReflect_e]
  congr 2; ext; simp

/-- Horizontal strand reflection sends `pZero` to `pLast`. -/
@[simp]
theorem strandReflect_pZero (R : Type u) [CommRing R] (δ : R) (m : ℕ) :
    strandReflect R δ (m + 2) (pZero R δ m) = pLast R δ m := by
  rw [← strandReflect_pLast, strandReflect_strandReflect]

/-- When `δ` is a unit, `pLast R δ m` is an idempotent element of `TemperleyLieb R δ (m + 2)`. -/
theorem isIdempotentElem_pLast {R : Type u} [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    IsIdempotentElem (pLast R δ m) := by
  rw [IsIdempotentElem, pLast_def, smul_mul_smul_comm, e_mul_self, smul_smul,
    mul_right_comm, Ring.inverse_mul_cancel δ hδ, one_mul]

/-- When `δ` is a unit, `pZero R δ m` is an idempotent element of `TemperleyLieb R δ (m + 2)`. -/
theorem isIdempotentElem_pZero {R : Type u} [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    IsIdempotentElem (pZero R δ m) := by
  have h := (isIdempotentElem_pLast hδ m).map (strandReflect R δ (m + 2))
  rwa [strandReflect_pLast] at h

/-- Recovering `e δ (Fin.last m)` from `pLast R δ m` when `δ` is a unit. -/
theorem smul_pLast_eq_e_last {R : Type u} [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    δ • pLast R δ m = e δ (Fin.last m) := by
  rw [pLast_def, smul_smul, Ring.mul_inverse_cancel δ hδ, one_smul]

/-- Every generator `e δ i` in `TemperleyLieb R δ (m + 2)` lies in the two-sided ideal generated
by the last generator `e δ (Fin.last m)`. -/
theorem e_mem_twoSidedIdeal_e_last (R : Type u) [CommRing R] (δ : R) (m : ℕ) (i : Fin (m + 1)) :
    e (n := m + 2) δ i ∈
      (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
        TwoSidedIdeal (TemperleyLieb R δ (m + 2))) := by
  suffices h : ∀ d (j : Fin (m + 1)), m - j.val = d →
      e (n := m + 2) δ j ∈
        (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
          TwoSidedIdeal (TemperleyLieb R δ (m + 2))) from h (m - i.val) i rfl
  intro d; induction d with
  | zero =>
    intro j hj
    have hlast : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
    rw [hlast]; exact TwoSidedIdeal.subset_span rfl
  | succ d ih =>
    intro j hj
    have hjlt : j.val < m := by omega
    let j' : Fin (m + 1) := ⟨j.val + 1, by omega⟩
    have hj' : e (n := m + 2) δ j' ∈
        (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
          TwoSidedIdeal (TemperleyLieb R δ (m + 2))) := ih j' (by simp [j']; omega)
    have hadj := e_mul_e_mul_e (R := R) (δ := δ) (n := m + 2) (i := j) (j := j')
      (Or.inl (by simp [j']))
    rw [← hadj]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hj')

/-- Every element `x : TemperleyLieb R δ (m + 2)` differs from `algebraMap R _ (aug x)` by an
element of the two-sided ideal generated by `e δ (Fin.last m)`. -/
theorem sub_aug_mem_twoSidedIdeal_e_last (R : Type u) [CommRing R] (δ : R) (m : ℕ)
    (x : TemperleyLieb R δ (m + 2)) :
    x - algebraMap R (TemperleyLieb R δ (m + 2)) (aug x) ∈
      (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
        TwoSidedIdeal (TemperleyLieb R δ (m + 2))) := by
  set I := (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
    TwoSidedIdeal (TemperleyLieb R δ (m + 2)))
  induction x using TemperleyLieb.induction with
  | e i =>
    have h := e_mem_twoSidedIdeal_e_last R δ m i
    simpa [I] using h
  | algebraMap r => simp [I]
  | add x y hx hy =>
    have heq : (x + y) - algebraMap R _ (aug (x + y)) =
        (x - algebraMap R _ (aug x)) + (y - algebraMap R _ (aug y)) := by
      simp [map_add]; abel
    rw [heq]; exact add_mem hx hy
  | mul x y hx hy =>
    have heq : (x * y) - algebraMap R _ (aug (x * y)) =
        (x - algebraMap R _ (aug x)) * y + algebraMap R _ (aug x) * (y - algebraMap R _ (aug y)) :=
      by simp [map_mul, sub_mul, mul_sub]
    rw [heq]; exact add_mem (I.mul_mem_right _ _ hx) (I.mul_mem_left _ _ hy)

/-- `1 - jonesWenzl δ (m + 2)` lies in the two-sided ideal generated by `e δ (Fin.last m)`. -/
theorem sub_jonesWenzl_mem_twoSidedIdeal_e_last (R : Type u) [CommRing R] (δ : R) (m : ℕ) :
    1 - jonesWenzl δ (m + 2) ∈
      (TwoSidedIdeal.span {e (n := m + 2) δ (Fin.last m)} :
        TwoSidedIdeal (TemperleyLieb R δ (m + 2))) := by
  have h := sub_aug_mem_twoSidedIdeal_e_last R δ m (jonesWenzl δ (m + 2))
  rw [aug_jonesWenzl, map_one] at h
  simpa using neg_mem h

/-- Canonical `R`-algebra homomorphism `TemperleyLieb R δ m →ₐ[R] TemperleyLieb R δ (m + 2)`
adjoining two straight strands on the right (`Algebra.ofId R _ ∘ aug` for `m = 0`, and
`strandIncl.comp strandIncl` for `m ≥ 1`). -/
def strandInclTwo (R : Type u) [CommSemiring R] (δ : R) :
    (m : ℕ) → TemperleyLieb R δ m →ₐ[R] TemperleyLieb R δ (m + 2)
  | 0 => (Algebra.ofId R (TemperleyLieb R δ 2)).comp
      (algEquivOfLeOne (n := 0) δ (by omega)).toAlgHom
  | m + 1 => (strandIncl (R := R) (δ := δ) (n := m + 1)).comp
      (strandIncl (R := R) (δ := δ) (n := m))

@[simp]
theorem strandInclTwo_zero (R : Type u) [CommSemiring R] (δ : R) (x : TemperleyLieb R δ 0) :
    strandInclTwo R δ 0 x = algebraMap R (TemperleyLieb R δ 2) (aug x) := by
  simp [strandInclTwo]

@[simp]
theorem strandInclTwo_succ (R : Type u) [CommSemiring R] (δ : R) (m : ℕ)
    (x : TemperleyLieb R δ (m + 1)) :
    strandInclTwo R δ (m + 1) x = strandIncl (strandIncl x) := by
  simp [strandInclTwo]

/-- The last generator `e δ (Fin.last m)` commutes with the image of `strandInclTwo R δ m`. -/
theorem commute_e_last_strandInclTwo (R : Type u) [CommSemiring R] (δ : R) (m : ℕ)
    (x : TemperleyLieb R δ m) :
    Commute (e (n := m + 2) δ (Fin.last m)) (strandInclTwo R δ m x) := by
  cases m with
  | zero =>
    rw [strandInclTwo_zero]
    exact Algebra.commute_algebraMap_right (aug x) _
  | succ m' =>
    rw [strandInclTwo_succ]
    exact commute_e_last_strandIncl_strandIncl x

/-- The boundary idempotent `pLast R δ m` commutes with `strandInclTwo R δ m x`. -/
theorem commute_pLast_strandInclTwo (R : Type u) [CommRing R] (δ : R) (m : ℕ)
    (x : TemperleyLieb R δ m) :
    Commute (pLast R δ m) (strandInclTwo R δ m x) :=
  (commute_e_last_strandInclTwo R δ m x).smul_left _

/-- Canonical `R`-algebra homomorphism from `TemperleyLieb R δ m` onto the corner algebra
`pLast * TemperleyLieb R δ (m + 2) * pLast`. -/
noncomputable def cornerHomLast (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    TemperleyLieb R δ m →ₐ[R] (isIdempotentElem_pLast hδ m).Corner where
  toFun x := (isIdempotentElem_pLast hδ m).compress (strandInclTwo R δ m x)
  map_one' := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_one, mul_one,
      (isIdempotentElem_pLast hδ m).eq, IsIdempotentElem.Corner.val_one]
  map_mul' x y := Subtype.ext <| by
    have hp := (isIdempotentElem_pLast hδ m).eq
    have hc := (commute_pLast_strandInclTwo R δ m x).eq
    rw [IsIdempotentElem.val_compress, map_mul, IsIdempotentElem.Corner.val_mul,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
    symm
    calc (pLast R δ m * strandInclTwo R δ m x * pLast R δ m) *
          (pLast R δ m * strandInclTwo R δ m y * pLast R δ m)
        = (pLast R δ m * strandInclTwo R δ m x) * (pLast R δ m * pLast R δ m) *
            strandInclTwo R δ m y * pLast R δ m := by simp only [mul_assoc]
      _ = (pLast R δ m * strandInclTwo R δ m x) * pLast R δ m *
            strandInclTwo R δ m y * pLast R δ m := by rw [hp]
      _ = (strandInclTwo R δ m x * pLast R δ m) * pLast R δ m *
            strandInclTwo R δ m y * pLast R δ m := by rw [hc]
      _ = strandInclTwo R δ m x * (pLast R δ m * pLast R δ m) *
            strandInclTwo R δ m y * pLast R δ m := by simp only [mul_assoc]
      _ = strandInclTwo R δ m x * pLast R δ m *
            strandInclTwo R δ m y * pLast R δ m := by rw [hp]
      _ = pLast R δ m * (strandInclTwo R δ m x * strandInclTwo R δ m y) *
            pLast R δ m := by rw [← hc]; simp only [mul_assoc]
  map_zero' := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_zero, mul_zero, zero_mul]; rfl
  map_add' x y := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_add, mul_add, add_mul, IsIdempotentElem.Corner.val_add,
      IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
  commutes' r := Subtype.ext <| by
    have hp := (isIdempotentElem_pLast hδ m).eq
    rw [IsIdempotentElem.val_compress, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, smul_mul_assoc, hp, IsIdempotentElem.Corner.val_algebraMap]

@[simp]
theorem val_cornerHomLast_apply (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ)
    (x : TemperleyLieb R δ m) :
    (cornerHomLast R hδ m x).val = pLast R δ m * strandInclTwo R δ m x * pLast R δ m :=
  IsIdempotentElem.val_compress _ _

private theorem exists_e_last_mul_strandIncl_mul_e_last_eq_two (R : Type u) [CommRing R] (δ : R)
    (m : ℕ) (a : TemperleyLieb R δ (m + 1)) :
    ∃ y : TemperleyLieb R δ m,
      e (n := m + 2) δ (Fin.last m) * strandIncl a * e (n := m + 2) δ (Fin.last m) =
        strandInclTwo R δ m y * e (n := m + 2) δ (Fin.last m) := by
  cases m with
  | zero =>
    refine ⟨algebraMap R (TemperleyLieb R δ 0) (δ * aug a), ?_⟩
    have ha : a = algebraMap R (TemperleyLieb R δ 1) (aug a) := by
      have h := (algEquivOfLeOne (n := 1) δ le_rfl).symm_apply_apply a
      rw [algEquivOfLeOne_apply, algEquivOfLeOne_symm_apply] at h
      exact h.symm
    conv_lhs => rw [ha]
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_mul_assoc, e_mul_self, smul_smul, strandInclTwo_zero, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp [mul_comm]
  | succ m' => exact exists_e_last_mul_strandIncl_mul_e_last_eq a

/-- `cornerHomLast` is surjective for every `m : ℕ` whenever `δ` is a unit. -/
theorem cornerHomLast_surjective (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    Function.Surjective (cornerHomLast R hδ m) := by
  intro b
  have hx' : pLast R δ m * b.val * pLast R δ m = b.val := by
    rw [(isIdempotentElem_pLast hδ m).mul_corner_val b,
      (isIdempotentElem_pLast hδ m).corner_val_mul b]
  have hs : ∀ z : TemperleyLieb R δ (m + 2), ∃ y : TemperleyLieb R δ m,
      e (n := m + 2) δ (Fin.last m) * z * e (n := m + 2) δ (Fin.last m) =
        strandInclTwo R δ m y * e (n := m + 2) δ (Fin.last m) := by
    intro z
    have hz : z ∈ Submodule.span R (Set.range (strandIncl (R := R) (δ := δ) (n := m)) ∪
        Set.range fun p : TemperleyLieb R δ (m + 1) × TemperleyLieb R δ (m + 1) ↦
          strandIncl p.1 * e δ (Fin.last m) * strandIncl p.2) := by
      rw [span_strandIncl_union_strandIncl_mul_e_last_mul_eq_top m]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨a, rfl⟩ | ⟨⟨a, c⟩, rfl⟩
      · exact exists_e_last_mul_strandIncl_mul_e_last_eq_two R δ m a
      · obtain ⟨y₁, hy₁⟩ := exists_e_last_mul_strandIncl_mul_e_last_eq_two R δ m a
        obtain ⟨y₂, hy₂⟩ := exists_e_last_mul_strandIncl_mul_e_last_eq_two R δ m c
        refine ⟨y₁ * y₂, ?_⟩
        calc e δ (Fin.last m) * (strandIncl a * e δ (Fin.last m) * strandIncl c) *
              e δ (Fin.last m)
            = (e δ (Fin.last m) * strandIncl a * e δ (Fin.last m)) * strandIncl c *
                e δ (Fin.last m) := by simp only [mul_assoc]
          _ = strandInclTwo R δ m y₁ * (e δ (Fin.last m) * strandIncl c * e δ (Fin.last m)) := by
                rw [hy₁]; simp only [mul_assoc]
          _ = strandInclTwo R δ m (y₁ * y₂) * e δ (Fin.last m) := by
                rw [hy₂, map_mul, mul_assoc]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨y₁, hy₁⟩ := hu; obtain ⟨y₂, hy₂⟩ := hv
      exact ⟨y₁ + y₂, by simp only [mul_add, add_mul, map_add, hy₁, hy₂]⟩
    | smul r u _ hu =>
      obtain ⟨y, hy⟩ := hu
      exact ⟨r • y, by simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy]⟩
  obtain ⟨y, hy⟩ := hs b.val
  refine ⟨Ring.inverse δ • y, Subtype.ext ?_⟩
  rw [val_cornerHomLast_apply, map_smul, mul_smul_comm, smul_mul_assoc]
  have hp_eq : Ring.inverse δ • e (n := m + 2) δ (Fin.last m) = pLast R δ m := rfl
  calc Ring.inverse δ • (pLast R δ m * strandInclTwo R δ m y * pLast R δ m)
      = Ring.inverse δ • (Ring.inverse δ •
          (e δ (Fin.last m) * strandInclTwo R δ m y * pLast R δ m)) := by
        rw [pLast_def, smul_mul_assoc, smul_mul_assoc]
    _ = Ring.inverse δ • (Ring.inverse δ •
          (strandInclTwo R δ m y * e δ (Fin.last m) * pLast R δ m)) := by
        rw [(commute_e_last_strandInclTwo R δ m y).eq]
    _ = Ring.inverse δ • (Ring.inverse δ • (Ring.inverse δ •
          (strandInclTwo R δ m y * e δ (Fin.last m) * e δ (Fin.last m)))) := by
        rw [pLast_def, mul_smul_comm]
    _ = Ring.inverse δ • (Ring.inverse δ • (Ring.inverse δ •
          ((e δ (Fin.last m) * b.val * e δ (Fin.last m)) * e δ (Fin.last m)))) := by rw [← hy]
    _ = Ring.inverse δ • (Ring.inverse δ • (Ring.inverse δ •
          (e δ (Fin.last m) * b.val * (e δ (Fin.last m) * e δ (Fin.last m))))) := by
        simp only [mul_assoc]
    _ = (Ring.inverse δ * Ring.inverse δ * (Ring.inverse δ * δ)) •
          (e δ (Fin.last m) * b.val * e δ (Fin.last m)) := by
        rw [e_mul_self, mul_smul_comm, smul_smul, smul_smul, smul_smul]
        congr 1; ring
    _ = Ring.inverse δ • (Ring.inverse δ • (e δ (Fin.last m) * b.val * e δ (Fin.last m))) := by
        rw [Ring.inverse_mul_cancel δ hδ, mul_one, smul_smul]
    _ = (Ring.inverse δ • e δ (Fin.last m)) * b.val * (Ring.inverse δ • e δ (Fin.last m)) := by
        rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = pLast R δ m * b.val * pLast R δ m := by rw [hp_eq]
    _ = b.val := hx'

/-- Canonical `R`-algebra homomorphism from `TemperleyLieb R δ m` onto the corner algebra
`pZero * TemperleyLieb R δ (m + 2) * pZero`. -/
noncomputable def cornerHomZero (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    TemperleyLieb R δ m →ₐ[R] (isIdempotentElem_pZero hδ m).Corner where
  toFun x := (isIdempotentElem_pZero hδ m).compress
    (strandReflect R δ (m + 2) (strandInclTwo R δ m x))
  map_one' := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_one, map_one, mul_one,
      (isIdempotentElem_pZero hδ m).eq, IsIdempotentElem.Corner.val_one]
  map_mul' x y := Subtype.ext <| by
    have hrefl : ∀ z : TemperleyLieb R δ m,
        ((isIdempotentElem_pZero hδ m).compress
          (strandReflect R δ (m + 2) (strandInclTwo R δ m z))).val =
          strandReflect R δ (m + 2) (cornerHomLast R hδ m z).val := fun z ↦ by
      rw [IsIdempotentElem.val_compress, val_cornerHomLast_apply, map_mul, map_mul,
        strandReflect_pLast]
    have hcomp : ∀ z : TemperleyLieb R δ m,
        pZero R δ m * (strandReflect R δ (m + 2) (cornerHomLast R hδ m z).val) * pZero R δ m =
          strandReflect R δ (m + 2) (cornerHomLast R hδ m z).val := fun z ↦ by
      rw [← strandReflect_pLast, ← map_mul, ← map_mul,
        (isIdempotentElem_pLast hδ m).mul_corner_val,
        (isIdempotentElem_pLast hδ m).corner_val_mul]
    rw [hrefl (x * y), map_mul, IsIdempotentElem.Corner.val_mul, map_mul,
      IsIdempotentElem.Corner.val_mul, hrefl x, hrefl y]
  map_zero' := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_zero, map_zero, mul_zero, zero_mul]; rfl
  map_add' x y := Subtype.ext <| by
    rw [IsIdempotentElem.val_compress, map_add, map_add, mul_add, add_mul,
      IsIdempotentElem.Corner.val_add, IsIdempotentElem.val_compress,
      IsIdempotentElem.val_compress]
  commutes' r := Subtype.ext <| by
    have hp := (isIdempotentElem_pZero hδ m).eq
    rw [IsIdempotentElem.val_compress, AlgHom.commutes, (strandReflect R δ (m + 2)).commutes,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hp,
      IsIdempotentElem.Corner.val_algebraMap]

@[simp]
theorem val_cornerHomZero_apply (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ)
    (x : TemperleyLieb R δ m) :
    (cornerHomZero R hδ m x).val =
      pZero R δ m * strandReflect R δ (m + 2) (strandInclTwo R δ m x) * pZero R δ m :=
  IsIdempotentElem.val_compress _ _

/-- `cornerHomZero` is surjective for every `m : ℕ` whenever `δ` is a unit. -/
theorem cornerHomZero_surjective (R : Type u) [CommRing R] {δ : R} (hδ : IsUnit δ) (m : ℕ) :
    Function.Surjective (cornerHomZero R hδ m) := by
  intro b
  have hx' : pZero R δ m * b.val * pZero R δ m = b.val := by
    rw [(isIdempotentElem_pZero hδ m).mul_corner_val b,
      (isIdempotentElem_pZero hδ m).corner_val_mul b]
  let b' : (isIdempotentElem_pLast hδ m).Corner :=
    (isIdempotentElem_pLast hδ m).compress (strandReflect R δ (m + 2) b.val)
  obtain ⟨u, hu⟩ := cornerHomLast_surjective R hδ m b'
  refine ⟨u, Subtype.ext ?_⟩
  have hval : (cornerHomLast R hδ m u).val = b'.val := congrArg Subtype.val hu
  rw [val_cornerHomLast_apply, IsIdempotentElem.val_compress] at hval
  rw [val_cornerHomZero_apply]
  calc pZero R δ m * strandReflect R δ (m + 2) (strandInclTwo R δ m u) * pZero R δ m
      = strandReflect R δ (m + 2)
          (pLast R δ m * strandInclTwo R δ m u * pLast R δ m) := by
        simp only [map_mul, strandReflect_pLast]
    _ = strandReflect R δ (m + 2)
          (pLast R δ m * strandReflect R δ (m + 2) b.val * pLast R δ m) := by rw [hval]
    _ = pZero R δ m * b.val * pZero R δ m := by
        simp only [map_mul, strandReflect_pLast, strandReflect_strandReflect]
    _ = b.val := hx'

end CornerIdempotents

end TemperleyLiebRep
