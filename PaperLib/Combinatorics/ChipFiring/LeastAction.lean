/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Greedy Chip-Firing, Borrowing Binge, and the Least Action Principle

This module develops legal firing sequences, the greedy chip-firing game (without a sink), the
dollar-game borrowing binge strategy, and the Abelian least action principle on finite simple
graphs `G : SimpleGraph V`:

1. **Firing vectors of vertex lists**: `SimpleGraph.firingVector`, with non-negativity and exact
   $L^1$ norm equality `SimpleGraph.firingNorm_firingVector`.
2. **Legal and greedy lending sequences**: `SimpleGraph.IsLegalLendingSeq`,
   `SimpleGraph.IsGreedyLendingSeq`, and append/composition lemmas.
3. **Least action principle for chip-firing**:
   `SimpleGraph.IsLegalLendingSeq.firingVector_le_of_isStableDivisor` — if `l` is a legal lending
   sequence from `C` and `v₁ ≥ 0` reaches a stable divisor `G.chipFire C v₁`, then
   `firingVector l ≤ v₁` coordinatewise. Deduces uniqueness of the greedy firing vector and terminal
   stable divisor (`IsGreedyLendingSeq.firingVector_eq`, `IsGreedyLendingSeq.target_eq`), length
   minimality, and termination whenever a non-negative stabilizing firing vector exists.
4. **Borrowing binge strategy and dollar-game duality**: `SimpleGraph.IsLegalBorrowingSeq`,
   `SimpleGraph.IsBorrowingBingeSeq`, equivalence with greedy lending on `K_G - C`, borrowing-binge
   least action and order-independence, and winnability-to-borrowing-binge termination.
5. **Non-vacuity and sharpness witnesses**: greedy least-action witness and non-negativity sharpness
   witness on `completeGraph (Fin 3)`.

## Main declarations

* `SimpleGraph.firingVector`, `SimpleGraph.firingNorm_firingVector`.
* `SimpleGraph.IsLegalLendingSeq`, `SimpleGraph.IsGreedyLendingSeq`.
* `SimpleGraph.IsLegalLendingSeq.firingVector_le_of_isStableDivisor`,
  `SimpleGraph.IsGreedyLendingSeq.firingVector_le_of_isStableDivisor`,
  `SimpleGraph.IsGreedyLendingSeq.firingVector_eq`,
  `SimpleGraph.IsGreedyLendingSeq.target_eq`,
  `SimpleGraph.IsGreedyLendingSeq.length_le_of_isStableDivisor`,
  `SimpleGraph.exists_isGreedyLendingSeq_of_exists_nonneg_isStableDivisor`,
  `SimpleGraph.exists_nonneg_isStableDivisor_of_divisorEquiv`,
  `SimpleGraph.exists_isGreedyLendingSeq_of_exists_isStableDivisor`.
* `SimpleGraph.IsLegalBorrowingSeq`, `SimpleGraph.IsBorrowingBingeSeq`,
  `SimpleGraph.isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub`,
  `SimpleGraph.IsBorrowingBingeSeq.firingVector_le_of_isEffectiveDivisor`,
  `SimpleGraph.IsBorrowingBingeSeq.firingVector_eq`,
  `SimpleGraph.IsBorrowingBingeSeq.target_eq`,
  `SimpleGraph.exists_isBorrowingBingeSeq_of_exists_isEffectiveDivisor`.

## References

* Marine Cases-Thomas, *On a question of Matt Baker regarding the dollar game*, arXiv:2308.12787
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Firing Vectors of Vertex Lists -/

section FiringVector

variable {V : Type*} [DecidableEq V]

/-- The firing-count vector $\phi(\ell) : V \to \mathbb{Z}$ counting how many times each vertex
appears in a vertex list `l : List V`. -/
def firingVector (l : List V) (i : V) : ℤ :=
  (l.count i : ℤ)

/-- Definitional equation for `SimpleGraph.firingVector`. -/
theorem firingVector_def (l : List V) : firingVector l = fun i ↦ (l.count i : ℤ) := rfl

/-- Pointwise evaluation of `SimpleGraph.firingVector`. -/
@[simp, grind =]
theorem firingVector_apply (l : List V) (i : V) : firingVector l i = (l.count i : ℤ) := rfl

/-- The empty list has zero firing vector. -/
@[simp, grind =]
theorem firingVector_nil : firingVector ([] : List V) = 0 := by
  ext i
  simp

/-- Prepending `u` to a vertex list adds `Pi.single u 1` to its firing vector. -/
@[simp, grind =]
theorem firingVector_cons (u : V) (l : List V) :
    firingVector (u :: l) = Pi.single u 1 + firingVector l := by
  ext i
  by_cases hi : u = i
  · subst hi
    simp [firingVector_def, add_comm]
  · simp [firingVector_def, hi]

/-- Concatenating vertex lists adds their firing vectors. -/
@[simp, grind =]
theorem firingVector_append (l₁ l₂ : List V) :
    firingVector (l₁ ++ l₂) = firingVector l₁ + firingVector l₂ := by
  ext i
  simp

/-- Every entry of `firingVector l` is non-negative. -/
theorem firingVector_nonneg (l : List V) (i : V) : 0 ≤ firingVector l i := by
  simp

/-- The $L^1$ firing norm of `firingVector l` equals `l.length`. -/
@[simp, grind =]
theorem firingNorm_firingVector [Fintype V] (l : List V) :
    firingNorm (firingVector l) = l.length := by
  zify
  rw [firingNorm_eq_sum_of_nonneg (firingVector_nonneg l)]
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [firingVector_cons, Pi.add_apply, Finset.sum_add_distrib, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hsingle : ∑ i : V, (Pi.single u (1 : ℤ) : V → ℤ) i = 1 := by
      simp
    omega

end FiringVector

/-! ### 2. Legal and Greedy Lending Sequences -/

section LegalAndGreedy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A list of vertices `l` is a legal lending sequence from `C` if each vertex fired along the
sequence holds at least as many chips as its degree at that step. -/
inductive IsLegalLendingSeq : (V → ℤ) → List V → Prop
  | nil (C : V → ℤ) : IsLegalLendingSeq C []
  | cons {C : V → ℤ} {u : V} {l : List V}
      (hu : (G.degree u : ℤ) ≤ C u)
      (hl : IsLegalLendingSeq (G.chipFire C (Pi.single u 1)) l) :
      IsLegalLendingSeq C (u :: l)

/-- The empty list is always a legal lending sequence. -/
@[simp]
theorem isLegalLendingSeq_nil (C : V → ℤ) : G.IsLegalLendingSeq C [] :=
  IsLegalLendingSeq.nil C

/-- Characterization of `IsLegalLendingSeq` on a cons list. -/
@[simp, grind =]
theorem isLegalLendingSeq_cons (C : V → ℤ) (u : V) (l : List V) :
    G.IsLegalLendingSeq C (u :: l) ↔
      (G.degree u : ℤ) ≤ C u ∧ G.IsLegalLendingSeq (G.chipFire C (Pi.single u 1)) l := by
  constructor
  · intro h
    cases h with
    | cons hu hl => exact ⟨hu, hl⟩
  · rintro ⟨hu, hl⟩
    exact IsLegalLendingSeq.cons hu hl

/-- Concatenation law for legal lending sequences. -/
theorem isLegalLendingSeq_append (C : V → ℤ) (l₁ l₂ : List V) :
    G.IsLegalLendingSeq C (l₁ ++ l₂) ↔
      G.IsLegalLendingSeq C l₁ ∧ G.IsLegalLendingSeq (G.chipFire C (firingVector l₁)) l₂ := by
  induction l₁ generalizing C with
  | nil => simp
  | cons u l₁ ih =>
    simp only [List.cons_append, isLegalLendingSeq_cons, firingVector_cons,
      ← G.chipFire_chipFire]
    rw [ih (G.chipFire C (Pi.single u 1))]
    tauto

/-- A list `l` is a greedy lending sequence from `C` if it is a legal lending sequence from `C`
and its terminal divisor `G.chipFire C (firingVector l)` is stable. -/
def IsGreedyLendingSeq (C : V → ℤ) (l : List V) : Prop :=
  G.IsLegalLendingSeq C l ∧ G.IsStableDivisor (G.chipFire C (firingVector l))

/-- Definitional equation for `SimpleGraph.IsGreedyLendingSeq`. -/
theorem isGreedyLendingSeq_def (C : V → ℤ) (l : List V) :
    G.IsGreedyLendingSeq C l =
      (G.IsLegalLendingSeq C l ∧ G.IsStableDivisor (G.chipFire C (firingVector l))) := rfl

/-- Characterization of `SimpleGraph.IsGreedyLendingSeq`. -/
@[simp, grind =]
theorem isGreedyLendingSeq_iff (C : V → ℤ) (l : List V) :
    G.IsGreedyLendingSeq C l ↔
      G.IsLegalLendingSeq C l ∧ G.IsStableDivisor (G.chipFire C (firingVector l)) := Iff.rfl

/-- Appending a suffix greedy sequence after a legal prefix yields a greedy sequence. -/
theorem isGreedyLendingSeq_append_of_isLegal {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsLegalLendingSeq C l₁)
    (h₂ : G.IsGreedyLendingSeq (G.chipFire C (firingVector l₁)) l₂) :
    G.IsGreedyLendingSeq C (l₁ ++ l₂) := by
  rw [isGreedyLendingSeq_iff, G.isLegalLendingSeq_append, firingVector_append,
    ← G.chipFire_chipFire]
  exact ⟨⟨h₁, h₂.1⟩, h₂.2⟩

end LegalAndGreedy

/-! ### 3. Least Action Principle, Uniqueness, and Termination -/

section LeastAction

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma single_le_of_chipFire_isStableDivisor {C v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) {u : V} (hu : (G.degree u : ℤ) ≤ C u) :
    1 ≤ v₁ u := by
  by_contra! hlt
  have hv₁u_nn : 0 ≤ v₁ u := hv₁ u
  have hv₁u : v₁ u = 0 := by omega
  have hstab := (G.isStableDivisor_iff_lt_degree _).mp hX₁ u
  rw [G.chipFire_apply, hv₁u, mul_zero, sub_zero] at hstab
  have hsum : 0 ≤ ∑ j ∈ G.neighborFinset u, v₁ j := Finset.sum_nonneg fun j _ ↦ hv₁ j
  omega

/-- **Least action principle (legal lending form).** If `l` is a legal lending sequence from `C`
and `v₁ ≥ 0` reaches a stable divisor `G.chipFire C v₁`, then `firingVector l ≤ v₁`
coordinatewise. -/
theorem IsLegalLendingSeq.firingVector_le_of_isStableDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsLegalLendingSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) :
    ∀ i : V, firingVector l i ≤ v₁ i := by
  induction hl generalizing v₁ with
  | nil C =>
    intro i
    simp [hv₁ i]
  | @cons C u l hu hl ih =>
    have huv : 1 ≤ v₁ u := single_le_of_chipFire_isStableDivisor hv₁ hX₁ hu
    let v₁' : V → ℤ := v₁ - Pi.single u 1
    have hv₁' : ∀ i, 0 ≤ v₁' i := fun i ↦ by
      by_cases hi : i = u
      · subst hi
        simp [v₁', huv]
      · simp [v₁', Pi.single_eq_of_ne hi, hv₁ i]
    have hX₁' : G.IsStableDivisor (G.chipFire (G.chipFire C (Pi.single u 1)) v₁') := by
      rwa [G.chipFire_chipFire, show Pi.single u (1 : ℤ) + v₁' = v₁ by simp [v₁']]
    have hih := ih hv₁' hX₁'
    intro i
    have hi := hih i
    simp only [firingVector_cons, Pi.add_apply]
    simp only [v₁', Pi.sub_apply] at hi
    omega

/-- **Least action principle (greedy form).** If `l` is a greedy lending sequence from `C` and
`v₁ ≥ 0` reaches a stable divisor `G.chipFire C v₁`, then `firingVector l ≤ v₁` coordinatewise. -/
theorem IsGreedyLendingSeq.firingVector_le_of_isStableDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsGreedyLendingSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) :
    ∀ i : V, firingVector l i ≤ v₁ i :=
  hl.1.firingVector_le_of_isStableDivisor hv₁ hX₁

/-- Any two greedy lending sequences from `C` have the same firing vector. -/
theorem IsGreedyLendingSeq.firingVector_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsGreedyLendingSeq C l₁) (h₂ : G.IsGreedyLendingSeq C l₂) :
    firingVector l₁ = firingVector l₂ := by
  ext i
  exact le_antisymm
    (h₁.firingVector_le_of_isStableDivisor (firingVector_nonneg l₂) h₂.2 i)
    (h₂.firingVector_le_of_isStableDivisor (firingVector_nonneg l₁) h₁.2 i)

/-- Any two greedy lending sequences from `C` reach the exact same stable divisor. -/
theorem IsGreedyLendingSeq.target_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsGreedyLendingSeq C l₁) (h₂ : G.IsGreedyLendingSeq C l₂) :
    G.chipFire C (firingVector l₁) = G.chipFire C (firingVector l₂) := by
  rw [h₁.firingVector_eq h₂]

/-- Any two greedy lending sequences from `C` have the same length. -/
theorem IsGreedyLendingSeq.length_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsGreedyLendingSeq C l₁) (h₂ : G.IsGreedyLendingSeq C l₂) :
    l₁.length = l₂.length := by
  rw [← firingNorm_firingVector l₁, ← firingNorm_firingVector l₂, h₁.firingVector_eq h₂]

/-- Any legal lending sequence from `C` has length at most `firingNorm v₁` for any non-negative
stabilizing vector `v₁`. -/
theorem IsLegalLendingSeq.length_le_of_isStableDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsLegalLendingSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) :
    l.length ≤ firingNorm v₁ := by
  rw [← firingNorm_firingVector l]
  exact firingNorm_le_of_nonneg_of_le (firingVector_nonneg l)
    (hl.firingVector_le_of_isStableDivisor hv₁ hX₁)

/-- Any greedy lending sequence from `C` has length at most `firingNorm v₁` for any non-negative
stabilizing vector `v₁`. -/
theorem IsGreedyLendingSeq.length_le_of_isStableDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsGreedyLendingSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hX₁ : G.IsStableDivisor (G.chipFire C v₁)) :
    l.length ≤ firingNorm v₁ :=
  hl.1.length_le_of_isStableDivisor hv₁ hX₁

variable (G) in
/-- If there exists a non-negative firing vector `v₁` transforming `C` into a stable divisor, then
the greedy chip-firing algorithm terminates from `C` in a greedy lending sequence. -/
theorem exists_isGreedyLendingSeq_of_exists_nonneg_isStableDivisor {C : V → ℤ}
    (h : ∃ v₁ : V → ℤ, (∀ i, 0 ≤ v₁ i) ∧ G.IsStableDivisor (G.chipFire C v₁)) :
    ∃ l : List V, G.IsGreedyLendingSeq C l := by
  classical
  suffices hstrong : ∀ (k : ℕ) (C : V → ℤ) (v₁ : V → ℤ),
      (∀ i, 0 ≤ v₁ i) → G.IsStableDivisor (G.chipFire C v₁) → firingNorm v₁ = k →
      ∃ l : List V, G.IsGreedyLendingSeq C l by
    obtain ⟨v₁, hv₁, hX₁⟩ := h
    exact hstrong (firingNorm v₁) C v₁ hv₁ hX₁ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro C v₁ hv₁ hX₁ hnorm
    by_cases hC : G.IsStableDivisor C
    · exact ⟨[], (G.isGreedyLendingSeq_iff C []).mpr ⟨G.isLegalLendingSeq_nil C, by simpa using hC⟩⟩
    · rw [G.isStableDivisor_iff_lt_degree] at hC
      push Not at hC
      obtain ⟨u, hu⟩ := hC
      have huv : 1 ≤ v₁ u := single_le_of_chipFire_isStableDivisor hv₁ hX₁ hu
      let C' := G.chipFire C (Pi.single u 1)
      let v₁' := v₁ - Pi.single u 1
      have hv₁' : ∀ i, 0 ≤ v₁' i := fun i ↦ by
        by_cases hi : i = u
        · subst hi; simp [v₁', huv]
        · simp [v₁', Pi.single_eq_of_ne hi, hv₁ i]
      have hX₁' : G.IsStableDivisor (G.chipFire C' v₁') := by
        rwa [G.chipFire_chipFire, show Pi.single u (1 : ℤ) + v₁' = v₁ by simp [v₁']]
      have hlt : firingNorm v₁' < k := by
        rw [← hnorm]
        have hsub : firingNorm v₁' + 1 = firingNorm v₁ := by
          zify
          rw [firingNorm_eq_sum_of_nonneg hv₁', firingNorm_eq_sum_of_nonneg hv₁]
          have hsplit : ∑ i : V, v₁' i = ∑ i : V, v₁ i - 1 := by
            simp only [v₁', Pi.sub_apply, Finset.sum_sub_distrib]
            have hsingle : ∑ i : V, (Pi.single u (1 : ℤ) : V → ℤ) i = 1 := by
              simp
            omega
          omega
        omega
      obtain ⟨l', hl'⟩ := ih (firingNorm v₁') hlt C' v₁' hv₁' hX₁' rfl
      refine ⟨u :: l', ?_⟩
      rw [G.isGreedyLendingSeq_iff, G.isLegalLendingSeq_cons, firingVector_cons,
        ← G.chipFire_chipFire]
      exact ⟨⟨hu, hl'.1⟩, hl'.2⟩

variable (G) in
/-- If a divisor `C` is linearly equivalent to some stable divisor `X`, then `X` is reachable from
`C` using only non-negative (lending) moves. -/
theorem exists_nonneg_isStableDivisor_of_divisorEquiv {C : V → ℤ}
    (h : ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X) :
    ∃ v₁ : V → ℤ, (∀ i, 0 ≤ v₁ i) ∧ G.IsStableDivisor (G.chipFire C v₁) := by
  classical
  rcases h with ⟨X, ⟨w, rfl⟩, hX⟩
  by_cases hV : Nonempty V
  · obtain ⟨i₀, _, himin⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
    let c : ℤ := -(w i₀)
    refine ⟨w + fun _ ↦ c, fun i ↦ by have := himin i (mem_univ i); simp [c]; omega, ?_⟩
    rwa [G.chipFire_add_const]
  · have hw0 : w = 0 := funext fun i ↦ False.elim (hV ⟨i⟩)
    subst hw0
    refine ⟨0, fun i ↦ False.elim (hV ⟨i⟩), ?_⟩
    simpa using hX

variable (G) in
/-- If a divisor `C` is linearly equivalent to some stable divisor, then the greedy lending
algorithm terminates from `C`. -/
theorem exists_isGreedyLendingSeq_of_exists_isStableDivisor {C : V → ℤ}
    (h : ∃ X : V → ℤ, G.DivisorEquiv C X ∧ G.IsStableDivisor X) :
    ∃ l : List V, G.IsGreedyLendingSeq C l :=
  G.exists_isGreedyLendingSeq_of_exists_nonneg_isStableDivisor
    (G.exists_nonneg_isStableDivisor_of_divisorEquiv h)

end LeastAction

/-! ### 4. Borrowing Binge Strategy and Dollar-Game Duality -/

section BorrowingBinge

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A list of vertices `l` is a legal borrowing sequence from `C` if each vertex borrowed from
along the sequence is strictly in debt (`C' u < 0`) at that step. -/
inductive IsLegalBorrowingSeq : (V → ℤ) → List V → Prop
  | nil (C : V → ℤ) : IsLegalBorrowingSeq C []
  | cons {C : V → ℤ} {u : V} {l : List V}
      (hu : C u < 0)
      (hl : IsLegalBorrowingSeq (G.chipFire C (-Pi.single u 1)) l) :
      IsLegalBorrowingSeq C (u :: l)

/-- The empty list is always a legal borrowing sequence. -/
@[simp]
theorem isLegalBorrowingSeq_nil (C : V → ℤ) : G.IsLegalBorrowingSeq C [] :=
  IsLegalBorrowingSeq.nil C

/-- Characterization of `IsLegalBorrowingSeq` on a cons list. -/
@[simp, grind =]
theorem isLegalBorrowingSeq_cons (C : V → ℤ) (u : V) (l : List V) :
    G.IsLegalBorrowingSeq C (u :: l) ↔
      C u < 0 ∧ G.IsLegalBorrowingSeq (G.chipFire C (-Pi.single u 1)) l := by
  constructor
  · intro h
    cases h with
    | cons hu hl => exact ⟨hu, hl⟩
  · rintro ⟨hu, hl⟩
    exact IsLegalBorrowingSeq.cons hu hl

/-- A list `l` is a borrowing binge sequence from `C` in the dollar game if it is a legal
borrowing sequence from `C` reaching an effective divisor `G.chipFire C (-firingVector l)`. -/
def IsBorrowingBingeSeq (C : V → ℤ) (l : List V) : Prop :=
  G.IsLegalBorrowingSeq C l ∧ IsEffectiveDivisor (G.chipFire C (-firingVector l))

/-- Definitional equation for `SimpleGraph.IsBorrowingBingeSeq`. -/
theorem isBorrowingBingeSeq_def (C : V → ℤ) (l : List V) :
    G.IsBorrowingBingeSeq C l =
      (G.IsLegalBorrowingSeq C l ∧ IsEffectiveDivisor (G.chipFire C (-firingVector l))) := rfl

/-- Characterization of `SimpleGraph.IsBorrowingBingeSeq`. -/
@[simp, grind =]
theorem isBorrowingBingeSeq_iff (C : V → ℤ) (l : List V) :
    G.IsBorrowingBingeSeq C l ↔
      G.IsLegalBorrowingSeq C l ∧ IsEffectiveDivisor (G.chipFire C (-firingVector l)) := Iff.rfl

/-- Concatenation law for legal borrowing sequences. -/
theorem isLegalBorrowingSeq_append (C : V → ℤ) (l₁ l₂ : List V) :
    G.IsLegalBorrowingSeq C (l₁ ++ l₂) ↔
      G.IsLegalBorrowingSeq C l₁ ∧ G.IsLegalBorrowingSeq (G.chipFire C (-firingVector l₁)) l₂ := by
  induction l₁ generalizing C with
  | nil => simp
  | cons u l₁ ih =>
    simp only [List.cons_append, isLegalBorrowingSeq_cons, firingVector_cons, neg_add,
      ← G.chipFire_chipFire]
    rw [ih (G.chipFire C (-Pi.single u 1))]
    tauto

/-- Under `C ↦ K_G - C`, legal borrowing sequences correspond to legal lending sequences. -/
theorem isLegalBorrowingSeq_iff_isLegalLendingSeq_canonicalStableDivisor_sub
    (C : V → ℤ) (l : List V) :
    G.IsLegalBorrowingSeq C l ↔ G.IsLegalLendingSeq (G.canonicalStableDivisor - C) l := by
  induction l generalizing C with
  | nil => simp
  | cons u l ih =>
    simp only [isLegalBorrowingSeq_cons, isLegalLendingSeq_cons]
    have hstep : C u < 0 ↔ (G.degree u : ℤ) ≤ (G.canonicalStableDivisor - C) u := by
      rw [Pi.sub_apply, G.canonicalStableDivisor_apply]
      omega
    rw [hstep, G.chipFire_canonicalStableDivisor_sub, ih (G.chipFire C (-Pi.single u 1))]

/-- Under `C ↦ K_G - C`, borrowing binge sequences correspond to greedy lending sequences. -/
theorem isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub
    (C : V → ℤ) (l : List V) :
    G.IsBorrowingBingeSeq C l ↔ G.IsGreedyLendingSeq (G.canonicalStableDivisor - C) l := by
  rw [isBorrowingBingeSeq_iff, isGreedyLendingSeq_iff,
    G.isLegalBorrowingSeq_iff_isLegalLendingSeq_canonicalStableDivisor_sub,
    G.chipFire_canonicalStableDivisor_sub, G.isStableDivisor_canonicalStableDivisor_sub_iff]

variable {G}

/-- **Least action principle (legal borrowing form).** If `l` is a legal borrowing sequence from
`C` and `v₁ ≥ 0` reaches an effective divisor `G.chipFire C (-v₁)`, then `firingVector l ≤ v₁`
coordinatewise. -/
theorem IsLegalBorrowingSeq.firingVector_le_of_isEffectiveDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsLegalBorrowingSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hE₁ : IsEffectiveDivisor (G.chipFire C (-v₁))) :
    ∀ i : V, firingVector l i ≤ v₁ i := by
  rw [G.isLegalBorrowingSeq_iff_isLegalLendingSeq_canonicalStableDivisor_sub] at hl
  have hst : G.IsStableDivisor (G.chipFire (G.canonicalStableDivisor - C) v₁) := by
    rw [G.chipFire_canonicalStableDivisor_sub, G.isStableDivisor_canonicalStableDivisor_sub_iff]
    exact hE₁
  exact hl.firingVector_le_of_isStableDivisor hv₁ hst

/-- **Least action principle (borrowing binge form).** If `l` is a borrowing binge sequence from
`C` and `v₁ ≥ 0` reaches an effective divisor `G.chipFire C (-v₁)`, then `firingVector l ≤ v₁`
coordinatewise. -/
theorem IsBorrowingBingeSeq.firingVector_le_of_isEffectiveDivisor {C : V → ℤ} {l : List V}
    (hl : G.IsBorrowingBingeSeq C l) {v₁ : V → ℤ} (hv₁ : ∀ i, 0 ≤ v₁ i)
    (hE₁ : IsEffectiveDivisor (G.chipFire C (-v₁))) :
    ∀ i : V, firingVector l i ≤ v₁ i :=
  hl.1.firingVector_le_of_isEffectiveDivisor hv₁ hE₁

/-- Order-independence of the borrowing binge strategy: any two borrowing binge sequences from `C`
have the exact same firing vector. -/
theorem IsBorrowingBingeSeq.firingVector_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsBorrowingBingeSeq C l₁) (h₂ : G.IsBorrowingBingeSeq C l₂) :
    firingVector l₁ = firingVector l₂ := by
  rw [G.isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub] at h₁ h₂
  exact h₁.firingVector_eq h₂

/-- Any two borrowing binge sequences from `C` reach the exact same effective divisor. -/
theorem IsBorrowingBingeSeq.target_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsBorrowingBingeSeq C l₁) (h₂ : G.IsBorrowingBingeSeq C l₂) :
    G.chipFire C (-firingVector l₁) = G.chipFire C (-firingVector l₂) := by
  rw [h₁.firingVector_eq h₂]

/-- Any two borrowing binge sequences from `C` have the same length. -/
theorem IsBorrowingBingeSeq.length_eq {C : V → ℤ} {l₁ l₂ : List V}
    (h₁ : G.IsBorrowingBingeSeq C l₁) (h₂ : G.IsBorrowingBingeSeq C l₂) :
    l₁.length = l₂.length := by
  rw [← firingNorm_firingVector l₁, ← firingNorm_firingVector l₂, h₁.firingVector_eq h₂]

variable (G) in
/-- If a dollar game is winnable (`∃ E, G.DivisorEquiv C E ∧ IsEffectiveDivisor E`), then it can
be won using only borrowing moves (`∃ v₁ ≥ 0, IsEffectiveDivisor (G.chipFire C (-v₁))`). -/
theorem exists_nonneg_isEffectiveDivisor_of_divisorEquiv {C : V → ℤ}
    (h : ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E) :
    ∃ v₁ : V → ℤ, (∀ i, 0 ≤ v₁ i) ∧ IsEffectiveDivisor (G.chipFire C (-v₁)) := by
  classical
  rcases h with ⟨E, ⟨w, rfl⟩, hE⟩
  by_cases hV : Nonempty V
  · obtain ⟨i₀, _, himax⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
    let c : ℤ := w i₀
    refine ⟨(fun _ ↦ c) - w, fun i ↦ sub_nonneg.mpr (himax i (mem_univ i)), ?_⟩
    have hneg : -((fun _ : V ↦ c) - w) = w + fun _ ↦ -c := by ext i; simp; ring
    rwa [hneg, G.chipFire_add_const]
  · have hw0 : w = 0 := funext fun i ↦ False.elim (hV ⟨i⟩)
    subst hw0
    refine ⟨0, fun i ↦ False.elim (hV ⟨i⟩), ?_⟩
    simpa using hE

variable (G) in
/-- If a dollar game is winnable, then the borrowing binge strategy terminates from `C`. -/
theorem exists_isBorrowingBingeSeq_of_exists_isEffectiveDivisor {C : V → ℤ}
    (h : ∃ E : V → ℤ, G.DivisorEquiv C E ∧ IsEffectiveDivisor E) :
    ∃ l : List V, G.IsBorrowingBingeSeq C l := by
  obtain ⟨v₁, hv₁, hE₁⟩ := G.exists_nonneg_isEffectiveDivisor_of_divisorEquiv h
  have hst : ∃ v₁ : V → ℤ,
      (∀ i, 0 ≤ v₁ i) ∧ G.IsStableDivisor (G.chipFire (G.canonicalStableDivisor - C) v₁) := by
    refine ⟨v₁, hv₁, ?_⟩
    rw [G.chipFire_canonicalStableDivisor_sub, G.isStableDivisor_canonicalStableDivisor_sub_iff]
    exact hE₁
  obtain ⟨l, hl⟩ := G.exists_isGreedyLendingSeq_of_exists_nonneg_isStableDivisor hst
  exact ⟨l, (G.isBorrowingBingeSeq_iff_isGreedyLendingSeq_canonicalStableDivisor_sub C l).mpr hl⟩

end BorrowingBinge

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive greedy least-action witness on `K₃`: `[0]` is a greedy lending sequence from
`![3, 0, 0]` reaching `![1, 1, 1]`, and every non-negative stabilizing firing vector dominates
`Pi.single 0 1`. -/
theorem isGreedyLendingSeq_completeThree_witness :
    let G := completeGraph (Fin 3)
    let C : Fin 3 → ℤ := ![3, 0, 0]
    G.IsGreedyLendingSeq C [0] ∧
      G.chipFire C (firingVector [0]) = ![1, 1, 1] ∧
      ∀ v₁ : Fin 3 → ℤ, (∀ i, 0 ≤ v₁ i) → G.IsStableDivisor (G.chipFire C v₁) →
        ∀ i, firingVector [0] i ≤ v₁ i := by
  intro G C
  have hdeg : ∀ i : Fin 3, G.degree i = 2 := fun i ↦ by fin_cases i <;> decide
  have hcf : G.chipFire C (Pi.single 0 1) = ![1, 1, 1] := by
    ext i
    rw [G.chipFire_single_apply]
    fin_cases i <;> simp [C, G, hdeg]
  have hfvec : firingVector ([0] : List (Fin 3)) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp
  have hgreedy : G.IsGreedyLendingSeq C [0] := by
    rw [G.isGreedyLendingSeq_iff, G.isLegalLendingSeq_cons, hfvec, hcf]
    refine ⟨⟨by simp [C, hdeg], G.isLegalLendingSeq_nil _⟩, ?_⟩
    intro i
    fin_cases i <;> simp [canonicalStableDivisor_apply, hdeg]
  refine ⟨hgreedy, ?_, fun v₁ hv₁ hX₁ ↦ hgreedy.firingVector_le_of_isStableDivisor hv₁ hX₁⟩
  rw [hfvec, hcf]

/-- Sharpness witness for the non-negativity hypothesis `v₁ ≥ 0` in the least action principle:
on `K₃` with `C = ![2, 0, 0]`, `[0]` is a greedy lending sequence with
`firingVector [0] = ![1, 0, 0]` reaching `![0, 1, 1]`, whereas `v₁ = ![0, -1, -1]` also
stabilizes `C` to `![0, 1, 1]` while failing `firingVector [0] 0 ≤ v₁ 0`. -/
theorem sharpness_nonneg_leastAction_witness :
    let G := completeGraph (Fin 3)
    let C : Fin 3 → ℤ := ![2, 0, 0]
    let v₁ : Fin 3 → ℤ := ![0, -1, -1]
    G.IsGreedyLendingSeq C [0] ∧
      G.IsStableDivisor (G.chipFire C v₁) ∧
      ¬ (firingVector [0] 0 ≤ v₁ 0) := by
  intro G C v₁
  have hdeg : ∀ i : Fin 3, G.degree i = 2 := fun i ↦ by fin_cases i <;> decide
  have hcf0 : G.chipFire C (Pi.single 0 1) = ![0, 1, 1] := by
    ext i
    rw [G.chipFire_single_apply]
    fin_cases i <;> simp [C, G, hdeg]
  have hfvec : firingVector ([0] : List (Fin 3)) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp
  have hst : G.IsStableDivisor ![0, 1, 1] := by
    intro i
    fin_cases i <;> simp [canonicalStableDivisor_apply, hdeg]
  have hgreedy : G.IsGreedyLendingSeq C [0] := by
    rw [G.isGreedyLendingSeq_iff, G.isLegalLendingSeq_cons, hfvec, hcf0]
    exact ⟨⟨by simp [C, hdeg], G.isLegalLendingSeq_nil _⟩, hst⟩
  have hv₁_eq : v₁ + (fun _ ↦ 1) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [v₁]
  have hcf1 : G.chipFire C v₁ = ![0, 1, 1] := by
    rw [← G.chipFire_add_const C v₁ 1, hv₁_eq, hcf0]
  refine ⟨hgreedy, hcf1 ▸ hst, ?_⟩
  simp [v₁]

end Witnesses

end SimpleGraph
