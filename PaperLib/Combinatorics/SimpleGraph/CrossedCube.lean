/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Crossed Cubes $CQ_n$: Pair Relation, Adjacency, Regularity, and Triangle-Freeness

This module defines the pair relation on $2$-bit binary strings and the $n$-dimensional crossed
cube $CQ_n$ on `Fin n → Bool`, and establishes its dimension-wise adjacency characterization,
$d$-dimensional neighbor involution, $n$-regularity, triangle-freeness, and connectedness under
standard Lean axioms.

## Main declarations

* Pair relation: `SimpleGraph.pairRelated`, `SimpleGraph.pairRelated_def`,
  `SimpleGraph.pairRelated_iff`, `SimpleGraph.pairRelated_iff_eq`,
  `SimpleGraph.pairRelated_symm`, `SimpleGraph.pairRelated_self_iff`,
  `SimpleGraph.instDecidablePairRelated`.
* Crossed cube $CQ_n$: `SimpleGraph.crossedCubeGraph`, `SimpleGraph.crossedCubeGraph_zero`,
  `SimpleGraph.crossedCubeGraph_one`, `SimpleGraph.crossedCubeGraph_succ_succ_adj`,
  `SimpleGraph.crossedCubeNbr`, `SimpleGraph.crossedCubeNbr_def`,
  `SimpleGraph.crossedCubeNbr_apply`, `SimpleGraph.crossedCubeNbr_involutive`,
  `SimpleGraph.crossedCubeNbr_injective`, `SimpleGraph.crossedCubeNbr_dim_injective`,
  `SimpleGraph.crossedCubeGraph_adj_iff_dim_char`,
  `SimpleGraph.crossedCubeGraph_adj_iff_exists_nbr`, `SimpleGraph.crossedCubeNbr_adj`,
  `SimpleGraph.instDecidableRelCrossedCubeGraphAdj`, `SimpleGraph.degree_crossedCubeGraph`,
  `SimpleGraph.isRegularOfDegree_crossedCubeGraph`,
  `SimpleGraph.crossedCubeGraph_eq_of_adj_last_ne`,
  `SimpleGraph.cliqueFree_three_crossedCubeGraph`,
  `SimpleGraph.not_adj_of_adj_of_adj_crossedCubeGraph`, `SimpleGraph.connected_crossedCubeGraph`.
* Non-vacuity witnesses: `SimpleGraph.degree_crossedCubeGraph_three_witness`,
  `SimpleGraph.crossedCubeGraph_zero_three_adj_witness`.

## References

* Lina Ba, Heping Zhang, *The structure connectivity of Data Center Networks*, arXiv:2212.13003
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Pair Relation on 2-Bit Binary Strings -/

/-- Two $2$-bit strings `a₁a₀` and `b₁b₀` are **pair-related** when
`((a₁, a₀), (b₁, b₀)) ∈ {(00, 00), (10, 10), (01, 11), (11, 01)}`, equivalently
`a₀ = b₀ ∧ (a₁ != b₁) = a₀`. -/
def pairRelated (a₁ a₀ b₁ b₀ : Bool) : Prop :=
  a₀ = b₀ ∧ (a₁ != b₁) = a₀

theorem pairRelated_def (a₁ a₀ b₁ b₀ : Bool) :
    pairRelated a₁ a₀ b₁ b₀ ↔ a₀ = b₀ ∧ (a₁ != b₁) = a₀ := Iff.rfl

@[simp, grind =]
theorem pairRelated_iff (a₁ a₀ b₁ b₀ : Bool) :
    pairRelated a₁ a₀ b₁ b₀ ↔ a₀ = b₀ ∧ (a₁ != b₁) = a₀ := Iff.rfl

/-- Functional characterization: `pairRelated a₁ a₀ b₁ b₀` uniquely determines `(b₁, b₀)` as
`(a₁ != a₀, a₀)`. -/
theorem pairRelated_iff_eq (a₁ a₀ b₁ b₀ : Bool) :
    pairRelated a₁ a₀ b₁ b₀ ↔ b₁ = (a₁ != a₀) ∧ b₀ = a₀ := by
  rw [pairRelated_def]; cases a₁ <;> cases a₀ <;> cases b₁ <;> cases b₀ <;> decide

/-- The pair relation is symmetric. -/
theorem pairRelated_symm {a₁ a₀ b₁ b₀ : Bool} (h : pairRelated a₁ a₀ b₁ b₀) :
    pairRelated b₁ b₀ a₁ a₀ := by
  rw [pairRelated_def] at h ⊢; cases a₁ <;> cases a₀ <;> cases b₁ <;> cases b₀ <;> simp_all

/-- A $2$-bit string is pair-related to itself if and only if its low bit is `false`. -/
theorem pairRelated_self_iff (a₁ a₀ : Bool) :
    pairRelated a₁ a₀ a₁ a₀ ↔ a₀ = false := by
  rw [pairRelated_def]; cases a₁ <;> cases a₀ <;> decide

/-- Decidability of `pairRelated`. -/
instance instDecidablePairRelated (a₁ a₀ b₁ b₀ : Bool) :
    Decidable (pairRelated a₁ a₀ b₁ b₀) :=
  decidable_of_iff (a₀ = b₀ ∧ (a₁ != b₁) = a₀) (pairRelated_def a₁ a₀ b₁ b₀).symm

/-! ### 2. Recursive Definition and Structural Properties of Crossed Cubes $CQ_n$ -/

private def crossedCubeAdj : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Prop
  | 0, _, _ => False
  | 1, u, v => u ≠ v
  | k + 2, u, v =>
    if u (Fin.last (k + 1)) = v (Fin.last (k + 1)) then
      crossedCubeAdj (k + 1) (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
    else
      (Even (k + 2) → u ⟨k, by omega⟩ = v ⟨k, by omega⟩) ∧
        ∀ i : ℕ, (hi : 2 * i + 1 < k + 1) →
          pairRelated (u ⟨2 * i + 1, by omega⟩) (u ⟨2 * i, by omega⟩)
            (v ⟨2 * i + 1, by omega⟩) (v ⟨2 * i, by omega⟩)

private theorem crossedCubeAdj_symm : ∀ n (u v : Fin n → Bool),
    crossedCubeAdj n u v → crossedCubeAdj n v u
  | 0, _, _, h => h
  | 1, _, _, h => h.symm
  | k + 2, u, v, h => by
    unfold crossedCubeAdj at h ⊢
    by_cases huv : u (Fin.last (k + 1)) = v (Fin.last (k + 1))
    · simp only [huv, ↓reduceIte] at h
      simp only [huv.symm, ↓reduceIte]
      exact crossedCubeAdj_symm (k + 1) _ _ h
    · have hvu : v (Fin.last (k + 1)) ≠ u (Fin.last (k + 1)) := Ne.symm huv
      simp only [huv, ↓reduceIte] at h
      simp only [hvu, ↓reduceIte]
      exact ⟨fun he ↦ (h.1 he).symm, fun i hi ↦ pairRelated_symm (h.2 i hi)⟩

private theorem crossedCubeAdj_loopless : ∀ n (u : Fin n → Bool), ¬ crossedCubeAdj n u u
  | 0, _, h => h
  | 1, _, h => h rfl
  | k + 2, u, h => by
    unfold crossedCubeAdj at h
    simp only [↓reduceIte] at h
    exact crossedCubeAdj_loopless (k + 1) (u ∘ Fin.castSucc) h

/-- The $n$-dimensional **crossed cube** $CQ_n$ on `Fin n → Bool`, defined recursively:
$CQ_0$ is the empty graph on $1$ vertex, $CQ_1 = K_2$, and $CQ_{k+2}$ joins two copies of
$CQ_{k+1}$ (indexed by the top bit `Fin.last (k + 1)`) via the pair-related cross-matching. -/
def crossedCubeGraph (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj := crossedCubeAdj n
  symm := ⟨crossedCubeAdj_symm n⟩
  loopless := ⟨crossedCubeAdj_loopless n⟩

@[simp]
theorem crossedCubeGraph_zero : crossedCubeGraph 0 = ⊥ := by
  ext u v; exact Iff.rfl

@[simp]
theorem crossedCubeGraph_one : crossedCubeGraph 1 = ⊤ := by
  ext u v; exact Iff.rfl

/-- Recursive adjacency characterization of `crossedCubeGraph (k + 2)`. -/
theorem crossedCubeGraph_succ_succ_adj {k : ℕ} {u v : Fin (k + 2) → Bool} :
    (crossedCubeGraph (k + 2)).Adj u v ↔
      if u (Fin.last (k + 1)) = v (Fin.last (k + 1)) then
        (crossedCubeGraph (k + 1)).Adj (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
      else
        (Even (k + 2) → u ⟨k, by omega⟩ = v ⟨k, by omega⟩) ∧
          ∀ i : ℕ, (hi : 2 * i + 1 < k + 1) →
            pairRelated (u ⟨2 * i + 1, by omega⟩) (u ⟨2 * i, by omega⟩)
              (v ⟨2 * i + 1, by omega⟩) (v ⟨2 * i, by omega⟩) := by rfl

/-- The unique `d`-dimensional neighbor `u^d` of `u` in `crossedCubeGraph n`. -/
def crossedCubeNbr (n : ℕ) (u : Fin n → Bool) (d : Fin n) : Fin n → Bool :=
  fun j ↦
    if j = d then !u j
    else if j.val < d.val ∧ j.val % 2 = 1 then u j != u ⟨j.val - 1, by omega⟩
    else u j

theorem crossedCubeNbr_def (n : ℕ) (u : Fin n → Bool) (d : Fin n) :
    crossedCubeNbr n u d = fun j ↦
      if j = d then !u j
      else if j.val < d.val ∧ j.val % 2 = 1 then u j != u ⟨j.val - 1, by omega⟩
      else u j := by rfl

@[simp, grind =]
theorem crossedCubeNbr_apply (n : ℕ) (u : Fin n → Bool) (d j : Fin n) :
    crossedCubeNbr n u d j =
      if j = d then !u j
      else if j.val < d.val ∧ j.val % 2 = 1 then u j != u ⟨j.val - 1, by omega⟩
      else u j := by rfl

/-- Applying `crossedCubeNbr` twice along the same dimension `d` returns the original vertex. -/
@[simp]
theorem crossedCubeNbr_involutive (n : ℕ) (u : Fin n → Bool) (d : Fin n) :
    crossedCubeNbr n (crossedCubeNbr n u d) d = u := by
  funext j
  rw [crossedCubeNbr_apply]
  by_cases hjd : j = d
  · subst hjd; simp
  · simp only [hjd, ↓reduceIte]
    by_cases hlt : j.val < d.val ∧ j.val % 2 = 1
    · have hprev_ne : (⟨j.val - 1, by omega⟩ : Fin n) ≠ d := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hprev_even : ¬ ((j.val - 1) < d.val ∧ (j.val - 1) % 2 = 1) := by omega
      simp only [hlt, ↓reduceIte, crossedCubeNbr_apply, hjd, hprev_ne, hprev_even]
      cases u j <;> cases u ⟨j.val - 1, by omega⟩ <;> decide
    · simp only [hlt, ↓reduceIte, crossedCubeNbr_apply, hjd]

/-- For fixed dimension `d`, `crossedCubeNbr n · d` is injective. -/
theorem crossedCubeNbr_injective (n : ℕ) (d : Fin n) :
    Function.Injective (fun u ↦ crossedCubeNbr n u d) :=
  Function.Involutive.injective fun u ↦ crossedCubeNbr_involutive n u d

/-- For fixed vertex `u`, `crossedCubeNbr n u ·` is injective in the dimension `d`. -/
theorem crossedCubeNbr_dim_injective (n : ℕ) (u : Fin n → Bool) :
    Function.Injective (crossedCubeNbr n u) := by
  intro d₁ d₂ h
  by_contra hne
  have hnot : ∀ b : Bool, b ≠ !b := fun b ↦ by cases b <;> decide
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := congrFun h d₂
    rw [crossedCubeNbr_apply, crossedCubeNbr_apply] at this
    have h1 : d₂ ≠ d₁ := Ne.symm hne
    have h2 : ¬ (d₂.val < d₁.val ∧ d₂.val % 2 = 1) := by omega
    simp only [h1, h2, ↓reduceIte] at this
    exact hnot (u d₂) this
  · have := congrFun h d₁
    rw [crossedCubeNbr_apply, crossedCubeNbr_apply] at this
    have h2 : ¬ (d₁.val < d₂.val ∧ d₁.val % 2 = 1) := by omega
    simp only [hne, h2, ↓reduceIte] at this
    exact hnot (u d₁) this.symm

/-- Non-recursive dimension characterization of adjacency in `crossedCubeGraph n`. -/
theorem crossedCubeGraph_adj_iff_dim_char {n : ℕ} {u v : Fin n → Bool} :
    (crossedCubeGraph n).Adj u v ↔
      ∃ d : Fin n,
        (∀ j : Fin n, d.val < j.val → u j = v j) ∧
        u d ≠ v d ∧
        (Odd d.val → ∀ (hd : 0 < d.val), u ⟨d.val - 1, by omega⟩ = v ⟨d.val - 1, by omega⟩) ∧
        (∀ i : ℕ, (hi : 2 * i + 1 < d.val) →
          pairRelated (u ⟨2 * i + 1, by omega⟩) (u ⟨2 * i, by omega⟩)
            (v ⟨2 * i + 1, by omega⟩) (v ⟨2 * i, by omega⟩)) := by
  induction n with
  | zero =>
    rw [crossedCubeGraph_zero]
    simp only [bot_adj, false_iff, not_exists]
    exact fun d ↦ Fin.elim0 d
  | succ m ih =>
    cases m with
    | zero =>
      rw [crossedCubeGraph_one]
      simp only [top_adj]
      constructor
      · intro hne
        refine ⟨0, fun j hj ↦ by omega, fun heq ↦ hne (funext fun j ↦ by fin_cases j; exact heq),
          fun hodd _ ↦ by rcases hodd with ⟨r, hr⟩; omega, fun i hi ↦ by omega⟩
      · rintro ⟨d, _, hne, _, _⟩ heq; exact hne (congrFun heq d)
    | succ k =>
      rw [crossedCubeGraph_succ_succ_adj]
      split_ifs with hlast
      · rw [ih]
        constructor
        · rintro ⟨d, hhi, hne, hodd, hpr⟩
          refine ⟨d.castSucc, fun j hj ↦ ?_, hne, fun ho hd ↦ hodd ho hd, fun i hi ↦ hpr i hi⟩
          by_cases hjl : j = Fin.last (k + 1)
          · subst hjl; exact hlast
          · exact hhi ⟨j.val, Fin.val_lt_last hjl⟩ hj
        · rintro ⟨d, hhi, hne, hodd, hpr⟩
          have hd_ne : d ≠ Fin.last (k + 1) := fun hd ↦ by subst hd; exact hne hlast
          refine ⟨⟨d.val, Fin.val_lt_last hd_ne⟩, fun j hj ↦ hhi j.castSucc hj, hne,
            fun ho hd ↦ hodd ho hd, fun i hi ↦ hpr i hi⟩
      · constructor
        · rintro ⟨heven, hpr⟩
          refine ⟨Fin.last (k + 1), fun j hj ↦ by simp [Fin.val_last] at hj; omega, hlast, ?_, ?_⟩
          · intro hodd _
            have hev : Even (k + 2) := by
              rcases hodd with ⟨r, hr⟩; simp [Fin.val_last] at hr; exact ⟨r + 1, by omega⟩
            simpa [Fin.val_last] using heven hev
          · intro i hi; exact hpr i (by simpa [Fin.val_last] using hi)
        · rintro ⟨d, hhi, hne, hodd, hpr⟩
          have hd : d = Fin.last (k + 1) := by
            by_contra hd_ne
            have hlt : d.val < (Fin.last (k + 1)).val := by
              rw [Fin.val_last]; exact Fin.val_lt_last hd_ne
            exact hlast (hhi (Fin.last (k + 1)) hlt)
          subst hd
          refine ⟨fun hev ↦ ?_, fun i hi ↦ hpr i (by simpa [Fin.val_last] using hi)⟩
          have hodd' : Odd (Fin.last (k + 1)).val := by
            rcases hev with ⟨r, hr⟩; exact ⟨r - 1, by simp [Fin.val_last]; omega⟩
          simpa [Fin.val_last] using hodd hodd' (by simp [Fin.val_last])

/-- Exact equivalence between adjacency in `crossedCubeGraph n` and being a `d`-dimensional
neighbor `crossedCubeNbr n u d`. -/
theorem crossedCubeGraph_adj_iff_exists_nbr {n : ℕ} {u v : Fin n → Bool} :
    (crossedCubeGraph n).Adj u v ↔ ∃ d : Fin n, v = crossedCubeNbr n u d := by
  rw [crossedCubeGraph_adj_iff_dim_char]
  constructor
  · rintro ⟨d, hhi, hne, hodd, hpr⟩
    refine ⟨d, funext fun j ↦ ?_⟩
    rw [crossedCubeNbr_apply]
    by_cases hjd : j = d
    · subst hjd; cases hu : u j <;> cases hv : v j <;> simp_all
    · simp only [hjd, ↓reduceIte]
      by_cases hlt : j.val < d.val
      · by_cases hpar : j.val % 2 = 1
        · simp only [hlt, hpar, and_self, ↓reduceIte]
          have hp := (pairRelated_iff_eq _ _ _ _).1 (hpr (j.val / 2) (by omega))
          have h1 : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          have h0 : (⟨2 * (j.val / 2), by omega⟩ : Fin n) = ⟨j.val - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h0] at hp; exact hp.1
        · simp only [hlt, hpar, and_false, ↓reduceIte]
          by_cases hj1 : j.val + 1 < d.val
          · have hp := (pairRelated_iff_eq _ _ _ _).1 (hpr (j.val / 2) (by omega))
            have h0 : (⟨2 * (j.val / 2), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [h0] at hp; exact hp.2
          · have h := hodd ⟨j.val / 2, by omega⟩ (by omega)
            have hidx : (⟨d.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            rw [hidx] at h; exact h.symm
      · have hgt : d.val < j.val := by have := Fin.val_ne_of_ne hjd; omega
        simp only [hlt, false_and, ↓reduceIte]; exact (hhi j hgt).symm
  · rintro ⟨d, rfl⟩
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [crossedCubeNbr_apply]
      have hne : j ≠ d := fun h ↦ by subst h; omega
      have hlt : ¬ (j.val < d.val ∧ j.val % 2 = 1) := by omega
      simp only [hne, hlt, ↓reduceIte]
    · rw [crossedCubeNbr_apply]; simp only [↓reduceIte]; cases u d <;> decide
    · intro hodd hd
      rw [crossedCubeNbr_apply]
      have hne : (⟨d.val - 1, by omega⟩ : Fin n) ≠ d := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have heven : ¬ (d.val - 1 < d.val ∧ (d.val - 1) % 2 = 1) := by rcases hodd with ⟨r, hr⟩; omega
      simp only [hne, heven, ↓reduceIte]
    · intro i hi
      rw [pairRelated_iff_eq, crossedCubeNbr_apply, crossedCubeNbr_apply]
      have hne1 : (⟨2 * i + 1, by omega⟩ : Fin n) ≠ d := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne0 : (⟨2 * i, by omega⟩ : Fin n) ≠ d := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hodd1 : 2 * i + 1 < d.val ∧ (2 * i + 1) % 2 = 1 := ⟨hi, by omega⟩
      have heven0 : ¬ (2 * i < d.val ∧ (2 * i) % 2 = 1) := by omega
      simp only [hne1, hne0, hodd1, heven0, ↓reduceIte, Nat.add_sub_cancel, and_self]

/-- Every `d`-dimensional neighbor `crossedCubeNbr n u d` is adjacent to `u` in $CQ_n$. -/
theorem crossedCubeNbr_adj (n : ℕ) (u : Fin n → Bool) (d : Fin n) :
    (crossedCubeGraph n).Adj u (crossedCubeNbr n u d) :=
  crossedCubeGraph_adj_iff_exists_nbr.2 ⟨d, rfl⟩

/-- Decidability of adjacency in `crossedCubeGraph n`. -/
instance instDecidableRelCrossedCubeGraphAdj (n : ℕ) :
    DecidableRel (crossedCubeGraph n).Adj := fun u v ↦
  decidable_of_iff (∃ d : Fin n, v = crossedCubeNbr n u d)
    crossedCubeGraph_adj_iff_exists_nbr.symm

/-- Every vertex of $CQ_n$ has degree `n`. -/
theorem degree_crossedCubeGraph (n : ℕ) (u : Fin n → Bool) :
    (crossedCubeGraph n).degree u = n := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (crossedCubeGraph n).neighborFinset u = Finset.univ.image (crossedCubeNbr n u) := by
    ext v
    simp only [mem_neighborFinset, crossedCubeGraph_adj_iff_exists_nbr, Finset.mem_image,
      Finset.mem_univ, true_and, eq_comm]
  rw [hset, Finset.card_image_of_injective _ (crossedCubeNbr_dim_injective n u),
    Finset.card_univ, Fintype.card_fin]

/-- $CQ_n$ is `n`-regular for every `n`. -/
theorem isRegularOfDegree_crossedCubeGraph (n : ℕ) :
    (crossedCubeGraph n).IsRegularOfDegree n :=
  degree_crossedCubeGraph n

/-- Every vertex in `CQ_{k + 2}` has a unique neighbor whose top bit differs from its own. -/
theorem crossedCubeGraph_eq_of_adj_last_ne {k : ℕ} {u v w : Fin (k + 2) → Bool}
    (hu : (crossedCubeGraph (k + 2)).Adj w u) (hv : (crossedCubeGraph (k + 2)).Adj w v)
    (huw : u (Fin.last (k + 1)) ≠ w (Fin.last (k + 1)))
    (hvw : v (Fin.last (k + 1)) ≠ w (Fin.last (k + 1))) : u = v := by
  obtain ⟨du, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hu
  obtain ⟨dv, rfl⟩ := crossedCubeGraph_adj_iff_exists_nbr.1 hv
  have hlast : ∀ d : Fin (k + 2),
      crossedCubeNbr (k + 2) w d (Fin.last (k + 1)) ≠ w (Fin.last (k + 1)) →
      d = Fin.last (k + 1) := by
    intro d hd; by_contra hne; apply hd; rw [crossedCubeNbr_apply]
    have hlt : ¬ ((Fin.last (k + 1)).val < d.val ∧ (Fin.last (k + 1)).val % 2 = 1) := by
      have := d.isLt; simp [Fin.val_last]; omega
    simp only [Ne.symm hne, hlt, ↓reduceIte]
  rw [hlast du huw, hlast dv hvw]

/-- $CQ_n$ is triangle-free (contains no $3$-clique). -/
theorem cliqueFree_three_crossedCubeGraph (n : ℕ) :
    (crossedCubeGraph n).CliqueFree 3 := by
  induction n with
  | zero => intro s hs; have := Finset.card_le_univ s; simp at this; have := hs.card_eq; omega
  | succ m ih =>
    cases m with
    | zero => intro s hs; have := Finset.card_le_univ s; simp at this; have := hs.card_eq; omega
    | succ k =>
      intro s hs
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 hs.card_eq
      have hadj_uv : (crossedCubeGraph (k + 2)).Adj u v := hs.isClique (by simp) (by simp) huv
      have hadj_uw : (crossedCubeGraph (k + 2)).Adj u w := hs.isClique (by simp) (by simp) huw
      have hadj_vw : (crossedCubeGraph (k + 2)).Adj v w := hs.isClique (by simp) (by simp) hvw
      by_cases h1 : u (Fin.last (k + 1)) = v (Fin.last (k + 1))
      · by_cases h2 : v (Fin.last (k + 1)) = w (Fin.last (k + 1))
        · rw [crossedCubeGraph_succ_succ_adj] at hadj_uv hadj_uw hadj_vw
          simp only [h1, h2, ↓reduceIte] at hadj_uv hadj_uw hadj_vw
          refine ih {u ∘ Fin.castSucc, v ∘ Fin.castSucc, w ∘ Fin.castSucc}
            ⟨?_, Finset.card_eq_three.2 ⟨_, _, _, hadj_uv.ne, hadj_uw.ne, hadj_vw.ne, rfl⟩⟩
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact (hxy rfl).elim | exact hadj_uv | exact hadj_uw | exact hadj_vw |
              exact hadj_uv.symm | exact hadj_uw.symm | exact hadj_vw.symm
        · exact huv (crossedCubeGraph_eq_of_adj_last_ne hadj_uw.symm hadj_vw.symm (h1 ▸ h2) h2)
      · by_cases h2 : v (Fin.last (k + 1)) = w (Fin.last (k + 1))
        · exact hvw (crossedCubeGraph_eq_of_adj_last_ne hadj_uv hadj_uw (Ne.symm h1)
            (h2 ▸ Ne.symm h1))
        · exact huw (crossedCubeGraph_eq_of_adj_last_ne hadj_uv.symm hadj_vw h1 (Ne.symm h2))

/-- Explicit triangle-free corollary: adjacent vertices in $CQ_n$ share no common neighbor. -/
theorem not_adj_of_adj_of_adj_crossedCubeGraph {n : ℕ} {u v w : Fin n → Bool}
    (huv : (crossedCubeGraph n).Adj u v) (hvw : (crossedCubeGraph n).Adj v w) :
    ¬ (crossedCubeGraph n).Adj u w := by
  intro huw
  refine cliqueFree_three_crossedCubeGraph n {u, v, w}
    ⟨?_, Finset.card_eq_three.2 ⟨u, v, w, huv.ne, huw.ne, hvw.ne, rfl⟩⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | exact huv | exact huw | exact hvw |
      exact huv.symm | exact huw.symm | exact hvw.symm

/-- $CQ_n$ is connected for every `n : ℕ`. -/
theorem connected_crossedCubeGraph (n : ℕ) : (crossedCubeGraph n).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  induction n with
  | zero => have : u = v := funext fun i ↦ Fin.elim0 i; subst this; exact Reachable.refl _
  | succ m ih =>
    cases m with
    | zero =>
      by_cases huv : u = v
      · subst huv; exact Reachable.refl _
      · exact Adj.reachable (by simpa [crossedCubeGraph_one] using huv)
    | succ k =>
      have hsnoc : ∀ w : Fin (k + 2) → Bool,
          Fin.snoc (α := fun _ ↦ Bool) (w ∘ Fin.castSucc) (w (Fin.last (k + 1))) = w := fun w ↦
        funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
      have liftReach : ∀ b (x y : Fin (k + 1) → Bool),
          (crossedCubeGraph (k + 1)).Reachable x y →
          (crossedCubeGraph (k + 2)).Reachable
            (Fin.snoc (α := fun _ ↦ Bool) x b) (Fin.snoc (α := fun _ ↦ Bool) y b) := by
        rintro b x y ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | cons hadj _ ihr =>
          refine (Adj.reachable ?_).trans ihr
          rw [crossedCubeGraph_succ_succ_adj]
          have hc : ∀ z : Fin (k + 1) → Bool,
              (Fin.snoc (α := fun _ ↦ Bool) z b) ∘ Fin.castSucc = z := fun z ↦
            funext fun j ↦ by simp
          simpa [hc] using hadj
      by_cases hlast : u (Fin.last (k + 1)) = v (Fin.last (k + 1))
      · rw [← hsnoc u, ← hsnoc v, hlast]; exact liftReach _ _ _ (ih _ _)
      · let u' := crossedCubeNbr (k + 2) u (Fin.last (k + 1))
        have hu'_last : u' (Fin.last (k + 1)) = v (Fin.last (k + 1)) := by
          simp only [u', crossedCubeNbr_apply, ↓reduceIte]
          cases hu : u (Fin.last (k + 1)) <;> cases hv : v (Fin.last (k + 1)) <;> simp_all
        refine (crossedCubeNbr_adj (k + 2) u (Fin.last (k + 1))).reachable.trans ?_
        change (crossedCubeGraph (k + 2)).Reachable u' v
        rw [← hsnoc u', ← hsnoc v, hu'_last]
        exact liftReach _ _ _ (ih _ _)

/-! ### 3. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: the all-zeros vertex of $CQ_3$ has degree $3$. -/
theorem degree_crossedCubeGraph_three_witness :
    (crossedCubeGraph 3).degree (fun _ ↦ false) = 3 :=
  degree_crossedCubeGraph 3 (fun _ ↦ false)

/-- Non-vacuity witness: the all-zeros vertex of $CQ_3$ is adjacent to its `0`-dimensional
neighbor and `CQ_3` is connected and triangle-free. -/
theorem crossedCubeGraph_zero_three_adj_witness :
    (crossedCubeGraph 3).Adj (fun _ ↦ false) (crossedCubeNbr 3 (fun _ ↦ false) 0) ∧
      (crossedCubeGraph 3).Connected ∧
      (crossedCubeGraph 3).CliqueFree 3 :=
  ⟨crossedCubeNbr_adj 3 (fun _ ↦ false) 0,
    connected_crossedCubeGraph 3,
    cliqueFree_three_crossedCubeGraph 3⟩

end SimpleGraph
