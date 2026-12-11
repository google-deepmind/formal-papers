/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridDistance
public import PaperLib.Probability.MarkovChain.PathComparison
public import PaperLib.Probability.MarkovChain.SeedCoupling
import PaperLib.Probability.MarkovChain.GlauberGridComparison

/-!
# The suffix-shift chain on $3$-colorings of a path

The $1 \times n$ grid is a path. A proper $3$-coloring of it is determined by the color of the
first cell and the differences between consecutive cells. The *suffix-shift chain* picks one of
these $n$ coordinates uniformly and resamples it, which shifts all colors from that cell on. Its
grand coupling contracts the number of differing coordinates by a factor $1 - 1/n$ per step, so
its relaxation time is at most $2 n + 1$. Each of its moves is a run of at most $4 n + 4$
single-cell flips. `PaperLib.Probability.MarkovChain.GlauberGridPathMixing` compares it with
Glauber dynamics.

## Main definitions

- `ProbabilityTheory.pathStep`: one move of the suffix-shift chain.
- `ProbabilityTheory.pathRoute`: the run of flips that carries out a move.

## Main results

- `ProbabilityTheory.maxTvDist_pathMatrix_le`: its distance to uniform after $t$ steps is at
  most $n (1 - 1/n)^t$.
- `ProbabilityTheory.relaxationTime_pathMatrix_le`: its relaxation time is at most $2 n + 1$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators Matrix
open Finset Matrix Combinatorics.Grid

namespace ProbabilityTheory

variable {n : ℕ}

section Basic

/-- Two cells of the $1 \times n$ grid are adjacent when their indices differ by one. -/
lemma rectGridGraph_one_adj {u v : Fin 1 × Fin n} :
    (rectGridGraph 1 n).Adj u v ↔ u.snd.val + 1 = v.snd.val ∨ v.snd.val + 1 = u.snd.val := by
  have h : u.fst = v.fst := Subsingleton.elim (α := Fin 1) _ _
  simp only [rectGridGraph_adj, rectGridDist_def, h, sub_self, Int.natAbs_zero, zero_add]
  omega

/-- The cell of the $1 \times n$ grid with index `i`. -/
@[expose] def pcell (i : Fin n) : Fin 1 × Fin n := (0, i)

private lemma pcell_snd (i : Fin n) : (pcell i).snd = i := rfl

/-- Every cell of the $1 \times n$ grid is `pcell` of its column. -/
lemma eq_pcell (u : Fin 1 × Fin n) : u = pcell u.snd :=
  Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl

/-- The $n$ coordinates of a coloring of the path: the color of the first cell, then the
difference of each cell with the one before. -/
def pathCoord (x : (rectGridGraph 1 n).Coloring (Fin 3)) (j : Fin n) : Fin 3 :=
  if hj : j.val = 0 then x (pcell j) else x (pcell j) - x (pcell ⟨j.val - 1, by omega⟩)

/-- At a cell other than the first, the color is the previous color plus the coordinate. -/
lemma apply_eq_add_pathCoord (x : (rectGridGraph 1 n).Coloring (Fin 3)) {u v : Fin 1 × Fin n}
    (h : v.snd.val + 1 = u.snd.val) : x u = x v + pathCoord x u.snd := by
  have hu : u.snd.val ≠ 0 := by omega
  have hv : v = pcell ⟨u.snd.val - 1, by omega⟩ :=
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Fin.ext (by simp only [pcell]; omega))
  rw [pathCoord, dite_eq_right hu, hv, ← eq_pcell u]
  abel

/-- Consecutive cells have different colors. -/
lemma pathCoord_ne_zero (x : (rectGridGraph 1 n).Coloring (Fin 3)) {j : Fin n} (hj : j.val ≠ 0) :
    pathCoord x j ≠ 0 := by
  have hadj : (rectGridGraph 1 n).Adj (pcell j) (pcell ⟨j.val - 1, by omega⟩) := by
    rw [rectGridGraph_one_adj]
    simp only [pcell]
    omega
  have h := apply_eq_add_pathCoord x (u := pcell j) (v := pcell ⟨j.val - 1, by omega⟩)
    (by simp only [pcell]; omega)
  intro h0
  rw [pcell_snd, h0, add_zero] at h
  exact x.valid hadj h

end Basic

section Chain

/-- Seeds of the suffix-shift chain: a coordinate, a color for the first cell and a nonzero
difference. -/
abbrev PathSeed (n : ℕ) := Fin n × Fin 3 × Fin 2

/-- The value a seed puts at its coordinate. -/
@[expose] def seedVal (θ : PathSeed n) : Fin 3 :=
  if θ.fst.val = 0 then θ.snd.fst else ⟨θ.snd.snd.val + 1, by omega⟩

private lemma seedVal_ne_zero {θ : PathSeed n} (h : θ.fst.val ≠ 0) : seedVal θ ≠ 0 := by
  rw [seedVal, ite_eq_right h]
  intro h0
  have := congrArg Fin.val h0
  simp at this

/-- One move of the suffix-shift chain: the coordinate `θ.fst` is set to `seedVal θ`, which adds
the same color to every cell from `θ.fst` on. -/
@[expose] def pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    (rectGridGraph 1 n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun u ↦ if θ.fst ≤ u.snd then x u + (seedVal θ - pathCoord x θ.fst) else x u) <| by
    intro u v hadj
    have hx := x.valid hadj
    rw [rectGridGraph_one_adj] at hadj
    have cross : ∀ a b : Fin 1 × Fin n, b.snd.val + 1 = a.snd.val → θ.fst ≤ a.snd →
        ¬ θ.fst ≤ b.snd → x a + (seedVal θ - pathCoord x θ.fst) ≠ x b := by
      intro a b hab ha hb
      have hj : θ.fst = a.snd := by
        rw [Fin.le_def] at ha hb
        ext
        omega
      rw [apply_eq_add_pathCoord x hab, ← hj]
      intro h
      apply seedVal_ne_zero (θ := θ) (by rw [hj]; omega)
      have h' := congrArg (· - x b) h
      simpa using h'
    split_ifs with h1 h2 h2
    · exact fun h ↦ hx (add_right_cancel h)
    · rcases hadj with h | h
      · exact absurd (h1.trans (Fin.le_def.mpr (by omega))) h2
      · exact cross u v h h1 h2
    · rcases hadj with h | h
      · exact fun e ↦ cross v u h h2 h1 e.symm
      · exact absurd (h2.trans (Fin.le_def.mpr (by omega))) h1
    · exact hx

/-- Pointwise value of `ProbabilityTheory.pathStep`. -/
lemma pathStep_apply (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n)
    (u : Fin 1 × Fin n) :
    pathStep x θ u = if θ.fst ≤ u.snd then x u + (seedVal θ - pathCoord x θ.fst) else x u := rfl

/-- A move of the suffix-shift chain sets one coordinate and keeps the others. -/
lemma pathCoord_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) (k : Fin n) :
    pathCoord (pathStep x θ) k = if k = θ.fst then seedVal θ else pathCoord x k := by
  by_cases hk : k.val = 0
  · have h0 : pathCoord x k = x (pcell k) := by rw [pathCoord, dite_eq_left hk]
    rw [pathCoord, dite_eq_left hk, pathStep_apply, pcell_snd]
    by_cases hj : θ.fst ≤ k
    · have hjk : k = θ.fst := by rw [Fin.le_def] at hj; ext; omega
      rw [ite_eq_left hj, ite_eq_left hjk, ← hjk, h0]
      abel
    · have hjk : k ≠ θ.fst := fun h ↦ hj (h ▸ le_rfl)
      rw [ite_eq_right hj, ite_eq_right hjk, h0]
  · set k' : Fin n := ⟨k.val - 1, by omega⟩
    have hc : ∀ y : (rectGridGraph 1 n).Coloring (Fin 3),
        pathCoord y k = y (pcell k) - y (pcell k') := fun y ↦ by rw [pathCoord, dite_eq_right hk]
    rw [hc, hc, pathStep_apply, pathStep_apply, pcell_snd, pcell_snd]
    by_cases h1 : θ.fst ≤ k'
    · have h2 : θ.fst ≤ k := h1.trans (Fin.le_def.mpr (by simp only [k']; omega))
      have hjk : k ≠ θ.fst := by
        intro h
        have h3 := Fin.le_def.mp h1
        rw [← h] at h3
        simp only [k'] at h3
        omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hjk]
      abel
    · by_cases h2 : θ.fst ≤ k
      · have hjk : k = θ.fst := by
          rw [Fin.le_def] at h1 h2; simp only [k'] at h1; ext; omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hjk, ← hjk, hc]
        abel
      · have hjk : k ≠ θ.fst := fun h ↦ h2 (h ▸ le_rfl)
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hjk]

/-- A coloring of the path is determined by its coordinates. -/
theorem eq_of_pathCoord_eq {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
    (h : ∀ k, pathCoord x k = pathCoord y k) : x = y := by
  have key : ∀ (i : ℕ) (hi : i < n), x (pcell ⟨i, hi⟩) = y (pcell ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := h ⟨0, hi⟩
      rwa [pathCoord, pathCoord, dite_eq_left rfl, dite_eq_left rfl] at this
    | succ i ih =>
      intro hi
      have hx := apply_eq_add_pathCoord x (u := pcell ⟨i + 1, hi⟩) (v := pcell ⟨i, by omega⟩) rfl
      have hy := apply_eq_add_pathCoord y (u := pcell ⟨i + 1, hi⟩) (v := pcell ⟨i, by omega⟩) rfl
      rw [hx, hy, ih (by omega), h]
  ext u
  rw [eq_pcell u]
  exact congrArg Fin.val (key u.snd.val u.snd.isLt)

/-- The transition matrix of the suffix-shift chain. -/
@[expose] noncomputable def pathMatrix (n : ℕ) :
    Matrix ((rectGridGraph 1 n).Coloring (Fin 3)) ((rectGridGraph 1 n).Coloring (Fin 3)) ℝ :=
  seedMatrix (pathStep (n := n))

/-- `pathMatrix n` is the seed matrix of `pathStep`. -/
lemma pathMatrix_def (n : ℕ) : pathMatrix n = seedMatrix (pathStep (n := n)) := rfl

/-- The seed that undoes a move of the suffix-shift chain. -/
def pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) : PathSeed n :=
  if θ.fst.val = 0 then (θ.fst, pathCoord x θ.fst, θ.snd.snd)
  else (θ.fst, θ.snd.fst, if pathCoord x θ.fst = 1 then 0 else 1)

private lemma seedVal_pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    seedVal (pathSeedBack x θ) = pathCoord x θ.fst := by
  by_cases hj : θ.fst.val = 0
  · rw [pathSeedBack, ite_eq_left hj, seedVal, ite_eq_left hj]
  · rw [pathSeedBack, ite_eq_right hj, seedVal, ite_eq_right hj]
    have key : ∀ c : Fin 3, c ≠ 0 →
        (⟨(if c = 1 then (0 : Fin 2) else 1).val + 1, by omega⟩ : Fin 3) = c := by decide
    exact key _ (pathCoord_ne_zero x hj)

private lemma pathStep_pathStep_pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3))
    (θ : PathSeed n) : pathStep (pathStep x θ) (pathSeedBack x θ) = x := by
  have hfst : (pathSeedBack x θ).fst = θ.fst := by
    unfold pathSeedBack; split_ifs <;> rfl
  refine eq_of_pathCoord_eq fun k ↦ ?_
  rw [pathCoord_pathStep, pathCoord_pathStep, hfst, seedVal_pathSeedBack]
  split_ifs with h <;> simp [h]

private lemma pathSeedBack_aux (b : Fin 2) :
    (if (⟨b.val + 1, by omega⟩ : Fin 3) = 1 then (0 : Fin 2) else 1) = b := by
  fin_cases b <;> rfl

private lemma pathSeedBack_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    pathSeedBack (pathStep x θ) (pathSeedBack x θ) = θ := by
  have hfst : (pathSeedBack x θ).fst = θ.fst := by
    unfold pathSeedBack; split_ifs <;> rfl
  have hc : pathCoord (pathStep x θ) θ.fst = seedVal θ := by
    rw [pathCoord_pathStep, ite_eq_left rfl]
  obtain ⟨j, a, b⟩ := θ
  by_cases hj : j.val = 0
  · simp only [pathSeedBack, hj, ite_true] at hc ⊢
    rw [hc, seedVal, ite_eq_left hj]
  · simp only [pathSeedBack, hj, ite_false] at hc ⊢
    rw [hc, seedVal, ite_eq_right hj]
    exact Prod.ext rfl (Prod.ext rfl (pathSeedBack_aux b))

/-- The suffix-shift chain is symmetric. -/
theorem isSymm_pathMatrix (n : ℕ) : (pathMatrix n).IsSymm :=
  isSymm_seedMatrix _ pathSeedBack (fun x θ _ ↦ pathStep_pathStep_pathSeedBack x θ)
    (fun x θ _ ↦ pathSeedBack_pathStep x θ)

/-- For $n \ge 1$, the suffix-shift chain is row-stochastic. -/
theorem isStochasticMatrix_pathMatrix (hn : 1 ≤ n) : IsStochasticMatrix (pathMatrix n) := by
  have : Nonempty (PathSeed n) := ⟨(⟨0, hn⟩, 0, 0)⟩
  exact isStochasticMatrix_seedMatrix _

/-- The uniform distribution satisfies detailed balance for the suffix-shift chain. -/
theorem isReversibleMeasure_pathMatrix_uniformDist (n : ℕ) :
    IsReversibleMeasure (pathMatrix n) (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) := by
  intro c c'
  simp only [uniformDist_apply]
  rw [(isSymm_pathMatrix n).apply c' c]

end Chain

/-! ### Mixing of the suffix-shift chain -/

section PathMixing

/-- The number of coordinates on which two colorings of the path differ. -/
def pathDist (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : ℕ :=
  (univ.filter fun k ↦ pathCoord x k ≠ pathCoord y k).card

/-- A coloring is at suffix-shift distance $0$ from itself. -/
lemma pathDist_self (x : (rectGridGraph 1 n).Coloring (Fin 3)) : pathDist x x = 0 := by
  simp [pathDist]

private lemma pathDist_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : pathDist x y ≤ n :=
  (card_filter_le _ _).trans (by simp)

/-- Under a common seed the set of differing coordinates loses the seed's coordinate and keeps
the others. -/
lemma filter_pathStep_subset (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    (univ.filter fun k ↦ pathCoord (pathStep x θ) k ≠ pathCoord (pathStep y θ) k) ⊆
      (univ.filter fun k ↦ pathCoord x k ≠ pathCoord y k).erase θ.fst := by
  intro k hk
  simp only [mem_filter, mem_univ, true_and, pathCoord_pathStep] at hk
  split_ifs at hk with h
  · exact absurd rfl hk
  · exact mem_erase.mpr ⟨h, mem_filter.mpr ⟨mem_univ _, hk⟩⟩

private lemma pathDist_pathStep_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    pathDist (pathStep x θ) (pathStep y θ) ≤ pathDist x y :=
  (card_le_card (filter_pathStep_subset x y θ)).trans (card_erase_le)

/-- A seed at a differing coordinate decreases the distance. -/
private lemma pathDist_pathStep_lt {x y : (rectGridGraph 1 n).Coloring (Fin 3)} {θ : PathSeed n}
    (h : pathCoord x θ.fst ≠ pathCoord y θ.fst) :
    pathDist (pathStep x θ) (pathStep y θ) < pathDist x y := by
  refine (card_le_card (filter_pathStep_subset x y θ)).trans_lt ?_
  exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)

end PathMixing

/-! ### Primitivity and spectral gap of the suffix-shift chain -/

section PathGap

/-- The first coordinate of a reverse seed is the coordinate of the seed. -/
lemma pathSeedBack_fst (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    (pathSeedBack x θ).fst = θ.fst := by
  unfold pathSeedBack
  split_ifs <;> rfl

/-- The graph of moves of the suffix-shift chain. -/
def pathGraph (n : ℕ) : SimpleGraph ((rectGridGraph 1 n).Coloring (Fin 3)) where
  Adj x y := x ≠ y ∧ ∃ θ, pathStep x θ = y
  symm := ⟨by
    rintro x _ ⟨h, θ, rfl⟩
    exact ⟨h.symm, pathSeedBack x θ, pathStep_pathStep_pathSeedBack x θ⟩⟩
  loopless := ⟨fun _ h ↦ h.left rfl⟩

private lemma reachable_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    (pathGraph n).Reachable x (pathStep x θ) := by
  by_cases h : x = pathStep x θ
  · rw [← h]
  · exact SimpleGraph.Adj.reachable ⟨h, θ, rfl⟩

/-- The coloring that agrees with `y` on the first `k` coordinates and with `x` on the rest. -/
def pathTowards (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    ℕ → (rectGridGraph 1 n).Coloring (Fin 3)
  | 0 => x
  | k + 1 => if h : k < n then pathStep (pathTowards x y k) (pathSeedBack y (⟨k, h⟩, 0, 0))
      else pathTowards x y k

private lemma pathCoord_pathTowards (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ)
    (j : Fin n) :
    pathCoord (pathTowards x y k) j = if j.val < k then pathCoord y j else pathCoord x j := by
  induction k with
  | zero => simp [pathTowards]
  | succ k ih =>
    rw [pathTowards]
    split_ifs with h h1 h1
    · rw [pathCoord_pathStep, pathSeedBack_fst, seedVal_pathSeedBack]
      split_ifs with h2
      · rw [h2]
      · rw [ih, ite_eq_left (by rw [Fin.ext_iff] at h2; simp only at h2; omega)]
    · have hjk : j ≠ ⟨k, h⟩ := fun e ↦ h1 (by rw [e]; simp)
      rw [pathCoord_pathStep, pathSeedBack_fst, ite_eq_right hjk, ih, ite_eq_right (by omega)]
    · rw [ih, ite_eq_left (by omega)]
    · rw [ih, ite_eq_right (by omega)]

private lemma reachable_pathTowards (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) :
    (pathGraph n).Reachable x (pathTowards x y k) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    rw [pathTowards]
    split_ifs
    · exact ih.trans (reachable_pathStep _ _)
    · exact ih

/-- The graph of moves of the suffix-shift chain is connected. -/
theorem pathGraph_connected (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    have := nontrivial_coloring (m := 1) (n := n) le_rfl hn
    infer_instance
  refine ⟨fun x y ↦ ?_⟩
  have h := reachable_pathTowards x y n
  have hy : pathTowards x y n = y :=
    eq_of_pathCoord_eq fun j ↦ by rw [pathCoord_pathTowards, ite_eq_left j.isLt]
  rwa [hy] at h

/-- A seed reached from a state has positive probability. -/
lemma pathMatrix_pathStep_pos (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    0 < pathMatrix n x (pathStep x θ) := by
  rw [pathMatrix_def, seedMatrix_apply]
  have : 0 < (univ.filter fun θ' ↦ pathStep x θ' = pathStep x θ).card :=
    card_pos.mpr ⟨θ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact div_pos (Nat.cast_pos.mpr this) (Nat.cast_pos.mpr (card_pos.mpr ⟨θ, mem_univ θ⟩))

/-- The suffix-shift chain stays put with positive probability. -/
lemma pathMatrix_self_pos (hn : 1 ≤ n) (x : (rectGridGraph 1 n).Coloring (Fin 3)) :
    0 < pathMatrix n x x := by
  have h : pathStep x (pathSeedBack x (⟨0, hn⟩, 0, 0)) = x := by
    refine eq_of_pathCoord_eq fun k ↦ ?_
    rw [pathCoord_pathStep, pathSeedBack_fst, seedVal_pathSeedBack]
    split_ifs with hk
    · rw [hk]
    · rfl
  have := pathMatrix_pathStep_pos x (pathSeedBack x (⟨0, hn⟩, 0, 0))
  rwa [h] at this

/-- The suffix-shift chain is primitive. -/
theorem isPrimitive_pathMatrix (hn : 1 ≤ n) : (pathMatrix n).IsPrimitive := by
  refine isPrimitive_of_connected (pathGraph_connected hn)
    (isStochasticMatrix_pathMatrix hn).nonneg (pathMatrix_self_pos hn) ?_
  rintro x _ ⟨-, θ, rfl⟩
  exact pathMatrix_pathStep_pos x θ

end PathGap

/-! ### Flips -/

section Flip

/-- The colors of a coloring of the path, indexed by `ℕ` and zero past the end. -/
def pathCol (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) : Fin 3 :=
  if h : k < n then x (pcell ⟨k, h⟩) else 0

private lemma pathCol_of_lt (x : (rectGridGraph 1 n).Coloring (Fin 3)) {k : ℕ} (h : k < n) :
    pathCol x k = x (pcell ⟨k, h⟩) := dite_eq_left h

/-- The coordinates of a coloring of the path, indexed by `ℕ` and zero past the end. -/
def pathVec (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) : Fin 3 :=
  if h : k < n then pathCoord x ⟨k, h⟩ else 0

/-- In range, `pathVec` agrees with `pathCoord`. -/
lemma pathVec_val (x : (rectGridGraph 1 n).Coloring (Fin 3)) (j : Fin n) :
    pathVec x j.val = pathCoord x j := by
  rw [pathVec, dite_eq_left j.isLt]

private lemma eq_of_pathVec_eq {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
    (h : ∀ k, pathVec x k = pathVec y k) : x = y :=
  eq_of_pathCoord_eq fun j ↦ by rw [← pathVec_val, ← pathVec_val, h]

/-- The coordinates in terms of the colors. -/
lemma pathVec_eq_pathCol (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) :
    pathVec x k = if k < n then (if k = 0 then pathCol x 0 else pathCol x k - pathCol x (k - 1))
      else 0 := by
  unfold pathVec
  split_ifs with h h0
  · rw [pathCoord, dite_eq_left h0, pathCol_of_lt x (by omega)]
    congr 2
    ext
    exact h0
  · rw [pathCoord, dite_eq_right h0, pathCol_of_lt x h, pathCol_of_lt x (by omega)]
  · rfl

/-- Consecutive cells have different colors. -/
lemma pathCol_succ_ne (x : (rectGridGraph 1 n).Coloring (Fin 3)) {k : ℕ} (h : k + 1 < n) :
    pathCol x (k + 1) ≠ pathCol x k := by
  rw [pathCol_of_lt x h, pathCol_of_lt x (by omega)]
  refine x.valid ?_
  rw [rectGridGraph_one_adj]
  simp [pcell]

/-- The cell whose color a flip avoids besides the old color: the cell before, or the second
cell for the first one. -/
def flipNb (i : ℕ) : ℕ := if i = 0 then 1 else i - 1

/-- The color a flip at cell `i` tries to put there: the third color besides those of `i` and
`flipNb i`. -/
def flipCol (x : (rectGridGraph 1 n).Coloring (Fin 3)) (i : ℕ) : Fin 3 :=
  -(pathCol x i + pathCol x (flipNb i))

/-- A *flip* at cell `i`: the Glauber move that recolors `i` with `flipCol x i` if allowed. Out
of range, and on paths with fewer than two cells, it does nothing. -/
def pathFlip (x : (rectGridGraph 1 n).Coloring (Fin 3)) (i : ℕ) :
    (rectGridGraph 1 n).Coloring (Fin 3) :=
  if h : i < n ∧ 2 ≤ n then glauberStep x (pcell ⟨i, h.left⟩) (flipCol x i) else x

/-- Out of range, or on a path with fewer than two cells, `pathFlip` does nothing. -/
lemma pathFlip_of_not (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ}
    (h : ¬ (i < n ∧ 2 ≤ n)) : pathFlip x i = x := by
  rw [pathFlip, dite_eq_right h]

/-- The neighbours of a cell of the path are the cells before and after it. -/
lemma forall_adj_pcell_iff (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ} (hi : i < n)
    (k : Fin 3) :
    (∀ w, (rectGridGraph 1 n).Adj (pcell ⟨i, hi⟩) w → k ≠ x w) ↔
      ((1 ≤ i → k ≠ pathCol x (i - 1)) ∧ (i + 1 < n → k ≠ pathCol x (i + 1))) := by
  constructor
  · intro h
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [pathCol_of_lt x (by omega)]
      exact h _ (by rw [rectGridGraph_one_adj]; simp only [pcell]; omega)
    · rw [pathCol_of_lt x h2]
      exact h _ (by rw [rectGridGraph_one_adj]; left; rfl)
  · rintro ⟨h1, h2⟩ w hw
    rw [rectGridGraph_one_adj] at hw
    simp only [pcell] at hw
    rcases hw with hw | hw
    · have hw' : w = pcell ⟨i + 1, by omega⟩ := (eq_pcell w).trans (by
        congr 1; ext; simp only; omega)
      rw [hw', ← pathCol_of_lt x]
      exact h2 (by omega)
    · have hw' : w = pcell ⟨i - 1, by omega⟩ := (eq_pcell w).trans (by
        congr 1; ext; simp only; omega)
      rw [hw', ← pathCol_of_lt x]
      exact h1 (by omega)

/-- A flip keeps every other cell. -/
lemma pathCol_pathFlip_of_ne (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i k : ℕ} (hk : k ≠ i) :
    pathCol (pathFlip x i) k = pathCol x k := by
  unfold pathFlip
  split_ifs with h
  · unfold pathCol
    split_ifs with hkn
    · rw [glauberStep_apply]
      split_ifs with h1 h2
      · exact absurd (congrArg (fun u ↦ u.snd.val) h2) (by simpa [pcell] using hk)
      · rfl
      · rfl
    · rfl
  · rfl

/-- An allowed flip recolors its cell. -/
lemma pathCol_pathFlip_self_of_acc (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ}
    (hi : i < n) (hn : 2 ≤ n)
    (hacc : (1 ≤ i → flipCol x i ≠ pathCol x (i - 1)) ∧
      (i + 1 < n → flipCol x i ≠ pathCol x (i + 1))) :
    pathCol (pathFlip x i) i = flipCol x i := by
  rw [pathFlip, dite_eq_left ⟨hi, hn⟩, pathCol_of_lt _ hi, glauberStep_apply,
    ite_eq_left ((forall_adj_pcell_iff x hi _).mpr hacc), ite_eq_left rfl]

/-- A forbidden flip does nothing. -/
private lemma pathCol_pathFlip_self_of_not_acc (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ}
    (hi : i < n)
    (hacc : ¬ ((1 ≤ i → flipCol x i ≠ pathCol x (i - 1)) ∧
      (i + 1 < n → flipCol x i ≠ pathCol x (i + 1)))) :
    pathCol (pathFlip x i) i = pathCol x i := by
  unfold pathFlip
  split_ifs with h
  · rw [pathCol_of_lt _ hi, pathCol_of_lt _ hi, glauberStep_apply,
      ite_eq_right (fun h' ↦ hacc ((forall_adj_pcell_iff x hi _).mp h'))]
  · rfl

private lemma flip_key_mid (a b c : Fin 3) (hb : b ≠ a) (hc : c ≠ b) :
    ((if -(b + a) ≠ a ∧ -(b + a) ≠ c then -(b + a) else b) - a = c - b) ∧
      (c - (if -(b + a) ≠ a ∧ -(b + a) ≠ c then -(b + a) else b) = b - a) := by
  revert a b c
  decide

private lemma flip_key_last (a b : Fin 3) (hb : b ≠ a) :
    -(b + a) - a = -(b - a) ∧ -(b + a) ≠ a := by
  revert a b
  decide

private lemma flip_key_first (a b : Fin 3) (hb : b ≠ a) :
    -(a + b) = a - (b - a) ∧ b - -(a + b) = -(b - a) ∧ -(a + b) ≠ b := by
  revert a b
  decide

/-- An interior flip swaps the two coordinates at its cell. -/
theorem pathVec_pathFlip_mid (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i + 1 < n) (k : ℕ) :
    pathVec (pathFlip x i) k = pathVec x (Equiv.swap i (i + 1) k) := by
  set a := pathCol x (i - 1)
  set b := pathCol x i
  set c := pathCol x (i + 1)
  have hb : b ≠ a := by
    have h := pathCol_succ_ne x (k := i - 1) (by omega)
    rwa [Nat.sub_add_cancel hi1] at h
  have hc : c ≠ b := pathCol_succ_ne x hi2
  have hF : flipCol x i = -(b + a) := by
    rw [flipCol, flipNb, ite_eq_right (by omega)]
  have hv : pathCol (pathFlip x i) i =
      if -(b + a) ≠ a ∧ -(b + a) ≠ c then -(b + a) else b := by
    by_cases hacc : -(b + a) ≠ a ∧ -(b + a) ≠ c
    · rw [ite_eq_left hacc, pathCol_pathFlip_self_of_acc x (by omega) (by omega)
        ⟨fun _ ↦ hF ▸ hacc.left, fun _ ↦ hF ▸ hacc.right⟩, hF]
    · rw [ite_eq_right hacc, pathCol_pathFlip_self_of_not_acc x (by omega)
        (fun h ↦ hacc ⟨hF ▸ h.left hi1, hF ▸ h.right hi2⟩)]
  have key := flip_key_mid a b c hb hc
  by_cases hki : k = i
  · rw [hki, Equiv.swap_apply_left, pathVec_eq_pathCol, pathVec_eq_pathCol]
    simp only [show i < n by omega, hi2, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, Nat.add_sub_cancel]
    rw [pathCol_pathFlip_of_ne x (show i - 1 ≠ i by omega), hv]
    exact key.left
  by_cases hki' : k = i + 1
  · rw [hki', Equiv.swap_apply_right, pathVec_eq_pathCol, pathVec_eq_pathCol]
    simp only [show i < n by omega, hi2, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega,
      ↓reduceIte, Nat.add_sub_cancel]
    rw [pathCol_pathFlip_of_ne x (show i + 1 ≠ i by omega), hv]
    exact key.right
  rw [Equiv.swap_apply_of_ne_of_ne hki hki', pathVec_eq_pathCol, pathVec_eq_pathCol]
  simp only [pathCol_pathFlip_of_ne x hki, pathCol_pathFlip_of_ne x (show k - 1 ≠ i by omega),
    pathCol_pathFlip_of_ne x (show 0 ≠ i by omega)]

/-- The flip at the last cell negates the last coordinate. -/
theorem pathVec_pathFlip_last (x : (rectGridGraph 1 n).Coloring (Fin 3)) (hn : 2 ≤ n) (k : ℕ) :
    pathVec (pathFlip x (n - 1)) k = if k = n - 1 then -pathVec x k else pathVec x k := by
  set a := pathCol x (n - 2)
  set b := pathCol x (n - 1)
  have hb : b ≠ a := by
    have h := pathCol_succ_ne x (k := n - 2) (by omega)
    rwa [show n - 2 + 1 = n - 1 by omega] at h
  have key := flip_key_last a b hb
  have hF : flipCol x (n - 1) = -(b + a) := by
    rw [flipCol, flipNb, ite_eq_right (by omega), show n - 1 - 1 = n - 2 by omega]
  have hv : pathCol (pathFlip x (n - 1)) (n - 1) = -(b + a) := by
    rw [pathCol_pathFlip_self_of_acc x (by omega) hn, hF]
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by omega)⟩
    rw [hF, show n - 1 - 1 = n - 2 by omega]
    exact key.right
  by_cases hk : k = n - 1
  · rw [hk, pathVec_eq_pathCol, pathVec_eq_pathCol]
    simp only [show n - 1 < n by omega, show n - 1 ≠ 0 by omega, ↓reduceIte]
    rw [hv, pathCol_pathFlip_of_ne x (by omega : n - 1 - 1 ≠ n - 1),
      (by omega : n - 1 - 1 = n - 2)]
    exact key.left
  rw [ite_eq_right hk, pathVec_eq_pathCol, pathVec_eq_pathCol]
  by_cases hkn : k < n
  · simp only [pathCol_pathFlip_of_ne x hk,
      pathCol_pathFlip_of_ne x (show k - 1 ≠ n - 1 by omega),
      pathCol_pathFlip_of_ne x (show 0 ≠ n - 1 by omega)]
  · simp only [hkn, ↓reduceIte]

/-- The flip at the first cell subtracts the second coordinate from the first and negates the
second. -/
theorem pathVec_pathFlip_first (x : (rectGridGraph 1 n).Coloring (Fin 3)) (hn : 2 ≤ n) (k : ℕ) :
    pathVec (pathFlip x 0) k = if k = 0 then pathVec x 0 - pathVec x 1
      else if k = 1 then -pathVec x 1 else pathVec x k := by
  set a := pathCol x 0
  set b := pathCol x 1
  have hb : b ≠ a := pathCol_succ_ne x (k := 0) (by omega)
  have key := flip_key_first a b hb
  have hF : flipCol x 0 = -(a + b) := by
    rw [flipCol, flipNb, ite_eq_left rfl]
  have hv : pathCol (pathFlip x 0) 0 = -(a + b) := by
    rw [pathCol_pathFlip_self_of_acc x (by omega) hn, hF]
    exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ key.right.right⟩
  have h0 : pathVec x 0 = a := by
    rw [pathVec_eq_pathCol, ite_eq_left (by omega), ite_eq_left rfl]
  have h1 : pathVec x 1 = b - a := by
    rw [pathVec_eq_pathCol, ite_eq_left (by omega), ite_eq_right (by omega)]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl, h0, h1, pathVec_eq_pathCol, ite_eq_left (by omega), ite_eq_left rfl, hv]
    exact key.left
  by_cases hk1 : k = 1
  · subst hk1
    rw [ite_eq_right hk0, ite_eq_left rfl, h1, pathVec_eq_pathCol, ite_eq_left (by omega),
      ite_eq_right (by omega), pathCol_pathFlip_of_ne x (show 1 ≠ 0 by omega), Nat.sub_self, hv]
    exact key.right.left
  rw [ite_eq_right hk0, ite_eq_right hk1, pathVec_eq_pathCol, pathVec_eq_pathCol]
  simp only [hk0, ↓reduceIte, pathCol_pathFlip_of_ne x hk0,
    pathCol_pathFlip_of_ne x (show k - 1 ≠ 0 by omega)]

/-- Flips are involutions. -/
theorem pathFlip_pathFlip (x : (rectGridGraph 1 n).Coloring (Fin 3)) (i : ℕ) :
    pathFlip (pathFlip x i) i = x := by
  by_cases h : i < n ∧ 2 ≤ n
  · obtain ⟨hi, hn⟩ := h
    refine eq_of_pathVec_eq fun k ↦ ?_
    by_cases h0 : i = 0
    · subst h0
      rw [pathVec_pathFlip_first _ hn, pathVec_pathFlip_first _ hn, pathVec_pathFlip_first _ hn,
        pathVec_pathFlip_first _ hn]
      split_ifs <;> simp_all
    by_cases hl : i = n - 1
    · subst hl
      rw [pathVec_pathFlip_last _ hn, pathVec_pathFlip_last _ hn]
      split_ifs with hk
      · rw [neg_neg]
      · rfl
    · rw [pathVec_pathFlip_mid _ (by omega) (by omega),
        pathVec_pathFlip_mid _ (by omega) (by omega), Equiv.swap_apply_self]
  · rw [pathFlip_of_not x h, pathFlip_of_not x h]

/-- For each index `i`, the flip `x ↦ pathFlip x i` is injective. -/
lemma pathFlip_injective (i : ℕ) :
    Function.Injective (fun x : (rectGridGraph 1 n).Coloring (Fin 3) ↦ pathFlip x i) :=
  fun x y h ↦ by
    rw [← pathFlip_pathFlip x i, ← pathFlip_pathFlip y i]
    exact congrArg (pathFlip · i) h

/-- A flip changes at most its own cell. -/
lemma pathFlip_apply_of_ne (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ}
    {u : Fin 1 × Fin n} (hu : u.snd.val ≠ i) : pathFlip x i u = x u := by
  have h := pathCol_pathFlip_of_ne x hu
  rwa [pathCol_of_lt _ u.snd.isLt, pathCol_of_lt _ u.snd.isLt, ← eq_pcell] at h

end Flip

/-! ### Routes of flips for the moves of the suffix-shift chain -/

section Route

/-- The transposition of `i` and `i + 1`. -/
def adjSwap (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

/-- A run of interior flips permutes the coordinates. -/
theorem pathVec_foldl_mid (L : List ℕ) (hL : ∀ i ∈ L, 1 ≤ i ∧ i + 1 < n)
    (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) :
    pathVec (L.foldl pathFlip x) k = pathVec x ((L.map adjSwap).prod k) := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    have hi := hL i (by simp)
    rw [List.foldl_cons, ih (fun j hj ↦ hL j (List.mem_cons_of_mem i hj)),
      pathVec_pathFlip_mid x hi.left hi.right, List.map_cons, List.prod_cons,
      Equiv.Perm.mul_apply]
    rfl

/-- The flips at `j, j + 1, …, j + l - 1` carry the coordinate at `j` to `j + l`. -/
private lemma prod_map_adjSwap_range' (j l : ℕ) :
    ((List.range' j l).map adjSwap).prod (j + l) = j := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      (by omega : j + (l + 1) = j + 1 + l), ih, adjSwap, Equiv.swap_apply_right]

private lemma prod_map_adjSwap_reverse (L : List ℕ) :
    (L.reverse.map adjSwap).prod = ((L.map adjSwap).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      _root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

/-- The flips that carry coordinate `j` to the last cell, flip it there and carry it back. -/
@[expose] def negRoute (n j : ℕ) : List ℕ :=
  List.range' j (n - 1 - j) ++ [n - 1] ++ (List.range' j (n - 1 - j)).reverse

/-- The route `ProbabilityTheory.negRoute` negates coordinate `j` and keeps the others. -/
theorem pathVec_foldl_negRoute (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n)
    (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) :
    pathVec ((negRoute n j).foldl pathFlip x) k = if k = j then -pathVec x k else pathVec x k := by
  have hL : ∀ i ∈ List.range' j (n - 1 - j), 1 ≤ i ∧ i + 1 < n := fun i hi ↦ by
    rw [List.mem_range'_1] at hi
    omega
  have hLr : ∀ i ∈ (List.range' j (n - 1 - j)).reverse, 1 ≤ i ∧ i + 1 < n :=
    fun i hi ↦ hL i (List.mem_reverse.mp hi)
  have hσ : ((List.range' j (n - 1 - j)).map adjSwap).prod (n - 1) = j := by
    have h := prod_map_adjSwap_range' j (n - 1 - j)
    rwa [show j + (n - 1 - j) = n - 1 by omega] at h
  have hinv : ∀ m, ((List.range' j (n - 1 - j)).map adjSwap).prod
      (((List.range' j (n - 1 - j)).map adjSwap).prod⁻¹ m) = m := fun m ↦ by
    rw [← Equiv.Perm.mul_apply, _root_.mul_inv_cancel, Equiv.Perm.one_apply]
  rw [negRoute, List.foldl_append, List.foldl_append, pathVec_foldl_mid _ hLr,
    prod_map_adjSwap_reverse, List.foldl_cons, List.foldl_nil, pathVec_pathFlip_last _ hn,
    pathVec_foldl_mid _ hL, hinv]
  simp only [Equiv.Perm.inv_eq_iff_eq, hσ]

/-- The flip at the first cell followed by `ProbabilityTheory.negRoute` at the second. -/
@[expose] def shiftRoute (n : ℕ) : List ℕ := 0 :: negRoute n 1

/-- The route `ProbabilityTheory.shiftRoute` subtracts the second coordinate from the first,
which shifts every color by the same amount. -/
theorem pathVec_foldl_shiftRoute (hn : 2 ≤ n) (x : (rectGridGraph 1 n).Coloring (Fin 3))
    (k : ℕ) : pathVec ((shiftRoute n).foldl pathFlip x) k =
      if k = 0 then pathVec x 0 - pathVec x 1 else pathVec x k := by
  rw [shiftRoute, List.foldl_cons, pathVec_foldl_negRoute hn le_rfl (by omega)]
  simp only [pathVec_pathFlip_first _ hn]
  split_ifs <;> simp_all

/-- The route used for label `k`: nothing, `ProbabilityTheory.negRoute`, or one or two copies of
`ProbabilityTheory.shiftRoute`. -/
@[expose] def pathRoute (n k : ℕ) : List ℕ :=
  if k = 0 then [] else if k < n then negRoute n k else if k = n then shiftRoute n
    else shiftRoute n ++ shiftRoute n

/-- Every route `pathRoute n k` has at most `4 * n + 4` steps. -/
lemma length_pathRoute_le (n k : ℕ) : (pathRoute n k).length ≤ 4 * n + 4 := by
  unfold pathRoute
  split_ifs <;> simp [negRoute, shiftRoute] <;> omega

/-- A move of the suffix-shift chain in coordinates. -/
private lemma pathVec_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) (k : ℕ) :
    pathVec (pathStep x θ) k = if k = θ.fst.val then seedVal θ else pathVec x k := by
  by_cases h : k < n
  · rw [pathVec, dite_eq_left h, pathVec, dite_eq_left h, pathCoord_pathStep]
    simp only [Fin.ext_iff]
  · rw [pathVec, dite_eq_right h, pathVec, dite_eq_right h,
      ite_eq_right (fun e : k = θ.fst.val ↦ h (e ▸ θ.fst.isLt))]

/-- The label of the route for a move: `0` when the move does nothing, the coordinate for a
change of a difference, and `n` or `n + 1` for a change of the first color. -/
@[expose] def pathLabel (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) : ℕ :=
  if θ.fst.val = 0 then
    (if seedVal θ = pathVec x 0 then 0 else if seedVal θ = pathVec x 0 - pathVec x 1 then n
      else n + 1)
  else if seedVal θ = pathVec x θ.fst.val then 0 else θ.fst.val

/-- Route labels are at most `n + 1`. -/
lemma pathLabel_le (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    pathLabel x θ ≤ n + 1 := by
  have := θ.fst.isLt
  unfold pathLabel
  split_ifs <;> omega

private lemma shift_key (c d s : Fin 3) (hd : d ≠ 0) (h1 : s ≠ c) (h2 : s ≠ c - d) :
    s = c - d - d := by
  revert c d s
  decide

private lemma neg_key (s d : Fin 3) (hs : s ≠ 0) (hd : d ≠ 0) (h : s ≠ d) : s = -d := by
  revert s d
  decide

/-- **The routes end where the moves do.** -/
theorem foldl_pathRoute_pathLabel (hn : 2 ≤ n) (x : (rectGridGraph 1 n).Coloring (Fin 3))
    (θ : PathSeed n) : (pathRoute n (pathLabel x θ)).foldl pathFlip x = pathStep x θ := by
  refine eq_of_pathVec_eq fun k ↦ ?_
  rw [pathVec_pathStep]
  have hp1 : pathVec x 1 ≠ 0 := by
    -- `pathVec x 1` is `pathVec x` at the value of the index `1 : Fin n`
    change pathVec x (⟨1, by omega⟩ : Fin n).val ≠ 0
    rw [pathVec_val]
    exact pathCoord_ne_zero x (by simp)
  unfold pathLabel
  by_cases hj : θ.fst.val = 0
  · rw [ite_eq_left hj, hj]
    by_cases h0 : seedVal θ = pathVec x 0
    · rw [ite_eq_left h0]
      simp only [pathRoute, ↓reduceIte, List.foldl_nil]
      split_ifs with hk
      · rw [hk, h0]
      · rfl
    rw [ite_eq_right h0]
    by_cases h1 : seedVal θ = pathVec x 0 - pathVec x 1
    · rw [ite_eq_left h1, pathRoute, ite_eq_right (by omega), ite_eq_right (lt_irrefl n),
        ite_eq_left rfl, pathVec_foldl_shiftRoute hn, h1]
    rw [ite_eq_right h1, pathRoute, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), List.foldl_append]
    simp only [pathVec_foldl_shiftRoute hn, ↓reduceIte, one_ne_zero]
    rw [shift_key _ _ _ hp1 h0 h1]
    split_ifs <;> rfl
  · rw [ite_eq_right hj]
    have hjn := θ.fst.isLt
    have hpj : pathVec x θ.fst.val ≠ 0 := by
      rw [pathVec_val]
      exact pathCoord_ne_zero x hj
    by_cases h0 : seedVal θ = pathVec x θ.fst.val
    · rw [ite_eq_left h0]
      simp only [pathRoute, ↓reduceIte, List.foldl_nil]
      split_ifs with hk
      · rw [hk, h0]
      · rfl
    rw [ite_eq_right h0, pathRoute, ite_eq_right hj, ite_eq_left hjn,
      pathVec_foldl_negRoute hn (by omega) hjn]
    split_ifs with hk
    · rw [hk, neg_key _ _ (seedVal_ne_zero hj) hpj h0]
    · rfl

end Route

/-! ### Edges of a run of moves -/

section Scan

open PaperLib.MarkovChain

variable {S α : Type*}

/-- The steps of `a` followed by a `List.scanl` list start with `(a, b)`. -/
lemma pathEdges_cons_scanl (f : S → α → S) (a b : S) (l : List α) :
    pathEdges (a :: List.scanl f b l) = (a, b) :: pathEdges (List.scanl f b l) := by
  cases l <;> simp [List.scanl_nil, List.scanl_cons]

/-- A `List.scanl` list over `l` has exactly `l.length` steps. -/
lemma length_pathEdges_scanl (f : S → α → S) (x : S) (l : List α) :
    (pathEdges (List.scanl f x l)).length = l.length := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.length_cons, ih, List.length_cons]

/-- Each edge of a run of moves is a move. -/
lemma exists_eq_of_mem_pathEdges_scanl (f : S → α → S) (x : S) (l : List α) {u v : S}
    (h : (u, v) ∈ pathEdges (List.scanl f x l)) : ∃ c, v = f u c := by
  induction l generalizing x with
  | nil => simp at h
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.mem_cons] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c, rfl⟩
    · exact ih _ h

/-- An edge occurs in a run of moves at most as often as the run visits its start. -/
lemma count_pathEdges_scanl_le [DecidableEq S] (f : S → α → S) (x z w : S) (l : List α) :
    (pathEdges (List.scanl f x l)).count (z, w) ≤
      ∑ s ∈ range l.length, if (l.take s).foldl f x = z then 1 else 0 := by
  induction l generalizing x with
  | nil => simp
  | cons c l ih =>
    rw [List.scanl_cons, pathEdges_cons_scanl, List.count_cons, List.length_cons, sum_range_succ']
    simp only [List.take_succ_cons, List.foldl_cons, List.take_zero, List.foldl_nil]
    have h1 : (if ((x, f x c) == (z, w)) = true then 1 else 0) ≤ (if x = z then 1 else 0) := by
      split_ifs with h1 h2 <;> simp_all
    exact Nat.add_le_add (ih (f x c)) h1

/-- A fold of injective moves is injective. -/
lemma foldl_injective (f : S → α → S) (hf : ∀ c, Function.Injective (f · c)) (l : List α) :
    Function.Injective (fun x ↦ l.foldl f x) := by
  induction l with
  | nil => exact fun _ _ h ↦ h
  | cons c l ih => exact fun x y h ↦ hf c (ih h)

end Scan

/-! ### A sharper spectral gap for the suffix-shift chain -/

section PathGapSharp

/-- The seeds whose coordinate lies in a given set: six per coordinate. -/
private lemma card_filter_fst_mem (s : Finset (Fin n)) :
    (univ.filter fun θ : PathSeed n ↦ θ.fst ∈ s).card = 6 * s.card := by
  have h : (univ.filter fun θ : PathSeed n ↦ θ.fst ∈ s) = s ×ˢ univ := by
    ext θ
    simp
  rw [h, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Distinct colorings of the path differ in at least one coordinate. -/
private lemma one_le_pathDist {x y : (rectGridGraph 1 n).Coloring (Fin 3)} (hne : x ≠ y) :
    1 ≤ pathDist x y := by
  obtain ⟨k, hk⟩ : ∃ k, pathCoord x k ≠ pathCoord y k := by
    by_contra h
    push Not at h
    exact hne (eq_of_pathCoord_eq h)
  exact card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩

/-- **Contraction of the suffix-shift chain**: under the grand coupling the number of differing
coordinates shrinks by the factor $1 - 1/n$ in expectation. -/
private theorem sum_pathDist_pathStep_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    (∑ θ : PathSeed n, (pathDist (pathStep x θ) (pathStep y θ) : ℝ)) ≤
      Fintype.card (PathSeed n) * (1 - 1 / n) * pathDist x y := by
  set s := univ.filter fun k ↦ pathCoord x k ≠ pathCoord y k with hs
  have hd : pathDist x y = s.card := rfl
  have hθ : ∀ θ : PathSeed n, (pathDist (pathStep x θ) (pathStep y θ) : ℝ) ≤
      pathDist x y - (if θ.fst ∈ s then 1 else 0) := fun θ ↦ by
    split_ifs with h
    · have h1 := pathDist_pathStep_lt (x := x) (y := y) (θ := θ) (mem_filter.mp h).right
      have h2 : (pathDist (pathStep x θ) (pathStep y θ) : ℝ) + 1 ≤ pathDist x y := by
        exact_mod_cast h1
      linarith
    · have h1 : (pathDist (pathStep x θ) (pathStep y θ) : ℝ) ≤ pathDist x y := by
        exact_mod_cast pathDist_pathStep_le x y θ
      linarith
  have hΘ : (Fintype.card (PathSeed n) : ℝ) = n * 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  calc _ ≤ ∑ θ : PathSeed n, ((pathDist x y : ℝ) - (if θ.fst ∈ s then 1 else 0)) :=
        sum_le_sum fun θ _ ↦ hθ θ
    _ = Fintype.card (PathSeed n) * pathDist x y - 6 * s.card := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_boole, card_filter_fst_mem]
        push_cast
        ring
    _ = _ := by
        rw [hΘ, hd]
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · have : s.card = 0 := by
            have := pathDist_le x y
            rw [hd] at this
            omega
          rw [this, Nat.cast_zero]
          ring
        · have : (n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp

/-- **Mixing of the suffix-shift chain from contraction**: for $n \ge 1$ the worst-case distance
at time $t$ is at most $n (1 - 1/n)^t$. -/
theorem maxTvDist_pathMatrix_le (hn : 1 ≤ n) (t : ℕ) :
    (pathMatrix n).maxTvDist (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) t ≤
      n * (1 - 1 / n) ^ t := by
  have : Nonempty ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    have := nontrivial_coloring (m := 1) (n := n) le_rfl hn
    infer_instance
  have : Nonempty (PathSeed n) := ⟨(⟨0, hn⟩, 0, 0)⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ : (0 : ℝ) ≤ 1 - 1 / n := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hn'
  rw [pathMatrix_def]
  exact maxTvDist_seedMatrix_le_of_contraction
    ((isReversibleMeasure_pathMatrix_uniformDist n).isStationaryMeasure
      (isStochasticMatrix_pathMatrix hn))
    (isProbDist_uniformDist _) (fun _ _ h ↦ one_le_pathDist h) pathDist_le hρ
    sum_pathDist_pathStep_le t

/-- **Relaxation time of the suffix-shift chain**: for $n \ge 2$ it is at most $2 n + 1$. -/
theorem relaxationTime_pathMatrix_le (hn : 2 ≤ n) :
    (pathMatrix n).relaxationTime ≤ 2 * n + 1 := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  have hP := isStochasticMatrix_pathMatrix (n := n) (by omega)
  have hPrim := isPrimitive_pathMatrix (n := n) (by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hρ0 : (0 : ℝ) < 1 - 1 / n := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  have hε : (0 : ℝ) < n * (1 - 1 / n) ^ (2 * n * (n + 1)) := by positivity
  have hlow := relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime hP hPrim
    (isReversibleMeasure_pathMatrix_uniformDist n) (isProbDist_uniformDist _) hε
  have hmix : ((pathMatrix n).mixingTime (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3)))
      (n * (1 - 1 / n) ^ (2 * n * (n + 1))) : ℝ) ≤ 2 * n * (n + 1) := by
    exact_mod_cast Matrix.mixingTime_le_of_le (maxTvDist_pathMatrix_le (by omega) _)
  have hlogρ : Real.log (1 - 1 / n) ≤ -(1 / n) := by
    linarith [Real.log_le_sub_one_of_pos hρ0]
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlogn : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog : (n : ℝ) + 2 ≤ Real.log (2 * (n * (1 - 1 / n) ^ (2 * n * (n + 1))))⁻¹ := by
    rw [Real.log_inv, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity)]
    have hT : (((2 * n * (n + 1) : ℕ) : ℝ)) * Real.log (1 - 1 / n) ≤ -(2 * (n + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hlogρ
        (Nat.cast_nonneg (α := ℝ) (2 * n * (n + 1)))
      have h2 : (((2 * n * (n + 1) : ℕ) : ℝ)) * (-(1 / n)) = -(2 * (n + 1)) := by
        push_cast
        field_simp
      linarith
    linarith
  have hτ1 := one_le_relaxationTime_of_isPrimitive hP hPrim
  have h1 : ((pathMatrix n).relaxationTime - 1) * (n + 2) ≤ 2 * n * (n + 1) :=
    (mul_le_mul_of_nonneg_left hlog (by linarith)).trans (hlow.trans hmix)
  nlinarith

/-- **Spectral gap of the suffix-shift chain**: for $n \ge 2$ its absolute spectral gap is at
least $1 / (2 n + 1)$. -/
theorem inv_two_mul_add_one_le_absSpectralGap_pathMatrix (hn : 2 ≤ n) :
    (2 * n + 1 : ℝ)⁻¹ ≤ (pathMatrix n).absSpectralGap := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  have hgap := absSpectralGap_pos_of_isPrimitive (isStochasticMatrix_pathMatrix (n := n)
    (by omega)) (isPrimitive_pathMatrix (n := n) (by omega))
  have hrel := relaxationTime_pathMatrix_le hn
  rw [relaxationTime_def] at hrel
  rw [inv_le_comm₀ (by positivity) hgap, ← one_div]
  exact hrel

end PathGapSharp

end ProbabilityTheory
