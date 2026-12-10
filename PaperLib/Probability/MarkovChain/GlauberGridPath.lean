/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridCompare

/-!
# Glauber dynamics on $3$-colorings of a path

The $1 \times n$ grid is a path. A proper $3$-coloring of it is determined by the color of the
first cell and the differences between consecutive cells. The *suffix-shift chain* picks one of
these $n$ coordinates uniformly and resamples it, which shifts all colors from that cell on. Its
grand coupling makes the coordinates agree one at a time, so it mixes within $4 n^3 + 1$ steps.
Each of its moves is a run of at most $4 n + 4$ single-cell flips, and a path-comparison argument
transfers its spectral gap to Glauber dynamics, which therefore mixes within $7776 n^9$ steps.

## Main declarations

- `ProbabilityTheory.pathStep`: one move of the suffix-shift chain.
- `ProbabilityTheory.mixingTime_pathMatrix_le`: the suffix-shift chain mixes within
  $\lceil 4 n^3 \rceil + 1$ steps.
- `ProbabilityTheory.pathLoad_pathCmp_le`: the load of the comparison paths.
- `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_le`: Glauber dynamics on the
  $1 \times n$ grid mixes within $7776 n^9$ steps.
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

lemma pcell_snd (i : Fin n) : (pcell i).snd = i := rfl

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
def seedVal (θ : PathSeed n) : Fin 3 :=
  if θ.fst.val = 0 then θ.snd.fst else ⟨θ.snd.snd.val + 1, by omega⟩

lemma seedVal_ne_zero {θ : PathSeed n} (h : θ.fst.val ≠ 0) : seedVal θ ≠ 0 := by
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

lemma pathMatrix_def (n : ℕ) : pathMatrix n = seedMatrix (pathStep (n := n)) := rfl

/-- The seed that undoes a move of the suffix-shift chain. -/
def pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) : PathSeed n :=
  if θ.fst.val = 0 then (θ.fst, pathCoord x θ.fst, θ.snd.snd)
  else (θ.fst, θ.snd.fst, if pathCoord x θ.fst = 1 then 0 else 1)

lemma seedVal_pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    seedVal (pathSeedBack x θ) = pathCoord x θ.fst := by
  by_cases hj : θ.fst.val = 0
  · rw [pathSeedBack, ite_eq_left hj, seedVal, ite_eq_left hj]
  · rw [pathSeedBack, ite_eq_right hj, seedVal, ite_eq_right hj]
    have key : ∀ c : Fin 3, c ≠ 0 →
        (⟨(if c = 1 then (0 : Fin 2) else 1).val + 1, by omega⟩ : Fin 3) = c := by decide
    exact key _ (pathCoord_ne_zero x hj)

lemma pathStep_pathStep_pathSeedBack (x : (rectGridGraph 1 n).Coloring (Fin 3))
    (θ : PathSeed n) : pathStep (pathStep x θ) (pathSeedBack x θ) = x := by
  have hfst : (pathSeedBack x θ).fst = θ.fst := by
    unfold pathSeedBack; split_ifs <;> rfl
  refine eq_of_pathCoord_eq fun k ↦ ?_
  rw [pathCoord_pathStep, pathCoord_pathStep, hfst, seedVal_pathSeedBack]
  split_ifs with h <;> simp [h]

lemma pathSeedBack_aux (b : Fin 2) :
    (if (⟨b.val + 1, by omega⟩ : Fin 3) = 1 then (0 : Fin 2) else 1) = b := by
  fin_cases b <;> rfl

lemma pathSeedBack_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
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

lemma pathDist_self (x : (rectGridGraph 1 n).Coloring (Fin 3)) : pathDist x x = 0 := by
  simp [pathDist]

lemma pathDist_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : pathDist x y ≤ n :=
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

lemma pathDist_pathStep_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    pathDist (pathStep x θ) (pathStep y θ) ≤ pathDist x y :=
  (card_le_card (filter_pathStep_subset x y θ)).trans (card_erase_le)

/-- A seed at a differing coordinate decreases the distance. -/
lemma pathDist_pathStep_lt {x y : (rectGridGraph 1 n).Coloring (Fin 3)} {θ : PathSeed n}
    (h : pathCoord x θ.fst ≠ pathCoord y θ.fst) :
    pathDist (pathStep x θ) (pathStep y θ) < pathDist x y := by
  refine (card_le_card (filter_pathStep_subset x y θ)).trans_lt ?_
  exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- Six of the $6 n$ seeds decrease the distance of two distinct colorings. -/
theorem card_pathDist_ne_ge {x y : (rectGridGraph 1 n).Coloring (Fin 3)} (hne : x ≠ y) :
    (1 / n : ℝ) * Fintype.card (PathSeed n) ≤
      ((univ.filter fun θ : PathSeed n ↦
        pathDist (pathStep x θ) (pathStep y θ) ≠ pathDist x y).card : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, pathCoord x k ≠ pathCoord y k := by
    by_contra h
    push Not at h
    exact hne (eq_of_pathCoord_eq h)
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos k)
  have hcard : 6 ≤ (univ.filter fun θ : PathSeed n ↦
      pathDist (pathStep x θ) (pathStep y θ) ≠ pathDist x y).card := by
    have h := card_le_card_of_injOn (s := (univ : Finset (Fin 3 × Fin 2)))
      (t := univ.filter fun θ : PathSeed n ↦
        pathDist (pathStep x θ) (pathStep y θ) ≠ pathDist x y)
      (fun p ↦ (k, p)) (fun p _ ↦ ?_) (fun p _ q _ h ↦ congrArg Prod.snd h)
    · simpa using h
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      exact (pathDist_pathStep_lt (θ := (k, p)) hk).ne
  have hΘ : (Fintype.card (PathSeed n) : ℝ) = n * 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  rw [hΘ, one_div, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  exact_mod_cast hcard

/-- **Mixing of the suffix-shift chain**: for $n \ge 1$ it mixes to total-variation distance
$1/4$ within $\lceil 4 n^3 \rceil + 1$ steps. -/
theorem mixingTime_pathMatrix_le (hn : 1 ≤ n) :
    (pathMatrix n).mixingTime (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) ≤
      ⌈4 * (n : ℝ) ^ 2 / (1 / n)⌉₊ + 1 := by
  have : Nonempty ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    have := nontrivial_coloring (m := 1) (n := n) le_rfl hn
    infer_instance
  have : Nonempty (PathSeed n) := ⟨(⟨0, hn⟩, 0, 0)⟩
  rw [pathMatrix_def]
  refine mixingTime_seedMatrix_le_of_drift (Φ := pathDist)
    ((isReversibleMeasure_pathMatrix_uniformDist n).isStationaryMeasure
      (isStochasticMatrix_pathMatrix hn))
    (isProbDist_uniformDist _) pathDist_self pathDist_le (fun x y ↦ ?_)
    (fun _ _ h ↦ card_pathDist_ne_ge h) ?_
  · calc (∑ θ, (pathDist (pathStep x θ) (pathStep y θ) : ℝ))
        ≤ ∑ _θ : PathSeed n, (pathDist x y : ℝ) :=
          sum_le_sum fun θ _ ↦ by exact_mod_cast pathDist_pathStep_le x y θ
      _ = _ := by simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity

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

lemma reachable_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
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

lemma pathCoord_pathTowards (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) (j : Fin n) :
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

lemma reachable_pathTowards (x y : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) :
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

/-- The mixing bound of the suffix-shift chain from `ProbabilityTheory.mixingTime_pathMatrix_le`. -/
@[expose] noncomputable def pathMixingBound (n : ℕ) : ℕ := ⌈4 * (n : ℝ) ^ 2 / (1 / n)⌉₊ + 1

lemma pathMixingBound_def (n : ℕ) :
    pathMixingBound n = ⌈4 * (n : ℝ) ^ 2 / (1 / n)⌉₊ + 1 := rfl

/-- The mixing bound of the suffix-shift chain is at most $4 n^3 + 2$. -/
theorem pathMixingBound_le (n : ℕ) : (pathMixingBound n : ℝ) ≤ 4 * (n : ℝ) ^ 3 + 2 := by
  have hx : 4 * (n : ℝ) ^ 2 / (1 / n) = 4 * (n : ℝ) ^ 3 := by
    rw [one_div, div_inv_eq_mul]
    ring
  have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (1 / n) by positivity)
  rw [hx] at hceil
  rw [pathMixingBound_def, hx]
  push_cast
  linarith

/-- **Spectral gap of the suffix-shift chain**: its absolute spectral gap is at least
$1 / (1 + B / \log 2)$, $B$ = `ProbabilityTheory.pathMixingBound`. -/
theorem inv_le_absSpectralGap_pathMatrix (hn : 1 ≤ n) :
    (1 + (pathMixingBound n : ℝ) / Real.log 2)⁻¹ ≤ (pathMatrix n).absSpectralGap := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl hn
  have hP := isStochasticMatrix_pathMatrix hn
  have hPrim := isPrimitive_pathMatrix hn
  have hlow := relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime hP hPrim
    (isReversibleMeasure_pathMatrix_uniformDist n) (isProbDist_uniformDist _)
    (ε := 1 / 4) (by norm_num)
  have hmix : ((pathMatrix n).mixingTime
      (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤ pathMixingBound n := by
    rw [pathMixingBound_def]
    exact_mod_cast mixingTime_pathMatrix_le hn
  have hlog : Real.log (2 * (1 / 4 : ℝ))⁻¹ = Real.log 2 := by norm_num
  rw [hlog] at hlow
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap := absSpectralGap_pos_of_isPrimitive hP hPrim
  have hrel : (pathMatrix n).relaxationTime ≤ 1 + (pathMixingBound n : ℝ) / Real.log 2 := by
    have h1 : ((pathMatrix n).relaxationTime - 1) ≤ (pathMixingBound n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact hlow.trans hmix
    linarith
  rw [relaxationTime_def] at hrel
  rw [inv_le_comm₀ (by positivity) hgap, ← one_div]
  exact hrel

end PathGap

/-! ### Flips -/

section Flip

/-- The colors of a coloring of the path, indexed by `ℕ` and zero past the end. -/
def pathCol (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) : Fin 3 :=
  if h : k < n then x (pcell ⟨k, h⟩) else 0

lemma pathCol_of_lt (x : (rectGridGraph 1 n).Coloring (Fin 3)) {k : ℕ} (h : k < n) :
    pathCol x k = x (pcell ⟨k, h⟩) := dite_eq_left h

/-- The coordinates of a coloring of the path, indexed by `ℕ` and zero past the end. -/
def pathVec (x : (rectGridGraph 1 n).Coloring (Fin 3)) (k : ℕ) : Fin 3 :=
  if h : k < n then pathCoord x ⟨k, h⟩ else 0

lemma pathVec_val (x : (rectGridGraph 1 n).Coloring (Fin 3)) (j : Fin n) :
    pathVec x j.val = pathCoord x j := by
  rw [pathVec, dite_eq_left j.isLt]

lemma eq_of_pathVec_eq {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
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

lemma flipNb_lt {i : ℕ} (hi : i < n) (hn : 2 ≤ n) : flipNb i < n := by
  unfold flipNb
  split_ifs <;> omega

/-- The color a flip at cell `i` tries to put there: the third color besides those of `i` and
`flipNb i`. -/
def flipCol (x : (rectGridGraph 1 n).Coloring (Fin 3)) (i : ℕ) : Fin 3 :=
  -(pathCol x i + pathCol x (flipNb i))

/-- A *flip* at cell `i`: the Glauber move that recolors `i` with `flipCol x i` if allowed. Out
of range, and on paths with fewer than two cells, it does nothing. -/
def pathFlip (x : (rectGridGraph 1 n).Coloring (Fin 3)) (i : ℕ) :
    (rectGridGraph 1 n).Coloring (Fin 3) :=
  if h : i < n ∧ 2 ≤ n then glauberStep x (pcell ⟨i, h.left⟩) (flipCol x i) else x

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
lemma pathCol_pathFlip_self_of_not_acc (x : (rectGridGraph 1 n).Coloring (Fin 3)) {i : ℕ}
    (hi : i < n)
    (hacc : ¬ ((1 ≤ i → flipCol x i ≠ pathCol x (i - 1)) ∧
      (i + 1 < n → flipCol x i ≠ pathCol x (i + 1)))) :
    pathCol (pathFlip x i) i = pathCol x i := by
  unfold pathFlip
  split_ifs with h
  · rw [pathCol_of_lt _ hi, pathCol_of_lt _ hi, glauberStep_apply,
      ite_eq_right (fun h' ↦ hacc ((forall_adj_pcell_iff x hi _).mp h'))]
  · rfl

lemma flip_key_mid (a b c : Fin 3) (hb : b ≠ a) (hc : c ≠ b) :
    ((if -(b + a) ≠ a ∧ -(b + a) ≠ c then -(b + a) else b) - a = c - b) ∧
      (c - (if -(b + a) ≠ a ∧ -(b + a) ≠ c then -(b + a) else b) = b - a) := by
  revert a b c
  decide

lemma flip_key_last (a b : Fin 3) (hb : b ≠ a) : -(b + a) - a = -(b - a) ∧ -(b + a) ≠ a := by
  revert a b
  decide

lemma flip_key_first (a b : Fin 3) (hb : b ≠ a) :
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
lemma prod_map_adjSwap_range' (j l : ℕ) : ((List.range' j l).map adjSwap).prod (j + l) = j := by
  induction l generalizing j with
  | zero => simp
  | succ l ih =>
    rw [List.range'_succ, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
      (by omega : j + (l + 1) = j + 1 + l), ih, adjSwap, Equiv.swap_apply_right]

lemma prod_map_adjSwap_reverse (L : List ℕ) :
    (L.reverse.map adjSwap).prod = ((L.map adjSwap).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      _root_.mul_inv_rev, adjSwap, Equiv.swap_inv]

/-- The flips that carry coordinate `j` to the last cell, flip it there and carry it back. -/
def negRoute (n j : ℕ) : List ℕ :=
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
def shiftRoute (n : ℕ) : List ℕ := 0 :: negRoute n 1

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
def pathRoute (n k : ℕ) : List ℕ :=
  if k = 0 then [] else if k < n then negRoute n k else if k = n then shiftRoute n
    else shiftRoute n ++ shiftRoute n

lemma length_pathRoute_le (n k : ℕ) : (pathRoute n k).length ≤ 4 * n + 4 := by
  unfold pathRoute
  split_ifs <;> simp [negRoute, shiftRoute] <;> omega

/-- A move of the suffix-shift chain in coordinates. -/
lemma pathVec_pathStep (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) (k : ℕ) :
    pathVec (pathStep x θ) k = if k = θ.fst.val then seedVal θ else pathVec x k := by
  by_cases h : k < n
  · rw [pathVec, dite_eq_left h, pathVec, dite_eq_left h, pathCoord_pathStep]
    simp only [Fin.ext_iff]
  · rw [pathVec, dite_eq_right h, pathVec, dite_eq_right h,
      ite_eq_right (fun e : k = θ.fst.val ↦ h (e ▸ θ.fst.isLt))]

/-- The label of the route for a move: `0` when the move does nothing, the coordinate for a
change of a difference, and `n` or `n + 1` for a change of the first color. -/
def pathLabel (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) : ℕ :=
  if θ.fst.val = 0 then
    (if seedVal θ = pathVec x 0 then 0 else if seedVal θ = pathVec x 0 - pathVec x 1 then n
      else n + 1)
  else if seedVal θ = pathVec x θ.fst.val then 0 else θ.fst.val

lemma pathLabel_le (x : (rectGridGraph 1 n).Coloring (Fin 3)) (θ : PathSeed n) :
    pathLabel x θ ≤ n + 1 := by
  have := θ.fst.isLt
  unfold pathLabel
  split_ifs <;> omega

lemma shift_key (c d s : Fin 3) (hd : d ≠ 0) (h1 : s ≠ c) (h2 : s ≠ c - d) : s = c - d - d := by
  revert c d s
  decide

lemma neg_key (s d : Fin 3) (hs : s ≠ 0) (hd : d ≠ 0) (h : s ≠ d) : s = -d := by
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

lemma pathEdges_cons_scanl (f : S → α → S) (a b : S) (l : List α) :
    pathEdges (a :: List.scanl f b l) = (a, b) :: pathEdges (List.scanl f b l) := by
  cases l <;> simp [List.scanl_nil, List.scanl_cons]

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

/-! ### The load of the routes -/

section Load

open PaperLib.MarkovChain

open Classical in
/-- The label of the route used for a pair: the label of a seed that moves `x` to `y`, if any. -/
noncomputable def cmpLabel (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : ℕ :=
  if h : ∃ θ, pathStep x θ = y then pathLabel x h.choose else 0

open Classical in
/-- The comparison path of a pair: the colorings along the route of flips for a move of the
suffix-shift chain, and the two-point list otherwise. -/
noncomputable def pathCmp (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    List ((rectGridGraph 1 n).Coloring (Fin 3)) :=
  if ∃ θ, pathStep x θ = y then List.scanl pathFlip x (pathRoute n (cmpLabel x y)) else [x, y]

lemma cmpLabel_le (x y : (rectGridGraph 1 n).Coloring (Fin 3)) : cmpLabel x y ≤ n + 1 := by
  unfold cmpLabel
  split_ifs
  · exact pathLabel_le _ _
  · omega

lemma foldl_pathRoute_cmpLabel (hn : 2 ≤ n) {x y : (rectGridGraph 1 n).Coloring (Fin 3)}
    (h : ∃ θ, pathStep x θ = y) : (pathRoute n (cmpLabel x y)).foldl pathFlip x = y := by
  rw [cmpLabel, dite_eq_left h, foldl_pathRoute_pathLabel hn, h.choose_spec]

lemma pathCmp_head? (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    (pathCmp x y).head? = some x := by
  unfold pathCmp
  split_ifs
  · exact List.head?_scanl
  · rfl

lemma pathCmp_getLast? (hn : 2 ≤ n) (x y : (rectGridGraph 1 n).Coloring (Fin 3)) :
    (pathCmp x y).getLast? = some y := by
  unfold pathCmp
  split_ifs with h
  · rw [List.getLast?_scanl, foldl_pathRoute_cmpLabel hn h]
  · rfl

/-- A flip that changes a coloring is an edge of the recoloring graph. -/
lemma glauberGraph_adj_pathFlip {z : (rectGridGraph 1 n).Coloring (Fin 3)} {c : ℕ}
    (h : z ≠ pathFlip z c) : (glauberGraph 1 n).Adj z (pathFlip z c) := by
  have hc : c < n := by
    by_contra hc
    exact h (pathFlip_of_not z (fun h' ↦ hc h'.left)).symm
  refine ⟨pcell ⟨c, hc⟩, fun hv ↦ h (DFunLike.ext _ _ fun u ↦ ?_), fun u hu ↦ ?_⟩
  · by_cases hu : u.snd.val = c
    · rw [eq_pcell u, show u.snd = ⟨c, hc⟩ from Fin.ext hu, hv]
    · exact (pathFlip_apply_of_ne z hu).symm
  · refine (pathFlip_apply_of_ne z fun h' ↦ hu ?_).symm
    rw [eq_pcell u]
    exact congrArg pcell (Fin.ext h')

/-- The pairs whose route visits `z` after `s` flips. -/
noncomputable def cmpVisits (z : (rectGridGraph 1 n).Coloring (Fin 3)) (s : ℕ) :
    Finset ((rectGridGraph 1 n).Coloring (Fin 3) × (rectGridGraph 1 n).Coloring (Fin 3)) :=
  univ.filter fun xy ↦ (∃ θ, pathStep xy.fst θ = xy.snd) ∧
    s < (pathRoute n (cmpLabel xy.fst xy.snd)).length ∧
    ((pathRoute n (cmpLabel xy.fst xy.snd)).take s).foldl pathFlip xy.fst = z

/-- At most $n + 2$ routes visit a coloring after a given number of flips: the label determines
the route, the route and the visit determine the start, and the start determines the end. -/
theorem card_cmpVisits_le (hn : 2 ≤ n) (z : (rectGridGraph 1 n).Coloring (Fin 3)) (s : ℕ) :
    (cmpVisits z s).card ≤ n + 2 := by
  have h := card_le_card_of_injOn (s := cmpVisits z s) (t := range (n + 2))
    (fun xy ↦ cmpLabel xy.fst xy.snd)
    (fun xy _ ↦ mem_range.mpr (Nat.lt_succ_of_le (cmpLabel_le _ _))) ?_
  · simpa using h
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' hl
  simp only [cmpVisits, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy hxy'
  simp only at hl
  have hx : x = x' := foldl_injective pathFlip pathFlip_injective _
    (show ((pathRoute n (cmpLabel x y)).take s).foldl pathFlip x =
      ((pathRoute n (cmpLabel x y)).take s).foldl pathFlip x' by
      rw [hxy.right.right, hl, hxy'.right.right])
  subst hx
  have hy := foldl_pathRoute_cmpLabel hn hxy.left
  rw [hl, foldl_pathRoute_cmpLabel hn hxy'.left] at hy
  rw [hy]

open Classical in
/-- The comparison path of a move is its run of flips. -/
lemma pathCmp_of_exists {x y : (rectGridGraph 1 n).Coloring (Fin 3)} (h : ∃ θ, pathStep x θ = y) :
    pathCmp x y = List.scanl pathFlip x (pathRoute n (cmpLabel x y)) := by
  rw [pathCmp, ite_eq_left h]

open Classical in
/-- **Total visits**: the comparison paths of all moves together use a step $(z, w)$ of Glauber
dynamics at most $(4 n + 4)(n + 2)$ times, and never use a pair that is not a step. -/
theorem sum_count_pathCmp_le (hn : 2 ≤ n) {z w : (rectGridGraph 1 n).Coloring (Fin 3)}
    (hzw : z ≠ w) :
    ∑ x, ∑ y, (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0) ≤
      if (glauberGraph 1 n).Adj z w then (4 * n + 4) * (n + 2) else 0 := by
  split_ifs with hadj
  · have hxy : ∀ x y, (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w)
        else 0) ≤ ∑ s ∈ range (4 * n + 4), if (x, y) ∈ cmpVisits z s then 1 else 0 := by
      intro x y
      split_ifs with h
      · rw [pathCmp_of_exists h]
        refine (count_pathEdges_scanl_le _ _ _ _ _).trans ?_
        refine le_of_eq_of_le (sum_congr rfl fun s hs ↦ ?_)
          (sum_le_sum_of_subset (range_subset_range.mpr (length_pathRoute_le n _)))
        rw [mem_range] at hs
        simp only [cmpVisits, mem_filter, mem_univ, true_and, h, hs]
      · exact Nat.zero_le _
    calc _ ≤ ∑ x, ∑ y, ∑ s ∈ range (4 * n + 4), if (x, y) ∈ cmpVisits z s then 1 else 0 :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hxy x y
      _ = ∑ s ∈ range (4 * n + 4), (cmpVisits z s).card := by
          rw [← Fintype.sum_prod_type', sum_comm]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [sum_boole]
          simp
      _ ≤ ∑ _s ∈ range (4 * n + 4), (n + 2) := sum_le_sum fun s _ ↦ card_cmpVisits_le hn z s
      _ = _ := by simp
  · refine le_of_eq (sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ ?_)
    split_ifs with h
    · rw [List.count_eq_zero]
      intro hmem
      rw [pathCmp_of_exists h] at hmem
      obtain ⟨c, rfl⟩ := exists_eq_of_mem_pathEdges_scanl _ _ _ hmem
      exact hadj (glauberGraph_adj_pathFlip hzw)
    · rfl

open Classical in
/-- **The load bound** for the path: with the comparison paths `ProbabilityTheory.pathCmp`, the
load of the suffix-shift chain through a step of Glauber dynamics is at most
$3 n (4 n + 4)^2 (n + 2)$ times the Glauber flow through it. -/
theorem pathLoad_pathCmp_le (hn : 2 ≤ n) {z w : (rectGridGraph 1 n).Coloring (Fin 3)}
    (hzw : z ≠ w) :
    pathLoad (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (pathMatrix n) pathCmp z w ≤
      (3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) *
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3)) z *
          glauberGridColoringMatrix 1 n 3 z w) := by
  set S := ∑ x, ∑ y, (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card *
    ((pathEdges (pathCmp x y)).length * (pathEdges (pathCmp x y)).count (z, w)) with hSdef
  have hload : pathLoad (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (pathMatrix n)
      pathCmp z w = (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ /
        Fintype.card (PathSeed n) * (S : ℝ) := by
    simp only [hSdef, pathLoad_def, uniformDist_apply, pathMatrix_def, seedMatrix_apply]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    ring
  have hterm : ∀ x y, (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card *
      ((pathEdges (pathCmp x y)).length * (pathEdges (pathCmp x y)).count (z, w)) ≤
      Fintype.card (PathSeed n) * ((4 * n + 4) *
        (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) := by
    intro x y
    by_cases h : ∃ θ, pathStep x θ = y
    · rw [ite_eq_left h]
      refine Nat.mul_le_mul (card_filter_le _ _) (Nat.mul_le_mul_right _ ?_)
      rw [pathCmp_of_exists h, length_pathEdges_scanl]
      exact length_pathRoute_le n _
    · have h0 : (univ.filter fun θ : PathSeed n ↦ pathStep x θ = y).card = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun θ _ hθ ↦ h ⟨θ, hθ⟩)
      rw [h0, zero_mul]
      exact Nat.zero_le _
  have hS : S ≤ Fintype.card (PathSeed n) * ((4 * n + 4) *
      (if (glauberGraph 1 n).Adj z w then (4 * n + 4) * (n + 2) else 0)) := by
    calc S ≤ ∑ x, ∑ y, Fintype.card (PathSeed n) * ((4 * n + 4) *
          (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hterm x y
      _ = Fintype.card (PathSeed n) * ((4 * n + 4) * ∑ x, ∑ y,
          (if ∃ θ, pathStep x θ = y then (pathEdges (pathCmp x y)).count (z, w) else 0)) := by
          simp only [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_count_pathCmp_le hn hzw))
  have hΘ : (Fintype.card (PathSeed n) : ℝ) = n * 6 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [hload, uniformDist_apply]
  by_cases hadj : (glauberGraph 1 n).Adj z w
  · have hP := le_glauberGridColoringMatrix_of_adj hadj
    rw [ite_eq_left hadj] at hS
    have hS' : (S : ℝ) ≤ n * 6 * ((4 * n + 4) * ((4 * n + 4) * (n + 2))) := by
      rw [← hΘ]
      exact_mod_cast hS
    calc _ ≤ (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ /
          Fintype.card (PathSeed n) * (n * 6 * ((4 * n + 4) * ((4 * n + 4) * (n + 2)))) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
      _ = (3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) *
          ((Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ *
            (1 / ((1 * n * 3 : ℕ) : ℝ))) := by
          rw [hΘ]
          push_cast
          field_simp
      _ ≤ _ := by gcongr
  · rw [ite_eq_right hadj, mul_zero, mul_zero] at hS
    have hS0 : S = 0 := by omega
    rw [hS0, Nat.cast_zero, mul_zero]
    have hP : 0 ≤ glauberGridColoringMatrix 1 n 3 z w := by
      rw [glauberGridColoringMatrix_apply]
      positivity
    positivity

end Load

/-! ### Mixing time of Glauber dynamics on a path -/

section GlauberPath

open PaperLib.MarkovChain

/-- The load bound $3 n (4 n + 4)^2 (n + 2)$ of `ProbabilityTheory.pathLoad_pathCmp_le` is
positive. -/
lemma pathLoadBound_pos (hn : 1 ≤ n) : (0 : ℝ) < 3 * n * (4 * n + 4) ^ 2 * (n + 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (mul_pos (mul_pos (by norm_num) hn') (by positivity)) (by positivity)

/-- **Comparison of spectral gaps** on the path: the absolute spectral gap of Glauber dynamics
on the $1 \times n$ grid is at least $\min(\gamma / A, 2/3)$, where $\gamma$ is the spectral gap
of the suffix-shift chain and $A = 3 n (4 n + 4)^2 (n + 2)$. -/
theorem min_spectralGap_pathMatrix_div_le_absSpectralGap (hn : 2 ≤ n) :
    min ((pathMatrix n).spectralGap / (3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ)) (2 * (1 / 3)) ≤
      (glauberGridColoringMatrix 1 n 3).absSpectralGap := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  refine min_spectralGap_div_le_absSpectralGap_of_pathLoad_le (pathLoadBound_pos (by omega))
    (isStochasticMatrix_glauberGridColoringMatrix le_rfl (by omega) (by norm_num))
    (isReversibleMeasure_glauberGridColoringMatrix_uniformDist 1 n 3)
    (isStochasticMatrix_pathMatrix (by omega)) (isReversibleMeasure_pathMatrix_uniformDist n)
    (isProbDist_uniformDist _) (fun x ↦ ?_) pathCmp pathCmp_head? (pathCmp_getLast? hn)
    (fun z w hzw ↦ pathLoad_pathCmp_le hn hzw)
    (third_le_glauberGridColoringMatrix_self le_rfl (by omega))
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- **Mixing time of Glauber dynamics on a path**, before simplification: for $n \ge 2$, Glauber
dynamics on proper $3$-colorings of the $1 \times n$ grid mixes to total-variation distance $1/4$
within $\max(A (1 + B / \log 2), 3/2) \log (4 N)$ steps, where $A = 3 n (4 n + 4)^2 (n + 2)$ is
the load bound, $B$ = `ProbabilityTheory.pathMixingBound` the mixing bound of the suffix-shift
chain and $N$ the number of colorings. -/
theorem mixingTime_glauberGridColoringMatrix_one_le_max (hn : 2 ≤ n) :
    ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      max ((3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) * (1 + (pathMixingBound n : ℝ) / Real.log 2))
        (3 / 2) * Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) := by
  have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
  have hP := isStochasticMatrix_glauberGridColoringMatrix (m := 1) (n := n) (q := 3)
    le_rfl (by omega) (by norm_num)
  have hPrim := isPrimitive_glauberGridColoringMatrix (m := 1) (n := n) le_rfl (by omega)
  have hrev := isReversibleMeasure_glauberGridColoringMatrix_uniformDist 1 n 3
  have hA0 := pathLoadBound_pos (n := n) (by omega)
  set A : ℝ := 3 * n * (4 * n + 4) ^ 2 * (n + 2) with hA
  set T : ℝ := 1 + (pathMixingBound n : ℝ) / Real.log 2 with hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT0 : 0 < T := by positivity
  have hspec : T⁻¹ ≤ (pathMatrix n).spectralGap :=
    (inv_le_absSpectralGap_pathMatrix (by omega)).trans (absSpectralGap_le_spectralGap _)
  have hg : min (T⁻¹ / A) (2 * (1 / 3)) ≤ (glauberGridColoringMatrix 1 n 3).absSpectralGap :=
    (min_le_min_right _ (div_le_div_of_nonneg_right hspec hA0.le)).trans
      (min_spectralGap_pathMatrix_div_le_absSpectralGap hn)
  have hg0 : 0 < min (T⁻¹ / A) (2 * (1 / 3)) := lt_min (by positivity) (by norm_num)
  have hrel : (glauberGridColoringMatrix 1 n 3).relaxationTime ≤ max (A * T) (3 / 2) := by
    rw [relaxationTime_def]
    refine (one_div_le_one_div_of_le hg0 hg).trans ?_
    rcases min_cases (T⁻¹ / A) (2 * (1 / 3)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [one_div_div, div_inv_eq_mul, mul_comm]
      exact le_max_left _ _
    · norm_num
  have hinf : univ.inf' univ_nonempty (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) =
      (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ := by
    rw [uniformDist_def, inf'_const]
  have hεπ : (1 / 4 : ℝ) * univ.inf' univ_nonempty
      (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) ≤ 1 := by
    rw [hinf]
    have : (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    linarith
  have hup := mixingTime_le_relaxationTime_mul_log_inv_mul hP hPrim hrev
    (isProbDist_uniformDist _) (ε := 1 / 4) (by norm_num) hεπ
  rw [hinf] at hup
  have hlogN : (1 / 4 * (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ)⁻¹)⁻¹ =
      4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    field_simp
  rw [hlogN] at hup
  have hlog0 : 0 ≤ Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) :=
        Nat.one_le_cast.mpr Fintype.card_pos
      linarith)
  exact hup.trans (mul_le_mul_of_nonneg_right hrel hlog0)

/-- **Polynomial mixing of Glauber dynamics on a path**: for $n \ge 2$, Glauber dynamics on
proper $3$-colorings of the $1 \times n$ grid mixes to total-variation distance $1/4$ within
$7776 n^9$ steps. -/
theorem mixingTime_glauberGridColoringMatrix_one_le_pow (hn : 2 ≤ n) :
    ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      7776 * (n : ℝ) ^ 9 := by
  have hmain := mixingTime_glauberGridColoringMatrix_one_le_max hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hn' 3
    norm_num at this
    linarith
  have hn7 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ (by linarith)
  -- the number of colorings and its logarithm
  have hN1 : (1 : ℝ) ≤ Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) := by
    have := nontrivial_coloring (m := 1) (n := n) le_rfl (by omega)
    exact Nat.one_le_cast.mpr Fintype.card_pos
  have hN : (Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3)) : ℝ) ≤ 3 ^ (1 * n) := by
    exact_mod_cast card_coloring_le 1 n
  have hlog : Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) ≤ 4 * n := by
    have h1 : Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) ≤
        Real.log (4 * 3 ^ (1 * n)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (4 * (3 : ℝ) ^ (1 * n)) = Real.log 4 + (1 * n : ℕ) * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h3 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h4 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h5 : ((1 * n : ℕ) : ℝ) = n := by push_cast; ring
    rw [h2, h5] at h1
    nlinarith
  -- the mixing bound of the suffix-shift chain, divided by `log 2`
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hB := pathMixingBound_le n
  have hB0 : (0 : ℝ) ≤ pathMixingBound n := Nat.cast_nonneg _
  have hBdiv : (pathMixingBound n : ℝ) / Real.log 2 ≤ 2 * pathMixingBound n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hT : 1 + (pathMixingBound n : ℝ) / Real.log 2 ≤ 9 * (n : ℝ) ^ 3 := by linarith
  have hT0 : 0 ≤ 1 + (pathMixingBound n : ℝ) / Real.log 2 := by positivity
  have hA : (3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) ≤ 216 * (n : ℝ) ^ 4 := by
    calc (3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) ≤ 3 * n * (6 * n) ^ 2 * (2 * n) := by
          gcongr <;> linarith
      _ = 216 * (n : ℝ) ^ 4 := by ring
  have hmax : max ((3 * n * (4 * n + 4) ^ 2 * (n + 2) : ℝ) *
      (1 + (pathMixingBound n : ℝ) / Real.log 2)) (3 / 2) ≤ 1944 * (n : ℝ) ^ 7 := by
    refine max_le ?_ (by linarith)
    calc _ ≤ 216 * (n : ℝ) ^ 4 * (9 * (n : ℝ) ^ 3) := mul_le_mul hA hT hT0 (by positivity)
      _ = 1944 * (n : ℝ) ^ 7 := by ring
  have hlog0 : 0 ≤ Real.log (4 * Fintype.card ((rectGridGraph 1 n).Coloring (Fin 3))) :=
    Real.log_nonneg (by linarith)
  have h89 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc _ ≤ _ := hmain
    _ ≤ 1944 * (n : ℝ) ^ 7 * (4 * n) := mul_le_mul hmax hlog hlog0 (by positivity)
    _ = 7776 * (n : ℝ) ^ 8 := by ring
    _ ≤ 7776 * (n : ℝ) ^ 9 := by gcongr

/-- **Glauber dynamics on a path**: for $n \ge 1$, Glauber dynamics on proper $3$-colorings of the
$1 \times n$ grid mixes to total-variation distance $1/4$ within $7776 n^9$ steps. -/
theorem mixingTime_glauberGridColoringMatrix_one_le (hn : 1 ≤ n) :
    ((glauberGridColoringMatrix 1 n 3).mixingTime
        (uniformDist ((rectGridGraph 1 n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      7776 * (n : ℝ) ^ 9 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    rw [mixingTime_glauberGridColoringMatrix_one_one_three.left]
    norm_num
  · exact mixingTime_glauberGridColoringMatrix_one_le_pow h

end GlauberPath

end ProbabilityTheory
