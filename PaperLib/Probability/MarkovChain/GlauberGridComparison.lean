/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridTowerChain
public import PaperLib.Probability.MarkovChain.PathComparison
public import PaperLib.Probability.MarkovChain.GlauberGridColoring
import PaperLib.Probability.MarkovChain.GlauberGridVariance

/-!
# Comparing the tower chain with Glauber dynamics

[GMP2004, Section 7]: the canonical-path comparison of the chain with tower
moves (`ProbabilityTheory.auxMatrix`) with single-site Glauber dynamics
(`ProbabilityTheory.glauberGridColoringMatrix`) on proper $3$-colorings of an $m \times n$ grid.

Each tower move is routed along its walk of single-site recolorings
(`ProbabilityTheory.towerWalk`), and every other move along the direct step. A Glauber step is then
used by its own Glauber move and by at most $(m + n)^2$ tower moves, since a tower through a given
cell is fixed by its two end cells, which lie in the row or the column of that cell. Counting the
seeds behind each move gives the load bound $A = ((m + n)^2 + 1)/4$, and the comparison theorem
`PaperLib.MarkovChain.min_spectralGap_div_le_absSpectralGap_of_pathLoad_le` transfers the
spectral gap of the chain with tower moves to Glauber dynamics.

## Main definitions

- `ProbabilityTheory.cmpPath`: the comparison paths.

## Main results

- `ProbabilityTheory.isPrimitive_of_connected`: a nonnegative matrix with positive diagonal that is
  positive along the edges of a connected graph is primitive.
- `ProbabilityTheory.card_towerPairsThrough_le`: at most $(m + n)^2$ tower moves use one step.
- `ProbabilityTheory.pathLoad_cmpPath_le`: the load bound.
- `ProbabilityTheory.min_spectralGap_auxMatrix_div_le_absSpectralGap`: comparison of the gaps.
- `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_le_poly`,
  `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_le_min_max`: for $m, n \ge 2$, Glauber
  dynamics mixes within $600 (m + n)^5 (m n)^4 \le 19200 \min(m, n)^4 \max(m, n)^9$ steps.
- `ProbabilityTheory.glauber_grid_three_coloring_mixing_of_two_le_of_le`: the paper's theorem,
  $C m^4 n^9$ for $2 \le m \le n$.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open Finset Matrix Combinatorics.Grid

namespace ProbabilityTheory

/-! ### Primitivity from a connected graph -/

section Primitive

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Along a walk of a graph on whose edges a nonnegative matrix is positive, the power of the
matrix at the walk length is positive. -/
private theorem pow_length_apply_pos_of_walk {A : Matrix S S ℝ} {G : SimpleGraph S}
    (hnn : ∀ x y, 0 ≤ A x y) (hadj : ∀ x y, G.Adj x y → 0 < A x y) {x y : S} (w : G.Walk x y) :
    0 < (A ^ w.length) x y := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact pow_apply_add_pos_of_pos hnn (by rw [pow_one]; exact hadj a b h) ih

/-- Powers of a nonnegative matrix with positive diagonal have positive diagonal. -/
private theorem pow_apply_self_pos {A : Matrix S S ℝ} (hnn : ∀ x y, 0 ≤ A x y)
    (hdiag : ∀ x, 0 < A x x)
    (j : ℕ) (x : S) : 0 < (A ^ j) x x := by
  induction j with
  | zero => simp
  | succ j ih => exact pow_apply_add_pos_of_pos hnn ih (by rw [pow_one]; exact hdiag x)

/-- A nonnegative matrix with positive diagonal that is positive along the edges of a connected
graph is primitive. -/
theorem isPrimitive_of_connected {A : Matrix S S ℝ} {G : SimpleGraph S} (hG : G.Connected)
    (hnn : ∀ x y, 0 ≤ A x y) (hdiag : ∀ x, 0 < A x x) (hadj : ∀ x y, G.Adj x y → 0 < A x y) :
    A.IsPrimitive := by
  refine ⟨hnn, Fintype.card S, Fintype.card_pos_iff.mpr ⟨hG.nonempty.some⟩, fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected x y
  set p := w.toPath
  have hlt : (p : G.Walk x y).length < Fintype.card S := p.property.length_lt
  have h := pow_apply_add_pos_of_pos hnn (pow_apply_self_pos hnn hdiag
    (Fintype.card S - (p : G.Walk x y).length) x) (pow_length_apply_pos_of_walk hnn hadj p.val)
  rwa [Nat.sub_add_cancel hlt.le] at h

end Primitive

/-! ### Basic facts about the two chains -/

section Facts

variable {m n : ℕ}

/-- Every acceptance threshold is at most $4 (m+n)!$. -/
lemma auxAccept_le (c : (rectGridGraph m n).Coloring (Fin 3)) (x : Fin m × Fin n) (col : Fin 3) :
    auxAccept c x col ≤ 4 * (m + n).factorial := by
  classical
  by_cases hf : IsFreeColor c x col
  · rw [auxAccept_of_isFreeColor hf]
    split_ifs <;> omega
  · have := auxAccept_le_of_not_free hf
    omega

/-- Glauber dynamics stays put with probability at least $1/3$. -/
theorem third_le_glauberGridColoringMatrix_self (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : (rectGridGraph m n).Coloring (Fin 3)) :
    1 / 3 ≤ glauberGridColoringMatrix m n 3 c c := by
  rw [glauberGridColoringMatrix_apply]
  have hcard : m * n ≤ (univ.filter fun p : (Fin m × Fin n) × Fin 3 ↦
      glauberStep c p.fst p.snd = c).card := by
    have h := card_le_card_of_injOn (s := (univ : Finset (Fin m × Fin n)))
      (t := univ.filter fun p : (Fin m × Fin n) × Fin 3 ↦ glauberStep c p.fst p.snd = c)
      (fun v ↦ (v, c v)) (fun v _ ↦ ?_) (fun v _ w _ h ↦ congrArg Prod.fst h)
    · simpa using h
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      ext u
      rw [glauberStep_apply]
      split_ifs with h1 h2
      · rw [h2]
      · rfl
      · rfl
  have hpos : (0 : ℝ) < ((m * n * 3 : ℕ) : ℝ) := by
    have : 0 < m * n * 3 := by positivity
    exact_mod_cast this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  push_cast
  have : ((m * n : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hcard
  push_cast at this
  linarith

/-- Glauber dynamics moves along each edge of the recoloring graph with probability at least
$1 / (3 m n)$. -/
theorem le_glauberGridColoringMatrix_of_adj {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    (h : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj c c') :
    1 / ((m * n * 3 : ℕ) : ℝ) ≤ glauberGridColoringMatrix m n 3 c c' := by
  obtain ⟨v, k, -, rfl⟩ := recoloringGraph_adj_iff_exists_isGlauberMove.mp h
  rw [glauberGridColoringMatrix_apply]
  have hone : 1 ≤ (univ.filter fun p : (Fin m × Fin n) × Fin 3 ↦
      glauberStep c p.fst p.snd = glauberStep c v k).card :=
    card_pos.mpr ⟨(v, k), by simp⟩
  have : (1 : ℝ) ≤ _ := Nat.one_le_cast.mpr hone
  calc 1 / ((m * n * 3 : ℕ) : ℝ) = 1 / ((m * n * 3 : ℕ) : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Glauber dynamics on proper $3$-colorings of a grid with $m, n \ge 1$ is primitive. -/
theorem isPrimitive_glauberGridColoringMatrix (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (glauberGridColoringMatrix m n 3).IsPrimitive := by
  have hP := isStochasticMatrix_glauberGridColoringMatrix hm hn (by norm_num : 1 ≤ 3)
  refine isPrimitive_of_connected recoloringGraph_rectGridGraph_connected hP.nonneg
    (fun c ↦ lt_of_lt_of_le (by norm_num) (third_le_glauberGridColoringMatrix_self hm hn c))
    (fun c c' h ↦ lt_of_lt_of_le ?_ (le_glauberGridColoringMatrix_of_adj h))
  have : 0 < m * n * 3 := by positivity
  positivity

/-- The chain with tower moves stays put with positive probability. -/
theorem auxMatrix_self_pos (hm : 1 ≤ m) (hn : 1 ≤ n) (c : (rectGridGraph m n).Coloring (Fin 3)) :
    0 < auxMatrix m n c c := by
  rw [auxMatrix_def, seedMatrix_apply]
  have hF := Nat.factorial_pos (m + n)
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨x₀⟩ := this
  have hlt : auxDen m n - 1 < auxDen m n := by have := auxDen_pos m n; omega
  have hθ : auxStep c (x₀, 0, ⟨auxDen m n - 1, hlt⟩) = c := auxStep_of_not_lt (by
    have := auxAccept_le c x₀ 0
    simp only [auxDen_def] at hlt ⊢
    omega)
  have : 0 < (univ.filter fun θ ↦ auxStep c θ = c).card :=
    card_pos.mpr ⟨(x₀, 0, ⟨auxDen m n - 1, hlt⟩), mem_filter.mpr ⟨mem_univ _, hθ⟩⟩
  exact div_pos (Nat.cast_pos.mpr this)
    (Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_univ (x₀, 0, ⟨auxDen m n - 1, hlt⟩)⟩))

/-- The chain with tower moves follows each edge of the recoloring graph with positive
probability. -/
theorem auxMatrix_pos_of_adj {c c' : (rectGridGraph m n).Coloring (Fin 3)}
    (h : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj c c') : 0 < auxMatrix m n c c' := by
  obtain ⟨v, k, hmv, rfl⟩ := recoloringGraph_adj_iff_exists_isGlauberMove.mp h
  rw [auxMatrix_def, seedMatrix_apply]
  have hfree : IsFreeColor c v k := And.left hmv
  have hF := Nat.factorial_pos (m + n)
  have hacc : 0 < auxAccept c v k := by
    classical
    rw [auxAccept_of_isFreeColor hfree]
    split_ifs <;> omega
  set θ : AuxSeed m n := (v, k, ⟨0, auxDen_pos m n⟩)
  have hθ : auxStep c θ = glauberStep c v k := by
    rw [auxStep_of_lt hacc, auxResult_of_isFreeColor hfree]
  have : 0 < (univ.filter fun θ ↦ auxStep c θ = glauberStep c v k).card :=
    card_pos.mpr ⟨θ, mem_filter.mpr ⟨mem_univ _, hθ⟩⟩
  exact div_pos (Nat.cast_pos.mpr this) (Nat.cast_pos.mpr (card_pos.mpr ⟨θ, mem_univ θ⟩))

/-- The chain with tower moves is primitive. -/
theorem isPrimitive_auxMatrix (hm : 1 ≤ m) (hn : 1 ≤ n) : (auxMatrix m n).IsPrimitive :=
  isPrimitive_of_connected recoloringGraph_rectGridGraph_connected (isStochasticMatrix_auxMatrix hm
      hn).nonneg
    (auxMatrix_self_pos hm hn) (fun _ _ h ↦ auxMatrix_pos_of_adj h)

end Facts

/-! ### Tower walks are paths -/

section TowerPaths

open PaperLib.MarkovChain

variable {m n : ℕ} {c : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- Partial tower moves with different numbers of untouched cells differ. -/
private theorem IsTower.towerShift_ne (ht : IsTower c p k) {i j : ℕ} (hij : i < j)
    (hj : j ≤ k + 1) :
    towerShift ht j ≠ towerShift ht i := by
  intro heq
  have hpi : p i ∈ towerCells p i k := mem_towerCells.mpr ⟨i, le_rfl, by omega, rfl⟩
  have hpi' : p i ∉ towerCells p j k := fun hmem ↦ by
    obtain ⟨l, h1, h2, h3⟩ := mem_towerCells.mp hmem
    have := ht.injOn h2 (by omega) h3
    omega
  have hδ : c (p 1) - c (p 0) ≠ 0 := sub_ne_zero.mpr (c.valid (ht.adj 0 ht.one_le)).symm
  have := congrArg (fun f ↦ f (p i)) heq
  simp only [towerShift_apply, towerShiftColor_def, ite_eq_right hpi', ite_eq_left hpi] at this
  exact hδ (by simpa using this)

/-- Every coloring on the walk `ProbabilityTheory.towerWalkAux` at $j$ is a partial tower move
with at most $j$ further cells to recolor. -/
private theorem towerWalkAux_support_mem (ht : IsTower c p k) :
    ∀ (j : ℕ) (hj : j ≤ k + 1), ∀ x ∈ (towerWalkAux ht j hj).support,
      ∃ i, i ≤ j ∧ x = towerShift ht i
  | 0, hj, x, hx => by
    have h0 : (towerWalkAux ht 0 hj).support = [towerShift ht 0] := rfl
    rw [h0, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx⟩
  | j + 1, hj, x, hx => by
    simp only [towerWalkAux, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨j + 1, le_rfl, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := towerWalkAux_support_mem ht j (by omega) x hx
      exact ⟨i, by omega, rfl⟩

/-- `ProbabilityTheory.towerWalkAux` is a path. -/
private theorem isPath_towerWalkAux (ht : IsTower c p k) :
    ∀ (j : ℕ) (hj : j ≤ k + 1), (towerWalkAux ht j hj).IsPath
  | 0, hj => by
    have : towerWalkAux ht 0 hj = SimpleGraph.Walk.nil := rfl
    rw [this]
    exact SimpleGraph.Walk.IsPath.nil
  | j + 1, hj => by
    simp only [towerWalkAux]
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨isPath_towerWalkAux ht j (by omega), fun hmem ↦ ?_⟩
    obtain ⟨i, hi, heq⟩ := towerWalkAux_support_mem ht j (by omega) _ hmem
    exact ht.towerShift_ne (by omega : i < j + 1) hj heq

/-- The tower move walk is a path. -/
theorem isPath_towerWalk (ht : IsTower c p k) : (towerWalk ht).IsPath := by
  unfold towerWalk
  rw [SimpleGraph.Walk.isPath_copy]
  exact isPath_towerWalkAux ht (k + 1) le_rfl

/-- The consecutive pairs of a walk's vertex list are its darts. -/
private theorem pathEdges_support {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v) :
    pathEdges q.support = q.darts.map fun d ↦ (d.fst, d.snd) := by
  induction q with
  | nil => simp
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.darts_cons, List.map_cons]
    rw [← SimpleGraph.Walk.cons_tail_support q] at ih ⊢
    rw [pathEdges_cons_cons, ih]

/-- A pair occurs at most once among the consecutive pairs of a path's vertex list. -/
private theorem count_pathEdges_support_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) (e : V × V) : (pathEdges q.support).count e ≤ 1 := by
  rw [pathEdges_support]
  refine List.nodup_iff_count_le_one.mp (List.Nodup.map ?_
    (SimpleGraph.Walk.darts_nodup_of_support_nodup hq.support_nodup)) e
  intro d d' h
  rcases d with ⟨⟨a, b⟩, _⟩
  rcases d' with ⟨⟨a', b'⟩, _⟩
  simp_all

/-- The vertex list of a walk starts at its start. -/
private theorem head?_support {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v) :
    q.support.head? = some u := by
  rw [← SimpleGraph.Walk.cons_tail_support q]
  rfl

/-- The vertex list of a walk ends at its end. -/
private theorem getLast?_support {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v) :
    q.support.getLast? = some v := by
  rw [List.getLast?_eq_getLast_of_ne_nil (by simp), SimpleGraph.Walk.getLast_support]

/-- The tower move walk has $k + 1$ steps. -/
private theorem length_pathEdges_towerWalk (ht : IsTower c p k) :
    (pathEdges (towerWalk ht).support).length = k + 1 := by
  rw [pathEdges_support, List.length_map, SimpleGraph.Walk.length_darts, length_towerWalk]

/-- The steps of `ProbabilityTheory.towerWalkAux` at $j$ recolor $p_{j-1}, \dots, p_0$. -/
private theorem mem_pathEdges_towerWalkAux (ht : IsTower c p k) :
    ∀ (j : ℕ) (hj : j ≤ k + 1) {z w : (rectGridGraph m n).Coloring (Fin 3)},
      (z, w) ∈ pathEdges (towerWalkAux ht j hj).support →
        ∃ i < j, z = towerShift ht (i + 1) ∧ w = towerShift ht i
  | 0, hj, z, w, h => by
    have h0 : (towerWalkAux ht 0 hj).support = [towerShift ht 0] := rfl
    rw [h0, pathEdges_singleton] at h
    exact absurd h List.not_mem_nil
  | j + 1, hj, z, w, h => by
    rw [pathEdges_support] at h
    simp only [towerWalkAux, SimpleGraph.Walk.darts_cons, List.map_cons, List.mem_cons,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨j, by omega, rfl, rfl⟩
    · rw [← pathEdges_support] at h
      obtain ⟨i, hi, rfl, rfl⟩ := mem_pathEdges_towerWalkAux ht j (by omega) h
      exact ⟨i, by omega, rfl, rfl⟩

/-- The steps of the tower move walk recolor $p_k, \dots, p_0$. -/
private theorem mem_pathEdges_towerWalk (ht : IsTower c p k)
    {z w : (rectGridGraph m n).Coloring (Fin 3)} (h : (z, w) ∈ pathEdges (towerWalk ht).support) :
    ∃ i ≤ k, z = towerShift ht (i + 1) ∧ w = towerShift ht i := by
  unfold towerWalk at h
  rw [SimpleGraph.Walk.support_copy] at h
  obtain ⟨i, hi, h1, h2⟩ := mem_pathEdges_towerWalkAux ht (k + 1) le_rfl h
  exact ⟨i, by omega, h1, h2⟩

end TowerPaths

/-! ### Geometry of towers -/

section TowerGeometry

variable {m n : ℕ} {c c' : (rectGridGraph m n).Coloring (Fin 3)} {p q : ℕ → Fin m × Fin n}
  {k k' : ℕ}

/-- A tower runs from $p_0$ in a unit direction $(a, b)$. -/
theorem IsTower.exists_dir (ht : IsTower c p k) :
    ∃ a b : ℤ, ((a = 0 ∧ (b = 1 ∨ b = -1)) ∨ ((a = 1 ∨ a = -1) ∧ b = 0)) ∧
      ∀ i ≤ k, ((p i).fst : ℤ) = (p 0).fst + i * a ∧ ((p i).snd : ℤ) = (p 0).snd + i * b := by
  refine ⟨((p 1).fst : ℤ) - (p 0).fst, ((p 1).snd : ℤ) - (p 0).snd, ?_, ht.coord_eq⟩
  -- the first step of the tower, with `0 + 1` written as `1`
  have hadj : (rectGridGraph m n).Adj (p 0) (p 1) := ht.adj 0 ht.one_le
  rcases rectGridGraph_adj_iff.mp hadj with ⟨he, hs⟩ | ⟨he, hs⟩
  · left
    rw [he]
    omega
  · right
    rw [he]
    omega

/-- All cells of a tower lie in one row or one column. -/
theorem IsTower.fst_eq_or_snd_eq (ht : IsTower c p k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    (p i).fst = (p j).fst ∨ (p i).snd = (p j).snd := by
  obtain ⟨a, b, hab, h⟩ := ht.exists_dir
  obtain ⟨hi1, hi2⟩ := h i hi
  obtain ⟨hj1, hj2⟩ := h j hj
  rcases hab with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · left
    exact Fin.ext (by omega)
  · right
    exact Fin.ext (by omega)

/-- A tower is determined by its two end cells. -/
private theorem IsTower.eq_of_ends (ht : IsTower c p k) (hq : IsTower c' q k') (h0 : p 0 = q 0)
    (hk : p k = q k') : k = k' ∧ ∀ i ≤ k, p i = q i := by
  obtain ⟨a, b, hab, hp⟩ := ht.exists_dir
  obtain ⟨a', b', hab', hq'⟩ := hq.exists_dir
  obtain ⟨hk1, hk2⟩ := hp k le_rfl
  obtain ⟨hk1', hk2'⟩ := hq' k' le_rfl
  rw [hk] at hk1 hk2
  rw [← h0] at hk1' hk2'
  simp only [← h0] at hq'
  have h1 := ht.one_le
  have h1' := hq.one_le
  have hkk : k = k' := by
    rcases hab with ⟨rfl, hb | hb⟩ | ⟨ha | ha, rfl⟩ <;>
      rcases hab' with ⟨rfl, hb' | hb'⟩ | ⟨ha' | ha', rfl⟩ <;> subst_vars <;> omega
  subst hkk
  have hdir : a = a' ∧ b = b' := by
    rcases hab with ⟨rfl, hb | hb⟩ | ⟨ha | ha, rfl⟩ <;>
      rcases hab' with ⟨rfl, hb' | hb'⟩ | ⟨ha' | ha', rfl⟩ <;> subst_vars <;> omega
  obtain ⟨rfl, rfl⟩ := hdir
  refine ⟨rfl, fun i hi ↦ ?_⟩
  obtain ⟨e1, e2⟩ := hp i hi
  obtain ⟨e1', e2'⟩ := hq' i hi
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Two towers on the same cells start at an end of the other. -/
private theorem IsTower.start_eq_of_towerCells_eq (ht : IsTower c p k) (hq : IsTower c' q k')
    (hcells : towerCells p 0 k = towerCells q 0 k') : q 0 = p 0 ∨ q 0 = p k := by
  have hq0 : q 0 ∈ towerCells p 0 k := hcells ▸ mem_towerCells.mpr ⟨0, le_rfl, by omega, rfl⟩
  have hp0 : p 0 ∈ towerCells q 0 k' := hcells ▸ mem_towerCells.mpr ⟨0, le_rfl, by omega, rfl⟩
  have hpk : p k ∈ towerCells q 0 k' := hcells ▸ mem_towerCells.mpr ⟨k, by omega, le_rfl, rfl⟩
  obtain ⟨i, -, hi, hqi⟩ := mem_towerCells.mp hq0
  obtain ⟨t, -, htk, hpt⟩ := mem_towerCells.mp hp0
  obtain ⟨t', -, htk', hpt'⟩ := mem_towerCells.mp hpk
  obtain ⟨a, b, hab, hp⟩ := ht.exists_dir
  obtain ⟨a', b', hab', hq'⟩ := hq.exists_dir
  obtain ⟨u1, u2⟩ := hp i hi
  obtain ⟨v1, v2⟩ := hp k le_rfl
  obtain ⟨w1, w2⟩ := hq' t htk
  obtain ⟨x1, x2⟩ := hq' t' htk'
  rw [hpt] at w1 w2
  rw [hpt'] at x1 x2
  rw [← hqi] at w1 w2 x1 x2
  rcases eq_or_ne i 0 with rfl | hi0
  · exact Or.inl hqi.symm
  rcases eq_or_ne i k with rfl | hik
  · exact Or.inr hqi.symm
  exfalso
  rcases hab with ⟨rfl, hb | hb⟩ | ⟨ha | ha, rfl⟩ <;>
    rcases hab' with ⟨rfl, hb' | hb'⟩ | ⟨ha' | ha', rfl⟩ <;> subst_vars <;> omega

end TowerGeometry

/-! ### Comparison paths -/

section ComparisonPaths

open PaperLib.MarkovChain

variable {m n : ℕ} {c x y : (rectGridGraph m n).Coloring (Fin 3)} {p : ℕ → Fin m × Fin n} {k : ℕ}

/-- A partial tower move changes exactly the moved cells. -/
theorem IsTower.towerShift_apply_ne_iff (ht : IsTower c p k) (j : ℕ) (u : Fin m × Fin n) :
    towerShift ht j u ≠ c u ↔ u ∈ towerCells p j k := by
  have hδ : c (p 1) - c (p 0) ≠ 0 := sub_ne_zero.mpr (c.valid (ht.adj 0 ht.one_le)).symm
  rw [towerShift_apply, towerShiftColor_def]
  split_ifs with hu
  · exact ⟨fun _ ↦ hu, fun _ h ↦ hδ (add_eq_left.mp h)⟩
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩

/-- A tower has $k + 1$ distinct cells. -/
theorem IsTower.card_towerCells (ht : IsTower c p k) : (towerCells p 0 k).card = k + 1 := by
  rw [towerCells, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro i hi j hj h
    rw [coe_Icc, Set.mem_Icc] at hi hj
    exact ht.injOn hi.right hj.right h

/-- `y` is the tower move of some tower of `x`. -/
def IsTowerPair (x y : (rectGridGraph m n).Coloring (Fin 3)) : Prop :=
  ∃ (p : ℕ → Fin m × Fin n) (k : ℕ), ∃ ht : IsTower x p k, towerMove ht = y

/-- The cells of a chosen tower whose move is `y`. -/
noncomputable def IsTowerPair.path (h : IsTowerPair x y) : ℕ → Fin m × Fin n :=
  Classical.choose h

/-- The end index of a chosen tower whose move is `y`. -/
noncomputable def IsTowerPair.len (h : IsTowerPair x y) : ℕ :=
  Classical.choose (Classical.choose_spec h)

/-- The chosen cells form a tower of `x`. -/
theorem IsTowerPair.isTower (h : IsTowerPair x y) : IsTower x h.path h.len :=
  (Classical.choose_spec (Classical.choose_spec h)).fst

/-- The chosen tower moves `x` to `y`. -/
theorem IsTowerPair.towerMove_eq (h : IsTowerPair x y) : towerMove h.isTower = y :=
  (Classical.choose_spec (Classical.choose_spec h)).snd

/-- Two colorings that agree off one cell are not related by a tower move. -/
theorem not_isTowerPair_of_eq_off {v : Fin m × Fin n} (h : ∀ u, u ≠ v → x u = y u) :
    ¬ IsTowerPair x y := by
  rintro ⟨p, k, ht, rfl⟩
  have h0 := (ht.towerShift_apply_ne_iff 0 (p 0)).mpr
    (mem_towerCells.mpr ⟨0, le_rfl, by omega, rfl⟩)
  have h1 := (ht.towerShift_apply_ne_iff 0 (p 1)).mpr
    (mem_towerCells.mpr ⟨1, by omega, ht.one_le, rfl⟩)
  -- the first step of the tower, with `0 + 1` written as `1`
  have hadj : (rectGridGraph m n).Adj (p 0) (p 1) := ht.adj 0 ht.one_le
  by_cases hv : p 0 = v
  · exact h1 (h (p 1) (fun h' ↦ (rectGridGraph m n).ne_of_adj hadj (hv.trans h'.symm))).symm
  · exact h0 (h (p 0) hv).symm

open Classical in
/-- The comparison path from `x` to `y`: the walk of a tower move when `y` is one, otherwise the
direct step. -/
noncomputable def cmpPath (x y : (rectGridGraph m n).Coloring (Fin 3)) :
    List ((rectGridGraph m n).Coloring (Fin 3)) :=
  if h : IsTowerPair x y then (towerWalk h.isTower).support else [x, y]

/-- The comparison path of a tower move. -/
lemma cmpPath_of_isTowerPair (h : IsTowerPair x y) :
    cmpPath x y = (towerWalk h.isTower).support := by
  unfold cmpPath
  rw [dite_eq_left h]

/-- The comparison path of a pair that is not a tower move. -/
lemma cmpPath_of_not_isTowerPair (h : ¬ IsTowerPair x y) : cmpPath x y = [x, y] := by
  unfold cmpPath
  rw [dite_eq_right h]

/-- The comparison path starts at `x`. -/
private theorem head?_cmpPath (x y : (rectGridGraph m n).Coloring (Fin 3)) :
    (cmpPath x y).head? = some x := by
  by_cases h : IsTowerPair x y
  · rw [cmpPath_of_isTowerPair h, head?_support]
  · rw [cmpPath_of_not_isTowerPair h]
    rfl

/-- The comparison path ends at `y`. -/
private theorem getLast?_cmpPath (x y : (rectGridGraph m n).Coloring (Fin 3)) :
    (cmpPath x y).getLast? = some y := by
  by_cases h : IsTowerPair x y
  · rw [cmpPath_of_isTowerPair h, getLast?_support, h.towerMove_eq]
  · rw [cmpPath_of_not_isTowerPair h]
    rfl

end ComparisonPaths

/-! ### Counting the seeds behind a transition -/

section SeedCounts

open PaperLib.MarkovChain

variable {m n : ℕ} {x y : (rectGridGraph m n).Coloring (Fin 3)}

/-- A seed moving `x` to a coloring `y` that is neither `x` nor a tower move of `x` recolors a cell
`v` where they differ to `y v`, with threshold below $4 (m+n)!$, and `y` is a Glauber neighbor of
`x`. -/
theorem auxStep_eq_of_not_isTowerPair {v : Fin m × Fin n} (hv : x v ≠ y v)
    (hxy : ¬ IsTowerPair x y) {θ : AuxSeed m n} (hθ : auxStep x θ = y) :
    θ.fst = v ∧ θ.snd.fst = y v ∧ (θ.snd.snd : ℕ) < 4 * (m + n).factorial ∧
      ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj x y := by
  classical
  obtain ⟨w, col, u⟩ := θ
  have hne : x ≠ y := fun h ↦ hv (h ▸ rfl)
  by_cases hu : (u : ℕ) < auxAccept x w col
  swap
  · rw [auxStep_of_not_lt hu] at hθ
    exact absurd hθ hne
  rw [auxStep_of_lt hu] at hθ
  have hacc := auxAccept_le x w col
  by_cases hf : IsFreeColor x w col
  swap
  · by_cases ht : HasTowerAt x w col
    · rw [auxResult_of_hasTowerAt hf ht] at hθ
      exact absurd ⟨_, _, ht.spec.left, hθ⟩ hxy
    · rw [auxResult_of_not hf ht] at hθ
      exact absurd hθ hne
  rw [auxResult_of_isFreeColor hf] at hθ
  subst hθ
  have happ : ∀ t, glauberStep x w col t = if t = w then col else x t := fun t ↦ by
    rw [glauberStep_apply,
      ite_eq_left (show ∀ w', (rectGridGraph m n).Adj w w' → col ≠ x w' from hf)]
  have hvw : v = w := by
    by_contra h
    exact hv (by rw [happ, ite_eq_right h])
  subst hvw
  refine ⟨rfl, by rw [happ, ite_eq_left rfl], hu.trans_le hacc,
    SimpleGraph.recoloringGraph_adj_of_ne v hv fun t ht ↦ ?_⟩
  rw [happ, ite_eq_right ht]

/-- A seed performing a tower move of `x` starts at one of the two end cells of the tower, with
start color the new color there, and threshold $u$ with $(u + 1)(k + 1) \le 2 (m+n)!$. -/
private theorem IsTowerPair.auxStep_eq (h : IsTowerPair x y) {θ : AuxSeed m n}
    (hθ : auxStep x θ = y) :
    (θ.fst = h.path 0 ∨ θ.fst = h.path h.len) ∧ θ.snd.fst = y θ.fst ∧
      ((θ.snd.snd : ℕ) + 1) * (h.len + 1) ≤ 2 * (m + n).factorial := by
  classical
  obtain ⟨w, col, u⟩ := θ
  have ht0 := h.isTower
  have hne : x ≠ y := fun hxy ↦
    not_isTowerPair_of_eq_off (v := h.path 0) (fun t _ ↦ by rw [hxy]) h
  by_cases hu : (u : ℕ) < auxAccept x w col
  swap
  · rw [auxStep_of_not_lt hu] at hθ
    exact absurd hθ hne
  rw [auxStep_of_lt hu] at hθ
  by_cases hf : IsFreeColor x w col
  · rw [auxResult_of_isFreeColor hf] at hθ
    refine absurd h (not_isTowerPair_of_eq_off (v := w) fun t ht ↦ ?_)
    rw [← hθ, glauberStep_apply]
    split_ifs <;> rfl
  by_cases hT : HasTowerAt x w col
  swap
  · rw [auxResult_of_not hf hT] at hθ
    exact absurd hθ hne
  rw [auxResult_of_hasTowerAt hf hT] at hθ
  have hq := hT.spec.left
  have hq0 : hT.path 0 = w := hT.spec.right.left
  have hq1 : x (hT.path 1) = col := hT.spec.right.right
  have hcells : towerCells h.path 0 h.len = towerCells hT.path 0 hT.len := by
    ext t
    rw [← ht0.towerShift_apply_ne_iff 0 t, ← hq.towerShift_apply_ne_iff 0 t, ← towerMove_def,
      ← towerMove_def, h.towerMove_eq, hθ]
  have hlen : hT.len = h.len := by
    have hc := ht0.card_towerCells
    rw [hcells, hq.card_towerCells] at hc
    omega
  have hcol : y w = col := by
    calc y w = y (hT.path 0) := by rw [hq0]
      _ = x (hT.path 1) := by
          rw [← hθ, towerMove_def, towerShift_apply, towerShiftColor_def,
            ite_eq_left (mem_towerCells.mpr ⟨0, le_rfl, by omega, rfl⟩)]
          abel
      _ = col := hq1
  refine ⟨?_, hcol.symm, ?_⟩
  · have hs := ht0.start_eq_of_towerCells_eq hq hcells
    rw [hq0] at hs
    exact hs
  · calc ((u : ℕ) + 1) * (h.len + 1) ≤ auxAccept x w col * (hT.len + 1) := by
          rw [hlen]
          exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hu)
      _ ≤ (if IsBoundaryTower hT.path hT.len then 1 else 2) * (m + n).factorial := by
          rw [auxAccept_of_hasTowerAt hf hT]
          exact Nat.div_mul_le_self _ _
      _ ≤ 2 * (m + n).factorial := by split_ifs <;> omega

/-- Thresholds $u$ with $(u + 1) a \le M$ number at most $M / a$. -/
private lemma card_filter_succ_mul_le (D a M : ℕ) (ha : 0 < a) :
    (univ.filter fun u : Fin D ↦ ((u : ℕ) + 1) * a ≤ M).card * a ≤ M := by
  have hcard : (univ.filter fun u : Fin D ↦ ((u : ℕ) + 1) * a ≤ M).card ≤ M / a := by
    have hc := card_le_card_of_injOn (fun u : Fin D ↦ (u : ℕ))
      (s := univ.filter fun u : Fin D ↦ ((u : ℕ) + 1) * a ≤ M) (t := range (M / a))
      (fun u hu ↦ ?_) (fun u _ v _ huv ↦ Fin.ext huv)
    · simpa using hc
    · rw [mem_coe, mem_filter] at hu
      rw [mem_coe, mem_range]
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le ha).mpr hu.right)
  exact (Nat.mul_le_mul_right a hcard).trans (Nat.div_mul_le_self M a)

/-- A tower move of length $k + 1$ is performed by at most $4 (m+n)! / (k + 1)$ seeds. -/
private theorem IsTowerPair.card_mul_le (h : IsTowerPair x y) :
    (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card * (h.len + 1) ≤
      4 * (m + n).factorial := by
  classical
  set S := univ.filter fun u : Fin (auxDen m n) ↦
    ((u : ℕ) + 1) * (h.len + 1) ≤ 2 * (m + n).factorial with hSdef
  have hS := card_filter_succ_mul_le (auxDen m n) (h.len + 1) (2 * (m + n).factorial) (by omega)
  rw [← hSdef] at hS
  have hsub : (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y) ⊆
      S.image (fun u ↦ (h.path 0, y (h.path 0), u)) ∪
        S.image (fun u ↦ (h.path h.len, y (h.path h.len), u)) := by
    intro θ hθ
    rw [mem_filter] at hθ
    obtain ⟨h1, h2, h3⟩ := h.auxStep_eq hθ.right
    have hθS : θ.snd.snd ∈ S := mem_filter.mpr ⟨mem_univ _, h3⟩
    rw [mem_union, mem_image, mem_image]
    rcases h1 with h1 | h1
    · exact Or.inl ⟨θ.snd.snd, hθS, by rw [← h1, ← h2]⟩
    · exact Or.inr ⟨θ.snd.snd, hθS, by rw [← h1, ← h2]⟩
  calc _ ≤ (S.image (fun u ↦ (h.path 0, y (h.path 0), u)) ∪
        S.image (fun u ↦ (h.path h.len, y (h.path h.len), u))).card * (h.len + 1) :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ ≤ (S.card + S.card) * (h.len + 1) :=
        Nat.mul_le_mul_right _ ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
    _ ≤ 4 * (m + n).factorial := by
        rw [add_mul]
        linarith

/-- A Glauber move that is not a tower move is performed by at most $4 (m+n)!$ seeds. -/
private theorem card_auxStep_eq_le_of_not_isTowerPair (hne : x ≠ y) (hxy : ¬ IsTowerPair x y) :
    (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card ≤ 4 * (m + n).factorial := by
  classical
  obtain ⟨v, hv⟩ := DFunLike.exists_ne hne
  set S := univ.filter fun u : Fin (auxDen m n) ↦
    ((u : ℕ) + 1) * 1 ≤ 4 * (m + n).factorial with hSdef
  have hS := card_filter_succ_mul_le (auxDen m n) 1 (4 * (m + n).factorial) one_pos
  rw [← hSdef, mul_one] at hS
  have hsub : (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y) ⊆
      S.image (fun u ↦ (v, y v, u)) := fun θ hθ ↦ by
    rw [mem_filter] at hθ
    obtain ⟨h1, h2, h3, -⟩ := auxStep_eq_of_not_isTowerPair hv hxy hθ.right
    rw [mem_image]
    exact ⟨θ.snd.snd, mem_filter.mpr ⟨mem_univ _, by omega⟩, by rw [← h2, ← h1]⟩
  exact (card_le_card hsub).trans (card_image_le.trans hS)

/-- A coloring that is neither `x`, a Glauber neighbor of `x`, nor a tower move of `x` is not
reached in one step. -/
private theorem card_auxStep_eq_eq_zero (hne : x ≠ y) (hxy : ¬ IsTowerPair x y)
    (hadj : ¬ ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj x y) :
    (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card = 0 := by
  obtain ⟨v, hv⟩ := DFunLike.exists_ne hne
  rw [card_eq_zero, filter_eq_empty_iff]
  intro θ _ hθ
  exact hadj (auxStep_eq_of_not_isTowerPair hv hxy hθ).right.right.right

end SeedCounts

/-! ### The load bound -/

section LoadBound

open PaperLib.MarkovChain

variable {m n : ℕ} {x y z w : (rectGridGraph m n).Coloring (Fin 3)}

/-- The pairs whose comparison path is a tower walk through the step $(z, w)$. -/
noncomputable def towerPairsThrough (z w : (rectGridGraph m n).Coloring (Fin 3)) :
    Finset ((rectGridGraph m n).Coloring (Fin 3) × (rectGridGraph m n).Coloring (Fin 3)) := by
  classical
  exact univ.filter fun xy ↦ IsTowerPair xy.fst xy.snd ∧ (z, w) ∈ pathEdges (cmpPath xy.fst xy.snd)

/-- Membership in `ProbabilityTheory.towerPairsThrough`. -/
lemma mem_towerPairsThrough {xy : (rectGridGraph m n).Coloring (Fin 3) ×
    (rectGridGraph m n).Coloring (Fin 3)} :
    xy ∈ towerPairsThrough z w ↔
      IsTowerPair xy.fst xy.snd ∧ (z, w) ∈ pathEdges (cmpPath xy.fst xy.snd) := by
  classical
  unfold towerPairsThrough
  rw [mem_filter]
  exact ⟨fun h ↦ h.right, fun h ↦ ⟨mem_univ _, h⟩⟩

open Classical in
/-- **Load of one pair.** The seeds moving `x` to `y`, weighted by the length of the comparison
path and the number of its uses of the step $(z, w)$, are at most $4 (m+n)!$ for $(x, y) = (z, w)$
a Glauber move and for tower pairs through $(z, w)$, and $0$ otherwise. -/
private theorem card_mul_load_le (hzw : z ≠ w) (x y : (rectGridGraph m n).Coloring (Fin 3)) :
    (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card *
        ((pathEdges (cmpPath x y)).length * (pathEdges (cmpPath x y)).count (z, w)) ≤
      4 * (m + n).factorial * ((if x = z ∧ y = w ∧ ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj
          z w then 1 else 0) +
        (if (x, y) ∈ towerPairsThrough z w then 1 else 0)) := by
  classical
  by_cases h : IsTowerPair x y
  · have hcnt := count_pathEdges_support_le_one (isPath_towerWalk h.isTower) (z, w)
    by_cases hmem : (z, w) ∈ pathEdges (cmpPath x y)
    · rw [ite_eq_left (mem_towerPairsThrough.mpr ⟨h, hmem⟩), cmpPath_of_isTowerPair h,
        length_pathEdges_towerWalk]
      calc _ ≤ (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card * ((h.len + 1) * 1) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcnt)
        _ ≤ 4 * (m + n).factorial := by
            rw [mul_one]
            exact h.card_mul_le
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    · rw [List.count_eq_zero_of_not_mem hmem]
      simp
  · rw [cmpPath_of_not_isTowerPair h, ite_eq_right (fun h' ↦ h (mem_towerPairsThrough.mp h').left)]
    by_cases hxy : x = z ∧ y = w
    · obtain ⟨rfl, rfl⟩ := hxy
      simp only [pathEdges_cons_cons, pathEdges_singleton, List.length_singleton,
        List.count_singleton_self, mul_one, add_zero, true_and]
      by_cases hadj : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj x y
      · rw [ite_eq_left hadj, mul_one]
        exact card_auxStep_eq_le_of_not_isTowerPair hzw h
      · rw [ite_eq_right hadj, card_auxStep_eq_eq_zero hzw h hadj, mul_zero]
    · have hnot : (z, w) ∉ pathEdges [x, y] := by
        rw [pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton]
        intro he
        exact hxy ⟨(Prod.ext_iff.mp he).left.symm, (Prod.ext_iff.mp he).right.symm⟩
      rw [List.count_eq_zero_of_not_mem hnot]
      simp

/-- A tower pair through $(z, w)$ moves the cell where `z` and `w` differ, and recovers `x` from
`z` and `w`. -/
private theorem IsTowerPair.data_of_mem (h : IsTowerPair x y)
    (hmem : (z, w) ∈ pathEdges (cmpPath x y)) {v : Fin m × Fin n} (hv : z v ≠ w v) :
    ∃ i ≤ h.len, h.path i = v ∧
      ∀ u, x u = z u - (if u ∈ towerCells h.path (i + 1) h.len then w v - z v else 0) := by
  rw [cmpPath_of_isTowerPair h] at hmem
  obtain ⟨i, hi, rfl, rfl⟩ := mem_pathEdges_towerWalk h.isTower hmem
  have ht := h.isTower
  have hpi : h.path i ∈ towerCells h.path i h.len := mem_towerCells.mpr ⟨i, le_rfl, hi, rfl⟩
  have hpi' : h.path i ∉ towerCells h.path (i + 1) h.len := fun hmem' ↦ by
    obtain ⟨l, h1, h2, h3⟩ := mem_towerCells.mp hmem'
    have := ht.injOn h2 hi h3
    omega
  have hiff : ∀ u, u ≠ h.path i →
      (u ∈ towerCells h.path (i + 1) h.len ↔ u ∈ towerCells h.path i h.len) := fun u hu ↦ by
    simp only [mem_towerCells]
    refine ⟨fun ⟨l, h1, h2, h3⟩ ↦ ⟨l, (by omega), h2, h3⟩, fun ⟨l, h1, h2, h3⟩ ↦ ⟨l, ?_, h2, h3⟩⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact absurd h3.symm hu
    · omega
  have hvi : h.path i = v := by
    by_contra hne
    refine hv ?_
    simp only [towerShift_apply, towerShiftColor_def]
    by_cases hmv : v ∈ towerCells h.path i h.len
    · rw [ite_eq_left ((hiff v (Ne.symm hne)).mpr hmv), ite_eq_left hmv]
    · rw [ite_eq_right (mt (hiff v (Ne.symm hne)).mp hmv), ite_eq_right hmv]
  subst hvi
  refine ⟨i, hi, rfl, fun u ↦ ?_⟩
  simp only [towerShift_apply, towerShiftColor_def, ite_eq_right hpi', ite_eq_left hpi]
  split_ifs <;> abel

/-- The cells in the row or the column of a cell. -/
private lemma card_filter_fst_eq_or_snd_eq_le (v : Fin m × Fin n) :
    (univ.filter fun u : Fin m × Fin n ↦ u.fst = v.fst ∨ u.snd = v.snd).card ≤ m + n := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have h1 : (univ.filter fun u : Fin m × Fin n ↦ u.fst = v.fst) = {v.fst} ×ˢ univ := by
    ext ⟨a, b⟩
    simp [eq_comm]
  have h2 : (univ.filter fun u : Fin m × Fin n ↦ u.snd = v.snd) = univ ×ˢ {v.snd} := by
    ext ⟨a, b⟩
    simp [eq_comm]
  rw [h1, h2, card_product, card_product]
  simp only [card_singleton, card_univ, Fintype.card_fin, one_mul, mul_one]
  omega

/-- **Counting tower pairs.** At most $(m + n)^2$ tower pairs route through one Glauber step:
such a pair is determined by the two end cells of its tower, which lie in the row or column of
the recolored cell. -/
theorem card_towerPairsThrough_le (hadj : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj z w) :
    (towerPairsThrough z w).card ≤ (m + n) ^ 2 := by
  classical
  obtain ⟨v, hv, -⟩ := SimpleGraph.recoloringGraph_adj_iff_exists_ne.mp hadj
  set R := univ.filter fun u : Fin m × Fin n ↦ u.fst = v.fst ∨ u.snd = v.snd with hRdef
  let f : (rectGridGraph m n).Coloring (Fin 3) × (rectGridGraph m n).Coloring (Fin 3) →
      (Fin m × Fin n) × (Fin m × Fin n) := fun xy ↦
    if h : IsTowerPair xy.fst xy.snd then (h.path 0, h.path h.len) else (v, v)
  have hR : R.card ≤ m + n := card_filter_fst_eq_or_snd_eq_le v
  have hmaps : ∀ xy ∈ towerPairsThrough z w, f xy ∈ R ×ˢ R := by
    intro xy hxy
    obtain ⟨h, hmem⟩ := mem_towerPairsThrough.mp hxy
    obtain ⟨i, hi, hpi, -⟩ := h.data_of_mem hmem hv
    have hf : f xy = (h.path 0, h.path h.len) := dite_eq_left h
    rw [hf, mem_product, hRdef, mem_filter, mem_filter, ← hpi]
    have ht := h.isTower
    refine ⟨⟨mem_univ _, ?_⟩, ⟨mem_univ _, ?_⟩⟩
    · rcases ht.fst_eq_or_snd_eq (Nat.zero_le _) hi with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    · rcases ht.fst_eq_or_snd_eq le_rfl hi with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  have hinj : Set.InjOn f (towerPairsThrough z w) := by
    intro xy hxy xy' hxy' hff
    obtain ⟨h, hmem⟩ := mem_towerPairsThrough.mp hxy
    obtain ⟨h', hmem'⟩ := mem_towerPairsThrough.mp hxy'
    obtain ⟨i, hi, hpi, hx⟩ := h.data_of_mem hmem hv
    obtain ⟨i', hi', hpi', hx'⟩ := h'.data_of_mem hmem' hv
    have hf : f xy = (h.path 0, h.path h.len) := dite_eq_left h
    have hf' : f xy' = (h'.path 0, h'.path h'.len) := dite_eq_left h'
    rw [hf, hf', Prod.mk.injEq] at hff
    obtain ⟨hk, hpq⟩ := h.isTower.eq_of_ends h'.isTower hff.left hff.right
    have hii : i = i' := h.isTower.injOn hi (hk ▸ hi') (hpi.trans (hpq i' (hk ▸ hi') ▸ hpi').symm)
    subst hii
    have hcells : ∀ u, u ∈ towerCells h.path (i + 1) h.len ↔
        u ∈ towerCells h'.path (i + 1) h'.len := fun u ↦ by
      simp only [mem_towerCells]
      refine ⟨fun ⟨l, h1, h2, h3⟩ ↦ ⟨l, h1, hk ▸ h2, (hpq l h2) ▸ h3⟩,
        fun ⟨l, h1, h2, h3⟩ ↦ ⟨l, h1, hk ▸ h2, (hpq l (hk ▸ h2)).symm ▸ h3⟩⟩
    have hxx : xy.fst = xy'.fst := by
      ext u
      rw [hx u, hx' u]
      by_cases hu : u ∈ towerCells h.path (i + 1) h.len
      · rw [ite_eq_left hu, ite_eq_left ((hcells u).mp hu)]
      · rw [ite_eq_right hu, ite_eq_right (mt (hcells u).mpr hu)]
    have hyy : xy.snd = xy'.snd := by
      rw [← h.towerMove_eq, ← h'.towerMove_eq]
      exact towerMove_congr h.isTower h'.isTower hxx hk hpq
    exact Prod.ext hxx hyy
  calc (towerPairsThrough z w).card ≤ (R ×ˢ R).card := card_le_card_of_injOn f hmaps hinj
    _ = R.card * R.card := card_product _ _
    _ ≤ (m + n) * (m + n) := Nat.mul_le_mul hR hR
    _ = (m + n) ^ 2 := (sq _).symm

/-- Tower pairs route only through Glauber steps. -/
private theorem adj_of_mem_towerPairsThrough {xy : (rectGridGraph m n).Coloring (Fin 3) ×
    (rectGridGraph m n).Coloring (Fin 3)} (hxy : xy ∈ towerPairsThrough z w) :
    ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj z w := by
  obtain ⟨h, hmem⟩ := mem_towerPairsThrough.mp hxy
  rw [cmpPath_of_isTowerPair h] at hmem
  obtain ⟨i, hi, rfl, rfl⟩ := mem_pathEdges_towerWalk h.isTower hmem
  exact h.isTower.recoloringGraph_adj_towerShift hi

end LoadBound

/-! ### The spectral gap of Glauber dynamics -/

section GlauberGap

open PaperLib.MarkovChain

variable {m n : ℕ}

/-- The number of seeds is $3 m n \cdot 16 (m+n)!$. -/
lemma card_auxSeed : Fintype.card (AuxSeed m n) = m * n * (3 * auxDen m n) := by
  simp [Fintype.card_prod]

open Classical in
/-- **Total load through one step**: the seed-weighted lengths of the comparison paths through
$(z, w)$ add up to at most $4 (m+n)! \, (1 + T)$ for a Glauber step, $T$ the number of tower pairs
through it, and to $0$ otherwise. -/
private theorem sum_card_mul_load_le {z w : (rectGridGraph m n).Coloring (Fin 3)} (hzw : z ≠ w) :
    ∑ x, ∑ y, (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card *
        ((pathEdges (cmpPath x y)).length * (pathEdges (cmpPath x y)).count (z, w)) ≤
      4 * (m + n).factorial * ((if ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj z w then 1 else
          0) +
        (towerPairsThrough z w).card) := by
  calc _ ≤ ∑ x, ∑ y, 4 * (m + n).factorial *
        ((if x = z ∧ y = w ∧ ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj z w then 1 else 0) +
          (if (x, y) ∈ towerPairsThrough z w then 1 else 0)) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ card_mul_load_le hzw x y
    _ = _ := by
        simp only [← mul_sum, sum_add_distrib]
        congr 2
        · simp [ite_and]
        · rw [← Fintype.sum_prod_type', sum_boole]
          simp

/-- **The load bound** ([GMP2004, Section 7]): with the comparison paths
`ProbabilityTheory.cmpPath`, the load of the chain with tower moves through a step of Glauber
dynamics is at most $((m + n)^2 + 1) / 4$ times the Glauber flow through it. -/
theorem pathLoad_cmpPath_le {z w : (rectGridGraph m n).Coloring (Fin 3)} (hzw : z ≠ w) :
    pathLoad (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (auxMatrix m n) cmpPath z w ≤
      ((((m + n : ℕ) : ℝ)) ^ 2 + 1) / 4 *
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3)) z *
          glauberGridColoringMatrix m n 3 z w) := by
  classical
  set S := ∑ x, ∑ y, (univ.filter fun θ : AuxSeed m n ↦ auxStep x θ = y).card *
    ((pathEdges (cmpPath x y)).length * (pathEdges (cmpPath x y)).count (z, w)) with hSdef
  have hload : pathLoad (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (auxMatrix m n)
      cmpPath z w = (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ /
        Fintype.card (AuxSeed m n) * (S : ℝ) := by
    simp only [hSdef, pathLoad_def, uniformDist_apply, auxMatrix_def, seedMatrix_apply]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    ring
  have hsum : S ≤ _ := sum_card_mul_load_le hzw
  have hπ : (0 : ℝ) ≤ (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ := by positivity
  rw [hload, uniformDist_apply]
  by_cases hadj : ((rectGridGraph m n).recoloringGraph (Fin 3)).Adj z w
  · have hP := le_glauberGridColoringMatrix_of_adj hadj
    have hT := card_towerPairsThrough_le hadj
    rw [ite_eq_left hadj] at hsum
    have hS : (S : ℝ) ≤ 4 * (m + n).factorial * (1 + ((m + n : ℕ) : ℝ) ^ 2) := by
      have h' : S ≤ 4 * (m + n).factorial * (1 + (m + n) ^ 2) :=
        hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hT 1))
      exact_mod_cast h'
    have hm : (0 : ℝ) < m := by
      have := hadj.ne
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        exact absurd (Subsingleton.elim z w) hzw
      · exact_mod_cast h0
    have hn : (0 : ℝ) < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exact absurd (Subsingleton.elim z w) hzw
      · exact_mod_cast h0
    have hΘ : (Fintype.card (AuxSeed m n) : ℝ) = m * n * 3 * (16 * (m + n).factorial) := by
      rw [card_auxSeed, auxDen_def]
      push_cast
      ring
    have hF : (0 : ℝ) < (m + n).factorial := by exact_mod_cast Nat.factorial_pos _
    calc _ ≤ (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ /
          Fintype.card (AuxSeed m n) * (4 * (m + n).factorial * (1 + ((m + n : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = ((((m + n : ℕ) : ℝ)) ^ 2 + 1) / 4 *
          ((Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ *
            (1 / ((m * n * 3 : ℕ) : ℝ))) := by
          rw [hΘ]
          push_cast
          field_simp
          ring
      _ ≤ _ := by gcongr
  · have hT : (towerPairsThrough z w).card = 0 :=
      card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun xy hxy ↦
        hadj (adj_of_mem_towerPairsThrough hxy))
    rw [ite_eq_right hadj, hT] at hsum
    have hS0 : S = 0 := by omega
    rw [hS0, Nat.cast_zero, mul_zero]
    have hP : 0 ≤ glauberGridColoringMatrix m n 3 z w := by
      rw [glauberGridColoringMatrix_apply]
      positivity
    positivity

/-- A grid with at least one cell has two distinct proper $3$-colorings. -/
theorem nontrivial_coloring (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nontrivial ((rectGridGraph m n).Coloring (Fin 3)) := by
  let c₀ := heightColoring (RectGridHeightFn.standard m n) (RectGridHeightFn.standard m n).isHeight
  let c₁ : (rectGridGraph m n).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun u ↦ c₀ u + 1) fun {u v} hadj heq ↦
      c₀.valid hadj (add_right_cancel heq)
  refine ⟨c₀, c₁, fun h ↦ ?_⟩
  have hu := congrArg (fun c : (rectGridGraph m n).Coloring (Fin 3) ↦ c (⟨0, hm⟩, ⟨0, hn⟩)) h
  have h1 : (1 : Fin 3) = 0 := add_eq_left.mp hu.symm
  exact absurd h1 (by decide)

/-- **Comparison of spectral gaps** ([GMP2004, Section 7]): the absolute spectral
gap of Glauber dynamics is at least $\min(\gamma / A, 2/3)$, where $\gamma$ is the spectral gap of
the chain with tower moves and $A = ((m + n)^2 + 1) / 4$. -/
theorem min_spectralGap_auxMatrix_div_le_absSpectralGap (hm : 1 ≤ m) (hn : 1 ≤ n) :
    min ((auxMatrix m n).spectralGap / (((((m + n : ℕ) : ℝ)) ^ 2 + 1) / 4)) (2 * (1 / 3)) ≤
      (glauberGridColoringMatrix m n 3).absSpectralGap := by
  have := nontrivial_coloring hm hn
  have : Nonempty ((rectGridGraph m n).Coloring (Fin 3)) := inferInstance
  refine min_spectralGap_div_le_absSpectralGap_of_pathLoad_le (by positivity)
    (isStochasticMatrix_glauberGridColoringMatrix hm hn (by norm_num))
    (isReversibleMeasure_glauberGridColoringMatrix_uniformDist m n 3)
    (isStochasticMatrix_auxMatrix hm hn) (isReversibleMeasure_auxMatrix_uniformDist m n)
    (isProbDist_uniformDist _) (fun x ↦ ?_) cmpPath head?_cmpPath getLast?_cmpPath
    (fun z w hzw ↦ pathLoad_cmpPath_le hzw) (third_le_glauberGridColoringMatrix_self hm hn)
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

end GlauberGap

/-! ### Mixing time of Glauber dynamics -/

section GlauberMixing

variable {m n : ℕ}

/-- The mixing-time bound of the chain with tower moves from
`ProbabilityTheory.mixingTime_auxMatrix_le`. -/
@[expose] noncomputable def auxMixingBound (m n : ℕ) : ℕ :=
  ⌈4 * ((m * n * (m + n) : ℕ) : ℝ) ^ 2 / (1 / (48 * m * n * (m + n)))⌉₊ + 1

/-- Definitional unfolding of `ProbabilityTheory.auxMixingBound`. -/
lemma auxMixingBound_def (m n : ℕ) : auxMixingBound m n =
    ⌈4 * ((m * n * (m + n) : ℕ) : ℝ) ^ 2 / (1 / (48 * m * n * (m + n)))⌉₊ + 1 := rfl

/-- **Spectral gap of the chain with tower moves**: for $m, n \ge 2$ its absolute spectral gap is
at least $1 / (1 + B / \log 2)$, $B$ = `ProbabilityTheory.auxMixingBound`, by the lower bound of
the mixing time in terms of the relaxation time. -/
private theorem inv_le_absSpectralGap_auxMatrix (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (1 + (auxMixingBound m n : ℝ) / Real.log 2)⁻¹ ≤ (auxMatrix m n).absSpectralGap := by
  have := nontrivial_coloring (m := m) (n := n) (by omega) (by omega)
  have hP := isStochasticMatrix_auxMatrix (m := m) (n := n) (by omega) (by omega)
  have hPrim := isPrimitive_auxMatrix (m := m) (n := n) (by omega) (by omega)
  have hlow := relaxationTime_sub_one_mul_log_inv_two_mul_le_mixingTime hP hPrim
    (isReversibleMeasure_auxMatrix_uniformDist m n) (isProbDist_uniformDist _)
    (ε := 1 / 4) (by norm_num)
  have hmix : ((auxMatrix m n).mixingTime
      (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤ auxMixingBound m n := by
    rw [auxMixingBound_def]
    exact_mod_cast mixingTime_auxMatrix_le hm hn
  have hlog : Real.log (2 * (1 / 4 : ℝ))⁻¹ = Real.log 2 := by norm_num
  rw [hlog] at hlow
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap := absSpectralGap_pos_of_isPrimitive hP hPrim
  have hrel : (auxMatrix m n).relaxationTime ≤ 1 + (auxMixingBound m n : ℝ) / Real.log 2 := by
    have h1 : ((auxMatrix m n).relaxationTime - 1) ≤ (auxMixingBound m n : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      exact hlow.trans hmix
    linarith
  rw [relaxationTime_def] at hrel
  rw [inv_le_comm₀ (by positivity) hgap, ← one_div]
  exact hrel

/-- **Mixing time of Glauber dynamics** ([GMP2004, Section 7], before
simplification): for $m, n \ge 2$, Glauber dynamics on proper $3$-colorings of the $m \times n$
grid mixes to total-variation distance $1/4$ within
$\max(A (1 + B / \log 2), 3/2) \log (4 N)$ steps, where $A = ((m + n)^2 + 1)/4$ is the load
bound, $B$ = `ProbabilityTheory.auxMixingBound` the mixing bound of the chain with tower moves and
$N$ the number of colorings. -/
theorem mixingTime_glauberGridColoringMatrix_le_max (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      max ((((m + n : ℕ) : ℝ) ^ 2 + 1) / 4 * (1 + (auxMixingBound m n : ℝ) / Real.log 2)) (3 / 2) *
        Real.log (4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3))) := by
  have := nontrivial_coloring (m := m) (n := n) (by omega) (by omega)
  have hP := isStochasticMatrix_glauberGridColoringMatrix (m := m) (n := n) (q := 3)
    (by omega) (by omega) (by norm_num)
  have hPrim := isPrimitive_glauberGridColoringMatrix (m := m) (n := n) (by omega) (by omega)
  have hrev := isReversibleMeasure_glauberGridColoringMatrix_uniformDist m n 3
  set A : ℝ := (((m + n : ℕ) : ℝ) ^ 2 + 1) / 4 with hA
  set T : ℝ := 1 + (auxMixingBound m n : ℝ) / Real.log 2 with hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 < A := by positivity
  have hT0 : 0 < T := by positivity
  have hspec : T⁻¹ ≤ (auxMatrix m n).spectralGap :=
    (inv_le_absSpectralGap_auxMatrix hm hn).trans (absSpectralGap_le_spectralGap _)
  have hg : min (T⁻¹ / A) (2 * (1 / 3)) ≤ (glauberGridColoringMatrix m n 3).absSpectralGap :=
    (min_le_min_right _ (div_le_div_of_nonneg_right hspec hA0.le)).trans
      (min_spectralGap_auxMatrix_div_le_absSpectralGap (by omega) (by omega))
  have hg0 : 0 < min (T⁻¹ / A) (2 * (1 / 3)) := lt_min (by positivity) (by norm_num)
  have hrel : (glauberGridColoringMatrix m n 3).relaxationTime ≤ max (A * T) (3 / 2) := by
    rw [relaxationTime_def]
    refine (one_div_le_one_div_of_le hg0 hg).trans ?_
    rcases min_cases (T⁻¹ / A) (2 * (1 / 3)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · rw [one_div_div, div_inv_eq_mul, mul_comm]
      exact le_max_left _ _
    · norm_num
  have hN : (0 : ℝ) < Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hinf : univ.inf' univ_nonempty (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) =
      (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ := by
    rw [uniformDist_def, inf'_const]
  have hεπ : (1 / 4 : ℝ) * univ.inf' univ_nonempty
      (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) ≤ 1 := by
    rw [hinf]
    have : (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr Fintype.card_pos)
    linarith
  have hup := mixingTime_le_relaxationTime_mul_log_inv_mul hP hPrim hrev
    (isProbDist_uniformDist _) (ε := 1 / 4) (by norm_num) hεπ
  rw [hinf] at hup
  have hlogN : (1 / 4 * (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ)⁻¹)⁻¹ =
      4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) := by
    field_simp
  rw [hlogN] at hup
  have hlog0 : 0 ≤ Real.log (4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3))) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) :=
        Nat.one_le_cast.mpr Fintype.card_pos
      linarith)
  exact hup.trans (mul_le_mul_of_nonneg_right hrel hlog0)

/-- A grid has at most $3^{m n}$ proper $3$-colorings. -/
theorem card_coloring_le (m n : ℕ) :
    Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) ≤ 3 ^ (m * n) := by
  have h := Fintype.card_le_of_injective
    (fun c : (rectGridGraph m n).Coloring (Fin 3) ↦ (c : Fin m × Fin n → Fin 3))
    DFunLike.coe_injective
  simpa using h

/-- The mixing bound of the chain with tower moves is at most $192 D^3 + 2$, $D = m n (m + n)$. -/
private theorem auxMixingBound_le (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (auxMixingBound m n : ℝ) ≤ 192 * ((m : ℝ) * n * (m + n)) ^ 3 + 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 4 * ((m * n * (m + n) : ℕ) : ℝ) ^ 2 / (1 / (48 * m * n * (m + n))) =
      192 * ((m : ℝ) * n * (m + n)) ^ 3 := by
    push_cast
    field_simp
    ring
  have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
    4 * ((m * n * (m + n) : ℕ) : ℝ) ^ 2 / (1 / (48 * m * n * (m + n))) by positivity)
  rw [hx] at hceil
  rw [auxMixingBound_def, hx]
  push_cast
  linarith

/-- **Polynomial mixing of Glauber dynamics** ([GMP2004]): for $m, n \ge 2$,
Glauber dynamics on proper $3$-colorings of the $m \times n$ grid mixes to total-variation
distance $1/4$ within $600 (m + n)^5 (m n)^4$ steps. -/
theorem mixingTime_glauberGridColoringMatrix_le_poly (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      600 * ((m : ℝ) + n) ^ 5 * ((m : ℝ) * n) ^ 4 := by
  have hmain := mixingTime_glauberGridColoringMatrix_le_max hm hn
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set S : ℝ := (m : ℝ) + n with hS
  set Pm : ℝ := (m : ℝ) * n with hPm
  have hS4 : 4 ≤ S := by linarith
  have hP4 : 4 ≤ Pm := by nlinarith
  set D : ℝ := Pm * S with hD
  have hD1 : 1 ≤ D := by nlinarith
  have hD3 : 1 ≤ D ^ 3 := one_le_pow₀ hD1
  -- the number of colorings and its logarithm
  have hN1 : (1 : ℝ) ≤ Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) := by
    have := nontrivial_coloring (m := m) (n := n) (by omega) (by omega)
    exact Nat.one_le_cast.mpr Fintype.card_pos
  have hN : (Fintype.card ((rectGridGraph m n).Coloring (Fin 3)) : ℝ) ≤ 3 ^ (m * n) := by
    exact_mod_cast card_coloring_le m n
  have hlog : Real.log (4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3))) ≤ 3 * Pm := by
    have h1 : Real.log (4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3))) ≤
        Real.log (4 * 3 ^ (m * n)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (4 * (3 : ℝ) ^ (m * n)) = Real.log 4 + (m * n : ℕ) * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h3 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h4 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have h5 : ((m * n : ℕ) : ℝ) = Pm := by rw [hPm]; push_cast; ring
    rw [h2, h5] at h1
    nlinarith
  -- the mixing bound of the chain with tower moves, divided by `log 2`
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hB := auxMixingBound_le (m := m) (n := n) (by omega) (by omega)
  have hB0 : (0 : ℝ) ≤ auxMixingBound m n := Nat.cast_nonneg _
  have hBdiv : (auxMixingBound m n : ℝ) / Real.log 2 ≤ 2 * auxMixingBound m n := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hT : 1 + (auxMixingBound m n : ℝ) / Real.log 2 ≤ 389 * D ^ 3 := by
    have : (auxMixingBound m n : ℝ) ≤ 192 * D ^ 3 + 2 := by rw [hD, hPm, hS]; exact hB
    linarith
  have hT0 : 0 ≤ 1 + (auxMixingBound m n : ℝ) / Real.log 2 := by positivity
  have hA : (((m + n : ℕ) : ℝ) ^ 2 + 1) / 4 ≤ S ^ 2 / 2 := by
    have : ((m + n : ℕ) : ℝ) = S := by rw [hS]; push_cast; ring
    rw [this]
    nlinarith
  have hmax : max ((((m + n : ℕ) : ℝ) ^ 2 + 1) / 4 * (1 + (auxMixingBound m n : ℝ) / Real.log 2))
      (3 / 2) ≤ 195 * S ^ 2 * D ^ 3 := by
    have hS2 : 16 ≤ S ^ 2 := by nlinarith
    refine max_le ?_ (by nlinarith)
    calc _ ≤ S ^ 2 / 2 * (389 * D ^ 3) := mul_le_mul hA hT hT0 (by positivity)
      _ ≤ 195 * S ^ 2 * D ^ 3 := by nlinarith
  have hlog0 : 0 ≤ Real.log (4 * Fintype.card ((rectGridGraph m n).Coloring (Fin 3))) :=
    Real.log_nonneg (by linarith)
  calc _ ≤ _ := hmain
    _ ≤ 195 * S ^ 2 * D ^ 3 * (3 * Pm) := mul_le_mul hmax hlog hlog0 (by positivity)
    _ = 585 * S ^ 5 * Pm ^ 4 := by rw [hD]; ring
    _ ≤ 600 * S ^ 5 * Pm ^ 4 := by gcongr; norm_num

/-- **Goldberg–Martin–Paterson mixing bound**: for $m, n \ge 2$, Glauber dynamics on proper
$3$-colorings of the $m \times n$ grid mixes to total-variation distance $1/4$ within
$19200 \min(m, n)^4 \max(m, n)^9$ steps. -/
theorem mixingTime_glauberGridColoringMatrix_le_min_max (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
      19200 * ((min m n : ℕ) : ℝ) ^ 4 * ((max m n : ℕ) : ℝ) ^ 9 := by
  refine (mixingTime_glauberGridColoringMatrix_le_poly hm hn).trans ?_
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      600 * (a + b) ^ 5 * (a * b) ^ 4 ≤ 19200 * a ^ 4 * b ^ 9 := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have h1 : (a + b) ^ 5 ≤ (2 * b) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
    calc 600 * (a + b) ^ 5 * (a * b) ^ 4 ≤ 600 * (2 * b) ^ 5 * (a * b) ^ 4 := by gcongr
      _ = 19200 * a ^ 4 * b ^ 9 := by ring
  rcases le_total m n with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact key _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr h)
  · rw [min_eq_right h, max_eq_left h]
    have := key _ _ (Nat.cast_nonneg _) (Nat.cast_le.mpr h)
    calc 600 * ((m : ℝ) + n) ^ 5 * ((m : ℝ) * n) ^ 4 =
          600 * ((n : ℝ) + m) ^ 5 * ((n : ℝ) * m) ^ 4 := by ring
      _ ≤ _ := this

/-- The Goldberg–Martin–Paterson theorem in the form the paper proves it (it assumes
$2 \le m \le n$): Glauber dynamics on proper $3$-colorings of the $m \times n$ grid mixes to
total-variation distance $1/4$ in at most $C m^4 n^9$ steps. This is
`glauber_grid_three_coloring_mixing` restricted to $2 \le m \le n$. -/
theorem glauber_grid_three_coloring_mixing_of_two_le_of_le :
    ∃ C > 0, ∀ (m n : ℕ), 2 ≤ m → m ≤ n →
      ((glauberGridColoringMatrix m n 3).mixingTime
        (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) : ℝ) ≤
        C * (m : ℝ) ^ 4 * (n : ℝ) ^ 9 := by
  refine ⟨19200, by norm_num, fun m n hm hmn ↦ ?_⟩
  have h := mixingTime_glauberGridColoringMatrix_le_min_max hm (hm.trans hmn)
  rwa [min_eq_left hmn, max_eq_right hmn] at h

end GlauberMixing

end ProbabilityTheory
