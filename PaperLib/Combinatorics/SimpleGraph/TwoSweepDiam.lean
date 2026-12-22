/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric

/-!
# Computable Adjacency-List BFS and Linear-Time Two-Sweep Tree Diameter

This module develops a computable adjacency-list graph carrier on `Fin n`, a verified FIFO queue
breadth-first search algorithm returning exact shortest-path distances, a farthest vertex, and an
explicit neighbor-inspection count, and the linear-time two-sweep tree diameter algorithm:

1. **Computable adjacency-list graphs (`SimpleGraph.AdjListGraph`,
   `SimpleGraph.AdjListGraph.Represents`)**:
   - Representation predicate ensuring each neighbor list is duplicate-free and matches graph
     adjacency, with exact list-length identity
     `SimpleGraph.AdjListGraph.Represents.length_adj_eq_degree` and tree degree-sum identity
     `SimpleGraph.AdjListGraph.Represents.sum_adj_length_of_isTree` ($\sum_u |A(u)| = 2(n - 1)$).
2. **Computable FIFO queue BFS (`SimpleGraph.relaxNeighbors`, `SimpleGraph.adjListBfsLoop`,
   `SimpleGraph.adjListBfs`)**:
   - Distance correctness `SimpleGraph.adjListBfs_dist_eq_of_reachable` and
     `SimpleGraph.adjListBfs_dist_eq`.
   - Farthest-vertex optimality `SimpleGraph.adjListBfs_farthest_spec`.
   - Linear neighbor-inspection bound `SimpleGraph.adjListBfs_steps_le`.
3. **Linear-time two-sweep tree diameter (`SimpleGraph.twoSweepTreeDiam`)**:
   - Combined with `SimpleGraph.IsTree.twoSweep_dist_eq_diam` from
     `PaperLib.Combinatorics.SimpleGraph.BoxProductMetric`, proves exact diameter recovery and
     the linear work bound `4 * (n - 1)` in `SimpleGraph.twoSweepTreeDiam_spec`.
   - Computable path-graph adjacency list `SimpleGraph.pathGraphAdjList`, representation theorem
     `SimpleGraph.represents_pathGraphAdjList`, and concrete witness
     `SimpleGraph.twoSweepTreeDiam_pathGraph_four`.

## Main declarations

- `SimpleGraph.AdjListGraph`, `SimpleGraph.AdjListGraph.Represents`,
  `SimpleGraph.AdjListGraph.represents_def`, `SimpleGraph.AdjListGraph.represents_iff`,
  `SimpleGraph.AdjListGraph.Represents.nodup`, `SimpleGraph.AdjListGraph.Represents.mem_adj_iff`,
  `SimpleGraph.AdjListGraph.Represents.length_adj_eq_degree`,
  `SimpleGraph.AdjListGraph.Represents.sum_adj_length_of_isTree`
- `SimpleGraph.relaxNeighbors`, `SimpleGraph.adjListBfsLoop`, `SimpleGraph.adjListBfs`,
  `SimpleGraph.adjListBfs_def`, `SimpleGraph.adjListBfs_dist_eq_of_reachable`,
  `SimpleGraph.adjListBfs_dist_eq`, `SimpleGraph.adjListBfs_farthest_spec`,
  `SimpleGraph.adjListBfs_steps_le`
- `SimpleGraph.twoSweepTreeDiam`, `SimpleGraph.twoSweepTreeDiam_def`,
  `SimpleGraph.twoSweepTreeDiam_spec`
- `SimpleGraph.pathGraphAdjList`, `SimpleGraph.pathGraphAdjList_def`,
  `SimpleGraph.represents_pathGraphAdjList`, `SimpleGraph.twoSweepTreeDiam_pathGraph_four`

## References

* Alejandro Estrada-Moreno, *On the $k$-partition dimension of graphs*, arXiv:1805.04966 (2018)
  (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Computable Adjacency-List Graph Representation -/

section AdjListGraph

/-- Computable adjacency-list representation of a graph on `Fin n`, storing for each vertex
`u : Fin n` its list of neighbors `adj u`. -/
@[ext]
structure AdjListGraph (n : ℕ) where
  /-- List of neighbors of each vertex. -/
  adj : Fin n → List (Fin n)

/-- An adjacency-list graph `A` represents a simple graph `G` on `Fin n` if each neighbor list
`A.adj u` is duplicate-free and contains precisely the neighbors of `u` in `G`. -/
def AdjListGraph.Represents {n : ℕ} (A : AdjListGraph n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u : Fin n, (A.adj u).Nodup ∧ ∀ v : Fin n, v ∈ A.adj u ↔ G.Adj u v

lemma AdjListGraph.represents_def {n : ℕ} (A : AdjListGraph n) (G : SimpleGraph (Fin n)) :
    A.Represents G = ∀ u : Fin n, (A.adj u).Nodup ∧ ∀ v : Fin n, v ∈ A.adj u ↔ G.Adj u v := rfl

@[simp, grind =]
lemma AdjListGraph.represents_iff {n : ℕ} (A : AdjListGraph n) (G : SimpleGraph (Fin n)) :
    A.Represents G ↔ ∀ u : Fin n, (A.adj u).Nodup ∧ ∀ v : Fin n, v ∈ A.adj u ↔ G.Adj u v :=
  Iff.rfl

lemma AdjListGraph.Represents.nodup {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (u : Fin n) : (A.adj u).Nodup := (hA u).1

lemma AdjListGraph.Represents.mem_adj_iff {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (u v : Fin n) : v ∈ A.adj u ↔ G.Adj u v := (hA u).2 v

/-- In a valid adjacency-list representation of `G`, each neighbor list has length `G.degree u`. -/
theorem AdjListGraph.Represents.length_adj_eq_degree {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G) (u : Fin n) :
    (A.adj u).length = G.degree u := by
  have hfin : (A.adj u).toFinset = G.neighborFinset u := by
    ext v
    simp [hA.mem_adj_iff]
  rw [← List.toFinset_card_of_nodup (hA.nodup u), hfin, card_neighborFinset_eq_degree]

/-- In a valid adjacency-list representation of a finite tree on `Fin n`, the total adjacency-list
length equals `2 * (n - 1)`. -/
theorem AdjListGraph.Represents.sum_adj_length_of_isTree {n : ℕ} {A : AdjListGraph n}
    {T : SimpleGraph (Fin n)} (hA : A.Represents T) (hT : T.IsTree) :
    ∑ u : Fin n, (A.adj u).length = 2 * (n - 1) := by
  classical
  have hdeg : ∑ u : Fin n, (A.adj u).length = ∑ u : Fin n, T.degree u :=
    Finset.sum_congr rfl fun u _ ↦ hA.length_adj_eq_degree u
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hcard := hT.card_edgeFinset
  rw [Fintype.card_fin] at hcard
  rw [hdeg, hhand]
  omega

end AdjListGraph

/-! ### 2. Computable FIFO Queue BFS -/

section AdjListBfs

/-- Scan a neighbor list `ws`, collecting all vertices currently unvisited (`dist w = none`) and
assigning them distance `some d`. -/
def relaxNeighbors {n : ℕ} (d : ℕ) :
    List (Fin n) → (Fin n → Option ℕ) → List (Fin n) × (Fin n → Option ℕ)
  | [], dist => ([], dist)
  | w :: ws, dist =>
    match dist w with
    | some _ => relaxNeighbors d ws dist
    | none =>
      let res := relaxNeighbors d ws (Function.update dist w (some d))
      (w :: res.1, res.2)

@[simp, grind =]
lemma relaxNeighbors_nil {n : ℕ} (d : ℕ) (dist : Fin n → Option ℕ) :
    relaxNeighbors d [] dist = ([], dist) := rfl

private lemma relaxNeighbors_spec {n : ℕ} (d : ℕ) (ws : List (Fin n)) (hnd : ws.Nodup)
    (dist : Fin n → Option ℕ) :
    let res := relaxNeighbors d ws dist
    res.1.Nodup ∧
      (∀ x, x ∈ res.1 ↔ x ∈ ws ∧ dist x = none) ∧
      (∀ x, res.2 x = if x ∈ ws ∧ dist x = none then some d else dist x) := by
  induction ws generalizing dist with
  | nil => simp [relaxNeighbors]
  | cons w ws ih =>
    rcases List.nodup_cons.mp hnd with ⟨hw, hnd'⟩
    cases hdw : dist w with
    | some k =>
      have ⟨h1, h2, h3⟩ := ih hnd' dist
      refine ⟨?_, ?_, ?_⟩
      · simpa [relaxNeighbors, hdw] using h1
      · intro x
        simp only [relaxNeighbors, hdw, h2, List.mem_cons]
        constructor
        · rintro ⟨hx, hdx⟩; exact ⟨Or.inr hx, hdx⟩
        · rintro ⟨rfl | hx, hdx⟩
          · simp [hdw] at hdx
          · exact ⟨hx, hdx⟩
      · intro x
        simp only [relaxNeighbors, hdw, h3, List.mem_cons]
        by_cases hxw : x = w
        · subst hxw; simp [hdw]
        · simp [hxw]
    | none =>
      let dist₁ := Function.update dist w (some d)
      have ⟨h1, h2, h3⟩ := ih hnd' dist₁
      have hdist₁_ne : ∀ {x}, x ≠ w → dist₁ x = dist x := fun hx ↦ by simp [dist₁, hx]
      refine ⟨?_, ?_, ?_⟩
      · simp only [relaxNeighbors, hdw, List.nodup_cons]
        exact ⟨fun hmem ↦ hw ((h2 w).mp hmem).1, h1⟩
      · intro x
        simp only [relaxNeighbors, hdw, List.mem_cons]
        by_cases hxw : x = w
        · subst hxw; simp [hdw]
        · simp only [hxw, false_or]
          exact (h2 x).trans (by simp [hdist₁_ne hxw])
      · intro x
        simp only [relaxNeighbors, hdw, List.mem_cons]
        by_cases hxw : x = w
        · subst hxw
          rw [h3 x]
          simp [hw, hdw, dist₁]
        · rw [h3 x]
          simp [hxw, hdist₁_ne hxw]

/-- Fuel-bounded computable FIFO queue BFS loop on an adjacency-list graph `A`, returning
`(dist, farthest, steps)`. -/
def adjListBfsLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → List (Fin n) → (Fin n → Option ℕ) → Fin n → ℕ →
      (Fin n → Option ℕ) × Fin n × ℕ
  | 0, _, dist, last, steps => (dist, last, steps)
  | _ + 1, [], dist, last, steps => (dist, last, steps)
  | fuel + 1, u :: rest, dist, _, steps =>
    let du := (dist u).getD 0
    let res := relaxNeighbors (du + 1) (A.adj u) dist
    adjListBfsLoop A fuel (rest ++ res.1) res.2 u (steps + (A.adj u).length)

@[simp, grind =]
lemma adjListBfsLoop_zero {n : ℕ} (A : AdjListGraph n) (q : List (Fin n))
    (dist : Fin n → Option ℕ) (last : Fin n) (steps : ℕ) :
    adjListBfsLoop A 0 q dist last steps = (dist, last, steps) := rfl

@[simp, grind =]
lemma adjListBfsLoop_nil {n : ℕ} (A : AdjListGraph n) (fuel : ℕ)
    (dist : Fin n → Option ℕ) (last : Fin n) (steps : ℕ) :
    adjListBfsLoop A fuel [] dist last steps = (dist, last, steps) := by
  cases fuel <;> rfl

/-- Computable FIFO queue BFS on an adjacency-list graph `A` starting from `r`, returning
`(dist, farthest, steps)` where `dist` maps reachable vertices to their shortest-path distance,
`farthest` is a reachable vertex maximizing distance from `r`, and `steps` counts neighbor
inspections. -/
def adjListBfs {n : ℕ} (A : AdjListGraph n) (r : Fin n) :
    (Fin n → Option ℕ) × Fin n × ℕ :=
  adjListBfsLoop A n [r] (Function.update (fun _ ↦ none) r (some 0)) r 0

lemma adjListBfs_def {n : ℕ} (A : AdjListGraph n) (r : Fin n) :
    adjListBfs A r =
      adjListBfsLoop A n [r] (Function.update (fun _ ↦ none) r (some 0)) r 0 := rfl

private structure AdjBfsInv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n)
    (queue : List (Fin n)) (dist : Fin n → Option ℕ) (last : Fin n) (steps : ℕ) : Prop where
  dist_r : dist r = some 0
  nodup : queue.Nodup
  queue_some : ∀ v ∈ queue, (dist v).isSome
  dist_eq : ∀ v d, dist v = some d → G.Reachable r v ∧ G.dist r v = d
  expanded_closed : ∀ v, (dist v).isSome → v ∉ queue → ∀ w, G.Adj v w → (dist w).isSome
  sorted : queue.Pairwise (fun a b ↦ G.dist r a ≤ G.dist r b)
  diam_le_one : ∀ a ∈ queue, ∀ b ∈ queue, G.dist r b ≤ G.dist r a + 1
  closer_expanded : ∀ u ∈ queue.head?, ∀ z,
    G.Reachable r z → G.dist r z < G.dist r u → (dist z).isSome ∧ z ∉ queue
  last_mem : (dist last).isSome
  last_ge_expanded : ∀ v, (dist v).isSome → v ∉ queue → G.dist r v ≤ G.dist r last
  last_le_queue : ∀ u ∈ queue, G.dist r last ≤ G.dist r u
  steps_eq :
    steps = ∑ v ∈ Finset.univ.filter (fun v ↦ (dist v).isSome ∧ v ∉ queue), G.degree v

private lemma exists_adj_dist_pred_fin {n : ℕ} {G : SimpleGraph (Fin n)} {r z : Fin n} {m : ℕ}
    (hr : G.Reachable r z) (hd : G.dist r z = m + 1) :
    ∃ y, G.Reachable r y ∧ G.dist r y = m ∧ G.Adj y z := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hrev_len : p.reverse.length = m + 1 := by rw [Walk.length_reverse, hp, hd]
  cases hrev : p.reverse with
  | nil => simp [hrev] at hrev_len
  | @cons _ y _ hadj q =>
    have hq_len : q.length = m := by rw [hrev, Walk.length_cons] at hrev_len; omega
    have hry : G.Reachable r y := q.reverse.reachable
    have hdy_le : G.dist r y ≤ m :=
      (dist_le q.reverse).trans_eq (by rw [Walk.length_reverse, hq_len])
    have hdz_le : G.dist r z ≤ G.dist r y + 1 :=
      (hadj.symm.reachable.dist_triangle_right r).trans_eq
        (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
    exact ⟨y, hry, by omega, hadj.symm⟩

private lemma AdjBfsInv.isSome_of_dist_le_head {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {r u z : Fin n} {rest : List (Fin n)} {dist : Fin n → Option ℕ}
    {last : Fin n} {steps : ℕ} (hinv : AdjBfsInv G r (u :: rest) dist last steps)
    (hrz : G.Reachable r z) (hdz : G.dist r z ≤ G.dist r u) :
    (dist z).isSome := by
  cases h : G.dist r z with
  | zero =>
    have hzr : z = r := (hrz.dist_eq_zero_iff.mp h).symm
    subst hzr
    simp [hinv.dist_r]
  | succ m =>
    obtain ⟨y, hry, hdy, hadj⟩ := exists_adj_dist_pred_fin hrz h
    obtain ⟨hy_s, hy_nq⟩ := hinv.closer_expanded u (by simp) y hry (by omega)
    exact hinv.expanded_closed y hy_s hy_nq z hadj

private lemma AdjBfsInv.dist_fresh_eq {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {r u w : Fin n} {rest : List (Fin n)} {dist : Fin n → Option ℕ} {last : Fin n} {steps : ℕ}
    (hinv : AdjBfsInv G r (u :: rest) dist last steps)
    (hadj : G.Adj u w) (hnw : dist w = none) :
    G.Reachable r w ∧ G.dist r w = G.dist r u + 1 := by
  obtain ⟨du, hdu⟩ := Option.isSome_iff_exists.mp (hinv.queue_some u (by simp))
  have hru : G.Reachable r u := (hinv.dist_eq u du hdu).1
  have hrw : G.Reachable r w := hru.trans hadj.reachable
  have hle : G.dist r w ≤ G.dist r u + 1 :=
    (hadj.reachable.dist_triangle_right r).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
  have hgt : ¬ G.dist r w ≤ G.dist r u := fun h ↦ by
    have hs := hinv.isSome_of_dist_le_head hrw h
    simp [hnw] at hs
  exact ⟨hrw, by omega⟩

private lemma adjBfsInv_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : Fin n) :
    AdjBfsInv G r [r] (Function.update (fun _ ↦ none) r (some 0)) r 0 where
  dist_r := by simp
  nodup := List.nodup_singleton r
  queue_some v hv := by simp only [List.mem_singleton] at hv; subst hv; simp
  dist_eq v d hvd := by
    by_cases hvr : v = r
    · subst hvr; simp only [Function.update_self, Option.some.injEq] at hvd
      exact ⟨Reachable.refl v, by simp [hvd]⟩
    · simp [hvr] at hvd
  expanded_closed v hv hnq := by
    by_cases hvr : v = r
    · subst hvr; simp at hnq
    · simp [hvr] at hv
  sorted := List.pairwise_singleton _ _
  diam_le_one a ha b hb := by
    simp only [List.mem_singleton] at ha hb; simp [ha, hb]
  closer_expanded u hu z _ hlt := by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    subst hu; simp at hlt
  last_mem := by simp
  last_ge_expanded v hv hnq := by
    by_cases hvr : v = r
    · subst hvr; simp at hnq
    · simp [hvr] at hv
  last_le_queue u hu := by simp only [List.mem_singleton] at hu; subst hu; simp
  steps_eq := by
    symm
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton] at hv
    simp [hv.2] at hv

private lemma adjBfsInv_step {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hA : A.Represents G) {r u : Fin n} {rest : List (Fin n)}
    {dist : Fin n → Option ℕ} {last : Fin n} {steps : ℕ}
    (hinv : AdjBfsInv G r (u :: rest) dist last steps) :
    let du := (dist u).getD 0
    let res := relaxNeighbors (du + 1) (A.adj u) dist
    AdjBfsInv G r (rest ++ res.1) res.2 u (steps + (A.adj u).length) := by
  dsimp only
  obtain ⟨du, hdu⟩ := Option.isSome_iff_exists.mp (hinv.queue_some u (by simp))
  have hdu_eq : G.dist r u = du := (hinv.dist_eq u du hdu).2
  have hdu_get : (dist u).getD 0 = du := by simp [hdu]
  rw [hdu_get]
  have ⟨hfresh_nd, hfresh_mem, hdist'_eq⟩ :=
    relaxNeighbors_spec (du + 1) (A.adj u) (hA.nodup u) dist
  set res := relaxNeighbors (du + 1) (A.adj u) dist
  rcases List.nodup_cons.mp hinv.nodup with ⟨hu_not_rest, hrest_nd⟩
  have hfresh_adj : ∀ w ∈ res.1, G.Adj u w ∧ dist w = none := fun w hw ↦
    ⟨(hA.mem_adj_iff u w).mp ((hfresh_mem w).mp hw).1, ((hfresh_mem w).mp hw).2⟩
  have hfresh_dist : ∀ w ∈ res.1, G.Reachable r w ∧ G.dist r w = du + 1 := fun w hw ↦ by
    have ⟨hadj, hnone⟩ := hfresh_adj w hw
    have ⟨hr, hd⟩ := hinv.dist_fresh_eq hadj hnone
    exact ⟨hr, hd.trans (congrArg (· + 1) hdu_eq)⟩
  have hdist'_isSome : ∀ v, (res.2 v).isSome ↔ (dist v).isSome ∨ v ∈ res.1 := fun v ↦ by
    rw [hdist'_eq v, hfresh_mem v]
    by_cases hv : v ∈ A.adj u ∧ dist v = none
    · simp [hv]
    · simp [hv]
  have hrest_disj : ∀ x ∈ rest, x ∉ res.1 := fun x hx hxf ↦ by
    have hxs := hinv.queue_some x (List.mem_cons_of_mem u hx)
    rw [(hfresh_adj x hxf).2] at hxs; simp at hxs
  have hu_not_fresh : u ∉ res.1 := fun huf ↦ by
    rw [(hfresh_adj u huf).2] at hdu; simp at hdu
  refine
    { dist_r := ?_
      nodup := List.nodup_append.mpr ⟨hrest_nd, hfresh_nd, fun a ha b hb hab ↦
        hrest_disj a ha (hab ▸ hb)⟩
      queue_some := fun v hv ↦ by
        rw [hdist'_isSome]
        rcases List.mem_append.mp hv with h1 | h2
        · exact Or.inl (hinv.queue_some v (List.mem_cons_of_mem u h1))
        · exact Or.inr h2
      dist_eq := fun v d hvd ↦ by
        rw [hdist'_eq v] at hvd
        split_ifs at hvd with hv
        · obtain rfl := Option.some.inj hvd
          exact hfresh_dist v ((hfresh_mem v).mpr hv)
        · exact hinv.dist_eq v d hvd
      expanded_closed := fun v hv hnq w hadj ↦ by
        rw [List.mem_append, not_or] at hnq
        have hvs : (dist v).isSome := (hdist'_isSome v).mp hv |>.resolve_right hnq.2
        rw [hdist'_isSome]
        by_cases hvu : v = u
        · subst hvu
          cases hdw : dist w with
          | some _ => exact Or.inl (by simp)
          | none => exact Or.inr ((hfresh_mem w).mpr ⟨(hA.mem_adj_iff v w).mpr hadj, hdw⟩)
        · have hv_nq : v ∉ u :: rest := by simp [hvu, hnq.1]
          exact Or.inl (hinv.expanded_closed v hvs hv_nq w hadj)
      sorted := ?_
      diam_le_one := ?_
      closer_expanded := ?_
      last_mem := (hdist'_isSome u).mpr (Or.inl (by simp [hdu]))
      last_ge_expanded := fun v hv hnq ↦ by
        rw [List.mem_append, not_or] at hnq
        have hvs : (dist v).isSome := (hdist'_isSome v).mp hv |>.resolve_right hnq.2
        by_cases hvu : v = u
        · subst hvu; exact le_rfl
        · have hv_nq : v ∉ u :: rest := by simp [hvu, hnq.1]
          exact (hinv.last_ge_expanded v hvs hv_nq).trans (hinv.last_le_queue u (by simp))
      last_le_queue := fun x hx ↦ by
        rcases List.mem_append.mp hx with h1 | h2
        · exact (List.pairwise_cons.mp hinv.sorted).1 x h1
        · have := (hfresh_dist x h2).2; omega
      steps_eq := ?_ }
  · rw [hdist'_eq r, hinv.dist_r]; simp
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_cons.mp hinv.sorted).2,
      List.pairwise_iff_getElem.mpr fun i j hi hj _ ↦ by
        have h1 := (hfresh_dist _ (List.getElem_mem hi)).2
        have h2 := (hfresh_dist _ (List.getElem_mem hj)).2
        omega,
      fun a ha b hb ↦ ?_⟩
    have h1 := hinv.diam_le_one u (by simp) a (List.mem_cons_of_mem u ha)
    have h2 := (hfresh_dist b hb).2
    omega
  · intro a ha b hb
    rcases List.mem_append.mp ha with ha1 | ha2 <;> rcases List.mem_append.mp hb with hb1 | hb2
    · exact hinv.diam_le_one a (List.mem_cons_of_mem u ha1) b (List.mem_cons_of_mem u hb1)
    · have ha_ge : G.dist r u ≤ G.dist r a := (List.pairwise_cons.mp hinv.sorted).1 a ha1
      have hb_eq := (hfresh_dist b hb2).2
      omega
    · have ha_eq := (hfresh_dist a ha2).2
      have hb_le := hinv.diam_le_one u (by simp) b (List.mem_cons_of_mem u hb1)
      omega
    · have ha_eq := (hfresh_dist a ha2).2
      have hb_eq := (hfresh_dist b hb2).2
      omega
  · intro head hhead z hrz hdz
    have hhead_mem : head ∈ rest ++ res.1 := List.mem_of_head? hhead
    have hhead_ge : G.dist r u ≤ G.dist r head := by
      rcases List.mem_append.mp hhead_mem with h1 | h2
      · exact (List.pairwise_cons.mp hinv.sorted).1 head h1
      · have := (hfresh_dist head h2).2; omega
    have hhead_le : G.dist r head ≤ G.dist r u + 1 := by
      rcases List.mem_append.mp hhead_mem with h1 | h2
      · exact hinv.diam_le_one u (by simp) head (List.mem_cons_of_mem u h1)
      · have := (hfresh_dist head h2).2; omega
    have hz_le_u : G.dist r z ≤ G.dist r u := by omega
    have hz_s : (dist z).isSome := hinv.isSome_of_dist_le_head hrz hz_le_u
    refine ⟨(hdist'_isSome z).mpr (Or.inl hz_s), ?_⟩
    rw [List.mem_append, not_or]
    refine ⟨fun hz_rest ↦ ?_,
      fun hz_fresh ↦ by rw [(hfresh_adj z hz_fresh).2] at hz_s; simp at hz_s⟩
    have hhead_rest : rest.head? = some head := by
      cases hrc : rest with
      | nil => simp [hrc] at hz_rest
      | cons a as =>
        rw [hrc, List.cons_append, List.head?_cons] at hhead
        simpa [hrc] using hhead
    have hle_z : G.dist r head ≤ G.dist r z := by
      cases hrc : rest with
      | nil => simp [hrc] at hz_rest
      | cons a as =>
        rw [hrc, List.head?_cons, Option.some.injEq] at hhead_rest
        subst hhead_rest
        rw [hrc, List.mem_cons] at hz_rest
        rcases hz_rest with rfl | hmem
        · exact le_rfl
        · have hsr := (List.pairwise_cons.mp hinv.sorted).2
          rw [hrc] at hsr
          exact (List.pairwise_cons.mp hsr).1 z hmem
    omega
  · have hset : Finset.univ.filter (fun v ↦ (res.2 v).isSome ∧ v ∉ rest ++ res.1) =
        insert u (Finset.univ.filter (fun v ↦ (dist v).isSome ∧ v ∉ u :: rest)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        List.mem_append, List.mem_cons, not_or, hdist'_isSome]
      by_cases hvu : v = u
      · subst hvu; simp [hdu, hu_not_rest, hu_not_fresh]
      · simp only [hvu, false_or, true_and, not_false_eq_true]
        by_cases hvr : v ∈ res.1
        · have hnone : dist v = none := (hfresh_adj v hvr).2
          simp [hvr, hnone]
        · simp [hvr]
    have hu_not_mem : u ∉ Finset.univ.filter (fun v ↦ (dist v).isSome ∧ v ∉ u :: rest) := by
      simp
    rw [hset, Finset.sum_insert hu_not_mem, ← hinv.steps_eq, hA.length_adj_eq_degree u, add_comm]

private lemma adjListBfsLoop_inv {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hA : A.Represents G) {r : Fin n} :
    ∀ (fuel : ℕ) (queue : List (Fin n)) (dist : Fin n → Option ℕ) (last : Fin n) (steps : ℕ),
      AdjBfsInv G r queue dist last steps →
      queue.length + (Finset.univ.filter fun v ↦ dist v = none).card ≤ fuel →
      let res := adjListBfsLoop A fuel queue dist last steps
      AdjBfsInv G r [] res.1 res.2.1 res.2.2
  | 0, queue, dist, last, steps, hinv, hfuel => by
    have hq : queue = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq
    exact hinv
  | fuel + 1, [], dist, last, steps, hinv, _ => hinv
  | fuel + 1, u :: rest, dist, last, steps, hinv, hfuel => by
    have hinv' := adjBfsInv_step hA hinv
    set res := relaxNeighbors ((dist u).getD 0 + 1) (A.adj u) dist
    have ⟨hfresh_nd, hfresh_mem, hdist'_eq⟩ :=
      relaxNeighbors_spec ((dist u).getD 0 + 1) (A.adj u) (hA.nodup u) dist
    have hsub : res.1.toFinset ⊆ Finset.univ.filter (fun v ↦ dist v = none) := fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((hfresh_mem v).mp (List.mem_toFinset.mp hv)).2
    have hsdiff : Finset.univ.filter (fun v ↦ res.2 v = none) =
        (Finset.univ.filter (fun v ↦ dist v = none)) \ res.1.toFinset := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        List.mem_toFinset]
      change (relaxNeighbors ((dist u).getD 0 + 1) (A.adj u) dist).2 v = none ↔
        dist v = none ∧ v ∉ (relaxNeighbors ((dist u).getD 0 + 1) (A.adj u) dist).1
      rw [hdist'_eq v, hfresh_mem v]
      by_cases hv : v ∈ A.adj u ∧ dist v = none
      · simp [hv]
      · simp [hv]
    have hcard_fresh : res.1.length = res.1.toFinset.card :=
      (List.toFinset_card_of_nodup hfresh_nd).symm
    have hcard_le : res.1.toFinset.card ≤ (Finset.univ.filter (fun v ↦ dist v = none)).card :=
      Finset.card_le_card hsub
    have hfuel' : (rest ++ res.1).length +
        (Finset.univ.filter fun v ↦ res.2 v = none).card ≤ fuel := by
      rw [List.length_append, hsdiff, Finset.card_sdiff_of_subset hsub, ← hcard_fresh]
      rw [List.length_cons] at hfuel
      omega
    exact adjListBfsLoop_inv hA fuel (rest ++ res.1) res.2 u (steps + (A.adj u).length)
      hinv' hfuel'

private lemma adjListBfs_inv {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hA : A.Represents G) (r : Fin n) :
    let res := adjListBfs A r
    AdjBfsInv G r [] res.1 res.2.1 res.2.2 := by
  refine adjListBfsLoop_inv hA n [r] (Function.update (fun _ ↦ none) r (some 0)) r 0
    (adjBfsInv_init G r) ?_
  have hfilter : Finset.univ.filter
      (fun v : Fin n ↦ Function.update (fun _ : Fin n ↦ (none : Option ℕ)) r (some 0) v = none) =
      Finset.univ.erase r := by
    ext v
    by_cases hvr : v = r <;> simp [hvr]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hr := r.isLt
  simp only [List.length_singleton]
  omega

private lemma isSome_of_reachable_of_adjBfsInv {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {r v : Fin n} {dist : Fin n → Option ℕ} {last : Fin n} {steps : ℕ}
    (hinv : AdjBfsInv G r [] dist last steps) (hr : G.Reachable r v) :
    (dist v).isSome := by
  obtain ⟨p⟩ := hr
  have hwalk : ∀ {a b : Fin n}, G.Walk a b → (dist a).isSome → (dist b).isSome := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      exact fun hx ↦ ih (hinv.expanded_closed x hx (by simp) y hadj)
  exact hwalk p (by simp [hinv.dist_r])

/-- Distance correctness of `SimpleGraph.adjListBfs`: for every vertex `v` reachable from `r`,
the BFS distance map equals `some (G.dist r v)`. -/
theorem adjListBfs_dist_eq_of_reachable {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {r v : Fin n} (hr : G.Reachable r v) :
    (adjListBfs A r).1 v = some (G.dist r v) := by
  classical
  have hinv := adjListBfs_inv hA r
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (isSome_of_reachable_of_adjBfsInv hinv hr)
  rw [hd, (hinv.dist_eq v d hd).2]

/-- Distance correctness of `SimpleGraph.adjListBfs` on a connected graph. -/
theorem adjListBfs_dist_eq {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (r v : Fin n) :
    (adjListBfs A r).1 v = some (G.dist r v) :=
  adjListBfs_dist_eq_of_reachable hA (hG r v)

/-- Farthest-vertex optimality of `SimpleGraph.adjListBfs`: on a connected graph, the returned
vertex `farthest` maximizes graph distance from `r`. -/
theorem adjListBfs_farthest_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (hG : G.Connected) (r v : Fin n) :
    G.dist r v ≤ G.dist r (adjListBfs A r).2.1 := by
  classical
  have hinv := adjListBfs_inv hA r
  exact hinv.last_ge_expanded v (isSome_of_reachable_of_adjBfsInv hinv (hG r v)) (by simp)

/-- Linear edge-inspection bound for `SimpleGraph.adjListBfs`: total neighbor inspections are at
most the sum of adjacency-list lengths `∑ v, (A.adj v).length`. -/
theorem adjListBfs_steps_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (r : Fin n) :
    (adjListBfs A r).2.2 ≤ ∑ v : Fin n, (A.adj v).length := by
  classical
  have hinv := adjListBfs_inv hA r
  rw [hinv.steps_eq]
  calc ∑ v ∈ Finset.univ.filter (fun v ↦ ((adjListBfs A r).1 v).isSome ∧ v ∉ ([] : List (Fin n))),
          G.degree v
      ≤ ∑ v : Fin n, G.degree v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = ∑ v : Fin n, (A.adj v).length :=
        Finset.sum_congr rfl fun v _ ↦ (hA.length_adj_eq_degree v).symm

end AdjListBfs

/-! ### 3. Linear-Time Two-Sweep Tree Diameter and Concrete Witness -/

section TwoSweepDiam

/-- Computable two-sweep BFS tree diameter algorithm on an adjacency-list graph `A` starting from
vertex `r : Fin n`. Returns `(a, b, d, steps)` where `a` is farthest from `r`, `b` is farthest
from `a`, `d` is the computed distance `G.dist a b`, and `steps` is total neighbor inspections
across both sweeps. -/
def twoSweepTreeDiam {n : ℕ} (A : AdjListGraph n) (r : Fin n) :
    Fin n × Fin n × ℕ × ℕ :=
  let res₁ := adjListBfs A r
  let a := res₁.2.1
  let res₂ := adjListBfs A a
  let b := res₂.2.1
  let d := (res₂.1 b).getD 0
  (a, b, d, res₁.2.2 + res₂.2.2)

lemma twoSweepTreeDiam_def {n : ℕ} (A : AdjListGraph n) (r : Fin n) :
    twoSweepTreeDiam A r =
      let res₁ := adjListBfs A r
      let a := res₁.2.1
      let res₂ := adjListBfs A a
      let b := res₂.2.1
      (a, b, (res₂.1 b).getD 0, res₁.2.2 + res₂.2.2) := rfl

/-- Full correctness and linear-time complexity specification of `SimpleGraph.twoSweepTreeDiam`:
on any finite tree `T` on `Fin n` represented by `A`, `twoSweepTreeDiam A r` returns `(a, b, d, s)`
with `d = T.diam`, `T.dist a b = T.diam`, and `s ≤ 4 * (n - 1)`. -/
theorem twoSweepTreeDiam_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) (r : Fin n) :
    let res := twoSweepTreeDiam A r
    res.2.2.1 = T.diam ∧ T.dist res.1 res.2.1 = T.diam ∧ res.2.2.2 ≤ 4 * (n - 1) := by
  dsimp only [twoSweepTreeDiam]
  set a := (adjListBfs A r).2.1
  set b := (adjListBfs A a).2.1
  have hdiam : T.dist a b = T.diam :=
    hT.twoSweep_dist_eq_diam (adjListBfs_farthest_spec hA hT.connected r)
      (adjListBfs_farthest_spec hA hT.connected a)
  have hd : ((adjListBfs A a).1 b).getD 0 = T.diam := by
    rw [adjListBfs_dist_eq hA hT.connected a b, Option.getD_some, hdiam]
  have hs1 := adjListBfs_steps_le hA r
  have hs2 := adjListBfs_steps_le hA a
  have hsum := hA.sum_adj_length_of_isTree hT
  exact ⟨hd, hdiam, by omega⟩

/-- Computable adjacency-list representation of `SimpleGraph.pathGraph n`. -/
def pathGraphAdjList (n : ℕ) : AdjListGraph n where
  adj i :=
    (if h : 0 < i.val then [⟨i.val - 1, by omega⟩] else []) ++
    (if h : i.val + 1 < n then [⟨i.val + 1, h⟩] else [])

lemma pathGraphAdjList_def (n : ℕ) (i : Fin n) :
    (pathGraphAdjList n).adj i =
      (if h : 0 < i.val then [⟨i.val - 1, by omega⟩] else []) ++
      (if h : i.val + 1 < n then [⟨i.val + 1, h⟩] else []) := rfl

/-- `SimpleGraph.pathGraphAdjList n` represents `SimpleGraph.pathGraph n`. -/
theorem represents_pathGraphAdjList (n : ℕ) :
    (pathGraphAdjList n).Represents (pathGraph n) := by
  intro u
  rw [pathGraphAdjList_def]
  constructor
  · split_ifs <;> simp [Fin.ext_iff]
  · intro v
    simp only [List.mem_append, pathGraph_adj]
    split_ifs with h1 h2 <;> simp only [List.mem_singleton, List.not_mem_nil, Fin.ext_iff,
      or_false, false_or, or_self]
    · exact ⟨fun h ↦ by rcases h with h | h <;> omega,
        fun h ↦ by rcases h with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)]⟩
    · exact ⟨fun h ↦ Or.inr (by omega), fun h ↦ by rcases h with h | h <;> omega⟩
    · exact ⟨fun h ↦ Or.inl (by omega), fun h ↦ by rcases h with h | h <;> omega⟩
    · constructor
      · rintro ⟨⟩
      · intro h; omega

/-- Concrete two-sweep tree diameter witness: starting from interior vertex `1` of `pathGraph 4`,
`twoSweepTreeDiam` discovers diametral endpoints `(3, 0)`, exact diameter `3 = (pathGraph 4).diam`,
and performs `12 ≤ 4 * (4 - 1)` neighbor inspections. -/
theorem twoSweepTreeDiam_pathGraph_four :
    twoSweepTreeDiam (pathGraphAdjList 4) 1 = (3, 0, 3, 12) ∧
      (twoSweepTreeDiam (pathGraphAdjList 4) 1).2.2.1 = (pathGraph 4).diam := by
  refine ⟨by decide, ?_⟩
  exact (twoSweepTreeDiam_spec (represents_pathGraphAdjList 4) (isTree_pathGraph_add_one 3) 1).1

end TwoSweepDiam

end SimpleGraph
