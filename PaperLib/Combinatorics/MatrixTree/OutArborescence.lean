/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian

/-!
# Directed Multigraph Out-Arborescences and Column-Zero-Sum Directed Matrix-Tree Theorem

Develops arc reversal (`DirectedMultigraph.reverse`), underlying digraphs
(`DirectedMultigraph.toDigraph`), mutual reachability (`DirectedMultigraph.Reaches`,
`DirectedMultigraph.MutuallyReachable`), out-arborescences (`DirectedMultigraph.IsOutArborescence`)
together with their characterizations dual to `DirectedMultigraph.IsInArborescence`, weighted
out-arborescence sums (`DirectedMultigraph.outArborescenceWeightSum`,
`DirectedMultigraph.outArborescencePoly`), and the column-zero-sum incoming Laplacian
(`DirectedMultigraph.inLaplacianMatrix`) with Tutte's Directed Matrix-Tree Theorem in
principal-minor, adjugate, and signed deleted-minor forms, all proved under standard Lean axioms.

## Main declarations

- `DirectedMultigraph.reverse`, `DirectedMultigraph.reverse_src`,
  `DirectedMultigraph.reverse_tgt`, `DirectedMultigraph.reverse_reverse`,
  `DirectedMultigraph.outEdges_reverse`, `DirectedMultigraph.inEdges_reverse`,
  `DirectedMultigraph.outdeg_reverse`, `DirectedMultigraph.indeg_reverse`,
  `DirectedMultigraph.reachesIn_reverse_iff`, `DirectedMultigraph.toGraph_reverse`,
  `DirectedMultigraph.restrictGraph_reverse`
- `DirectedMultigraph.toDigraph`, `DirectedMultigraph.toDigraph_adj`,
  `DirectedMultigraph.toDigraph_reverse`, `DirectedMultigraph.Reaches`,
  `DirectedMultigraph.MutuallyReachable`, `DirectedMultigraph.mutuallyReachable_iff_toSCC_eq`,
  `DirectedMultigraph.reachesIn_univ_iff_reaches`
- `DirectedMultigraph.IsOutArborescence`, `DirectedMultigraph.isOutArborescence_iff_reverse`,
  `DirectedMultigraph.isOutArborescence_iff_card`,
  `DirectedMultigraph.IsOutArborescence.card_eq_card_sub_one`,
  `DirectedMultigraph.isOutArborescence_iff_card_and_reaches`,
  `DirectedMultigraph.isOutArborescence_iff_no_cycle`,
  `DirectedMultigraph.isOutArborescence_iff_isTree_and_indeg`,
  `DirectedMultigraph.isOutArborescence_iff_unique_directedWalk`,
  `DirectedMultigraph.exists_outdeg_eq_zero_of_isOutArborescence`
- `DirectedMultigraph.outArborescenceWeightSum`,
  `DirectedMultigraph.outArborescenceWeightSum_eq_reverse`,
  `DirectedMultigraph.outArborescenceWeightSum_map`,
  `DirectedMultigraph.outArborescenceWeightSum_one`,
  `DirectedMultigraph.outArborescencePoly`,
  `DirectedMultigraph.outArborescencePoly_eq_reverse`
- `DirectedMultigraph.inLaplacianMatrix`,
  `DirectedMultigraph.inLaplacianMatrix_eq_transpose_reverse`,
  `DirectedMultigraph.sum_col_inLaplacianMatrix`,
  `DirectedMultigraph.det_inLaplacianMatrix_eq_zero`,
  `DirectedMultigraph.inLaplacianMatrix_map`,
  `DirectedMultigraph.inLaplacianMatrix_update_loop`,
  `DirectedMultigraph.det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum`,
  `DirectedMultigraph.adjugate_inLaplacianMatrix`,
  `DirectedMultigraph.det_submatrix_eraseOrderEmb_inLaplacianMatrix`
- Non-vacuity and sharpness witnesses on `Fin 2` (`witness_two_cycle_outArborescence`,
  `witness_loop_parallel_outArborescence`)

## References

* Sayani Ghosh, Bradley S. Meyer, *On Directed Graphs with the Same Sum over Arborescence
  Weights*, arXiv:2603.11451 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace DirectedMultigraph

/-! ### Arc Reversal and Underlying Digraph -/

section ReverseAndDigraph

variable {V E : Type*}

/-- Reverse every directed arc of `G`, swapping `src` and `tgt`. -/
def reverse (G : DirectedMultigraph V E) : DirectedMultigraph V E where
  src := G.tgt
  tgt := G.src

/-- Definitional expansion of `DirectedMultigraph.reverse`. -/
theorem reverse_def (G : DirectedMultigraph V E) :
    G.reverse = ⟨G.tgt, G.src⟩ := by rfl

@[simp, grind =]
theorem reverse_src (G : DirectedMultigraph V E) (e : E) :
    G.reverse.src e = G.tgt e := by rfl

@[simp, grind =]
theorem reverse_tgt (G : DirectedMultigraph V E) (e : E) :
    G.reverse.tgt e = G.src e := by rfl

@[simp]
theorem reverse_reverse (G : DirectedMultigraph V E) : G.reverse.reverse = G := by rfl

@[simp]
theorem outEdges_reverse [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.reverse.outEdges v = G.inEdges v := by
  ext e; simp [outEdges_def, inEdges_def]

@[simp]
theorem inEdges_reverse [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.reverse.inEdges v = G.outEdges v := by
  ext e; simp [outEdges_def, inEdges_def]

@[simp]
theorem outdeg_reverse [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.reverse.outdeg v = G.indeg v := by
  simp [outdeg_def, indeg_def]

@[simp]
theorem indeg_reverse [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E) (v : V) :
    G.reverse.indeg v = G.outdeg v := by
  simp [outdeg_def, indeg_def]

/-- Reversing arcs preserves self-loops. -/
theorem isLoop_reverse_iff (G : DirectedMultigraph V E) (e : E) :
    G.reverse.IsLoop e ↔ G.IsLoop e := by
  simp [isLoop_iff, eq_comm]

@[simp]
theorem isLoopless_reverse_iff (G : DirectedMultigraph V E) :
    G.reverse.IsLoopless ↔ G.IsLoopless := by
  simp [isLoopless_def, ne_comm]

/-- Directed reachability in `G.reverse` reverses endpoints in `G`. -/
theorem reachesIn_reverse_iff (G : DirectedMultigraph V E) (T : Finset E) (u v : V) :
    G.reverse.ReachesIn T u v ↔ G.ReachesIn T v u := by
  simp only [reachesIn_def]
  constructor <;> intro h
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he, hs, ht⟩
      exact Relation.ReflTransGen.head ⟨e, he, ht, hs⟩ ih
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he, hs, ht⟩
      exact Relation.ReflTransGen.head ⟨e, he, ht, hs⟩ ih

/-- Positive-length reachability in `G.reverse` reverses endpoints in `G`. -/
theorem transGen_reverse_iff (G : DirectedMultigraph V E) (T : Finset E) (u v : V) :
    Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.reverse.src e = x ∧ G.reverse.tgt e = y) u v ↔
      Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v u := by
  constructor <;> intro h
  · induction h with
    | single hxy =>
      rcases hxy with ⟨e, he, hs, ht⟩
      exact Relation.TransGen.single ⟨e, he, ht, hs⟩
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he, hs, ht⟩
      exact Relation.TransGen.head ⟨e, he, ht, hs⟩ ih
  · induction h with
    | single hxy =>
      rcases hxy with ⟨e, he, hs, ht⟩
      exact Relation.TransGen.single ⟨e, he, ht, hs⟩
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨e, he, hs, ht⟩
      exact Relation.TransGen.head ⟨e, he, ht, hs⟩ ih

@[simp]
theorem toGraph_reverse (G : DirectedMultigraph V E) :
    G.reverse.toGraph = G.toGraph := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [toGraph_isLink, reverse_src, reverse_tgt]
  tauto

@[simp]
theorem restrictGraph_reverse (G : DirectedMultigraph V E) (T : Finset E) :
    G.reverse.restrictGraph T = G.restrictGraph T := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [restrictGraph_isLink, reverse_src, reverse_tgt]
  tauto

/-- Underlying simple-arc `Digraph V` obtained by projecting parallel arcs of `G` to ordered
pairs `(u, v)`. -/
def toDigraph (G : DirectedMultigraph V E) : Digraph V where
  Adj u v := ∃ e : E, G.src e = u ∧ G.tgt e = v

/-- Definitional expansion of `DirectedMultigraph.toDigraph`. -/
theorem toDigraph_def (G : DirectedMultigraph V E) :
    G.toDigraph = ⟨fun u v ↦ ∃ e : E, G.src e = u ∧ G.tgt e = v⟩ := by rfl

@[simp, grind =]
theorem toDigraph_adj (G : DirectedMultigraph V E) (u v : V) :
    G.toDigraph.Adj u v ↔ ∃ e : E, G.src e = u ∧ G.tgt e = v := Iff.rfl

@[simp]
theorem toDigraph_reverse (G : DirectedMultigraph V E) :
    G.reverse.toDigraph = G.toDigraph.reverse := by
  ext u v
  simp [and_comm]

/-- Directed reachability from `u` to `v` in `G` along any finite sequence of arcs. -/
def Reaches (G : DirectedMultigraph V E) (u v : V) : Prop :=
  Relation.ReflTransGen G.toDigraph.Adj u v

/-- Definitional expansion of `DirectedMultigraph.Reaches`. -/
theorem reaches_def (G : DirectedMultigraph V E) (u v : V) :
    G.Reaches u v ↔ Relation.ReflTransGen G.toDigraph.Adj u v := Iff.rfl

@[refl]
theorem Reaches.refl (G : DirectedMultigraph V E) (u : V) : G.Reaches u u :=
  Relation.ReflTransGen.refl

theorem Reaches.single {G : DirectedMultigraph V E} (e : E) :
    G.Reaches (G.src e) (G.tgt e) :=
  Relation.ReflTransGen.single ⟨e, rfl, rfl⟩

theorem Reaches.trans {G : DirectedMultigraph V E} {u v w : V}
    (huv : G.Reaches u v) (hvw : G.Reaches v w) : G.Reaches u w :=
  Relation.ReflTransGen.trans huv hvw

/-- Reachability along `T` implies global reachability in `G`. -/
theorem ReachesIn.reaches {G : DirectedMultigraph V E} {T : Finset E} {u v : V}
    (h : G.ReachesIn T u v) : G.Reaches u v := by
  induction h with
  | refl => exact Reaches.refl G u
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, _, hs, ht⟩
    exact ih.trans (hs ▸ ht ▸ Reaches.single e)

/-- When `E` is finite, reachability in `Finset.univ` coincides with `G.Reaches`. -/
theorem reachesIn_univ_iff_reaches [Fintype E] (G : DirectedMultigraph V E) (u v : V) :
    G.ReachesIn Finset.univ u v ↔ G.Reaches u v := by
  refine ⟨ReachesIn.reaches, fun h ↦ ?_⟩
  induction h with
  | refl => exact ReachesIn.refl G Finset.univ u
  | @tail b c _ hbc ih =>
    rcases hbc with ⟨e, hs, ht⟩
    exact ih.trans (hs ▸ ht ▸ ReachesIn.single (Finset.mem_univ e))

/-- Vertices `u` and `v` are mutually reachable (strongly connected) in `G`. -/
def MutuallyReachable (G : DirectedMultigraph V E) (u v : V) : Prop :=
  G.Reaches u v ∧ G.Reaches v u

/-- Definitional expansion of `DirectedMultigraph.MutuallyReachable`. -/
theorem mutuallyReachable_def (G : DirectedMultigraph V E) (u v : V) :
    G.MutuallyReachable u v ↔ G.Reaches u v ∧ G.Reaches v u := Iff.rfl

/-- Mutual reachability in `G` coincides with equality of strongly connected components in
`G.toDigraph`. -/
theorem mutuallyReachable_iff_toSCC_eq (G : DirectedMultigraph V E) (u v : V) :
    G.MutuallyReachable u v ↔ G.toDigraph.toSCC u = G.toDigraph.toSCC v := by
  rw [mutuallyReachable_def, reaches_def, reaches_def, Digraph.toSCC_eq_iff]

@[simp]
theorem mutuallyReachable_self (G : DirectedMultigraph V E) (u : V) :
    G.MutuallyReachable u u :=
  ⟨Reaches.refl G u, Reaches.refl G u⟩

theorem mutuallyReachable_comm (G : DirectedMultigraph V E) (u v : V) :
    G.MutuallyReachable u v ↔ G.MutuallyReachable v u :=
  and_comm

@[simp]
theorem reaches_reverse_iff (G : DirectedMultigraph V E) (u v : V) :
    G.reverse.Reaches u v ↔ G.Reaches v u := by
  simp [reaches_def, Digraph.reflTransGen_reverse_iff]

@[simp]
theorem mutuallyReachable_reverse_iff (G : DirectedMultigraph V E) (u v : V) :
    G.reverse.MutuallyReachable u v ↔ G.MutuallyReachable u v := by
  simp [mutuallyReachable_def, and_comm]

end ReverseAndDigraph

/-! ### Out-Arborescences -/

section OutArborescence

variable {V E : Type*}

/-- An edge set `T` is an `r`-rooted out-arborescence of `G` if `r` has no incoming edges in `T`,
every vertex `v ≠ r` has a unique incoming edge in `T`, and every vertex is reachable from `r`
along `T`. -/
def IsOutArborescence (G : DirectedMultigraph V E) (r : V) (T : Finset E) : Prop :=
  (∀ e ∈ T, G.tgt e ≠ r) ∧
    (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧
    ∀ v : V, G.ReachesIn T r v

/-- Definitional expansion of `DirectedMultigraph.IsOutArborescence`. -/
theorem isOutArborescence_def (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutArborescence r T ↔
      (∀ e ∈ T, G.tgt e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧
      ∀ v : V, G.ReachesIn T r v := Iff.rfl

/-- `T` is an `r`-rooted out-arborescence of `G` if and only if `T` is an `r`-rooted
in-arborescence of `G.reverse`. -/
theorem isOutArborescence_iff_reverse (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutArborescence r T ↔ G.reverse.IsInArborescence r T := by
  simp only [isOutArborescence_def, isInArborescence_def, reverse_src, reachesIn_reverse_iff]

theorem IsOutArborescence.tgt_ne_root {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsOutArborescence r T) {e : E} (he : e ∈ T) : G.tgt e ≠ r :=
  hT.1 e he

theorem IsOutArborescence.existsUnique_inEdge {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsOutArborescence r T) {v : V} (hv : v ≠ r) : ∃! e ∈ T, G.tgt e = v :=
  hT.2.1 v hv

theorem IsOutArborescence.reaches_from_root {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsOutArborescence r T) (v : V) : G.ReachesIn T r v :=
  hT.2.2 v

/-- In an out-arborescence `T`, any two edges in `T` sharing the same target are equal. -/
theorem IsOutArborescence.eq_of_tgt {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hT : G.IsOutArborescence r T) {e₁ e₂ : E} (he₁ : e₁ ∈ T) (he₂ : e₂ ∈ T)
    (ht : G.tgt e₁ = G.tgt e₂) : e₁ = e₂ := by
  have hne : G.tgt e₁ ≠ r := hT.tgt_ne_root he₁
  exact (hT.existsUnique_inEdge hne).unique ⟨he₁, rfl⟩ ⟨he₂, ht.symm⟩

/-- Cardinality characterization of `DirectedMultigraph.IsOutArborescence`. -/
theorem isOutArborescence_iff_card [DecidableEq V] (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutArborescence r T ↔
      (T.filter (fun e ↦ G.tgt e = r)).card = 0 ∧
      (∀ v, v ≠ r → (T.filter (fun e ↦ G.tgt e = v)).card = 1) ∧
      ∀ v : V, G.ReachesIn T r v := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_card]
  simp [reachesIn_reverse_iff]

/-- Every `r`-rooted out-arborescence on a finite vertex type has `|V| - 1` edges. -/
theorem IsOutArborescence.card_eq_card_sub_one [Fintype V] {G : DirectedMultigraph V E}
    {r : V} {T : Finset E} (hT : G.IsOutArborescence r T) :
    T.card + 1 = Fintype.card V :=
  ((isOutArborescence_iff_reverse G r T).mp hT).card_eq_card_sub_one

/-- On a finite vertex type, `T` is an `r`-rooted out-arborescence of `G` if and only if
`T.card + 1 = Fintype.card V` and every vertex is reachable from `r` along `T`. -/
theorem isOutArborescence_iff_card_and_reaches [Fintype V] (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutArborescence r T ↔ T.card + 1 = Fintype.card V ∧ ∀ v : V, G.ReachesIn T r v := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_card_and_reaches]
  simp [reachesIn_reverse_iff]

/-- An edge set `T` with in-degree `0` at `r` and `1` away from `r` is an `r`-rooted
out-arborescence if and only if `T` contains no directed cycle. -/
theorem isOutArborescence_iff_no_cycle (G : DirectedMultigraph V E) (r : V) (T : Finset E) :
    G.IsOutArborescence r T ↔
      (∀ e ∈ T, G.tgt e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) ∧
      ∀ v : V, ¬ Relation.TransGen (fun x y ↦ ∃ e ∈ T, G.src e = x ∧ G.tgt e = y) v v := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_no_cycle]
  refine and_congr (by simp) (and_congr (by simp) ?_)
  exact forall_congr' fun v ↦ not_congr (G.transGen_reverse_iff T v v)

/-- An edge set `T` is an `r`-rooted out-arborescence of `G` if and only if its underlying
undirected graph `G.restrictGraph T` is a tree, `r` has no incoming edges in `T`, and every
vertex `v ≠ r` has a unique incoming edge in `T`. -/
theorem isOutArborescence_iff_isTree_and_indeg (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutArborescence r T ↔
      (G.restrictGraph T).IsTree ∧
      (∀ e ∈ T, G.tgt e ≠ r) ∧
      (∀ v, v ≠ r → ∃! e ∈ T, G.tgt e = v) := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_isTree_and_outdeg,
    restrictGraph_reverse]
  simp

private theorem directedWalk_append_assoc {G : DirectedMultigraph V E} {T : Finset E}
    {u v w z : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w)
    (r : G.DirectedWalk T w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e he hs ht p ih =>
    simp only [DirectedWalk.cons_append, ih]

private def directedWalkToReverse {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {u v : V}, G.DirectedWalk T u v → G.reverse.DirectedWalk T v u
  | u, _, .nil _ => .nil u
  | _, _, .cons e he hs ht p =>
    (directedWalkToReverse p).append (.cons e he ht hs (.nil _))

private def directedWalkOfReverse {G : DirectedMultigraph V E} {T : Finset E} :
    ∀ {u v : V}, G.reverse.DirectedWalk T u v → G.DirectedWalk T v u
  | u, _, .nil _ => .nil u
  | _, _, .cons e he hs ht p =>
    (directedWalkOfReverse p).append (.cons e he ht hs (.nil _))

private theorem directedWalkToReverse_append {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w) :
    directedWalkToReverse (p.append q) =
      (directedWalkToReverse q).append (directedWalkToReverse p) := by
  induction p with
  | nil _ => simp [directedWalkToReverse]
  | @cons a b c e he hs ht p ih =>
    simp only [DirectedWalk.cons_append, directedWalkToReverse, ih, directedWalk_append_assoc]

private theorem directedWalkOfReverse_append {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (p : G.reverse.DirectedWalk T u v) (q : G.reverse.DirectedWalk T v w) :
    directedWalkOfReverse (p.append q) =
      (directedWalkOfReverse q).append (directedWalkOfReverse p) := by
  induction p with
  | nil _ => simp [directedWalkOfReverse]
  | @cons a b c e he hs ht p ih =>
    simp only [DirectedWalk.cons_append, directedWalkOfReverse, ih, directedWalk_append_assoc]

private theorem directedWalkOfReverse_toReverse {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) :
    directedWalkOfReverse (directedWalkToReverse p) = p := by
  induction p with
  | nil _ => rfl
  | @cons a b c e he hs ht p ih =>
    rw [directedWalkToReverse, directedWalkOfReverse_append, ih]
    rfl

private theorem directedWalkToReverse_ofReverse {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.reverse.DirectedWalk T u v) :
    directedWalkToReverse (directedWalkOfReverse p) = p := by
  induction p with
  | nil _ => rfl
  | @cons a b c e he hs ht p ih =>
    rw [directedWalkOfReverse, directedWalkToReverse_append, ih]
    rfl

/-- An edge set `T` is an `r`-rooted out-arborescence of `G` if and only if every vertex `v` has
a unique directed walk from `r` in `T`. -/
theorem isOutArborescence_iff_unique_directedWalk (G : DirectedMultigraph V E) (r : V)
    (T : Finset E) :
    G.IsOutArborescence r T ↔ ∀ v : V, Nonempty (Unique (G.DirectedWalk T r v)) := by
  rw [isOutArborescence_iff_reverse, isInArborescence_iff_unique_directedWalk]
  refine forall_congr' fun v ↦ ⟨fun ⟨u⟩ ↦ ?_, fun ⟨u⟩ ↦ ?_⟩
  · refine ⟨⟨⟨directedWalkOfReverse u.default⟩, fun w ↦ ?_⟩⟩
    have h := u.uniq (directedWalkToReverse w)
    exact (directedWalkOfReverse_toReverse w).symm.trans (congrArg directedWalkOfReverse h)
  · refine ⟨⟨⟨directedWalkToReverse u.default⟩, fun w ↦ ?_⟩⟩
    have h := u.uniq (directedWalkOfReverse w)
    exact (directedWalkToReverse_ofReverse w).symm.trans (congrArg directedWalkToReverse h)

/-- For any `r`-rooted out-arborescence `T` on a finite vertex type with `2 ≤ Fintype.card V`,
the root `r` has at least one outgoing edge in `T` and there exists a leaf vertex `v ≠ r` with no
outgoing edges in `T`. -/
theorem exists_outdeg_eq_zero_of_isOutArborescence [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V E} {r : V} {T : Finset E}
    (hV : 2 ≤ Fintype.card V) (hT : G.IsOutArborescence r T) :
    1 ≤ (T.filter (fun e ↦ G.src e = r)).card ∧
      ∃ v : V, v ≠ r ∧ (T.filter (fun e ↦ G.src e = v)).card = 0 :=
  G.reverse.exists_indeg_eq_zero_of_isInArborescence hV
    ((isOutArborescence_iff_reverse G r T).mp hT)

end OutArborescence

/-! ### Out-Arborescence Weight Sums, Incoming Laplacian, and Directed Matrix-Tree Theorem -/

section WeightSumAndLaplacian

variable {V E R : Type*}

/-- Sum of edge-weight products over all `r`-rooted out-arborescences of `G`. -/
noncomputable def outArborescenceWeightSum [Fintype E] [CommSemiring R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) : R :=
  ∑ T ∈ @Finset.filter _ (G.IsOutArborescence r) (Classical.decPred _) Finset.univ,
    ∏ e ∈ T, w e

/-- Definitional expansion of `DirectedMultigraph.outArborescenceWeightSum`. -/
theorem outArborescenceWeightSum_def [Fintype E] [CommSemiring R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    G.outArborescenceWeightSum w r =
      ∑ T ∈ @Finset.filter _ (G.IsOutArborescence r) (Classical.decPred _) Finset.univ,
        ∏ e ∈ T, w e := by rfl

/-- Over any commutative ring, `G.outArborescenceWeightSum w r` equals
`G.reverse.arborescenceWeightSum w r`. -/
theorem outArborescenceWeightSum_eq_reverse [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    G.outArborescenceWeightSum w r = G.reverse.arborescenceWeightSum w r := by
  classical
  rw [outArborescenceWeightSum_def, arborescenceWeightSum_def]
  congr 1
  ext T
  simp [isOutArborescence_iff_reverse]

/-- `outArborescenceWeightSum` commutes with semiring homomorphisms applied to edge weights. -/
theorem outArborescenceWeightSum_map [Fintype E] [CommSemiring R]
    {S : Type*} [CommSemiring S] (G : DirectedMultigraph V E) (w : E → R) (r : V)
    (φ : R →+* S) :
    φ (G.outArborescenceWeightSum w r) = G.outArborescenceWeightSum (φ ∘ w) r := by
  classical
  simp only [outArborescenceWeightSum_def, map_sum, map_prod, Function.comp_apply]

/-- With unit weights `1` in `ℤ`, `G.outArborescenceWeightSum` counts the `r`-rooted
out-arborescences of `G`. -/
theorem outArborescenceWeightSum_one [Fintype E] (G : DirectedMultigraph V E) (r : V) :
    G.outArborescenceWeightSum (fun _ ↦ (1 : ℤ)) r =
      ((@Finset.filter _ (G.IsOutArborescence r) (Classical.decPred _) Finset.univ).card : ℤ) := by
  rw [outArborescenceWeightSum_eq_reverse, arborescenceWeightSum_one]
  congr 2
  ext T
  simp [isOutArborescence_iff_reverse]

/-- Universal out-arborescence generating polynomial in `MvPolynomial E R` rooted at `r`. -/
noncomputable def outArborescencePoly [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommSemiring R] (r : V) : MvPolynomial E R :=
  G.outArborescenceWeightSum (MvPolynomial.X (R := R)) r

/-- Definitional expansion of `DirectedMultigraph.outArborescencePoly`. -/
theorem outArborescencePoly_def [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommSemiring R] (r : V) :
    G.outArborescencePoly R r = G.outArborescenceWeightSum (MvPolynomial.X (R := R)) r := by rfl

/-- Over a commutative ring, `G.outArborescencePoly R r` equals
`G.reverse.arborescencePoly R r`. -/
theorem outArborescencePoly_eq_reverse [Fintype E] (G : DirectedMultigraph V E)
    (R : Type*) [CommRing R] (r : V) :
    G.outArborescencePoly R r = G.reverse.arborescencePoly R r :=
  G.outArborescenceWeightSum_eq_reverse (MvPolynomial.X (R := R)) r

/-- Weighted incoming Laplacian matrix of `G` with edge weights `w : E → R`. Every column sums to
`0`, and `G.inLaplacianMatrix w` equals `(G.reverse.outLaplacianMatrix w)ᵀ`. -/
def inLaplacianMatrix [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) : Matrix V V R :=
  Matrix.of fun u v ↦
    (if u = v then ∑ e ∈ G.inEdges v, w e else 0) -
      ∑ e ∈ (G.inEdges v).filter (fun e ↦ G.src e = u), w e

/-- Definitional expansion of `DirectedMultigraph.inLaplacianMatrix`. -/
theorem inLaplacianMatrix_def [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.inLaplacianMatrix w = Matrix.of fun u v ↦
      (if u = v then ∑ e ∈ G.inEdges v, w e else 0) -
        ∑ e ∈ (G.inEdges v).filter (fun e ↦ G.src e = u), w e := by rfl

@[simp, grind =]
theorem inLaplacianMatrix_apply [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (u v : V) :
    G.inLaplacianMatrix w u v =
      (if u = v then ∑ e ∈ G.inEdges v, w e else 0) -
        ∑ e ∈ (G.inEdges v).filter (fun e ↦ G.src e = u), w e := by rfl

/-- `G.inLaplacianMatrix w` is the transpose of `G.reverse.outLaplacianMatrix w`. -/
theorem inLaplacianMatrix_eq_transpose_reverse [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) :
    G.inLaplacianMatrix w = (G.reverse.outLaplacianMatrix w)ᵀ := by
  ext u v
  simp only [inLaplacianMatrix_apply, Matrix.transpose_apply, outLaplacianMatrix_apply,
    outEdges_reverse, reverse_tgt]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

/-- Every column of `G.inLaplacianMatrix w` sums to `0`. -/
theorem sum_col_inLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (v : V) :
    ∑ u : V, G.inLaplacianMatrix w u v = 0 := by
  simp only [inLaplacianMatrix_eq_transpose_reverse, Matrix.transpose_apply]
  exact G.reverse.sum_row_outLaplacianMatrix w v

/-- On a nonempty vertex type, the incoming Laplacian has determinant `0`. -/
theorem det_inLaplacianMatrix_eq_zero [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    [Nonempty V] (G : DirectedMultigraph V E) (w : E → R) :
    (G.inLaplacianMatrix w).det = 0 := by
  rw [inLaplacianMatrix_eq_transpose_reverse, Matrix.det_transpose]
  exact G.reverse.det_outLaplacianMatrix_eq_zero w

/-- `inLaplacianMatrix` commutes with ring homomorphisms applied to edge weights. -/
theorem inLaplacianMatrix_map [Fintype E] [DecidableEq V] [CommRing R]
    {S : Type*} [CommRing S] (G : DirectedMultigraph V E) (w : E → R) (φ : R →+* S) :
    (G.inLaplacianMatrix w).map φ = G.inLaplacianMatrix (φ ∘ w) := by
  ext u v
  simp only [Matrix.map_apply, inLaplacianMatrix_apply, map_sub, map_sum, Function.comp_apply]
  congr 1; split_ifs <;> simp

/-- Modifying the weight of a loop leaves `G.inLaplacianMatrix w` unchanged. -/
theorem inLaplacianMatrix_update_loop [Fintype E] [DecidableEq V] [DecidableEq E]
    [CommRing R] (G : DirectedMultigraph V E) (w : E → R) {e : E} (he : G.IsLoop e) (c : R) :
    G.inLaplacianMatrix (Function.update w e c) = G.inLaplacianMatrix w := by
  rw [inLaplacianMatrix_eq_transpose_reverse,
    G.reverse.outLaplacianMatrix_update_loop w ((G.isLoop_reverse_iff e).mpr he) c,
    ← inLaplacianMatrix_eq_transpose_reverse]

/-- **Directed Matrix-Tree Theorem (Out-Arborescence Principal-Minor Form)**: over any commutative
ring `R`, the principal `(r, r)`-cofactor of `G.inLaplacianMatrix w` equals
`G.outArborescenceWeightSum w r`. -/
theorem det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum
    [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r : V) :
    ((G.inLaplacianMatrix w).submatrix (fun x : {v : V // v ≠ r} ↦ x.val)
      (fun x : {v : V // v ≠ r} ↦ x.val)).det = G.outArborescenceWeightSum w r := by
  rw [inLaplacianMatrix_eq_transpose_reverse, ← Matrix.transpose_submatrix, Matrix.det_transpose,
    G.reverse.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum w r,
    ← G.outArborescenceWeightSum_eq_reverse]

/-- **Directed Matrix-Tree Theorem (Out-Arborescence Adjugate Form)**: over any commutative ring
`R`, the `(r, v)` entry of `(G.inLaplacianMatrix w).adjugate` is independent of `v` and equals
`G.outArborescenceWeightSum w r`. -/
theorem adjugate_inLaplacianMatrix [Fintype V] [Fintype E] [DecidableEq V] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r v : V) :
    (G.inLaplacianMatrix w).adjugate r v = G.outArborescenceWeightSum w r := by
  rw [inLaplacianMatrix_eq_transpose_reverse, ← Matrix.adjugate_transpose, Matrix.transpose_apply,
    G.reverse.adjugate_outLaplacianMatrix w v r, ← G.outArborescenceWeightSum_eq_reverse]

/-- **Directed Matrix-Tree Theorem (Out-Arborescence Signed Deleted-Minor Form)**: deleting row `v`
and column `r` of `G.inLaplacianMatrix w` gives
`(-1)^(ordRank r + ordRank v) * G.outArborescenceWeightSum w r`. -/
theorem det_submatrix_eraseOrderEmb_inLaplacianMatrix
    [Fintype V] [LinearOrder V] [Fintype E] [CommRing R]
    (G : DirectedMultigraph V E) (w : E → R) (r v : V) :
    ((G.inLaplacianMatrix w).submatrix (SimpleGraph.eraseOrderEmb v)
      (SimpleGraph.eraseOrderEmb r)).det =
      (-1 : R) ^ (SimpleGraph.ordRank r + SimpleGraph.ordRank v) *
        G.outArborescenceWeightSum w r := by
  classical
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    G.adjugate_inLaplacianMatrix w r v]

end WeightSumAndLaplacian

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Fin 2`: the 2-cycle (`0 → 1` via edge `0`, `1 → 0` via edge `1`) has
unique `0`-rooted out-arborescence `{0}`, nonzero `outArborescencePoly`, `(0, 0)`-cofactor
`w 0`, and constant row `0` in `inLaplacianMatrix.adjugate` equal to `w 0`. -/
theorem witness_two_cycle_outArborescence (R : Type*) [CommRing R] [Nontrivial R]
    (w : Fin 2 → R) :
    let G : DirectedMultigraph (Fin 2) (Fin 2) := ⟨id, fun e ↦ 1 - e⟩
    G.IsOutArborescence 0 {0} ∧
    G.outArborescencePoly R 0 ≠ 0 ∧
    G.outArborescencePoly R 0 = MvPolynomial.X 0 ∧
    ((G.inLaplacianMatrix w).submatrix (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)).det = w 0 ∧
    (∀ v : Fin 2, (G.inLaplacianMatrix w).adjugate 0 v = w 0) := by
  intro G
  have h0 : G.IsOutArborescence 0 {0} := by
    rw [isOutArborescence_iff_reverse]
    refine ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · have hv1 : v = 1 := by fin_cases v <;> simp_all
      subst hv1
      exact ⟨0, ⟨Finset.mem_singleton_self 0, rfl⟩, fun e ⟨he, _⟩ ↦ Finset.mem_singleton.mp he⟩
    · fin_cases v
      · exact ReachesIn.refl G.reverse {0} 0
      · exact ReachesIn.single (G := G.reverse) (Finset.mem_singleton_self 0)
  have hsum : ∀ {S : Type _} [CommRing S] (u : Fin 2 → S),
      G.outArborescenceWeightSum u 0 = u 0 := fun {S} _ u ↦ by
    classical
    rw [outArborescenceWeightSum_def, Finset.sum_eq_single ({0} : Finset (Fin 2))]
    · simp
    · intro T hT hne; exfalso; apply hne
      obtain ⟨e, ⟨he, htgt⟩, _⟩ := (Finset.mem_filter.mp hT).2.2.1 1 (by decide)
      have he0 : e = 0 := by fin_cases e <;> simp_all [G]
      subst he0
      ext a; fin_cases a
      · simp [he]
      · exact iff_of_false (fun ha ↦ (Finset.mem_filter.mp hT).2.1 1 ha (by decide)) (by decide)
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩) hnot
  have hsum_w : G.outArborescenceWeightSum w 0 = w 0 := hsum w
  have hsum_mv : G.outArborescencePoly R 0 = MvPolynomial.X 0 := by
    rw [outArborescencePoly_def]
    exact hsum (MvPolynomial.X (R := R))
  have hne : G.outArborescencePoly R 0 ≠ 0 := by
    rw [hsum_mv]
    exact MvPolynomial.X_ne_zero 0
  exact ⟨h0, hne, hsum_mv,
    (G.det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum w 0).trans hsum_w,
    fun v ↦ (G.adjugate_inLaplacianMatrix w 0 v).trans hsum_w⟩

/-- Loop and parallel-edge witness on `Fin 2`: parallel edges `0, 1 : 0 → 1` contribute
`w 0 + w 1` while loop `2 : 1 → 1` contributes nothing and cancels from `inLaplacianMatrix`. -/
theorem witness_loop_parallel_outArborescence (R : Type*) [CommRing R] (w : Fin 3 → R) (c : R) :
    let G : DirectedMultigraph (Fin 2) (Fin 3) := ⟨![0, 0, 1], ![1, 1, 1]⟩
    G.IsLoop 2 ∧
    G.IsOutArborescence 0 {0} ∧
    G.IsOutArborescence 0 {1} ∧
    ¬ G.IsOutArborescence 0 {2} ∧
    G.outArborescencePoly R 0 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
    ((G.inLaplacianMatrix w).submatrix (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)).det = w 0 + w 1 ∧
    G.inLaplacianMatrix (Function.update w 2 c) = G.inLaplacianMatrix w := by
  intro G
  have hrev := DirectedMultigraph.witness_loop_parallel_arborescence R w c
  have hGrev : G.reverse = (⟨![1, 1, 1], ![0, 0, 1]⟩ : DirectedMultigraph (Fin 2) (Fin 3)) := by
    ext e <;> fin_cases e <;> rfl
  rcases hrev with ⟨hloop_rev, h0_rev, h1_rev, hn2_rev, hpoly_rev, hdet_rev, hlap_rev⟩
  have hloop : G.IsLoop 2 := (G.isLoop_reverse_iff 2).mp (hGrev ▸ hloop_rev)
  have h0 : G.IsOutArborescence 0 {0} :=
    (G.isOutArborescence_iff_reverse 0 {0}).mpr (hGrev ▸ h0_rev)
  have h1 : G.IsOutArborescence 0 {1} :=
    (G.isOutArborescence_iff_reverse 0 {1}).mpr (hGrev ▸ h1_rev)
  have hn2 : ¬ G.IsOutArborescence 0 {2} := fun h ↦
    hn2_rev (hGrev ▸ (G.isOutArborescence_iff_reverse 0 {2}).mp h)
  have hpoly : G.outArborescencePoly R 0 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [outArborescencePoly_eq_reverse, hGrev]
    exact hpoly_rev
  have hdet : ((G.inLaplacianMatrix w).submatrix (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)
      (fun x : {v : Fin 2 // v ≠ 0} ↦ x.val)).det = w 0 + w 1 := by
    rw [det_submatrix_inLaplacianMatrix_eq_outArborescenceWeightSum,
      outArborescenceWeightSum_eq_reverse, hGrev,
      ← DirectedMultigraph.det_submatrix_outLaplacianMatrix_eq_arborescenceWeightSum]
    exact hdet_rev
  have hlap : G.inLaplacianMatrix (Function.update w 2 c) = G.inLaplacianMatrix w := by
    rw [inLaplacianMatrix_eq_transpose_reverse, inLaplacianMatrix_eq_transpose_reverse, hGrev]
    exact congrArg Matrix.transpose hlap_rev
  exact ⟨hloop, h0, h1, hn2, hpoly, hdet, hlap⟩

end Witnesses

end DirectedMultigraph

