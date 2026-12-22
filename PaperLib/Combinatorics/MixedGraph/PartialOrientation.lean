module

public import PaperLib.Combinatorics.Digraph.WienerIndex
public import PaperLib.Combinatorics.MixedGraph.Basic

/-!
# Partial Orientations and Directed Distances of Mixed Graphs

This module develops partial orientations of mixed graphs (`MixedGraph.IsPartialOrientationOf`),
directed distances `MixedGraph.dist`, and geodesic distance monotonicity along partial-orientation
chains on trees:

1. **Partial orientations of mixed graphs (`MixedGraph.IsPartialOrientationOf`)**:
   a mixed graph `Y` is a partial orientation of `X` when `Y.underlyingGraph = X.underlyingGraph`,
   every digon of `Y` is a digon of `X` (`Y.digon ≤ X.digon`), and every oriented arc of `X`
   remains an oriented arc of `Y` (equivalently, `Y` is obtained from `X` by orienting a subset
   of its unoriented digons). Establishes reflexivity, transitivity, antisymmetry, reversal
   invariance, spanning subdigraph monotonicity `Y.toDigraph ≤ X.toDigraph`, and exact
   characterizations on `ofSimpleGraph G`, `ofOrientedDigraph D hD`, and `⊥`.
2. **Directed distance (`MixedGraph.dist`)**:
   directed distance `X.dist u v = X.toDigraph.dist u v` (taking `0` when `v` is unreachable from
   `u`), converse symmetry `X.reverse.dist u v = X.dist v u`, mixed-graph isomorphism invariance,
   and agreement with `SimpleGraph.dist` on `ofSimpleGraph G` and `Digraph.dist` on
   `ofOrientedDigraph D hD`.
3. **Geodesic agreement and distance monotonicity on trees**:
   in any partial orientation `X` of `ofSimpleGraph T` on a tree `T`, every reachable pair `(u, v)`
   satisfies `X.dist u v = T.dist u v`
   (`MixedGraph.IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen`), so along any
   chain `D₂.IsPartialOrientationOf D₁` and `D₁.IsPartialOrientationOf (ofSimpleGraph T)` on a
   tree `T`, directed distances decrease monotonically (`D₂.dist u v ≤ D₁.dist u v ≤ T.dist u v`).
4. **Concrete witnesses on `Fin 4` and `Fin 3`**:
   explicit strict chain `orientedPathFinFour < partialPathFinFour < ofSimpleGraph (pathGraph 4)`
   on `Fin 4` witnessing both preserved geodesic distances and reachability drops to `0`, together
   with a triangle (`Fin 3`) counterexample showing why `T.IsTree` cannot be omitted in distance
   monotonicity.

## Main declarations

- `MixedGraph.IsPartialOrientationOf`, `MixedGraph.isPartialOrientationOf_def`,
  `MixedGraph.isPartialOrientationOf_iff`, `MixedGraph.IsPartialOrientationOf.refl`,
  `MixedGraph.IsPartialOrientationOf.trans`, `MixedGraph.IsPartialOrientationOf.antisymm`,
  `MixedGraph.isPartialOrientationOf_reverse_iff`, `MixedGraph.IsPartialOrientationOf.toDigraph_le`,
  `MixedGraph.isPartialOrientationOf_ofSimpleGraph_iff`,
  `MixedGraph.ofOrientedDigraph_isPartialOrientationOf_ofSimpleGraph`,
  `MixedGraph.eq_of_isPartialOrientationOf_ofOrientedDigraph`,
  `MixedGraph.isPartialOrientationOf_bot_iff`
- `MixedGraph.dist`, `MixedGraph.dist_def`, `MixedGraph.dist_self`, `MixedGraph.dist_reverse`,
  `MixedGraph.Iso.toDigraphIso`, `MixedGraph.Iso.dist_eq`,
  `MixedGraph.dist_eq_zero_of_not_reflTransGen`, `MixedGraph.dist_ofSimpleGraph`,
  `MixedGraph.dist_ofOrientedDigraph`
- `MixedGraph.IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen`,
  `MixedGraph.IsTree.dist_le_of_isPartialOrientationOf`
- `MixedGraph.partialPathFinFour`, `MixedGraph.orientedPathFinFour`,
  `MixedGraph.pathGraph_four_partialOrientation_dist_witness`,
  `MixedGraph.exists_fin_three_cycle_partialOrientation_dist_gt`

## References

* Peter Dankelmann, *On the Wiener Index of Orientations of Graphs*, arXiv:2209.08946 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation

namespace MixedGraph

/-! ### 1. Partial Orientations of Mixed Graphs -/

section PartialOrientation
variable {V : Type*}

/-- A mixed graph `Y` is a *partial orientation* of a mixed graph `X` if `Y` and `X` share the
same underlying simple graph, every digon of `Y` is a digon of `X`, and every oriented arc of `X`
is also an oriented arc of `Y`. -/
def IsPartialOrientationOf (Y X : MixedGraph V) : Prop :=
  Y.underlyingGraph = X.underlyingGraph ∧
    (∀ u v, Y.digon.Adj u v → X.digon.Adj u v) ∧
    (∀ u v, X.arc u v → Y.arc u v)

/-- Definitional unfolding of `MixedGraph.IsPartialOrientationOf`. -/
lemma isPartialOrientationOf_def (Y X : MixedGraph V) :
    Y.IsPartialOrientationOf X =
      (Y.underlyingGraph = X.underlyingGraph ∧
        (∀ u v, Y.digon.Adj u v → X.digon.Adj u v) ∧
        (∀ u v, X.arc u v → Y.arc u v)) := rfl

/-- Equivalence unfolding `MixedGraph.IsPartialOrientationOf`. -/
@[grind =] theorem isPartialOrientationOf_iff {Y X : MixedGraph V} :
    Y.IsPartialOrientationOf X ↔
      Y.underlyingGraph = X.underlyingGraph ∧
        (∀ u v, Y.digon.Adj u v → X.digon.Adj u v) ∧
        (∀ u v, X.arc u v → Y.arc u v) := .rfl

/-- A partial orientation `Y` of `X` has the same underlying simple graph as `X`. -/
theorem IsPartialOrientationOf.underlyingGraph_eq {Y X : MixedGraph V}
    (h : Y.IsPartialOrientationOf X) : Y.underlyingGraph = X.underlyingGraph := h.1

/-- Every digon of `Y` is a digon of `X` whenever `Y` is a partial orientation of `X`. -/
theorem IsPartialOrientationOf.digon_of_digon {Y X : MixedGraph V}
    (h : Y.IsPartialOrientationOf X) {u v : V} (hd : Y.digon.Adj u v) : X.digon.Adj u v :=
  h.2.1 u v hd

/-- Every oriented arc of `X` is an oriented arc of `Y` whenever `Y` is a partial orientation of
`X`. -/
theorem IsPartialOrientationOf.arc_of_arc {Y X : MixedGraph V}
    (h : Y.IsPartialOrientationOf X) {u v : V} (ha : X.arc u v) : Y.arc u v :=
  h.2.2 u v ha

/-- Digon inclusion `Y.digon ≤ X.digon` for a partial orientation `Y` of `X`. -/
theorem IsPartialOrientationOf.digon_le {Y X : MixedGraph V}
    (h : Y.IsPartialOrientationOf X) : Y.digon ≤ X.digon :=
  h.2.1

/-- Every mixed graph is a partial orientation of itself. -/
@[refl] theorem IsPartialOrientationOf.refl (X : MixedGraph V) : X.IsPartialOrientationOf X :=
  ⟨rfl, fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Transitivity of `MixedGraph.IsPartialOrientationOf`. -/
@[trans] theorem IsPartialOrientationOf.trans {Z Y X : MixedGraph V}
    (hZY : Z.IsPartialOrientationOf Y) (hYX : Y.IsPartialOrientationOf X) :
    Z.IsPartialOrientationOf X :=
  ⟨hZY.1.trans hYX.1, fun u v h ↦ hYX.2.1 u v (hZY.2.1 u v h),
    fun u v h ↦ hZY.2.2 u v (hYX.2.2 u v h)⟩

/-- Antisymmetry of `MixedGraph.IsPartialOrientationOf`. -/
theorem IsPartialOrientationOf.antisymm {Y X : MixedGraph V}
    (hYX : Y.IsPartialOrientationOf X) (hXY : X.IsPartialOrientationOf Y) : Y = X := by
  ext u v
  · exact ⟨fun h ↦ hYX.2.1 u v h, fun h ↦ hXY.2.1 u v h⟩
  · exact ⟨fun h ↦ hXY.2.2 u v h, fun h ↦ hYX.2.2 u v h⟩

/-- Arc reversal preserves and reflects `MixedGraph.IsPartialOrientationOf`. -/
@[simp] theorem isPartialOrientationOf_reverse_iff {Y X : MixedGraph V} :
    Y.reverse.IsPartialOrientationOf X.reverse ↔ Y.IsPartialOrientationOf X := by
  simp only [isPartialOrientationOf_iff, underlyingGraph_reverse, reverse_digon, reverse_arc]
  refine and_congr .rfl (and_congr .rfl ⟨fun h u v ha ↦ h v u ha, fun h u v ha ↦ h v u ha⟩)

/-- If `Y` is a partial orientation of `X`, then `Y.reverse` is a partial orientation of
`X.reverse`. -/
theorem IsPartialOrientationOf.reverse {Y X : MixedGraph V} (h : Y.IsPartialOrientationOf X) :
    Y.reverse.IsPartialOrientationOf X.reverse :=
  isPartialOrientationOf_reverse_iff.mpr h

/-- Every partial orientation `Y` of `X` induces a spanning subdigraph `Y.toDigraph ≤ X.toDigraph`.
-/
theorem IsPartialOrientationOf.toDigraph_le {Y X : MixedGraph V}
    (h : Y.IsPartialOrientationOf X) : Y.toDigraph ≤ X.toDigraph := by
  intro u v huv
  rw [toDigraph_adj] at huv ⊢
  rcases huv with hd | ha
  · exact .inl (h.digon_of_digon hd)
  · have hadj : X.underlyingGraph.Adj u v := by
      rw [← h.underlyingGraph_eq]
      exact Y.adj_underlyingGraph_of_arc ha
    rcases (X.underlyingGraph_adj u v).mp hadj with hdX | haX | haX
    · exact .inl hdX
    · exact .inr haX
    · exact absurd (h.arc_of_arc haX) (Y.arc_asymm ha)

/-- A mixed graph `Y` is a partial orientation of the all-digon mixed graph `ofSimpleGraph G` if
and only if `Y.underlyingGraph = G`. -/
theorem isPartialOrientationOf_ofSimpleGraph_iff (Y : MixedGraph V) (G : SimpleGraph V) :
    Y.IsPartialOrientationOf (ofSimpleGraph G) ↔ Y.underlyingGraph = G := by
  rw [isPartialOrientationOf_iff, underlyingGraph_ofSimpleGraph]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u v hd ↦ ?_, fun u v ha ↦ False.elim ha⟩⟩
  rw [ofSimpleGraph_digon, ← h]
  exact Y.adj_underlyingGraph_of_digon hd

/-- Every orientation `D` of a simple graph `G` embeds via `ofOrientedDigraph` as a partial
orientation of `ofSimpleGraph G`. -/
theorem ofOrientedDigraph_isPartialOrientationOf_ofSimpleGraph (D : Digraph V)
    {G : SimpleGraph V} (hDG : D.IsOrientationOf G) :
    (ofOrientedDigraph D hDG.isOriented).IsPartialOrientationOf (ofSimpleGraph G) := by
  rw [isPartialOrientationOf_ofSimpleGraph_iff, underlyingGraph_ofOrientedDigraph, hDG.2]

/-- Any partial orientation of a purely oriented mixed graph `ofOrientedDigraph D hD` equals
`ofOrientedDigraph D hD`. -/
theorem eq_of_isPartialOrientationOf_ofOrientedDigraph {Y : MixedGraph V} {D : Digraph V}
    {hD : D.IsOriented} (h : Y.IsPartialOrientationOf (ofOrientedDigraph D hD)) :
    Y = ofOrientedDigraph D hD := by
  refine h.antisymm ⟨h.underlyingGraph_eq.symm, fun u v hd ↦ False.elim hd, fun u v ha ↦ ?_⟩
  have hadj : (ofOrientedDigraph D hD).underlyingGraph.Adj u v := by
    rw [← h.underlyingGraph_eq]
    exact Y.adj_underlyingGraph_of_arc ha
  rcases (underlyingGraph_adj _ u v).mp hadj with hd | ha' | ha'
  · exact False.elim hd
  · exact ha'
  · exact absurd (h.arc_of_arc ha') (Y.arc_asymm ha)

/-- A mixed graph `Y` is a partial orientation of `⊥` if and only if `Y = ⊥`. -/
@[simp] theorem isPartialOrientationOf_bot_iff {Y : MixedGraph V} :
    Y.IsPartialOrientationOf ⊥ ↔ Y = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl _⟩
  rw [← ofSimpleGraph_bot, isPartialOrientationOf_ofSimpleGraph_iff] at h
  ext u v
  · rw [bot_digon, SimpleGraph.bot_adj, iff_false]
    intro hd
    have hadj := Y.adj_underlyingGraph_of_digon hd
    rw [h] at hadj
    exact hadj
  · rw [bot_arc, iff_false]
    intro ha
    have hadj := Y.adj_underlyingGraph_of_arc ha
    rw [h] at hadj
    exact hadj

end PartialOrientation

/-! ### 2. Directed Distance on Mixed Graphs -/

section Dist
variable {V W : Type*}

/-- The `ℕ`-valued directed distance `X.dist u v` from `u` to `v` in a mixed graph `X`, defined as
`X.toDigraph.dist u v` (taking the default value `0` when `v` is not reachable from `u`). -/
noncomputable def dist (X : MixedGraph V) (u v : V) : ℕ :=
  X.toDigraph.dist u v

/-- Definitional unfolding of `MixedGraph.dist`. -/
lemma dist_def (X : MixedGraph V) (u v : V) : X.dist u v = X.toDigraph.dist u v := rfl

/-- The directed distance from any vertex to itself in a mixed graph is `0`. -/
@[simp, grind =] theorem dist_self (X : MixedGraph V) (v : V) : X.dist v v = 0 :=
  X.toDigraph.dist_self v

/-- Reversing all oriented arcs swaps the arguments of `MixedGraph.dist`. -/
theorem dist_reverse (X : MixedGraph V) (u v : V) : X.reverse.dist u v = X.dist v u := by
  rw [dist_def, dist_def, toDigraph_reverse, Digraph.dist_reverse]

/-- A mixed-graph isomorphism `φ : X.Iso Y` induces a digraph isomorphism
`X.toDigraph.Iso Y.toDigraph`. -/
def Iso.toDigraphIso {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) :
    X.toDigraph.Iso Y.toDigraph where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    simp only [toDigraph_adj, Iso.coe_toEquiv, φ.map_digon_iff, φ.map_arc_iff]

/-- Applying `Iso.toDigraphIso` agrees with the underlying mixed-graph isomorphism. -/
@[simp] theorem Iso.toDigraphIso_apply {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y)
    (v : V) : φ.toDigraphIso v = φ v := rfl

/-- Mixed-graph isomorphisms preserve `MixedGraph.dist`. -/
theorem Iso.dist_eq {X : MixedGraph V} {Y : MixedGraph W} (φ : X.Iso Y) (u v : V) :
    Y.dist (φ u) (φ v) = X.dist u v := by
  rw [dist_def, dist_def, ← φ.toDigraphIso_apply u, ← φ.toDigraphIso_apply v]
  exact φ.toDigraphIso.dist_eq u v

/-- If `v` is not reachable from `u` in `X.toDigraph`, then `X.dist u v = 0`. -/
theorem dist_eq_zero_of_not_reflTransGen {X : MixedGraph V} {u v : V}
    (h : ¬ ReflTransGen X.toDigraph.Adj u v) : X.dist u v = 0 :=
  Digraph.dist_eq_zero_of_not_reflTransGen h

private def simpleWalkToArrowWalk {G : SimpleGraph V} {u : V} :
    ∀ {v : V}, G.Walk u v → TauCeti.ArrowWalk G.toDigraph.AdjHom u v
  | _, .nil => TauCeti.ArrowWalk.nil _
  | _, .cons h p =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨(SimpleGraph.toDigraph_adj G _ _).mpr h⟩).comp
      (simpleWalkToArrowWalk p)

private theorem length_simpleWalkToArrowWalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (simpleWalkToArrowWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y z h q ih =>
    let s : TauCeti.ArrowWalk G.toDigraph.AdjHom x y :=
      (TauCeti.ArrowWalk.nil x).cons ⟨(SimpleGraph.toDigraph_adj G x y).mpr h⟩
    have hcomp : (s.comp (simpleWalkToArrowWalk q)).length =
        s.length + (simpleWalkToArrowWalk q).length :=
      @Quiver.Path.length_comp V ⟨G.toDigraph.AdjHom⟩ x y s z (simpleWalkToArrowWalk q)
    change (s.comp (simpleWalkToArrowWalk q)).length = q.length + 1
    rw [hcomp, ih]
    change 1 + q.length = q.length + 1
    omega

private def arrowWalkToSimpleWalk {G : SimpleGraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.toDigraph.AdjHom u v → G.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk p).concat ((SimpleGraph.toDigraph_adj G _ _).mp e.down)

private theorem length_arrowWalkToSimpleWalk {G : SimpleGraph V} {u v : V}
    (p : TauCeti.ArrowWalk G.toDigraph.AdjHom u v) :
    (arrowWalkToSimpleWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    rw [arrowWalkToSimpleWalk, SimpleGraph.Walk.length_concat, ih]
    rfl

/-- On an all-digon mixed graph `ofSimpleGraph G`, `MixedGraph.dist` agrees with `SimpleGraph.dist`.
-/
@[simp] theorem dist_ofSimpleGraph (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).dist u v = G.dist u v := by
  rw [dist_def, toDigraph_ofSimpleGraph, Digraph.dist_def, SimpleGraph.dist]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Digraph.edist_def]
    refine le_iInf fun w ↦ ?_
    exact (Digraph.edist_le_length (simpleWalkToArrowWalk w)).trans_eq
      (by rw [length_simpleWalkToArrowWalk])
  · rw [SimpleGraph.edist]
    refine le_iInf fun p ↦ ?_
    exact (SimpleGraph.Walk.edist_le (arrowWalkToSimpleWalk p)).trans_eq
      (by rw [length_arrowWalkToSimpleWalk])

/-- On a purely oriented mixed graph `ofOrientedDigraph D hD`, `MixedGraph.dist` agrees with
`Digraph.dist`. -/
@[simp] theorem dist_ofOrientedDigraph (D : Digraph V) (hD : D.IsOriented) (u v : V) :
    (ofOrientedDigraph D hD).dist u v = D.dist u v := by
  rw [dist_def, toDigraph_ofOrientedDigraph]

end Dist

/-! ### 3. Geodesic Agreement and Distance Monotonicity on Trees -/

section TreeDist
variable {V : Type*}

private def digraphArrowWalkToSimpleWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → G.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (digraphArrowWalkToSimpleWalk hDG p).concat (hDG e.down)

private theorem length_digraphArrowWalkToSimpleWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (digraphArrowWalkToSimpleWalk hDG p).length = p.length := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    rw [digraphArrowWalkToSimpleWalk, SimpleGraph.Walk.length_concat, ih]
    rfl

private theorem support_digraphArrowWalkToSimpleWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (digraphArrowWalkToSimpleWalk hDG p).support = p.vertices := by
  induction p with
  | nil => rfl
  | @cons x y q e ih =>
    rw [digraphArrowWalkToSimpleWalk, SimpleGraph.Walk.support_concat, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private theorem isPath_digraphArrowWalkToSimpleWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ ⦃x y : V⦄, D.Adj x y → G.Adj x y) {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) :
    (digraphArrowWalkToSimpleWalk hDG p).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, support_digraphArrowWalkToSimpleWalk hDG p]
  rwa [TauCeti.ArrowWalk.isPath_def] at hp

/-- In any partial orientation `X` of `ofSimpleGraph T` on a tree `T`, whenever `v` is reachable
from `u` in `X.toDigraph`, the directed distance `X.dist u v` equals the tree distance
`T.dist u v`. -/
theorem IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen
    {T : SimpleGraph V} (hT : T.IsTree) {X : MixedGraph V}
    (hX : X.IsPartialOrientationOf (ofSimpleGraph T)) {u v : V}
    (huv : ReflTransGen X.toDigraph.Adj u v) :
    X.dist u v = T.dist u v := by
  have hXT : ∀ ⦃x y : V⦄, X.toDigraph.Adj x y → T.Adj x y := by
    intro x y hxy
    have hne : x ≠ y := fun h ↦ X.isLoopless_toDigraph y (h ▸ hxy)
    have hu : X.underlyingGraph.Adj x y := by
      rw [← X.toSimpleGraphInclusive_toDigraph]
      exact ⟨hne, .inl hxy⟩
    have hEq := hX.underlyingGraph_eq
    rw [underlyingGraph_ofSimpleGraph] at hEq
    exact hEq ▸ hu
  have hed_ne : X.toDigraph.edist u v ≠ ⊤ := Digraph.edist_ne_top_iff_reflTransGen.mpr huv
  have hcast : (X.dist u v : ℕ∞) = X.toDigraph.edist u v := by
    rw [dist_def, Digraph.dist_def, ENat.natCast_toNat hed_ne]
  obtain ⟨p, hp, hlen⟩ := Digraph.exists_isPath_length_eq_of_edist_eq_coe hcast.symm
  have hw : (digraphArrowWalkToSimpleWalk hXT p).IsPath :=
    isPath_digraphArrowWalkToSimpleWalk hXT hp
  rw [← hlen, ← length_digraphArrowWalkToSimpleWalk hXT p, hT.uniquePath_eq_of_isPath hw,
    hT.uniquePath_length_eq_dist]

/-- Pointwise distance monotonicity along partial orientations of a tree: for a tree `T`, a partial
orientation `D₁` of `ofSimpleGraph T`, and a partial orientation `D₂` of `D₁`, directed distances
satisfy `D₂.dist u v ≤ D₁.dist u v` and `D₁.dist u v ≤ T.dist u v` for all `u, v : V`. -/
theorem IsTree.dist_le_of_isPartialOrientationOf {T : SimpleGraph V} (hT : T.IsTree)
    {D₁ D₂ : MixedGraph V} (h₁ : D₁.IsPartialOrientationOf (ofSimpleGraph T))
    (h₂ : D₂.IsPartialOrientationOf D₁) (u v : V) :
    D₂.dist u v ≤ D₁.dist u v ∧ D₁.dist u v ≤ T.dist u v := by
  have hD₁ : D₁.dist u v ≤ T.dist u v := by
    by_cases h1 : ReflTransGen D₁.toDigraph.Adj u v
    · exact (IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen hT h₁ h1).le
    · rw [dist_eq_zero_of_not_reflTransGen h1]
      exact Nat.zero_le _
  have hD₂ : D₂.dist u v ≤ D₁.dist u v := by
    by_cases h2 : ReflTransGen D₂.toDigraph.Adj u v
    · have h1 : ReflTransGen D₁.toDigraph.Adj u v := ReflTransGen.mono h₂.toDigraph_le u v h2
      rw [IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen hT (h₂.trans h₁) h2,
        IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen hT h₁ h1]
    · rw [dist_eq_zero_of_not_reflTransGen h2]
      exact Nat.zero_le _
  exact ⟨hD₂, hD₁⟩

end TreeDist

/-! ### 4. Concrete Witnesses on `Fin 4` and `Fin 3` -/

section Witnesses

/-- Partial orientation of `SimpleGraph.pathGraph 4` on `Fin 4` with oriented arc `0 → 1` and
unoriented digons `{1, 2}` and `{2, 3}`. -/
def partialPathFinFour : MixedGraph (Fin 4) where
  digon := SimpleGraph.fromRel (fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3))
  arc u v := u = 0 ∧ v = 1
  arc_asymm := by
    intro u v ⟨hu, hv⟩ ⟨hv', hu'⟩; omega
  disjoint_digon_arc := by
    intro u v hd ⟨hu, hv⟩
    simp only [SimpleGraph.fromRel_adj] at hd
    omega

/-- Decidability of digon adjacency on `MixedGraph.partialPathFinFour`. -/
instance instDecidableRelPartialPathFinFourDigonAdj :
    DecidableRel partialPathFinFour.digon.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    (((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)) ∨ ((v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3)))))

/-- Decidability of oriented arcs on `MixedGraph.partialPathFinFour`. -/
instance instDecidableRelPartialPathFinFourArc : DecidableRel partialPathFinFour.arc :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- Full orientation `0 → 1 ← 2 ← 3` of `SimpleGraph.pathGraph 4` on `Fin 4` extending
`partialPathFinFour`. -/
def orientedPathFinFour : MixedGraph (Fin 4) where
  digon := ⊥
  arc u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)
  arc_asymm := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  disjoint_digon_arc := fun _ _ h ↦ h.elim

/-- Decidability of digon adjacency on `MixedGraph.orientedPathFinFour`. -/
instance instDecidableRelOrientedPathFinFourDigonAdj :
    DecidableRel orientedPathFinFour.digon.Adj :=
  fun _ _ ↦ isFalse id

/-- Decidability of oriented arcs on `MixedGraph.orientedPathFinFour`. -/
instance instDecidableRelOrientedPathFinFourArc : DecidableRel orientedPathFinFour.arc :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 2)))

/-- Concrete `Fin 4` witness for tree partial-orientation distance monotonicity:
along the strict chain `orientedPathFinFour < partialPathFinFour < ofSimpleGraph (pathGraph 4)`,
`partialPathFinFour.dist 0 3 = 3 = (pathGraph 4).dist 0 3` while `orientedPathFinFour.dist 0 3 = 0`
and `partialPathFinFour.dist 3 0 = 0 < 3 = (pathGraph 4).dist 3 0`. -/
theorem pathGraph_four_partialOrientation_dist_witness :
    let T := SimpleGraph.pathGraph 4
    partialPathFinFour.IsPartialOrientationOf (ofSimpleGraph T) ∧
      orientedPathFinFour.IsPartialOrientationOf partialPathFinFour ∧
      partialPathFinFour ≠ ofSimpleGraph T ∧
      orientedPathFinFour ≠ partialPathFinFour ∧
      partialPathFinFour.dist 0 3 = 3 ∧
      orientedPathFinFour.dist 0 3 = 0 ∧
      partialPathFinFour.dist 3 0 = 0 ∧
      T.dist 3 0 = 3 := by
  intro T
  have hT : T.IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hp1 : partialPathFinFour.IsPartialOrientationOf (ofSimpleGraph T) := by
    rw [isPartialOrientationOf_ofSimpleGraph_iff]
    ext u v
    simp only [underlyingGraph_adj, partialPathFinFour, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hp2 : orientedPathFinFour.IsPartialOrientationOf partialPathFinFour := by
    rw [isPartialOrientationOf_iff]
    refine ⟨?_, fun u v h ↦ False.elim h, fun u v ha ↦ .inl ha⟩
    ext u v
    simp only [underlyingGraph_adj, orientedPathFinFour, SimpleGraph.bot_adj, false_or,
      partialPathFinFour, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hne1 : partialPathFinFour ≠ ofSimpleGraph T := by
    intro heq
    have harc : (ofSimpleGraph T).arc 0 1 := heq ▸ (by decide : partialPathFinFour.arc 0 1)
    exact harc
  have hne2 : orientedPathFinFour ≠ partialPathFinFour := by
    intro heq
    have hdig : orientedPathFinFour.digon.Adj 1 2 :=
      heq ▸ (by decide : partialPathFinFour.digon.Adj 1 2)
    exact hdig
  have h01 : partialPathFinFour.toDigraph.Adj 0 1 := by
    rw [toDigraph_adj]; exact .inr ⟨rfl, rfl⟩
  have h12 : partialPathFinFour.toDigraph.Adj 1 2 := by
    rw [toDigraph_adj]; exact .inl (by decide)
  have h23 : partialPathFinFour.toDigraph.Adj 2 3 := by
    rw [toDigraph_adj]; exact .inl (by decide)
  have hr03 : ReflTransGen partialPathFinFour.toDigraph.Adj 0 3 :=
    ((Relation.ReflTransGen.single h01).tail h12).tail h23
  have hd03_1 : partialPathFinFour.dist 0 3 = 3 := by
    rw [IsTree.dist_eq_tree_dist_of_isPartialOrientationOf_of_reflTransGen hT hp1 hr03,
      SimpleGraph.dist_pathGraph_eq_natDist]
    decide
  have hnr03_2 : ¬ ReflTransGen orientedPathFinFour.toDigraph.Adj 0 3 := by
    intro h
    have hinv : ∀ u v : Fin 4, ReflTransGen orientedPathFinFour.toDigraph.Adj u v →
        u = 0 → v = 0 ∨ v = 1 := by
      intro u v hr
      induction hr with
      | refl => intro hu; exact .inl hu
      | @tail y z _ hadj ih =>
        intro hu
        rw [toDigraph_adj] at hadj
        rcases hadj with hd | ha
        · exact False.elim hd
        · rcases ih hu with rfl | rfl <;> fin_cases z <;> simp_all [orientedPathFinFour]
    rcases hinv 0 3 h rfl with h30 | h31 <;> exact absurd (by assumption) (by decide)
  have hnr30_1 : ¬ ReflTransGen partialPathFinFour.toDigraph.Adj 3 0 := by
    intro h
    have hinv : ∀ u v : Fin 4, ReflTransGen partialPathFinFour.toDigraph.Adj u v →
        1 ≤ u → 1 ≤ v := by
      intro u v hr
      induction hr with
      | refl => exact id
      | @tail y z _ hadj ih =>
        intro hu
        have hy := ih hu
        rw [toDigraph_adj] at hadj
        fin_cases y <;> fin_cases z <;> simp_all [partialPathFinFour]
    exact absurd (hinv 3 0 h (by decide)) (by decide)
  have hd30_T : T.dist 3 0 = 3 := by
    rw [SimpleGraph.dist_pathGraph_eq_natDist]
    decide
  exact ⟨hp1, hp2, hne1, hne2, hd03_1, dist_eq_zero_of_not_reflTransGen hnr03_2,
    dist_eq_zero_of_not_reflTransGen hnr30_1, hd30_T⟩

/-- Sharpness counterexample on the triangle `⊤ : SimpleGraph (Fin 3)` (which is not a tree):
orienting `{0, 2}` as `2 → 0` while keeping `{0, 1}` and `{1, 2}` increases `dist 0 2` from `1`
to `2`, showing why `T.IsTree` cannot be omitted in `IsTree.dist_le_of_isPartialOrientationOf`. -/
theorem exists_fin_three_cycle_partialOrientation_dist_gt :
    ∃ D₁ D₂ : MixedGraph (Fin 3),
      D₁.IsPartialOrientationOf (ofSimpleGraph (⊤ : SimpleGraph (Fin 3))) ∧
      D₂.IsPartialOrientationOf D₁ ∧
      D₁.dist 0 2 < D₂.dist 0 2 := by
  let D₁ : MixedGraph (Fin 3) := ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  let D₂ : MixedGraph (Fin 3) :=
    { digon := SimpleGraph.fromRel (fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2))
      arc := fun u v ↦ u = 2 ∧ v = 0
      arc_asymm := by intro u v ⟨hu, hv⟩ ⟨hv', hu'⟩; omega
      disjoint_digon_arc := by
        intro u v hd ⟨hu, hv⟩
        simp only [SimpleGraph.fromRel_adj] at hd
        omega }
  refine ⟨D₁, D₂, .refl D₁, ?_, ?_⟩
  · rw [isPartialOrientationOf_ofSimpleGraph_iff]
    ext u v
    simp only [underlyingGraph_adj, D₂, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v <;> decide
  · have h1 : D₁.dist 0 2 = 1 := by
      rw [dist_ofSimpleGraph]
      exact (⊤ : SimpleGraph (Fin 3)).dist_eq_one_iff_adj.mpr (by decide)
    have h2 : D₂.dist 0 2 = 2 := by
      have h01 : D₂.toDigraph.Adj 0 1 := by rw [toDigraph_adj]; exact .inl (by decide)
      have h12 : D₂.toDigraph.Adj 1 2 := by rw [toDigraph_adj]; exact .inl (by decide)
      have hr02 : ReflTransGen D₂.toDigraph.Adj 0 2 :=
        (Relation.ReflTransGen.single h01).tail h12
      have hcast : (D₂.dist 0 2 : ℕ∞) = D₂.toDigraph.edist 0 2 := by
        rw [dist_def, Digraph.dist_def,
          ENat.natCast_toNat (Digraph.edist_ne_top_iff_reflTransGen.mpr hr02)]
      have hle2 : D₂.dist 0 2 ≤ 2 := by
        rw [← Nat.cast_le (α := ℕ∞), hcast]
        exact (D₂.toDigraph.edist_triangle 0 1 2).trans
          (add_le_add (Digraph.edist_le_of_adj h01) (Digraph.edist_le_of_adj h12))
      have hne0 : D₂.dist 0 2 ≠ 0 :=
        (Digraph.dist_eq_zero_iff_of_reflTransGen hr02).not.mpr (by decide)
      have hne1 : D₂.dist 0 2 ≠ 1 := by
        intro heq1
        have hadj : D₂.toDigraph.Adj 0 2 :=
          (D₂.isLoopless_toDigraph.dist_eq_one_iff).mp heq1
        rw [toDigraph_adj] at hadj
        rcases hadj with hd | ⟨h0, _⟩
        · simp only [D₂, SimpleGraph.fromRel_adj] at hd
          omega
        · exact absurd h0 (by decide)
      omega
    omega

end Witnesses

end MixedGraph
