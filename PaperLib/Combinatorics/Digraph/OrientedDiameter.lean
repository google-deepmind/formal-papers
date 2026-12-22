module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.Digraph.ArcReversal
import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected

/-!
# Robbins' Theorem, Oriented Diameter, and Subgraph Orientation Extension

This module develops Robbins' strong-orientation theorem in the `Digraph.IsOrientationOf`
interface, the extended and finite oriented diameter (`SimpleGraph.orientedEdiam`,
`SimpleGraph.orientedDiam`), and Cochran-style bounded-diameter extension of strongly connected
subgraph orientations across distance layers:

1. **Robbins' strong-orientation theorem**: necessity `Digraph.IsOrientationOf.isEdgeConnected_two`
   on arbitrary vertex types and `SimpleGraph.exists_isOrientationOf_isStronglyConnected_iff`
   under `[Finite G.edgeSet]`.
2. **Extended and finite oriented diameter**: `SimpleGraph.orientedEdiam` (`ℕ∞`) and
   `SimpleGraph.orientedDiam` (`ℕ`), finiteness via `G.IsEdgeConnected 2`, attainment, undirected
   and nontriviality lower bounds, order upper bounds (`Fintype.card V - 1`), antitonicity, and
   isomorphism invariance.
3. **Bounded-diameter subgraph orientation extension**: `Digraph.ExtendsSubgraphOrientation`,
   universal existence `SimpleGraph.Subgraph.exists_isOrientationOf_extends`, trail ear
   `2`-edge-connectivity (`SimpleGraph.Subgraph.isEdgeConnected_two_sup_toSubgraph_of_isTrail`), and
   `SimpleGraph.Subgraph.exists_isOrientationOf_extends_diam_le` proving
   `D.diam ≤ D_H.diam + 4 * Nat.choose (s + 1) 2` with `orientedDiam` and `s = 1, 2` corollaries.
4. **Finite witnesses and sharpness**: `K₃` (`diam = 1 < 2 = orientedDiam`), bridged `K₂`
   (`orientedEdiam = ⊤`), `C₄` (`orientedDiam = 3 = 4 - 1`), and proper subgraph extension on `K₄`.

## Main declarations

- `Digraph.IsOrientationOf.isEdgeConnected_two`,
  `SimpleGraph.exists_isOrientationOf_isStronglyConnected_iff`
- `SimpleGraph.orientedEdiam`, `SimpleGraph.orientedDiam`,
  `SimpleGraph.orientedEdiam_of_subsingleton`, `SimpleGraph.orientedDiam_of_subsingleton`,
  `SimpleGraph.orientedEdiam_eq_iInf_isStronglyConnected`, `SimpleGraph.orientedEdiam_ne_top_iff`,
  `SimpleGraph.orientedEdiam_eq_top_iff`,
  `SimpleGraph.IsEdgeConnected.exists_isOrientationOf_diam_eq_orientedDiam`,
  `SimpleGraph.IsEdgeConnected.natCast_orientedDiam_eq_orientedEdiam`,
  `SimpleGraph.IsEdgeConnected.orientedDiam_le_iff`, `SimpleGraph.ediam_le_orientedEdiam`,
  `SimpleGraph.IsEdgeConnected.diam_le_orientedDiam`, `SimpleGraph.two_le_orientedEdiam`,
  `SimpleGraph.IsEdgeConnected.two_le_orientedDiam`,
  `Digraph.IsStronglyConnected.diam_le_card_sub_one`,
  `SimpleGraph.IsEdgeConnected.orientedDiam_le_card_sub_one`,
  `SimpleGraph.IsEdgeConnected.orientedDiam_le_card`,
  `SimpleGraph.orientedEdiam_anti`, `SimpleGraph.IsEdgeConnected.orientedDiam_anti`,
  `SimpleGraph.Iso.orientedEdiam_eq`, `SimpleGraph.Iso.orientedDiam_eq`
- `Digraph.ExtendsSubgraphOrientation`, `SimpleGraph.Subgraph.exists_isOrientationOf_extends`,
  `SimpleGraph.Subgraph.isEdgeConnected_two_sup_toSubgraph_of_isTrail`,
  `SimpleGraph.Subgraph.min_one_add_length_le_edistToSet`,
  `SimpleGraph.Subgraph.bridge_deleted_shortest_length_le_two_mul`,
  `SimpleGraph.Subgraph.exists_layer_extension`,
  `SimpleGraph.Subgraph.exists_isOrientationOf_extends_diam_le`,
  `SimpleGraph.Subgraph.orientedDiam_le_add_four_mul_choose`,
  `SimpleGraph.Subgraph.exists_isOrientationOf_extends_diam_le_add_four`,
  `SimpleGraph.Subgraph.orientedDiam_le_add_four`,
  `SimpleGraph.Subgraph.exists_isOrientationOf_extends_diam_le_add_twelve`,
  `SimpleGraph.Subgraph.orientedDiam_le_add_twelve`
- `SimpleGraph.diam_top_fin_three_and_orientedDiam_top_fin_three`,
  `SimpleGraph.not_isEdgeConnected_two_top_fin_two_and_orientedEdiam_eq_top`,
  `SimpleGraph.isEdgeConnected_two_cycleGraph_four_and_orientedDiam_eq_three`,
  `SimpleGraph.Subgraph.exists_fin_four_proper_extends_diam_le_six`

## References

* Garner Cochran, *Large Girth and Small Oriented Diameter Graphs*, arXiv:2201.07618 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Function Relation

/-! ### Section 1: Robbins' Strong-Orientation Theorem -/

section Robbins
variable {V : Type*}

private theorem nonempty_hom_iff_ofGraphOrientation_adj {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation)
    (x y : (Graph.ofSimpleGraph G).vertexSet) :
    Nonempty (o.Hom x y) ↔ (Digraph.ofGraphOrientation o).Adj x.val y.val := by
  rw [Digraph.ofGraphOrientation_adj]
  constructor
  · rintro ⟨a⟩
    have hadj : G.Adj x.val y.val := a.adj
    have hedge : a.edge = ⟨s(x.val, y.val), (G.mem_edgeSet).mpr hadj⟩ := Subtype.ext a.isLink.1
    exact ⟨hadj, by simpa only [hedge] using congrArg Subtype.val a.tail_eq,
      by simpa only [hedge] using congrArg Subtype.val a.head_eq⟩
  · rintro ⟨hadj, htail, hhead⟩
    exact ⟨⟨⟨s(x.val, y.val), (G.mem_edgeSet).mpr hadj⟩, Subtype.ext htail, Subtype.ext hhead⟩⟩

private theorem isStronglyConnected_ofGraphOrientation_iff {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) :
    (Digraph.ofGraphOrientation o).IsStronglyConnected ↔
      @Quiver.IsStronglyConnected (Graph.ofSimpleGraph G).vertexSet ⟨o.Hom⟩ := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen, Quiver.isStronglyConnected_iff]
  constructor
  · intro h x y
    change @Quiver.Reachable (Graph.ofSimpleGraph G).vertexSet ⟨o.Hom⟩ x y
    rw [@Quiver.reachable_iff_reflTransGen (Graph.ofSimpleGraph G).vertexSet ⟨o.Hom⟩ x y]
    suffices ∀ {a b : V} (ha : a ∈ (Graph.ofSimpleGraph G).vertexSet)
        (hb : b ∈ (Graph.ofSimpleGraph G).vertexSet),
        ReflTransGen (Digraph.ofGraphOrientation o).Adj a b →
        ReflTransGen (fun u v : (Graph.ofSimpleGraph G).vertexSet ↦ Nonempty (o.Hom u v))
          ⟨a, ha⟩ ⟨b, hb⟩ from this x.property y.property (h x.val y.val)
    intro a b ha hb hab
    induction hab with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      have hc : c ∈ (Graph.ofSimpleGraph G).vertexSet := by simp
      exact (ih hc).tail ((nonempty_hom_iff_ofGraphOrientation_adj o ⟨c, hc⟩ ⟨d, hb⟩).mpr hcd)
  · intro h u v
    suffices ∀ a b : (Graph.ofSimpleGraph G).vertexSet,
        ReflTransGen (fun x y : (Graph.ofSimpleGraph G).vertexSet ↦ Nonempty (o.Hom x y)) a b →
        ReflTransGen (Digraph.ofGraphOrientation o).Adj a.val b.val by
      have hu : u ∈ (Graph.ofSimpleGraph G).vertexSet := by simp
      have hv : v ∈ (Graph.ofSimpleGraph G).vertexSet := by simp
      exact this ⟨u, hu⟩ ⟨v, hv⟩ ((@Quiver.reachable_iff_reflTransGen
        (Graph.ofSimpleGraph G).vertexSet ⟨o.Hom⟩ ⟨u, hu⟩ ⟨v, hv⟩).mp (h ⟨u, hu⟩ ⟨v, hv⟩))
    intro a b hab
    induction hab with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      exact ih.tail ((nonempty_hom_iff_ofGraphOrientation_adj o c d).mp hcd)

/-- **Robbins' theorem (necessity)**: if a simple graph `G` on an arbitrary vertex type admits a
strongly connected digraph orientation `D`, then `G` is `2`-edge-connected. -/
theorem Digraph.IsOrientationOf.isEdgeConnected_two {D : Digraph V} {G : SimpleGraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) : G.IsEdgeConnected 2 := by
  let o : (Graph.ofSimpleGraph G).Orientation :=
    Digraph.orientationEquivGraphOrientation G ⟨D, hor⟩
  have ho_eq : Digraph.ofGraphOrientation o = D :=
    congrArg Subtype.val ((Digraph.orientationEquivGraphOrientation G).symm_apply_apply ⟨D, hor⟩)
  have ho_sc : @Quiver.IsStronglyConnected (Graph.ofSimpleGraph G).vertexSet ⟨o.Hom⟩ :=
    (isStronglyConnected_ofGraphOrientation_iff o).mp (ho_eq.symm ▸ hsc)
  exact (Graph.isEdgeConnected_ofSimpleGraph_iff G 2).mp (o.isEdgeConnected_two ho_sc)

/-- **Robbins' theorem for `Digraph.IsOrientationOf`**: a simple graph `G` with finitely many edges
admits a strongly connected digraph orientation if and only if `G` is `2`-edge-connected. -/
theorem SimpleGraph.exists_isOrientationOf_isStronglyConnected_iff {G : SimpleGraph V}
    [Finite G.edgeSet] :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected) ↔ G.IsEdgeConnected 2 := by
  refine ⟨fun ⟨D, hor, hsc⟩ ↦ hor.isEdgeConnected_two hsc, fun hG ↦ ?_⟩
  have : Finite (Graph.ofSimpleGraph G).edgeSet := by rwa [Graph.edgeSet_ofSimpleGraph]
  obtain ⟨o, ho⟩ := Graph.exists_stronglyConnected_orientation_iff.mpr
    ((Graph.isEdgeConnected_ofSimpleGraph_iff G 2).mpr hG)
  exact ⟨Digraph.ofGraphOrientation o, Digraph.isOrientationOf_ofGraphOrientation o,
    (isStronglyConnected_ofGraphOrientation_iff o).mpr ho⟩

end Robbins

/-! ### Section 2: Extended and Finite Oriented Diameter -/

namespace Digraph
section OrderAndUndirectedBounds
variable {V : Type*}

/-- Every directed walk in an orientation `D` of `G` forgets to an undirected walk in `G` of the
same length, so `G.edist u v ≤ D.edist u v`. -/
theorem IsOrientationOf.simpleGraph_edist_le_edist {D : Digraph V} {G : SimpleGraph V}
    (hor : D.IsOrientationOf G) (u v : V) : G.edist u v ≤ D.edist u v := by
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  suffices ∃ q : G.Walk u v, q.length = p.length by
    obtain ⟨q, hq⟩ := this
    exact hq ▸ q.edist_le
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y p' e ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨q.concat (hor.adj_of_adj e.down), by rw [SimpleGraph.Walk.length_concat, hq]; rfl⟩

/-- The extended undirected diameter of `G` is at most the extended directed diameter of any
orientation `D` of `G`. -/
theorem IsOrientationOf.simpleGraph_ediam_le_ediam {D : Digraph V} {G : SimpleGraph V}
    (hor : D.IsOrientationOf G) : G.ediam ≤ D.ediam :=
  SimpleGraph.ediam_le_of_edist_le fun u v ↦
    (hor.simpleGraph_edist_le_edist u v).trans D.edist_le_ediam

/-- On a finite vertex type `V`, every strongly connected digraph `D` has directed diameter at most
`Fintype.card V - 1` (with `0 - 1 = 0` when `V` is empty). -/
theorem IsStronglyConnected.diam_le_card_sub_one [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.diam ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp [Digraph.diam_def, Digraph.ediam_def]
  · obtain ⟨u, v, huv⟩ := hD.exists_dist_eq_diam
    obtain ⟨p, hp, hlen⟩ := hD.exists_isPath_length_eq_dist u v
    have hcard : p.vertices.length ≤ Fintype.card V :=
      ((TauCeti.ArrowWalk.isPath_def p).mp hp).length_le_card
    have hvlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
    omega

end OrderAndUndirectedBounds
end Digraph

namespace SimpleGraph
section OrientedDiameter
variable {V W : Type*}

/-- The extended oriented diameter of a simple graph `G`: the infimum in `ℕ∞` of `D.ediam` over all
digraph orientations `D` of `G`. -/
noncomputable def orientedEdiam (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (D : Digraph V) (_ : D.IsOrientationOf G), D.ediam

/-- Definitional unfolding of `SimpleGraph.orientedEdiam`. -/
lemma orientedEdiam_def (G : SimpleGraph V) :
    G.orientedEdiam = ⨅ (D : Digraph V) (_ : D.IsOrientationOf G), D.ediam := by rfl

/-- The `ℕ`-valued oriented diameter of a simple graph `G`, obtained from `G.orientedEdiam` via
`ENat.toNat` (taking value `0` when `G.orientedEdiam = ⊤` or `V` is subsingleton). -/
noncomputable def orientedDiam (G : SimpleGraph V) : ℕ :=
  G.orientedEdiam.toNat

/-- Definitional unfolding of `SimpleGraph.orientedDiam`. -/
lemma orientedDiam_def (G : SimpleGraph V) : G.orientedDiam = G.orientedEdiam.toNat := by rfl

/-- The extended oriented diameter of `G` is at most the extended diameter of any orientation `D`
of `G`. -/
theorem orientedEdiam_le_ediam_of_isOrientationOf {G : SimpleGraph V} {D : Digraph V}
    (h : D.IsOrientationOf G) : G.orientedEdiam ≤ D.ediam :=
  iInf₂_le D h

/-- Universal lower-bound characterization of `SimpleGraph.orientedEdiam`. -/
@[simp, grind =] theorem le_orientedEdiam_iff {G : SimpleGraph V} {k : ℕ∞} :
    k ≤ G.orientedEdiam ↔ ∀ D : Digraph V, D.IsOrientationOf G → k ≤ D.ediam :=
  le_iInf₂_iff

/-- On a subsingleton vertex type, every simple graph has extended oriented diameter `0`. -/
@[simp] theorem orientedEdiam_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.orientedEdiam = 0 := by
  obtain ⟨D, hor⟩ := G.exists_isOrientationOf
  refine nonpos_iff_eq_zero.mp ((orientedEdiam_le_ediam_of_isOrientationOf hor).trans ?_)
  rw [Digraph.ediam_le_iff]
  exact fun u v ↦ by simp [Subsingleton.elim u v]

/-- On a subsingleton vertex type, every simple graph has oriented diameter `0`. -/
@[simp] theorem orientedDiam_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.orientedDiam = 0 := by
  simp [orientedDiam_def]

/-- On a finite vertex type, `G.orientedEdiam` is attained by some orientation `D` of `G`. -/
theorem exists_isOrientationOf_ediam_eq_orientedEdiam [Finite V] (G : SimpleGraph V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.ediam = G.orientedEdiam := by
  obtain ⟨D, hor, hmin⟩ := G.exists_min_orientation Digraph.ediam
  exact ⟨D, hor, le_antisymm (le_orientedEdiam_iff.mpr hmin)
    (orientedEdiam_le_ediam_of_isOrientationOf hor)⟩

/-- On a finite vertex type, `G.orientedEdiam` equals the infimum of `(D.diam : ℕ∞)` over all
strongly connected orientations `D` of `G`. -/
theorem orientedEdiam_eq_iInf_isStronglyConnected [Finite V] (G : SimpleGraph V) :
    G.orientedEdiam =
      ⨅ (D : Digraph V) (_ : D.IsOrientationOf G ∧ D.IsStronglyConnected), (D.diam : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun D ⟨hor, hsc⟩ ↦ ?_) ?_
  · rw [hsc.natCast_diam_eq_ediam]
    exact orientedEdiam_le_ediam_of_isOrientationOf hor
  · rw [orientedEdiam_def]
    refine le_iInf₂ fun D hor ↦ ?_
    by_cases hsc : D.IsStronglyConnected
    · rw [← hsc.natCast_diam_eq_ediam]
      exact iInf₂_le D ⟨hor, hsc⟩
    · have htop : D.ediam = ⊤ := by
        rwa [Digraph.isStronglyConnected_iff_ediam_ne_top, not_not] at hsc
      exact htop ▸ le_top

/-- On a finite vertex type, `G.orientedEdiam ≠ ⊤` holds if and only if `G` is
`2`-edge-connected. -/
theorem orientedEdiam_ne_top_iff [Finite V] {G : SimpleGraph V} :
    G.orientedEdiam ≠ ⊤ ↔ G.IsEdgeConnected 2 := by
  constructor
  · intro hne
    obtain ⟨D, hor, hed⟩ := G.exists_isOrientationOf_ediam_eq_orientedEdiam
    exact hor.isEdgeConnected_two
      (Digraph.isStronglyConnected_iff_ediam_ne_top.mpr (hed.symm ▸ hne))
  · intro hG
    obtain ⟨D, hor, hsc⟩ := exists_isOrientationOf_isStronglyConnected_iff.mpr hG
    exact ne_top_of_le_ne_top (Digraph.isStronglyConnected_iff_ediam_ne_top.mp hsc)
      (orientedEdiam_le_ediam_of_isOrientationOf hor)

/-- On a finite vertex type, `G.orientedEdiam = ⊤` holds if and only if `G` is not
`2`-edge-connected. -/
theorem orientedEdiam_eq_top_iff [Finite V] {G : SimpleGraph V} :
    G.orientedEdiam = ⊤ ↔ ¬ G.IsEdgeConnected 2 := by
  rw [← orientedEdiam_ne_top_iff, not_not]

/-- Every finite `2`-edge-connected simple graph admits a strongly connected orientation attaining
both `G.orientedDiam` and `G.orientedEdiam`. -/
theorem IsEdgeConnected.exists_isOrientationOf_diam_eq_orientedDiam [Finite V]
    {G : SimpleGraph V} (hG : G.IsEdgeConnected 2) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.diam = G.orientedDiam ∧ D.ediam = G.orientedEdiam := by
  obtain ⟨D, hor, hed⟩ := G.exists_isOrientationOf_ediam_eq_orientedEdiam
  have hsc : D.IsStronglyConnected :=
    Digraph.isStronglyConnected_iff_ediam_ne_top.mpr (hed.symm ▸ orientedEdiam_ne_top_iff.mpr hG)
  exact ⟨D, hor, hsc, by rw [Digraph.diam_def, orientedDiam_def, hed], hed⟩

/-- On a finite `2`-edge-connected simple graph, casting `G.orientedDiam` to `ℕ∞` recovers
`G.orientedEdiam`. -/
@[grind =] theorem IsEdgeConnected.natCast_orientedDiam_eq_orientedEdiam [Finite V]
    {G : SimpleGraph V} (hG : G.IsEdgeConnected 2) :
    (G.orientedDiam : ℕ∞) = G.orientedEdiam :=
  ENat.natCast_toNat (orientedEdiam_ne_top_iff.mpr hG)

/-- Every strongly connected orientation `D` of a finite `2`-edge-connected simple graph `G`
satisfies `G.orientedDiam ≤ D.diam`. -/
theorem IsEdgeConnected.orientedDiam_le_diam_of_isOrientationOf [Finite V]
    {G : SimpleGraph V} (hG : G.IsEdgeConnected 2) {D : Digraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) :
    G.orientedDiam ≤ D.diam := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_orientedDiam_eq_orientedEdiam,
    hsc.natCast_diam_eq_ediam]
  exact orientedEdiam_le_ediam_of_isOrientationOf hor

/-- For a finite `2`-edge-connected simple graph `G` and `k : ℕ`, `G.orientedDiam ≤ k` holds if and
only if `G` admits a strongly connected orientation of diameter at most `k`. -/
theorem IsEdgeConnected.orientedDiam_le_iff [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {k : ℕ} :
    G.orientedDiam ≤ k ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧ D.diam ≤ k := by
  refine ⟨fun hle ↦ ?_, fun ⟨D, hor, hsc, hle⟩ ↦
    (hG.orientedDiam_le_diam_of_isOrientationOf hor hsc).trans hle⟩
  obtain ⟨D, hor, hsc, hdiam, _⟩ := hG.exists_isOrientationOf_diam_eq_orientedDiam
  exact ⟨D, hor, hsc, hdiam.trans_le hle⟩

/-- The extended undirected diameter of `G` is at most its extended oriented diameter. -/
theorem ediam_le_orientedEdiam (G : SimpleGraph V) : G.ediam ≤ G.orientedEdiam :=
  le_orientedEdiam_iff.mpr fun _ hor ↦ hor.simpleGraph_ediam_le_ediam

/-- On a finite `2`-edge-connected simple graph `G`, `G.diam ≤ G.orientedDiam`. -/
theorem IsEdgeConnected.diam_le_orientedDiam [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) : G.diam ≤ G.orientedDiam :=
  ENat.toNat_le_toNat G.ediam_le_orientedEdiam (orientedEdiam_ne_top_iff.mpr hG)

/-- On any vertex type with at least two vertices, every simple graph has extended oriented
diameter at least `2`. -/
theorem two_le_orientedEdiam [Nontrivial V] (G : SimpleGraph V) : 2 ≤ G.orientedEdiam := by
  rw [le_orientedEdiam_iff]
  intro D hor
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have htwo_le : ∀ {a b : V}, a ≠ b → ¬ D.Adj a b → (2 : ℕ∞) ≤ D.edist a b := by
    intro a b hab hna
    by_contra! hlt
    have hle1 : D.edist a b ≤ 1 :=
      Order.le_of_lt_add_one (by change D.edist a b < 1 + 1 at hlt; exact hlt)
    have heq1 : D.edist a b = 1 :=
      le_antisymm hle1 (Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hab))
    exact hna (Digraph.edist_eq_one_iff.mp heq1).1
  by_cases h : D.Adj u v
  · exact (htwo_le huv.symm (hor.isOriented.not_adj_symm h)).trans D.edist_le_ediam
  · exact (htwo_le huv h).trans D.edist_le_ediam

/-- Every finite `2`-edge-connected simple graph on at least two vertices has oriented diameter at
least `2`. -/
theorem IsEdgeConnected.two_le_orientedDiam [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) : 2 ≤ G.orientedDiam := by
  rw [← Nat.cast_le (α := ℕ∞), hG.natCast_orientedDiam_eq_orientedEdiam]
  exact G.two_le_orientedEdiam

/-- Every finite `2`-edge-connected simple graph on `V` satisfies
`G.orientedDiam ≤ Fintype.card V - 1`. -/
theorem IsEdgeConnected.orientedDiam_le_card_sub_one [Fintype V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) : G.orientedDiam ≤ Fintype.card V - 1 := by
  obtain ⟨D, _, hsc, hdiam, _⟩ := hG.exists_isOrientationOf_diam_eq_orientedDiam
  exact hdiam ▸ hsc.diam_le_card_sub_one

/-- Every finite `2`-edge-connected simple graph on `V` satisfies
`G.orientedDiam ≤ Fintype.card V`. -/
theorem IsEdgeConnected.orientedDiam_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) : G.orientedDiam ≤ Fintype.card V :=
  hG.orientedDiam_le_card_sub_one.trans (Nat.sub_le _ _)

/-- Extended oriented diameter is antitone with respect to spanning subgraph inclusion. -/
@[gcongr] theorem orientedEdiam_anti {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.orientedEdiam ≤ G₁.orientedEdiam := by
  rw [orientedEdiam_def]
  refine le_iInf₂ fun D₁ hD₁ ↦ ?_
  obtain ⟨D₀, hD₀⟩ := G₂.exists_isOrientationOf
  let D₂ : Digraph V := ⟨fun u v ↦ D₁.Adj u v ∨ (¬ G₁.Adj u v ∧ D₀.Adj u v)⟩
  have hle : D₁ ≤ D₂ := fun _ _ hadj ↦ .inl hadj
  have hD₂ : D₂.IsOrientationOf G₂ := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩ <;> ext u v
    · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D₂]
      rintro (h1 | ⟨hn1, h0⟩) (h1' | ⟨hn1', h0'⟩)
      exacts [hD₁.isOriented.not_adj_symm h1 h1', hn1' (hD₁.adj_of_adj h1).symm,
        hn1 (hD₁.adj_of_adj h1').symm, hD₀.isOriented.not_adj_symm h0 h0']
    · simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, D₂]
      refine ⟨?_, fun huv ↦ ?_⟩
      · rintro ((h1 | ⟨_, h0⟩) | (h1 | ⟨_, h0⟩))
        exacts [h (hD₁.adj_of_adj h1), hD₀.adj_of_adj h0,
          h (hD₁.adj_of_adj h1).symm, (hD₀.adj_of_adj h0).symm]
      · by_cases h1 : G₁.Adj u v
        · exact (hD₁.adj_or_adj_of_adj h1).imp .inl .inl
        · exact (hD₀.adj_or_adj_of_adj huv).imp (fun h0 ↦ .inr ⟨h1, h0⟩)
            (fun h0 ↦ .inr ⟨fun hvu ↦ h1 hvu.symm, h0⟩)
  exact (orientedEdiam_le_ediam_of_isOrientationOf hD₂).trans (Digraph.ediam_anti hle)

/-- On a finite vertex type, oriented diameter is antitone under spanning subgraph inclusion
whenever the smaller graph is `2`-edge-connected. -/
theorem IsEdgeConnected.orientedDiam_anti [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (hG₁ : G₁.IsEdgeConnected 2) : G₂.orientedDiam ≤ G₁.orientedDiam :=
  ENat.toNat_le_toNat (orientedEdiam_anti h) (orientedEdiam_ne_top_iff.mpr hG₁)

private lemma Iso.orientedEdiam_le {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    G'.orientedEdiam ≤ G.orientedEdiam := by
  rw [orientedEdiam_def]
  refine le_iInf₂ fun D hD ↦ ?_
  have hmap : (D.mapEquiv φ.toEquiv).IsOrientationOf G' := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.mapEquiv_adj, Digraph.bot_adj,
        iff_false, not_and]
      exact fun h₁ h₂ ↦ hD.isOriented.not_adj_symm h₁ h₂
    · ext x y
      simp only [Digraph.sup_adj, Digraph.reverse_adj, Digraph.mapEquiv_adj, toDigraph_adj]
      rw [← φ.symm.map_adj_iff]
      exact ⟨fun h ↦ h.elim hD.adj_of_adj fun h' ↦ (hD.adj_of_adj h').symm,
        hD.adj_or_adj_of_adj⟩
  rw [← (D.isoMapEquiv φ.toEquiv).ediam_eq]
  exact orientedEdiam_le_ediam_of_isOrientationOf hmap

/-- Graph isomorphisms preserve extended oriented diameter. -/
theorem Iso.orientedEdiam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.orientedEdiam = G'.orientedEdiam :=
  le_antisymm e.symm.orientedEdiam_le e.orientedEdiam_le

/-- Graph isomorphisms preserve oriented diameter. -/
theorem Iso.orientedDiam_eq {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.orientedDiam = G'.orientedDiam :=
  congrArg ENat.toNat e.orientedEdiam_eq

end OrientedDiameter
end SimpleGraph

/-! ### Section 3: Subgraph Orientation Extension and Layered Ear Absorption -/

namespace Digraph
section ExtendsSubgraphOrientation
variable {V : Type*}

/-- A digraph `D` on `V` extends a digraph `D_H` on `H.verts` (for a subgraph `H : G.Subgraph`) if
every arc of `D_H` pushes forward to an arc of `D` on `V`. -/
def ExtendsSubgraphOrientation {G : SimpleGraph V} (D : Digraph V) (H : G.Subgraph)
    (D_H : Digraph H.verts) : Prop :=
  ∀ ⦃u v : H.verts⦄, D_H.Adj u v → D.Adj u.val v.val

/-- Definitional unfolding of `Digraph.ExtendsSubgraphOrientation`. -/
lemma extendsSubgraphOrientation_def {G : SimpleGraph V} (D : Digraph V) (H : G.Subgraph)
    (D_H : Digraph H.verts) :
    D.ExtendsSubgraphOrientation H D_H =
      ∀ ⦃u v : H.verts⦄, D_H.Adj u v → D.Adj u.val v.val := by rfl

/-- Characterization of `Digraph.ExtendsSubgraphOrientation`. -/
@[simp, grind =] theorem extendsSubgraphOrientation_iff {G : SimpleGraph V} {D : Digraph V}
    {H : G.Subgraph} {D_H : Digraph H.verts} :
    D.ExtendsSubgraphOrientation H D_H ↔ ∀ ⦃u v : H.verts⦄, D_H.Adj u v → D.Adj u.val v.val := .rfl

/-- When `D` is an orientation of `G` extending an orientation `D_H` of `H.coe`, `D` and `D_H`
agree in both directions on every edge of `H`. -/
theorem ExtendsSubgraphOrientation.adj_iff_of_adj {G : SimpleGraph V} {D : Digraph V}
    {H : G.Subgraph} {D_H : Digraph H.verts} (hext : D.ExtendsSubgraphOrientation H D_H)
    (hD : D.IsOrientationOf G) (hDH : D_H.IsOrientationOf H.coe)
    {u v : H.verts} (huv : H.coe.Adj u v) :
    D.Adj u.val v.val ↔ D_H.Adj u v :=
  ⟨fun h ↦ (hDH.adj_or_adj_of_adj huv).resolve_right fun h' ↦
    hD.isOriented.not_adj_symm h (hext h'), fun h ↦ hext h⟩

/-- Extending a subgraph orientation does not increase extended directed distances between vertices
of the subgraph. -/
theorem ExtendsSubgraphOrientation.edist_le {G : SimpleGraph V} {D : Digraph V}
    {H : G.Subgraph} {D_H : Digraph H.verts} (hext : D.ExtendsSubgraphOrientation H D_H)
    (u v : H.verts) : D.edist u.val v.val ≤ D_H.edist u v :=
  Hom.edist_le ⟨Subtype.val, fun h ↦ hext h⟩ u v

/-- Between vertices of `H`, a strongly connected extending orientation `D` has finite directed
distances bounded above by those in `D_H`. -/
theorem ExtendsSubgraphOrientation.dist_le {G : SimpleGraph V} {D : Digraph V}
    {H : G.Subgraph} {D_H : Digraph H.verts} (hext : D.ExtendsSubgraphOrientation H D_H)
    (hDH_sc : D_H.IsStronglyConnected) (u v : H.verts) :
    D.dist u.val v.val ≤ D_H.dist u v :=
  ENat.toNat_le_toNat (hext.edist_le u v)
    (edist_ne_top_iff_reflTransGen.mpr (hDH_sc u v))

/-- Transitivity of subgraph orientation extension along nested subgraphs `H₁ ≤ H₂`. -/
theorem ExtendsSubgraphOrientation.trans_inclusion {G : SimpleGraph V} {D : Digraph V}
    {H₁ H₂ : G.Subgraph} (hle : H₁ ≤ H₂) {D₁ : Digraph H₁.verts} {D₂ : Digraph H₂.verts}
    (h₁₂ : ∀ ⦃u v : H₁.verts⦄, D₁.Adj u v →
        D₂.Adj ⟨u.val, hle.1 u.property⟩ ⟨v.val, hle.1 v.property⟩)
    (h₂ : D.ExtendsSubgraphOrientation H₂ D₂) :
    D.ExtendsSubgraphOrientation H₁ D₁ :=
  fun _ _ hadj ↦ h₂ (h₁₂ hadj)

end ExtendsSubgraphOrientation
end Digraph

namespace SimpleGraph.Subgraph
section ExtensionAndAbsorption
variable {V : Type*}

/-- Every orientation `D_H` of a subgraph `H` of `G` on an arbitrary vertex type extends to an
orientation `D` of `G`. -/
theorem exists_isOrientationOf_extends {G : SimpleGraph V} (H : G.Subgraph)
    {D_H : Digraph H.verts} (hDH : D_H.IsOrientationOf H.coe) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.ExtendsSubgraphOrientation H D_H := by
  obtain ⟨D₀, hD₀⟩ := G.exists_isOrientationOf
  let D : Digraph V :=
    ⟨fun x y ↦ (∃ (hx : x ∈ H.verts) (hy : y ∈ H.verts), D_H.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (¬ H.Adj x y ∧ D₀.Adj x y)⟩
  refine ⟨D, ?_, fun u v hadj ↦ .inl ⟨u.property, v.property, hadj⟩⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩ <;> ext x y
  · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D]
    rintro (⟨hx, hy, h1⟩ | ⟨hnH, h0⟩) (⟨hy', hx', h2⟩ | ⟨hnH', h0'⟩)
    exacts [hDH.isOriented.not_adj_symm h1 h2, hnH' (by simpa using (hDH.adj_of_adj h1).symm),
      hnH (by simpa using (hDH.adj_of_adj h2).symm), hD₀.isOriented.not_adj_symm h0 h0']
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro ((⟨_, _, h1⟩ | ⟨_, h0⟩) | (⟨_, _, h1⟩ | ⟨_, h0⟩))
      exacts [H.adj_sub (by simpa using hDH.adj_of_adj h1), hD₀.adj_of_adj h0,
        (H.adj_sub (by simpa using hDH.adj_of_adj h1)).symm, (hD₀.adj_of_adj h0).symm]
    · by_cases hH : H.Adj x y
      · have hx : x ∈ H.verts := H.edge_vert hH
        have hy : y ∈ H.verts := H.edge_vert hH.symm
        rcases hDH.adj_or_adj_of_adj (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (by simpa using hH) with h1 | h1
        exacts [.inl (.inl ⟨hx, hy, h1⟩), .inr (.inl ⟨hy, hx, h1⟩)]
      · exact (hD₀.adj_or_adj_of_adj hxy).imp (fun h0 ↦ .inr ⟨hH, h0⟩)
          (fun h0 ↦ .inr ⟨fun hyx ↦ hH hyx.symm, h0⟩)

/-- **Ear-trail preservation of `2`-edge-connectivity**: if `H' : G.Subgraph` is `2`-edge-connected
and `T : G.Walk x v'` is a trail whose endpoints `x` and `v'` both lie in `H'.verts`, then
`(H' ⊔ T.toSubgraph).coe` is `2`-edge-connected. -/
theorem isEdgeConnected_two_sup_toSubgraph_of_isTrail {G : SimpleGraph V} {H' : G.Subgraph}
    (hH' : H'.coe.IsEdgeConnected 2) {x v' : V} (hx : x ∈ H'.verts) (hv' : v' ∈ H'.verts)
    {T : G.Walk x v'} (hT : T.IsTrail) :
    (H' ⊔ T.toSubgraph).coe.IsEdgeConnected 2 := by
  let K := H' ⊔ T.toSubgraph
  rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
  intro f
  let ι : H'.coe →g K.coe := Subgraph.inclusion (le_sup_left : H' ≤ K)
  have hι_inj : Injective ι := fun a b hab ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val hab)
  let s : Set (Sym2 H'.verts) := Sym2.map ι ⁻¹' {f}
  have hs_sub : s.Subsingleton :=
    Set.Subsingleton.preimage Set.subsingleton_singleton (Sym2.map.injective hι_inj)
  have hs_lt : s.encard < 2 :=
    (Set.encard_le_one_iff_subsingleton.mpr hs_sub).trans_lt (by norm_num)
  let ι' : H'.coe.deleteEdges s →g K.coe.deleteEdges {f} :=
    { toFun := ι
      map_rel' := fun {a b} hab ↦ by
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        refine ⟨ι.map_adj hab.1, ?_⟩
        rw [Set.mem_singleton_iff]
        intro hfeq
        change Sym2.map ι s(a, b) = f at hfeq
        exact hab.2 hfeq }
  have hreach_H' : ∀ a b : H'.verts, (K.coe.deleteEdges {f}).Reachable (ι a) (ι b) :=
    fun a b ↦ (hH' a b hs_lt).map ι'
  let xK : K.verts := ι ⟨x, hx⟩
  let v'K : K.verts := ι ⟨v', hv'⟩
  have hv'x : (K.coe.deleteEdges {f}).Reachable v'K xK := hreach_H' ⟨v', hv'⟩ ⟨x, hx⟩
  have hreach_all : ∀ z : K.verts, (K.coe.deleteEdges {f}).Reachable z xK := by
    rintro ⟨z, hz⟩
    rcases hz with hzH | hzT
    · exact hreach_H' ⟨z, hzH⟩ ⟨x, hx⟩
    · rcases hT.reachable_deleteEdges_coe_or_reachable_deleteEdges_coe
          (le_sup_right : T.toSubgraph ≤ K) f (T.mem_verts_toSubgraph.mp hzT) with hzx | hzv'
      exacts [hzx, hzv'.trans hv'x]
  exact fun a b ↦ (hreach_all a).trans (hreach_all b).symm

/-! #### Layered Ear Absorption Infrastructure -/

private noncomputable def distFromSet (D : Digraph V) (S : Set V) (w : V) : ℕ∞ :=
  ⨅ (h : V) (_ : h ∈ S), D.edist h w

private noncomputable def distToSet (D : Digraph V) (S : Set V) (w : V) : ℕ∞ :=
  ⨅ (h : V) (_ : h ∈ S), D.edist w h

private lemma distFromSet_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (S : Set V) (w : V) :
    distFromSet D₂ S w ≤ distFromSet D₁ S w := iInf₂_mono fun h _ ↦ Digraph.edist_anti hle h w

private lemma distToSet_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (S : Set V) (w : V) :
    distToSet D₂ S w ≤ distToSet D₁ S w := iInf₂_mono fun h _ ↦ Digraph.edist_anti hle w h

private lemma distFromSet_eq_zero_of_mem {D : Digraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    distFromSet D S w = 0 := nonpos_iff_eq_zero.mp ((iInf₂_le w hw).trans_eq (D.edist_self w))

private lemma distToSet_eq_zero_of_mem {D : Digraph V} {S : Set V} {w : V} (hw : w ∈ S) :
    distToSet D S w = 0 := nonpos_iff_eq_zero.mp ((iInf₂_le w hw).trans_eq (D.edist_self w))

private lemma one_le_distFromSet_of_notMem {D : Digraph V} {S : Set V} {w : V} (hw : w ∉ S) :
    1 ≤ distFromSet D S w :=
  le_iInf₂ fun _ hh ↦ Order.one_le_iff_pos.mpr (D.edist_pos_of_ne fun heq ↦ hw (heq ▸ hh))

private lemma one_le_distToSet_of_notMem {D : Digraph V} {S : Set V} {w : V} (hw : w ∉ S) :
    1 ≤ distToSet D S w :=
  le_iInf₂ fun _ hh ↦ Order.one_le_iff_pos.mpr (D.edist_pos_of_ne fun heq ↦ hw (heq.symm ▸ hh))

private lemma exists_eq_distFromSet (D : Digraph V) {S : Set V} (hS : S.Nonempty) (w : V) :
    ∃ h ∈ S, D.edist h w = distFromSet D S w :=
  let ⟨⟨h, hh⟩, heq⟩ := have := hS.to_subtype; ENat.exists_eq_iInf fun x : S ↦ D.edist x.val w
  ⟨h, hh, heq.trans (by simp [distFromSet, iInf_subtype])⟩

private lemma exists_eq_distToSet (D : Digraph V) {S : Set V} (hS : S.Nonempty) (w : V) :
    ∃ h ∈ S, D.edist w h = distToSet D S w :=
  let ⟨⟨h, hh⟩, heq⟩ := have := hS.to_subtype; ENat.exists_eq_iInf fun x : S ↦ D.edist w x.val
  ⟨h, hh, heq.trans (by simp [distToSet, iInf_subtype])⟩

private lemma distFromSet_triangle (D : Digraph V) {S : Set V} (hS : S.Nonempty)
    (u w : V) : distFromSet D S w ≤ distFromSet D S u + D.edist u w := by
  obtain ⟨h, hh, heq⟩ := exists_eq_distFromSet D hS u
  exact heq ▸ (iInf₂_le h hh).trans (D.edist_triangle h u w)

private lemma distToSet_triangle (D : Digraph V) {S : Set V} (hS : S.Nonempty)
    (u w : V) : distToSet D S u ≤ D.edist u w + distToSet D S w := by
  obtain ⟨h, hh, heq⟩ := exists_eq_distToSet D hS w
  exact heq ▸ (iInf₂_le h hh).trans (D.edist_triangle u w h)

private def pushSubgraphDigraph {G : SimpleGraph V} (H : G.Subgraph) (D_H : Digraph H.verts) :
    Digraph V := ⟨fun x y ↦ ∃ (hx : x ∈ H.verts) (hy : y ∈ H.verts), D_H.Adj ⟨x, hx⟩ ⟨y, hy⟩⟩

private lemma isOrientationOf_pushSubgraphDigraph {G : SimpleGraph V} (H : G.Subgraph)
    {D_H : Digraph H.verts} (hDH : D_H.IsOrientationOf H.coe) :
    (pushSubgraphDigraph H D_H).IsOrientationOf H.spanningCoe := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩ <;> ext x y
  · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and,
      pushSubgraphDigraph]
    rintro ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact hDH.isOriented.not_adj_symm h1 h2
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      Subgraph.spanningCoe_adj, pushSubgraphDigraph]
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (⟨_, _, h1⟩ | ⟨_, _, h1⟩)
      exacts [by simpa using hDH.adj_of_adj h1, by simpa using (hDH.adj_of_adj h1).symm]
    · have hx : x ∈ H.verts := H.edge_vert hxy
      have hy : y ∈ H.verts := H.edge_vert hxy.symm
      rcases hDH.adj_or_adj_of_adj (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (by simpa using hxy) with h1 | h1
      exacts [.inl ⟨hx, hy, h1⟩, .inr ⟨hy, hx, h1⟩]

private lemma isOrientationOf_induce_of_spanningCoe {G : SimpleGraph V} (H : G.Subgraph)
    {D : Digraph V} (hD : D.IsOrientationOf H.spanningCoe) :
    (D.induce H.verts).IsOrientationOf H.coe := by
  have hcoe : H.spanningCoe.induce H.verts = H.coe := by ext; simp
  exact hcoe ▸ hD.induce H.verts

private lemma edist_induce_eq_of_isOrientationOf_spanningCoe {G : SimpleGraph V} (H : G.Subgraph)
    {D : Digraph V} (hD : D.IsOrientationOf H.spanningCoe) (u v : H.verts) :
    (D.induce H.verts).edist u v = D.edist u.val v.val := by
  refine le_antisymm ?_ (Digraph.Hom.edist_le ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩ u v)
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  suffices ∀ {a b : V} (ha : a ∈ H.verts) (hb : b ∈ H.verts) (q : TauCeti.ArrowWalk D.AdjHom a b),
      ∃ q' : TauCeti.ArrowWalk (D.induce H.verts).AdjHom ⟨a, ha⟩ ⟨b, hb⟩,
        q'.length = q.length by
    obtain ⟨q', hq'⟩ := this u.property v.property p
    exact hq' ▸ Digraph.edist_le_length q'
  intro a b ha hb q
  induction q with
  | nil => exact ⟨TauCeti.ArrowWalk.nil _, rfl⟩
  | @cons x y q' e ih =>
    have hxy : H.Adj x y := hD.adj_of_adj e.down
    obtain ⟨q₀, hq₀⟩ := ih (H.edge_vert hxy)
    exact ⟨q₀.cons ⟨Digraph.induce_adj.mpr e.down⟩, congrArg (· + 1) hq₀⟩

private lemma induce_pushSubgraphDigraph {G : SimpleGraph V} (H : G.Subgraph)
    (D_H : Digraph H.verts) : (pushSubgraphDigraph H D_H).induce H.verts = D_H := by
  ext u v; simp [pushSubgraphDigraph]

private def trailDigraph {G : SimpleGraph V} {u v : V} (W : G.Walk u v) : Digraph V where
  Adj x y := ∃ h : G.Adj x y, (⟨(x, y), h⟩ : G.Dart) ∈ W.darts

private lemma isOrientationOf_trailDigraph {G : SimpleGraph V} {u v : V} {W : G.Walk u v}
    (hW : W.IsTrail) : (trailDigraph W).IsOrientationOf W.toSubgraph.spanningCoe := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩ <;> ext x y
  · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and,
      trailDigraph]
    rintro ⟨hxy, hd₁⟩ ⟨hyx, hd₂⟩
    have hnodup_map : (W.darts.map SimpleGraph.Dart.edge).Nodup := by
      simpa only [SimpleGraph.Walk.edges] using hW.edges_nodup
    have hinj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnodup_map)).mp hnodup_map
    have heq : (⟨(x, y), hxy⟩ : G.Dart) = ⟨(y, x), hyx⟩ :=
      hinj ⟨(x, y), hxy⟩ hd₁ ⟨(y, x), hyx⟩ hd₂ Sym2.eq_swap
    exact hxy.ne (congrArg (fun d : G.Dart ↦ d.fst) heq)
  · simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
      Subgraph.spanningCoe_adj, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges, trailDigraph]
    constructor
    · rintro (⟨hxy, hd⟩ | ⟨hyx, hd⟩) <;> rw [SimpleGraph.Walk.edges, List.mem_map]
      exacts [⟨⟨(x, y), hxy⟩, hd, rfl⟩, ⟨⟨(y, x), hyx⟩, hd, Sym2.eq_swap⟩]
    · intro hmem
      rw [SimpleGraph.Walk.edges, List.mem_map] at hmem
      obtain ⟨⟨⟨a, b⟩, hab⟩, hd, hdedge⟩ := hmem
      rcases Sym2.eq_iff.mp hdedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hab, hd⟩, .inr ⟨hab, hd⟩]

private lemma isOrientationOf_sup_of_disjoint {G₁ G₂ : SimpleGraph V} {D₁ D₂ : Digraph V}
    (hD₁ : D₁.IsOrientationOf G₁) (hD₂ : D₂.IsOrientationOf G₂)
    (hdisj : ∀ x y : V, G₁.Adj x y → ¬ G₂.Adj x y) :
    (D₁ ⊔ D₂).IsOrientationOf (G₁ ⊔ G₂) := by
  obtain ⟨_, hs₁⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD₁
  obtain ⟨_, hs₂⟩ := Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hD₂
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Digraph.inf_adj, Digraph.sup_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false,
      not_and]
    rintro (h1 | h2) (h1' | h2')
    exacts [hD₁.isOriented.not_adj_symm h1 h1',
      hdisj x y (hD₁.adj_of_adj h1) (hD₂.adj_of_adj h2').symm,
      hdisj x y (hD₁.adj_of_adj h1').symm (hD₂.adj_of_adj h2),
      hD₂.isOriented.not_adj_symm h2 h2']
  · rw [Digraph.reverse_sup, SimpleGraph.toDigraph_sup, ← hs₁, ← hs₂]
    ac_rfl

private lemma edist_le_walk_length {G : SimpleGraph V} {D : Digraph V} {u v : V}
    (W : G.Walk u v) (hW : ∀ d ∈ W.darts, D.Adj d.fst d.snd) :
    D.edist u v ≤ W.length := by
  induction W with
  | nil => simp
  | @cons x y z hadj q ih =>
    calc
      D.edist x z ≤ D.edist x y + D.edist y z := D.edist_triangle x y z
      _ ≤ 1 + q.length := add_le_add (Digraph.edist_le_of_adj (hW ⟨(x, y), hadj⟩ (by simp)))
          (ih fun d hd ↦ hW d (by simp [hd]))
      _ = ((SimpleGraph.Walk.cons hadj q).length : ℕ∞) := by simp [Nat.add_comm]

private lemma exists_prefix_first_mem {G : SimpleGraph V} {S : Set V} {u y : V}
    (P : G.Walk u y) (hP : P.IsPath) (hu : u ∉ S) (hy : y ∈ S) :
    ∃ (v' : V) (_ : v' ∈ S) (P₁ : G.Walk u v') (P₂ : G.Walk v' y),
      P₁.append P₂ = P ∧ P₁.IsPath ∧ (∀ w ∈ P₁.support, w ∈ S → w = v') := by
  induction P with
  | nil => exact (hu hy).elim
  | @cons a b _ hadj P' ih =>
    have hnodup : (a :: P'.support).Nodup := by simpa using hP.support_nodup
    obtain ⟨ha_not, hP'_nodup⟩ := List.nodup_cons.mp hnodup
    by_cases hb : b ∈ S
    · refine ⟨b, hb, .cons hadj .nil, P', rfl, .mk' (by simp [hadj.ne]), fun w hw hwS ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      exacts [(hu hwS).elim, rfl]
    · obtain ⟨v', hv', P₁, P₂, happ, hP₁_path, honly⟩ := ih (.mk' hP'_nodup) hb hy
      have ha_not_P₁ : a ∉ P₁.support := fun hm ↦
        ha_not (by rw [← happ, SimpleGraph.Walk.support_append]; exact List.mem_append_left _ hm)
      refine ⟨v', hv', .cons hadj P₁, P₂, by simp [happ],
        .mk' (List.nodup_cons.mpr ⟨ha_not_P₁, hP₁_path.support_nodup⟩), fun w hw hwS ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      exact hw.elim (fun hwa ↦ (hu (hwa ▸ hwS)).elim) fun hw' ↦ honly w hw' hwS

private lemma length_toDeleteEdges_eq {G : SimpleGraph V} {s : Set (Sym2 V)} {u v : V}
    (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∉ s) :
    (p.toDeleteEdges s hp).length = p.length := by simp

/-- **Bridge-deleted geodesic cut bound**: if `Q = Q₁.append Q₂` (`Q₁ : v ↝ w`, `Q₂ : w ↝ y`) is a
walk in `G' = G.deleteEdges {s(v, x)}` from `v ∉ H.verts` to `y ∈ H.verts` (`x ∈ H.verts`)
minimizing length among all walks in `G'` from `v` to `H.verts`, then
`min (1 + Q₁.length) Q₂.length ≤ G.edistToSet w H.verts`. -/
theorem min_one_add_length_le_edistToSet {G : SimpleGraph V} {H : G.Subgraph}
    {v x w y : V} (hv : v ∉ H.verts) (hx : x ∈ H.verts) (hy : y ∈ H.verts)
    (Q₁ : (G.deleteEdges {s(v, x)}).Walk v w)
    (Q₂ : (G.deleteEdges {s(v, x)}).Walk w y)
    (hmin : ∀ u ∈ H.verts,
      (((Q₁.append Q₂).length : ℕ) : ℕ∞) ≤ (G.deleteEdges {s(v, x)}).edist v u) :
    min ((1 + Q₁.length : ℕ) : ℕ∞) (Q₂.length : ℕ∞) ≤ G.edistToSet w H.verts := by
  classical
  rw [SimpleGraph.le_edistToSet_iff]
  intro h₁ hh₁
  by_contra! hlt
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨R₀, hR₀_len⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk_eq.symm
  let R := R₀.bypass
  have hR_path : R.IsPath := R₀.bypass_isPath
  have hR_len : R.length ≤ k := R₀.length_bypass_le_length.trans_eq hR₀_len
  rw [← hk_eq, lt_min_iff, Nat.cast_lt, Nat.cast_lt] at hlt
  have hk1 : R.length ≤ Q₁.length := by omega
  have hk2 : R.length < Q₂.length := by omega
  have hvx_ne : v ≠ x := fun heq ↦ hv (heq ▸ hx)
  have hno_short : ∀ {u : V} (hu : u ∈ H.verts) (W : (G.deleteEdges {s(v, x)}).Walk v u),
      W.length < (Q₁.append Q₂).length → False := fun hu W hW ↦
    (Nat.cast_lt.mpr hW).not_ge ((hmin _ hu).trans W.edist_le)
  by_cases hedge : s(v, x) ∉ R.edges
  · have hp : ∀ e ∈ R.edges, e ∉ ({s(v, x)} : Set (Sym2 V)) :=
      fun e he hes ↦ hedge (Set.mem_singleton_iff.mp hes ▸ he)
    refine hno_short hh₁ (Q₁.append (R.toDeleteEdges {s(v, x)} hp)) ?_
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      length_toDeleteEdges_eq R hp]
    omega
  · rw [not_not] at hedge
    have hvR : v ∈ R.support := R.fst_mem_support_of_mem_edges hedge
    by_cases hw_vx : w ∈ ({v, x} : Set V)
    · rcases hw_vx with rfl | rfl
      · rcases Nat.eq_zero_or_pos Q₁.length with hQ₁0 | hQ₁_pos
        · have hRnil : R.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp (by omega)
          exact absurd hedge (by simp [SimpleGraph.Walk.edges_eq_nil.mpr hRnil])
        · exact hno_short hy Q₂ (by simp [SimpleGraph.Walk.length_append]; omega)
      · exact hno_short hx Q₁ (by simp [SimpleGraph.Walk.length_append]; omega)
    · let Rv : G.Walk w v := R.takeUntil v hvR
      have hRv_path : Rv.IsPath := hR_path.takeUntil hvR
      obtain ⟨u', hu', S₁, S₂, hS_app, _, honly⟩ :=
        exists_prefix_first_mem Rv hRv_path hw_vx (by simp)
      have hS₁_no_vx : s(v, x) ∉ S₁.edges := fun hmem ↦
        hvx_ne ((honly v (S₁.fst_mem_support_of_mem_edges hmem) (by simp)).trans
          (honly x (S₁.snd_mem_support_of_mem_edges hmem) (by simp)).symm)
      have hRv_len : Rv.length + (R.dropUntil v hvR).length = R.length := by
        rw [← SimpleGraph.Walk.length_append, R.take_spec hvR]
      have hS_len : S₁.length + S₂.length = Rv.length := by
        rw [← SimpleGraph.Walk.length_append, hS_app]
      rcases hu' with hv_eq | hx_eq
      · subst u'
        have hS₁_supp : S₁.support = Rv.support := by
          have hnodup := hRv_path.support_nodup
          rw [← hS_app, SimpleGraph.Walk.support_append] at hnodup
          cases S₂ with
          | nil => simp [← hS_app]
          | cons _ _ =>
            exact absurd rfl ((List.nodup_append.mp hnodup).2.2 v S₁.end_mem_support v (by simp))
        have hx_not_Rv : x ∉ Rv.support :=
          fun hxRv ↦ hvx_ne (honly x (hS₁_supp.symm ▸ hxRv) (by simp)).symm
        have hdrop_pos : 1 ≤ (R.dropUntil v hvR).length := by
          have hx_app : x ∈ (Rv.append (R.dropUntil v hvR)).support := by
            rw [R.take_spec hvR]; exact R.snd_mem_support_of_mem_edges hedge
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hx_app
          have hx_drop := List.mem_of_mem_tail (hx_app.resolve_left hx_not_Rv)
          cases hd : R.dropUntil v hvR with
          | nil => exact (hvx_ne.symm (by simpa [hd] using hx_drop)).elim
          | cons _ _ => simp
        have hp : ∀ e ∈ S₁.reverse.edges, e ∉ ({s(v, x)} : Set (Sym2 V)) := fun e he hes ↦ by
          rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
          exact hS₁_no_vx (Set.mem_singleton_iff.mp hes ▸ he)
        refine hno_short hy ((S₁.reverse.toDeleteEdges {s(v, x)} hp).append Q₂) ?_
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
          length_toDeleteEdges_eq S₁.reverse hp, SimpleGraph.Walk.length_reverse]; omega
      · subst u'
        have hp : ∀ e ∈ S₁.edges, e ∉ ({s(v, x)} : Set (Sym2 V)) :=
          fun e he hes ↦ hS₁_no_vx (Set.mem_singleton_iff.mp hes ▸ he)
        refine hno_short hx (Q₁.append (S₁.toDeleteEdges {s(v, x)} hp)) ?_
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
          length_toDeleteEdges_eq S₁ hp]; omega

/-- **Bridge-deleted shortest-walk bound**: if every vertex of `G` lies within distance `r` of
`H.verts`, `v ∉ H.verts`, `x, y ∈ H.verts`, and `Q` is a walk in `G.deleteEdges {s(v, x)}` from
`v` to `y` minimizing length among all walks in `G.deleteEdges {s(v, x)}` from `v` to `H.verts`,
then `Q.length ≤ 2 * r`. -/
theorem bridge_deleted_shortest_length_le_two_mul {G : SimpleGraph V} {H : G.Subgraph}
    {r : ℕ} (hs : ∀ z : V, G.edistToSet z H.verts ≤ r)
    {v x y : V} (hv : v ∉ H.verts) (hx : x ∈ H.verts) (hy : y ∈ H.verts)
    (Q : (G.deleteEdges {s(v, x)}).Walk v y)
    (hmin : ∀ u ∈ H.verts, (Q.length : ℕ∞) ≤ (G.deleteEdges {s(v, x)}).edist v u) :
    Q.length ≤ 2 * r := by
  by_contra! hgt
  have hr_le : r ≤ Q.length := by omega
  let Q₁ := Q.take r
  let Q₂ := Q.drop r
  have happ : Q₁.append Q₂ = Q := Q.append_take_drop_eq r
  have hlen₁ : Q₁.length = r := by simp [Q₁, Nat.min_eq_left hr_le]
  have hlen₂ : r + 1 ≤ Q₂.length := by simp only [Q₂, SimpleGraph.Walk.drop_length]; omega
  have hcut := min_one_add_length_le_edistToSet hv hx hy Q₁ Q₂ (by rwa [happ])
  have hr1 : ((r + 1 : ℕ) : ℕ∞) ≤ min ((1 + Q₁.length : ℕ) : ℕ∞) (Q₂.length : ℕ∞) := by
    rw [le_min_iff, Nat.cast_le, Nat.cast_le]; omega
  exact (Nat.lt_succ_self r).not_ge
    (Nat.cast_le.mp ((hr1.trans hcut).trans (hs (Q.getVert r))))

private structure LayerState (G : SimpleGraph V) (H : G.Subgraph) (D₀ : Digraph V) (r : ℕ)
    (H' : G.Subgraph) (D' : Digraph V) : Prop where
  le_subgraph : H ≤ H'
  edgeConn : H'.coe.IsEdgeConnected 2
  orient : D'.IsOrientationOf H'.spanningCoe
  le_digraph : D₀ ≤ D'
  bounds : ∀ w ∈ H'.verts,
    min (distFromSet D' H.verts w) (distToSet D' H.verts w) ≤ G.edistToSet w H.verts ∧
      distFromSet D' H.verts w + distToSet D' H.verts w ≤ ((2 * r + 1 : ℕ) : ℕ∞)

private lemma exists_trailDigraph_sup_orientation {G G₀ : SimpleGraph V} {D' : Digraph V}
    (hD' : D'.IsOrientationOf G₀) {x v' : V} {T : G.Walk x v'} (hT : T.IsTrail)
    (hdisj : ∀ a b : V, G₀.Adj a b → ¬ T.toSubgraph.spanningCoe.Adj a b)
    {S : Set V} (hS : S.Nonempty) (hx : x ∈ S) {k : ℕ}
    (hmin : min (distFromSet D' S v') (distToSet D' S v') ≤ (k : ℕ∞)) :
    ∃ D'' : Digraph V, D''.IsOrientationOf (G₀ ⊔ T.toSubgraph.spanningCoe) ∧ D' ≤ D'' ∧
      ∀ (w : V) (T₁ : G.Walk x w) (P₂ : G.Walk w v'), T = T₁.append P₂ →
        (distFromSet D'' S w ≤ (T₁.length : ℕ∞) ∧
          distToSet D'' S w ≤ ((P₂.length + k : ℕ) : ℕ∞)) ∨
        (distFromSet D'' S w ≤ ((k + P₂.length : ℕ) : ℕ∞) ∧
          distToSet D'' S w ≤ (T₁.length : ℕ∞)) := by
  by_cases hdir : distToSet D' S v' ≤ distFromSet D' S v'
  · have hb : distToSet D' S v' ≤ (k : ℕ∞) := by simpa [min_eq_right hdir] using hmin
    refine ⟨D' ⊔ trailDigraph T,
      isOrientationOf_sup_of_disjoint hD' (isOrientationOf_trailDigraph hT) hdisj,
      le_sup_left, fun w T₁ P₂ hsplit ↦ .inl ⟨?_, ?_⟩⟩
    · exact (iInf₂_le x hx).trans (edist_le_walk_length T₁ fun d hd ↦
        Or.inr ⟨d.adj, (SimpleGraph.Walk.isSubwalk_of_append_left hsplit).darts_subset hd⟩)
    · have hwv' : (D' ⊔ trailDigraph T).edist w v' ≤ P₂.length :=
        edist_le_walk_length P₂ fun d hd ↦
          Or.inr ⟨d.adj, (SimpleGraph.Walk.isSubwalk_of_append_right hsplit).darts_subset hd⟩
      exact (distToSet_triangle _ hS w v').trans
        (((add_le_add hwv' (distToSet_anti le_sup_left S v')).trans
          (add_le_add le_rfl hb)).trans_eq (Nat.cast_add _ _).symm)
  · have ha : distFromSet D' S v' ≤ (k : ℕ∞) := by
      simpa [min_eq_left (le_of_not_ge hdir)] using hmin
    have hrev_sub : T.reverse.toSubgraph = T.toSubgraph := SimpleGraph.Walk.toSubgraph_reverse T
    refine ⟨D' ⊔ trailDigraph T.reverse, ?_, le_sup_left, fun w T₁ P₂ hsplit ↦ .inr ⟨?_, ?_⟩⟩
    · rw [← hrev_sub]
      exact isOrientationOf_sup_of_disjoint hD' (isOrientationOf_trailDigraph hT.reverse)
        (by rwa [hrev_sub])
    · have hrev : T.reverse = P₂.reverse.append T₁.reverse := by
        rw [hsplit, SimpleGraph.Walk.reverse_append]
      have hv'w : (D' ⊔ trailDigraph T.reverse).edist v' w ≤ P₂.length := by
        simpa using edist_le_walk_length P₂.reverse fun d hd ↦
          Or.inr ⟨d.adj, (SimpleGraph.Walk.isSubwalk_of_append_left hrev).darts_subset hd⟩
      exact (distFromSet_triangle _ hS v' w).trans
        (((add_le_add (distFromSet_anti le_sup_left S v') hv'w).trans
          (add_le_add ha le_rfl)).trans_eq (Nat.cast_add _ _).symm)
    · have hrev : T.reverse = P₂.reverse.append T₁.reverse := by
        rw [hsplit, SimpleGraph.Walk.reverse_append]
      have hwx : (D' ⊔ trailDigraph T.reverse).edist w x ≤ T₁.length := by
        simpa using edist_le_walk_length T₁.reverse fun d hd ↦
          Or.inr ⟨d.adj, (SimpleGraph.Walk.isSubwalk_of_append_right hrev).darts_subset hd⟩
      exact (iInf₂_le x hx).trans hwx

private lemma exists_mem_edist_le_of_edistToSet_le {G : SimpleGraph V} {S : Set V} {z : V}
    {r : ℕ} (hz : G.edistToSet z S ≤ r) : ∃ h ∈ S, G.edist z h ≤ r := by
  have hS : S.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    simp [SimpleGraph.edistToSet_def] at hz
  have : Nonempty S := hS.to_subtype
  obtain ⟨⟨h, hh⟩, heq⟩ := ENat.exists_eq_iInf (fun u : S ↦ G.edist z u.val)
  have h1 : G.edistToSet z S = ⨅ u : S, G.edist z u.val := by
    simp [SimpleGraph.edistToSet_def, iInf_subtype]
  exact ⟨h, hh, (heq.trans h1.symm).trans_le hz⟩

private lemma exists_layer_step {G : SimpleGraph V} (hG : G.IsEdgeConnected 2)
    {H : G.Subgraph} (hH_ne : H.verts.Nonempty) {D₀ : Digraph V} {r : ℕ}
    (hs : ∀ z : V, G.edistToSet z H.verts ≤ r)
    {H' : G.Subgraph} {D' : Digraph V} (hst : LayerState G H D₀ r H' D')
    {v : V} (hv_edist : G.edistToSet v H.verts ≤ 1) (hv_not : v ∉ H'.verts) :
    ∃ (H'' : G.Subgraph) (D'' : Digraph V),
      H'.verts ⊆ H''.verts ∧ v ∈ H''.verts ∧ LayerState G H D₀ r H'' D'' := by
  classical
  have hv_not_H : v ∉ H.verts := fun hvH ↦ hv_not (hst.le_subgraph.1 hvH)
  obtain ⟨x, hx, hvx_le1⟩ := exists_mem_edist_le_of_edistToSet_le hv_edist
  have hvx : G.Adj v x := SimpleGraph.edist_eq_one_iff_adj.mp (le_antisymm hvx_le1
    (Order.one_le_iff_pos.mpr (G.edist_pos_of_ne fun heq ↦ hv_not_H (heq ▸ hx))))
  let G' := G.deleteEdges {s(v, x)}
  have hG'_pre : G'.Preconnected :=
    (SimpleGraph.isEdgeConnected_two_iff_forall_preconnected.mp hG) s(v, x)
  have : Nonempty H.verts := hH_ne.to_subtype
  obtain ⟨⟨y, hy⟩, hy_eq⟩ := ENat.exists_eq_iInf (fun u : H.verts ↦ G'.edist v u.val)
  obtain ⟨Q_raw, hQ_raw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG'_pre v y))
  let Q := Q_raw.bypass
  have hQ_path : Q.IsPath := Q_raw.bypass_isPath
  have hQ_min : ∀ u ∈ H.verts, (Q.length : ℕ∞) ≤ G'.edist v u := fun u hu ↦
    ((Nat.cast_le.mpr Q_raw.length_bypass_le_length).trans_eq (hQ_raw.trans hy_eq)).trans
      (iInf_le (fun z : H.verts ↦ G'.edist v z.val) ⟨u, hu⟩)
  have hQ_len_le : Q.length ≤ 2 * r :=
    bridge_deleted_shortest_length_le_two_mul hs hv_not_H hx hy Q hQ_min
  obtain ⟨v', hv', P', Q_rem, hPQ_eq, hP'_path, hP'_only⟩ :=
    exists_prefix_first_mem Q hQ_path hv_not (hst.le_subgraph.1 hy)
  let P : G.Walk v v' := P'.mapLe (G.deleteEdges_le {s(v, x)})
  have hP_supp : P.support = P'.support :=
    SimpleGraph.Walk.support_mapLe_eq_support (G.deleteEdges_le {s(v, x)}) P'
  have hP_edges : P.edges = P'.edges :=
    SimpleGraph.Walk.edges_mapLe_eq_edges (G.deleteEdges_le {s(v, x)}) P'
  have hvx_not_P : s(x, v) ∉ P.edges := by
    rw [Sym2.eq_swap, hP_edges]
    exact fun hm ↦ (SimpleGraph.deleteEdges_adj.mp (P'.adj_of_mem_edges hm)).2 rfl
  have hP_trail : P.IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, hP_edges]; exact hP'_path.isTrail.edges_nodup
  let T : G.Walk x v' := .cons hvx.symm P
  have hT_trail : T.IsTrail := (SimpleGraph.Walk.isTrail_cons hvx.symm P).mpr ⟨hP_trail, hvx_not_P⟩
  have hx_H' : x ∈ H'.verts := hst.le_subgraph.1 hx
  have hdisj_HT : ∀ a b : V, H'.spanningCoe.Adj a b → ¬ T.toSubgraph.spanningCoe.Adj a b := by
    intro a b hH'ab hTab
    rw [Subgraph.spanningCoe_adj] at hH'ab hTab
    have haH' : a ∈ H'.verts := H'.edge_vert hH'ab
    have hbH' : b ∈ H'.verts := H'.edge_vert hH'ab.symm
    rw [SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges] at hTab
    simp only [T, SimpleGraph.Walk.edges_cons, List.mem_cons] at hTab
    rcases hTab with heq | hmemP
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hv_not hbH', hv_not haH']
    · have ha_eq := hP'_only a (hP_supp ▸ P.fst_mem_support_of_mem_edges hmemP) haH'
      have hb_eq := hP'_only b (hP_supp ▸ P.snd_mem_support_of_mem_edges hmemP) hbH'
      exact (H'.adj_sub hH'ab).ne (ha_eq.trans hb_eq.symm)
  let H'' : G.Subgraph := H' ⊔ T.toSubgraph
  have hH''_ec : H''.coe.IsEdgeConnected 2 :=
    isEdgeConnected_two_sup_toSubgraph_of_isTrail hst.edgeConn hx_H' hv' hT_trail
  have hv_mem_H'' : v ∈ H''.verts := Or.inr (T.mem_verts_toSubgraph.mpr (by simp [T]))
  have hv'_min_le : min (distFromSet D' H.verts v') (distToSet D' H.verts v') ≤
      (Q_rem.length : ℕ∞) := by
    have hmap := (Q_rem.mapLe (G.deleteEdges_le {s(v, x)})).edist_le
    rw [SimpleGraph.Walk.length_mapLe] at hmap
    exact (hst.bounds v' hv').1.trans ((SimpleGraph.edistToSet_le_of_mem hy).trans hmap)
  obtain ⟨D'', hD''_or, hD'_le, hT_bounds⟩ :=
    exists_trailDigraph_sup_orientation hst.orient hT_trail hdisj_HT hH_ne hx hv'_min_le
  have hD''_H'' : D''.IsOrientationOf H''.spanningCoe := by rwa [Subgraph.sup_spanningCoe]
  refine ⟨H'', D'', Set.subset_union_left, hv_mem_H'',
    hst.le_subgraph.trans le_sup_left, hH''_ec, hD''_H'', hst.le_digraph.trans hD'_le, ?_⟩
  intro w hw
  by_cases hwH' : w ∈ H'.verts
  · exact ⟨(min_le_min (distFromSet_anti hD'_le H.verts w)
      (distToSet_anti hD'_le H.verts w)).trans (hst.bounds w hwH').1,
      (add_le_add (distFromSet_anti hD'_le H.verts w)
      (distToSet_anti hD'_le H.verts w)).trans (hst.bounds w hwH').2⟩
  · have hwT : w ∈ T.support := T.mem_verts_toSubgraph.mp (hw.resolve_left hwH')
    simp only [T, SimpleGraph.Walk.support_cons, List.mem_cons] at hwT
    have hwP' : w ∈ P'.support := hP_supp ▸ hwT.resolve_left fun hwx ↦ hwH' (hwx ▸ hx_H')
    have hP'_split : (P'.takeUntil w hwP').append (P'.dropUntil w hwP') = P' := P'.take_spec hwP'
    have hQ_decomp : (P'.takeUntil w hwP').append ((P'.dropUntil w hwP').append Q_rem) = Q := by
      rw [SimpleGraph.Walk.append_assoc, hP'_split, hPQ_eq]
    have hcut := min_one_add_length_le_edistToSet hv_not_H hx hy
      (P'.takeUntil w hwP') ((P'.dropUntil w hwP').append Q_rem) (by rwa [hQ_decomp])
    rw [SimpleGraph.Walk.length_append] at hcut
    have hlen_sum :
        (P'.takeUntil w hwP').length + (P'.dropUntil w hwP').length + Q_rem.length ≤ 2 * r := by
      have h1 := congrArg SimpleGraph.Walk.length hP'_split
      have h2 := congrArg SimpleGraph.Walk.length hPQ_eq
      simp only [SimpleGraph.Walk.length_append] at h1 h2; omega
    let T₁ := SimpleGraph.Walk.cons hvx.symm
      ((P'.takeUntil w hwP').mapLe (G.deleteEdges_le {s(v, x)}))
    let P₂ := (P'.dropUntil w hwP').mapLe (G.deleteEdges_le {s(v, x)})
    have hT_split : T = T₁.append P₂ := by
      dsimp only [T, P, T₁, P₂]
      rw [SimpleGraph.Walk.cons_append, ← SimpleGraph.Walk.mapLe_append, hP'_split]
    have hT₁_len : T₁.length = 1 + (P'.takeUntil w hwP').length := by simp [T₁, Nat.add_comm]
    have hP₂_len : P₂.length = (P'.dropUntil w hwP').length := by simp [P₂]
    rcases hT_bounds w T₁ P₂ hT_split with ⟨ha_w, hb_w⟩ | ⟨ha_w, hb_w⟩
    · rw [hT₁_len] at ha_w; rw [hP₂_len] at hb_w
      refine ⟨(min_le_min ha_w hb_w).trans hcut, (add_le_add ha_w hb_w).trans ?_⟩
      norm_cast; omega
    · rw [hP₂_len] at ha_w; rw [hT₁_len] at hb_w
      refine ⟨(min_le_min ha_w hb_w).trans ?_, (add_le_add ha_w hb_w).trans (by norm_cast; omega)⟩
      rw [min_comm, Nat.add_comm Q_rem.length]; exact hcut

private lemma enat_le_of_one_le_of_add_le_succ {a b : ℕ∞} {m : ℕ} (hb : 1 ≤ b)
    (hsum : a + b ≤ ((m + 1 : ℕ) : ℕ∞)) : a ≤ (m : ℕ∞) := by
  obtain ⟨ka, hka⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (m + 1)) (le_self_add.trans hsum))
  obtain ⟨kb, hkb⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top (m + 1)) (le_add_self.trans hsum))
  rw [← hka] at hsum ⊢; rw [← hkb] at hsum hb
  norm_cast at hb hsum ⊢; omega

/-- **Single-layer ear absorption**: absorbs all vertices within distance `1` of `H` into a
`2`-edge-connected subgraph `H₁ ≥ H` reducing the covering radius from `r` to `r - 1` with
additive diameter slack `4 * r`, extending `D_H` to a strongly connected orientation `D₁` of
`H₁.coe`. -/
theorem exists_layer_extension [Finite V] {G : SimpleGraph V} (hG : G.IsEdgeConnected 2)
    {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2) {r : ℕ}
    (hs : ∀ z : V, G.edistToSet z H.verts ≤ r) {D_H : Digraph H.verts}
    (hDH_or : D_H.IsOrientationOf H.coe) (hDH_sc : D_H.IsStronglyConnected) :
    ∃ (H₁ : G.Subgraph) (hle : H ≤ H₁) (D₁ : Digraph H₁.verts),
      (∀ u : V, G.edistToSet u H.verts ≤ 1 → u ∈ H₁.verts) ∧
      H₁.coe.IsEdgeConnected 2 ∧
      (∀ z : V, G.edistToSet z H₁.verts ≤ r - 1) ∧
      D₁.IsOrientationOf H₁.coe ∧ D₁.IsStronglyConnected ∧
      (∀ ⦃u v : H.verts⦄, D_H.Adj u v →
          D₁.Adj ⟨u.val, hle.1 u.property⟩ ⟨v.val, hle.1 v.property⟩) ∧
      D₁.diam ≤ D_H.diam + 4 * r := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨z₀⟩⟩
  · exact ⟨H, le_rfl, D_H, fun u ↦ hE.elim u, hH, fun z ↦ hE.elim z, hDH_or, hDH_sc,
      fun _ _ h ↦ h, Nat.le_add_right _ _⟩
  · have hH_ne : H.verts.Nonempty :=
      let ⟨h, hh, _⟩ := exists_mem_edist_le_of_edistToSet_le (hs z₀); ⟨h, hh⟩
    let D₀ : Digraph V := pushSubgraphDigraph H D_H
    have hD₀_or : D₀.IsOrientationOf H.spanningCoe := isOrientationOf_pushSubgraphDigraph H hDH_or
    have hst₀ : LayerState G H D₀ r H D₀ := ⟨le_rfl, hH, hD₀_or, le_rfl, fun w hw ↦ by
      simp [distFromSet_eq_zero_of_mem hw, distToSet_eq_zero_of_mem hw]⟩
    have hloop : ∀ (m : ℕ) (H' : G.Subgraph) (D' : Digraph V),
        LayerState G H D₀ r H' D' → H'.vertsᶜ.ncard ≤ m →
        ∃ (H₁ : G.Subgraph) (D₁' : Digraph V), LayerState G H D₀ r H₁ D₁' ∧
          (∀ u : V, G.edistToSet u H.verts ≤ 1 → u ∈ H₁.verts) := by
      intro m
      induction m with
      | zero =>
        intro H' D' hst hm
        have hemp : H'.vertsᶜ = ∅ :=
          (Set.ncard_eq_zero (s := H'.vertsᶜ) (Set.toFinite _)).mp (Nat.le_zero.mp hm)
        exact ⟨H', D', hst, fun u _ ↦ by by_contra hu; exact Set.ext_iff.mp hemp u |>.mp hu⟩
      | succ m ih =>
        intro H' D' hst hm
        by_cases hex : ∃ v : V, G.edistToSet v H.verts ≤ 1 ∧ v ∉ H'.verts
        · obtain ⟨v, hv_ed, hv_not⟩ := hex
          obtain ⟨H'', D'', hsub, hv_in, hst''⟩ := exists_layer_step hG hH_ne hs hst hv_ed hv_not
          have hlt : H''.vertsᶜ.ncard < H'.vertsᶜ.ncard := Set.ncard_lt_ncard
            ⟨Set.compl_subset_compl.mpr hsub, fun h ↦ (h hv_not) hv_in⟩ (Set.toFinite _)
          exact ih H'' D'' hst'' (by omega)
        · push Not at hex; exact ⟨H', D', hst, hex⟩
    obtain ⟨H₁, D_end, hst₁, hlayer⟩ := hloop H.vertsᶜ.ncard H D₀ hst₀ le_rfl
    let D₁ : Digraph H₁.verts := D_end.induce H₁.verts
    have hD₁_or : D₁.IsOrientationOf H₁.coe :=
      isOrientationOf_induce_of_spanningCoe H₁ hst₁.orient
    have hrad : ∀ z : V, G.edistToSet z H₁.verts ≤ r - 1 := by
      intro z
      obtain ⟨h₀, hh₀, hzh₀⟩ := exists_mem_edist_le_of_edistToSet_le (hs z)
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hzh₀)
      have hkr : k ≤ r := Nat.cast_le.mp (hk.trans_le hzh₀)
      obtain ⟨W, hW_len⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hzh : z = h₀ := SimpleGraph.edist_eq_zero_iff.mp hk.symm
        exact (SimpleGraph.edistToSet_le_of_mem (hzh ▸ hst₁.le_subgraph.1 hh₀)).trans (by simp)
      · have hnp : ¬ W.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (hW_len ▸ hk_pos)
        have hpen_ed : G.edistToSet W.penultimate H.verts ≤ 1 :=
          (SimpleGraph.edistToSet_le_of_mem hh₀).trans
            (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr (W.adj_penultimate hnp)))
        have hdl_len : W.dropLast.length ≤ r - 1 := by
          rw [SimpleGraph.Walk.length_dropLast, hW_len]; omega
        exact (SimpleGraph.edistToSet_le_of_mem (hlayer W.penultimate hpen_ed)).trans
          (W.dropLast.edist_le.trans (Nat.cast_le.mpr hdl_len))
    have ha_le : ∀ z ∈ H₁.verts, distFromSet D_end H.verts z ≤ ((2 * r : ℕ) : ℕ∞) := by
      classical
      intro z hz
      by_cases hzH : z ∈ H.verts
      · simp [distFromSet_eq_zero_of_mem hzH]
      · exact enat_le_of_one_le_of_add_le_succ (one_le_distToSet_of_notMem hzH)
          (hst₁.bounds z hz).2
    have hb_le : ∀ z ∈ H₁.verts, distToSet D_end H.verts z ≤ ((2 * r : ℕ) : ℕ∞) := by
      classical
      intro z hz
      by_cases hzH : z ∈ H.verts
      · simp [distToSet_eq_zero_of_mem hzH]
      · exact enat_le_of_one_le_of_add_le_succ (one_le_distFromSet_of_notMem hzH)
          (add_comm (distToSet D_end H.verts z) _ ▸ (hst₁.bounds z hz).2)
    have hediam_le : D₁.ediam ≤ ((D_H.diam + 4 * r : ℕ) : ℕ∞) := by
      rw [Digraph.ediam_le_iff]
      intro u w
      rw [edist_induce_eq_of_isOrientationOf_spanningCoe H₁ hst₁.orient u w]
      obtain ⟨h₁, hh₁, heq₁⟩ := exists_eq_distToSet D_end hH_ne u.val
      obtain ⟨h₂, hh₂, heq₂⟩ := exists_eq_distFromSet D_end hH_ne w.val
      have hmid : D_end.edist h₁ h₂ ≤ (D_H.diam : ℕ∞) := by
        have h0 : D₀.edist h₁ h₂ = D_H.edist ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ := by
          rw [← edist_induce_eq_of_isOrientationOf_spanningCoe H hD₀_or ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩,
            induce_pushSubgraphDigraph]
        exact ((Digraph.edist_anti hst₁.le_digraph h₁ h₂).trans_eq h0).trans
          (D_H.edist_le_ediam.trans_eq hDH_sc.natCast_diam_eq_ediam.symm)
      have htri : D_end.edist u.val w.val ≤
          distToSet D_end H.verts u.val + (D_end.edist h₁ h₂ +
              distFromSet D_end H.verts w.val) := by
        rw [← heq₁, ← heq₂]
        exact (D_end.edist_triangle u.val h₁ w.val).trans
          (add_le_add le_rfl (D_end.edist_triangle h₁ h₂ w.val))
      exact (htri.trans (add_le_add (hb_le u.val u.property) (add_le_add hmid
          (ha_le w.val w.property)))).trans_eq
        (by norm_cast; omega)
    have hD₁_sc : D₁.IsStronglyConnected := Digraph.isStronglyConnected_iff_ediam_ne_top.mpr
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hediam_le)
    have hD₁_diam : D₁.diam ≤ D_H.diam + 4 * r := by
      rw [← Nat.cast_le (α := ℕ∞), hD₁_sc.natCast_diam_eq_ediam]; exact hediam_le
    refine ⟨H₁, hst₁.le_subgraph, D₁, hlayer, hst₁.edgeConn, hrad, hD₁_or, hD₁_sc,
      fun _ _ hadj ↦ Digraph.induce_adj.mpr (hst₁.le_digraph ⟨_, _, hadj⟩), hD₁_diam⟩

/-! #### Public Subgraph Extension Theorems and Corollaries -/

/-- **Bounded-diameter subgraph orientation extension**: if `G` is a finite `2`-edge-connected
simple graph, `H` is a `2`-edge-connected subgraph such that every vertex of `G` lies at distance
at most `s` from `H.verts`, and `D_H` is a strongly connected orientation of `H.coe`, then `D_H`
extends to a strongly connected orientation `D` of `G` with
`D.diam ≤ D_H.diam + 4 * Nat.choose (s + 1) 2`. -/
theorem exists_isOrientationOf_extends_diam_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2) {s : ℕ}
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ s) {D_H : Digraph H.verts}
    (hDH_or : D_H.IsOrientationOf H.coe) (hDH_sc : D_H.IsStronglyConnected) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.ExtendsSubgraphOrientation H D_H ∧ D.diam ≤ D_H.diam + 4 * Nat.choose (s + 1) 2 := by
  induction s generalizing H D_H with
  | zero =>
    have huniv : ∀ v : V, v ∈ H.verts := fun v ↦
      let ⟨h₀, hh₀, hv0⟩ := exists_mem_edist_le_of_edistToSet_le (hs v)
      (SimpleGraph.edist_eq_zero_iff (G := G)).mp (nonpos_iff_eq_zero.mp (by simpa using hv0)) ▸ hh₀
    obtain ⟨D, hD_or, hext⟩ := H.exists_isOrientationOf_extends hDH_or
    have hediam : D.ediam ≤ (D_H.diam : ℕ∞) := by
      rw [Digraph.ediam_le_iff]
      intro u v
      exact (hext.edist_le ⟨u, huniv u⟩ ⟨v, huniv v⟩).trans
        (D_H.edist_le_ediam.trans_eq hDH_sc.natCast_diam_eq_ediam.symm)
    have hD_sc : D.IsStronglyConnected := Digraph.isStronglyConnected_iff_ediam_ne_top.mpr
      (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hediam)
    have hD_diam : D.diam ≤ D_H.diam + 4 * Nat.choose 1 2 := by
      have hle : D.diam ≤ D_H.diam := by
        rw [← Nat.cast_le (α := ℕ∞), hD_sc.natCast_diam_eq_ediam]; exact hediam
      simpa using hle
    exact ⟨D, hD_or, hD_sc, hext, hD_diam⟩
  | succ s' ih =>
    obtain ⟨H₁, hle, D₁, _, hH₁_ec, hs', hD₁_or, hD₁_sc, hext₁, hdiam₁⟩ :=
      exists_layer_extension hG hH hs hDH_or hDH_sc
    obtain ⟨D, hD_or, hD_sc, hext₂, hdiam₂⟩ := ih hH₁_ec (by simpa using hs') hD₁_or hD₁_sc
    have hchoose : Nat.choose (s' + 1 + 1) 2 = Nat.choose (s' + 1) 2 + (s' + 1) := by
      rw [Nat.choose_succ_succ (s' + 1) 1, Nat.choose_one_right, Nat.add_comm]
    exact ⟨D, hD_or, hD_sc, hext₂.trans_inclusion hle hext₁, by omega⟩

/-- **Oriented-diameter subgraph bound**: if every vertex of a finite `2`-edge-connected simple
graph `G` lies within distance `s` of a `2`-edge-connected subgraph `H`, then
`G.orientedDiam ≤ H.coe.orientedDiam + 4 * Nat.choose (s + 1) 2`. -/
theorem orientedDiam_le_add_four_mul_choose [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2) {s : ℕ}
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ s) :
    G.orientedDiam ≤ H.coe.orientedDiam + 4 * Nat.choose (s + 1) 2 := by
  obtain ⟨D_H, hDH_or, hDH_sc, hDH_diam, _⟩ := hH.exists_isOrientationOf_diam_eq_orientedDiam
  obtain ⟨D, hD_or, hD_sc, _, hD_diam⟩ :=
    exists_isOrientationOf_extends_diam_le hG hH hs hDH_or hDH_sc
  exact (hG.orientedDiam_le_diam_of_isOrientationOf hD_or hD_sc).trans (hDH_diam ▸ hD_diam)

/-- Radius-`1` specialization (`s = 1`, `4 * C(2, 2) = 4`): extending a strongly connected
orientation from a dominating `2`-edge-connected subgraph adds at most `4` to the diameter. -/
theorem exists_isOrientationOf_extends_diam_le_add_four [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2)
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ 1) {D_H : Digraph H.verts}
    (hDH_or : D_H.IsOrientationOf H.coe) (hDH_sc : D_H.IsStronglyConnected) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.ExtendsSubgraphOrientation H D_H ∧ D.diam ≤ D_H.diam + 4 := by
  simpa using exists_isOrientationOf_extends_diam_le hG hH hs hDH_or hDH_sc

/-- Radius-`1` specialization for `SimpleGraph.orientedDiam`:
`G.orientedDiam ≤ H.coe.orientedDiam + 4`. -/
theorem orientedDiam_le_add_four [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2)
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ 1) :
    G.orientedDiam ≤ H.coe.orientedDiam + 4 := by
  simpa using orientedDiam_le_add_four_mul_choose hG hH hs

/-- Radius-`2` specialization (`s = 2`, `4 * C(3, 2) = 12`): extending a strongly connected
orientation from a distance-`2`-dominating `2`-edge-connected subgraph adds at most `12` to the
diameter. -/
theorem exists_isOrientationOf_extends_diam_le_add_twelve [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2)
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ 2) {D_H : Digraph H.verts}
    (hDH_or : D_H.IsOrientationOf H.coe) (hDH_sc : D_H.IsStronglyConnected) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
      D.ExtendsSubgraphOrientation H D_H ∧ D.diam ≤ D_H.diam + 12 := by
  simpa using exists_isOrientationOf_extends_diam_le hG hH hs hDH_or hDH_sc

/-- Radius-`2` specialization for `SimpleGraph.orientedDiam`:
`G.orientedDiam ≤ H.coe.orientedDiam + 12`. -/
theorem orientedDiam_le_add_twelve [Finite V] {G : SimpleGraph V}
    (hG : G.IsEdgeConnected 2) {H : G.Subgraph} (hH : H.coe.IsEdgeConnected 2)
    (hs : ∀ v : V, G.edistToSet v H.verts ≤ 2) :
    G.orientedDiam ≤ H.coe.orientedDiam + 12 := by
  simpa using orientedDiam_le_add_four_mul_choose hG hH hs

end ExtensionAndAbsorption
end SimpleGraph.Subgraph

/-! ### Section 4: Concrete Finite Witnesses and Sharpness -/

namespace SimpleGraph
section Witnesses

private lemma isEdgeConnected_two_top_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_preconnected]
  intro e u v
  induction e using Sym2.ind with
  | _ a b =>
    have hex : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
      let c : Fin 3 → Fin n := fun i ↦ ⟨i, by omega⟩
      by_contra! h
      have h01 : c 0 ≠ c 1 := by simp [c, Fin.ext_iff]
      have h02 : c 0 ≠ c 2 := by simp [c, Fin.ext_iff]
      have h12 : c 1 ≠ c 2 := by simp [c, Fin.ext_iff]
      have := h (c 0); have := h (c 1); have := h (c 2); grind
    obtain ⟨c, hca, hcb⟩ := hex
    have hreach : ∀ x : Fin n, ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}).Reachable x c :=
      fun x ↦ if hxc : x = c then hxc ▸ .rfl else Adj.reachable (by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, top_adj]
        refine ⟨hxc, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        exacts [hcb rfl, hca rfl])
    exact (hreach u).trans (hreach v).symm

/-- The complete graph `⊤` on `Fin 3` (`K₃`) is `2`-edge-connected. -/
theorem isEdgeConnected_two_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsEdgeConnected 2 :=
  isEdgeConnected_two_top_of_three_le le_rfl

/-- On `Fin 3`, `K₃` has undirected diameter `1` and oriented diameter `2` (with extended oriented
diameter `2`), witnessing strictness of `G.diam ≤ G.orientedDiam`. -/
theorem diam_top_fin_three_and_orientedDiam_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).diam = 1 ∧ (⊤ : SimpleGraph (Fin 3)).orientedDiam = 2 ∧
      (⊤ : SimpleGraph (Fin 3)).orientedEdiam = 2 := by
  have hG := isEdgeConnected_two_top_fin_three
  have hordiam : (⊤ : SimpleGraph (Fin 3)).orientedDiam = 2 :=
    le_antisymm (by simpa using hG.orientedDiam_le_card_sub_one) hG.two_le_orientedDiam
  exact ⟨diam_top, hordiam, by rw [← hG.natCast_orientedDiam_eq_orientedEdiam, hordiam]; rfl⟩

/-- On `Fin 2`, `K₂` consists of a single bridge, fails `2`-edge-connectivity, and has extended
oriented diameter `⊤`. -/
theorem not_isEdgeConnected_two_top_fin_two_and_orientedEdiam_eq_top :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsEdgeConnected 2 ∧
      (⊤ : SimpleGraph (Fin 2)).orientedEdiam = ⊤ := by
  have hnot : ¬ (⊤ : SimpleGraph (Fin 2)).IsEdgeConnected 2 := fun hG ↦ by
    have hdeg := hG.le_degree (u := (0 : Fin 2))
    rw [show (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 by decide] at hdeg
    exact absurd hdeg (by norm_num)
  exact ⟨hnot, orientedEdiam_eq_top_iff.mpr hnot⟩

/-- On `Fin 4`, `cycleGraph 4` (`C₄`) is `2`-edge-connected and has `orientedDiam = 3 = 4 - 1`,
witnessing sharpness of `IsEdgeConnected.orientedDiam_le_card_sub_one`. -/
theorem isEdgeConnected_two_cycleGraph_four_and_orientedDiam_eq_three :
    (cycleGraph 4).IsEdgeConnected 2 ∧ (cycleGraph 4).orientedDiam = 3 := by
  let D₄ : Digraph (Fin 4) := ⟨fun u v ↦ v = u + 1⟩
  have hD₄_or : D₄.IsOrientationOf (cycleGraph 4) := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩ <;> ext u v
    · simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and, D₄]
      fin_cases u <;> fin_cases v <;> decide
    · simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, D₄]
      fin_cases u <;> fin_cases v <;> decide
  have hD₄_sc : D₄.IsStronglyConnected := by
    rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
    have hstep : ∀ u : Fin 4, D₄.Adj u (u + 1) := fun _ ↦ rfl
    intro u v; fin_cases u <;> fin_cases v <;> first
      | exact .refl | exact .single (hstep _)
      | exact (ReflTransGen.single (hstep _)).tail (hstep _)
      | exact ((ReflTransGen.single (hstep _)).tail (hstep _)).tail (hstep _)
  have hC₄_ec : (cycleGraph 4).IsEdgeConnected 2 := hD₄_or.isEdgeConnected_two hD₄_sc
  refine ⟨hC₄_ec, le_antisymm (by simpa using hC₄_ec.orientedDiam_le_card_sub_one) ?_⟩
  by_contra! hlt
  obtain ⟨D, hor, hsc, hdiam⟩ := hC₄_ec.orientedDiam_le_iff.mp (Nat.le_of_lt_succ hlt)
  have hnot_both : ¬ D.Adj 0 1 ∨ ¬ D.Adj 0 3 := by
    by_contra! hboth
    cases hsc 1 0 with
    | @tail x _ _ hx0 =>
      have hx_adj : (cycleGraph 4).Adj x 0 := hor.adj_of_adj hx0
      fin_cases x
      exacts [(cycleGraph 4).loopless.irrefl 0 hx_adj, hor.isOriented.not_adj_symm hboth.1 hx0,
        absurd hx_adj (by decide), hor.isOriented.not_adj_symm hboth.2 hx0]
  have hno_len2 : ∀ w : Fin 4, (w = 1 ∨ w = 3) → ¬ D.Adj 0 w → ¬ D.dist 0 w ≤ 2 := by
    intro w hw hna hle2
    have hw_ne : (0 : Fin 4) ≠ w := by rcases hw with rfl | rfl <;> decide
    obtain ⟨p, -, hp_len⟩ := hsc.exists_isPath_length_eq_dist 0 w
    have hp_le2 : p.length ≤ 2 := hp_len.trans_le hle2
    cases p with
    | nil => exact hw_ne rfl
    | @cons y _ q eyw =>
      cases q with
      | nil => exact hna eyw.down
      | @cons z _ r ezy =>
        have hr0 : TauCeti.ArrowWalk.length r = 0 := by
          change TauCeti.ArrowWalk.length r + 1 + 1 ≤ 2 at hp_le2; omega
        have hz0 : (0 : Fin 4) = z := @Quiver.Path.eq_of_length_zero (Fin 4) ⟨D.AdjHom⟩ 0 z r hr0
        have hadj0y : (cycleGraph 4).Adj 0 y := hor.adj_of_adj (hz0 ▸ ezy.down)
        have hadjyw : (cycleGraph 4).Adj y w := hor.adj_of_adj eyw.down
        have hnyw : y ≠ w := fun heq ↦ hna (heq ▸ hz0 ▸ ezy.down)
        rcases hw with rfl | rfl <;> fin_cases y <;>
          first | exact hnyw rfl | exact absurd hadj0y (by decide) | exact absurd hadjyw (by decide)
  exact hnot_both.elim (fun hn01 ↦ hno_len2 1 (.inl rfl) hn01 ((hsc.dist_le_diam 0 1).trans hdiam))
    fun hn03 ↦ hno_len2 3 (.inr rfl) hn03 ((hsc.dist_le_diam 0 3).trans hdiam)

/-- Joint non-vacuity witness on `Fin 4`: the proper induced triangle `H` on `{0, 1, 2}` inside
`K₄` (`3 ∉ H.verts`) satisfies all hypotheses of
`SimpleGraph.Subgraph.exists_isOrientationOf_extends_diam_le` at `s = 1`, extending the directed
`3`-cycle `D_H` (`D_H.diam = 2`) to a strongly connected orientation `D` of `K₄` with
`D.diam ≤ 6`. -/
theorem Subgraph.exists_fin_four_proper_extends_diam_le_six :
    let G : SimpleGraph (Fin 4) := ⊤
    let H : G.Subgraph := (⊤ : G.Subgraph).induce {0, 1, 2}
    G.IsEdgeConnected 2 ∧ H.verts ≠ Set.univ ∧ H.coe.IsEdgeConnected 2 ∧
      (∀ v : Fin 4, G.edistToSet v H.verts ≤ 1) ∧
      ∃ (D_H : Digraph H.verts) (D : Digraph (Fin 4)),
        D_H.IsOrientationOf H.coe ∧ D_H.IsStronglyConnected ∧ D_H.diam = 2 ∧
        D.IsOrientationOf G ∧ D.IsStronglyConnected ∧
        D.ExtendsSubgraphOrientation H D_H ∧ D.diam ≤ 6 := by
  intro G H
  have hG : G.IsEdgeConnected 2 := isEdgeConnected_two_top_of_three_le (by decide)
  have hH_proper : H.verts ≠ Set.univ := fun h ↦ by
    have h3 : (3 : Fin 4) ∈ H.verts := h ▸ Set.mem_univ 3
    simp [H] at h3
  let ev : H.verts ≃ Fin 3 :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rcases x with ⟨x, hx⟩
        simp only [H, Subgraph.induce_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, by fin_cases i <;> simp [H]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by
        simp only [H, Subgraph.induce_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> rfl))
      right_inv := fun i ↦ Fin.ext (by fin_cases i <;> rfl) }
  have hiso : H.coe ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := ev
      map_rel_iff' := fun {a b} ↦ by
        rcases a, b with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        simp only [H, Subgraph.induce_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp [ev, H, G] }
  have hH_ec : H.coe.IsEdgeConnected 2 := orientedEdiam_ne_top_iff.mp
    (hiso.orientedEdiam_eq.symm ▸ orientedEdiam_ne_top_iff.mpr isEdgeConnected_two_top_fin_three)
  have hs : ∀ v : Fin 4, G.edistToSet v H.verts ≤ 1 := fun v ↦ by
    fin_cases v
    exacts [(G.edistToSet_le_of_mem (y := 0) (by simp [H])).trans (by simp),
      (G.edistToSet_le_of_mem (y := 1) (by simp [H])).trans (by simp),
      (G.edistToSet_le_of_mem (y := 2) (by simp [H])).trans (by simp),
      (G.edistToSet_le_of_mem (y := 0) (by simp [H])).trans
        (le_of_eq (edist_top_of_ne (by decide)))]
  obtain ⟨D_H, hDH_or, hDH_sc, hDH_diam, _⟩ := hH_ec.exists_isOrientationOf_diam_eq_orientedDiam
  have hDH_diam2 : D_H.diam = 2 := hDH_diam.trans
    (hiso.orientedDiam_eq.trans diam_top_fin_three_and_orientedDiam_top_fin_three.2.1)
  obtain ⟨D, hD_or, hD_sc, hext, hD_diam⟩ :=
    Subgraph.exists_isOrientationOf_extends_diam_le_add_four hG hH_ec hs hDH_or hDH_sc
  exact ⟨hG, hH_proper, hH_ec, hs, D_H, D, hDH_or, hDH_sc, hDH_diam2, hD_or, hD_sc, hext, by omega⟩

end Witnesses
end SimpleGraph
