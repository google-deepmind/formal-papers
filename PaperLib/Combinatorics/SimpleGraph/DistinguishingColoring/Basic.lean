module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Cardinal Degrees, Asymmetric Graphs, and Distinguishing Colorings

Foundational infrastructure under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on `SimpleGraph` for cardinal vertex degrees, cardinal regularity, isolated edges, asymmetric
graphs, disjoint-union (`SimpleGraph.sigmaGraph`) symmetry breaking, vertex-distinguishing
colorings, and the edge distinguishing index $D'(G)$ valued in `WithTop Cardinal.{u}` across
finite and infinite graphs, culminating in the Kalinowski–Pilśniak existence characterization and
the 2-edge-distinguishability bound from an asymmetric spanning subgraph.

## Main definitions

- `PaperLib.SimpleGraph.cardinalDegree`, `PaperLib.SimpleGraph.minCardinalDegree`,
  `PaperLib.SimpleGraph.IsCardinalRegular`: cardinal degree, minimum cardinal degree, and
  $\alpha$-cardinal regularity.
- `PaperLib.SimpleGraph.HasIsolatedEdge`, `PaperLib.SimpleGraph.IsAsymmetric`: isolated edges and
  asymmetric (rigid) simple graphs.
- `PaperLib.SimpleGraph.IsDistinguishingVertexColoring`,
  `PaperLib.SimpleGraph.IsVertexDistinguishable`,
  `PaperLib.SimpleGraph.vertexDistinguishingNumber`: vertex-distinguishing colorings and the
  cardinal-valued distinguishing number $D(G)$.
- `PaperLib.SimpleGraph.EdgeLabeling.PreservedBy`,
  `PaperLib.SimpleGraph.EdgeLabeling.IsDistinguishing`,
  `PaperLib.SimpleGraph.IsEdgeDistinguishable`, `PaperLib.SimpleGraph.distinguishingIndex`:
  edge-distinguishing colorings and the edge distinguishing index $D'(G)$.

## Main results

- **Cardinal degrees and regularity**: `PaperLib.SimpleGraph.cardinalDegree_def`,
  `PaperLib.SimpleGraph.cardinalDegree_bot`, `PaperLib.SimpleGraph.Iso.cardinalDegree_eq`,
  `PaperLib.SimpleGraph.cardinalDegree_mono`,
  `PaperLib.SimpleGraph.cardinalDegree_eq_natCast_degree`,
  `PaperLib.SimpleGraph.minCardinalDegree_def`,
  `PaperLib.SimpleGraph.minCardinalDegree_le_cardinalDegree`,
  `PaperLib.SimpleGraph.exists_cardinalDegree_eq_minCardinalDegree`,
  `PaperLib.SimpleGraph.le_minCardinalDegree_iff`,
  `PaperLib.SimpleGraph.aleph0_le_minCardinalDegree_iff`,
  `PaperLib.SimpleGraph.Iso.minCardinalDegree_eq`,
  `PaperLib.SimpleGraph.minCardinalDegree_eq_natCast_minDegree`,
  `PaperLib.SimpleGraph.isCardinalRegular_def`, `PaperLib.SimpleGraph.isCardinalRegular_iff`,
  `PaperLib.SimpleGraph.IsCardinalRegular.cardinalDegree_eq`,
  `PaperLib.SimpleGraph.Iso.isCardinalRegular_iff`,
  `PaperLib.SimpleGraph.isCardinalRegular_natCast_iff`,
  `PaperLib.SimpleGraph.ConnectedComponent.cardinalDegree_toSimpleGraph`,
  `PaperLib.SimpleGraph.ConnectedComponent.isCardinalRegular_toSimpleGraph`,
  `PaperLib.SimpleGraph.Connected.mk_eq_of_isCardinalRegular`.
- **Isolated vertices, isolated edges, asymmetric graphs, and `sigmaGraph` bridges**:
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_iff_neighborSet_nonempty`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_of_connected_nontrivial`,
  `PaperLib.SimpleGraph.hasIsolatedEdge_def`, `PaperLib.SimpleGraph.hasIsolatedEdge_iff`,
  `PaperLib.SimpleGraph.Iso.hasIsolatedEdge_iff`,
  `PaperLib.SimpleGraph.not_hasIsolatedEdge_of_forall_two_le_cardinalDegree`,
  `PaperLib.SimpleGraph.isAsymmetric_def`, `PaperLib.SimpleGraph.isAsymmetric_iff_forall_eq_one`,
  `PaperLib.SimpleGraph.Iso.isAsymmetric_iff`, `PaperLib.SimpleGraph.isAcyclic_sigmaGraph_iff`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_sigmaGraph_iff`,
  `PaperLib.SimpleGraph.isAsymmetric_sigmaGraph_of_connected_of_pairwise_isEmpty_iso`.
- **Vertex distinguishing colorings and edge distinguishing index**:
  `PaperLib.SimpleGraph.isDistinguishingVertexColoring_def`,
  `PaperLib.SimpleGraph.IsDistinguishingVertexColoring.comp_of_injective`,
  `PaperLib.SimpleGraph.isVertexDistinguishable_def`,
  `PaperLib.SimpleGraph.Iso.isVertexDistinguishable_iff`,
  `PaperLib.SimpleGraph.vertexDistinguishingNumber_def`,
  `PaperLib.SimpleGraph.vertexDistinguishingNumber_le_mk`,
  `PaperLib.SimpleGraph.Iso.vertexDistinguishingNumber_eq`,
  `PaperLib.SimpleGraph.EdgeLabeling.preservedBy_def`,
  `PaperLib.SimpleGraph.EdgeLabeling.preservedBy_iff_get`,
  `PaperLib.SimpleGraph.EdgeLabeling.PreservedBy.one`,
  `PaperLib.SimpleGraph.EdgeLabeling.PreservedBy.symm`,
  `PaperLib.SimpleGraph.EdgeLabeling.isDistinguishing_def`,
  `PaperLib.SimpleGraph.EdgeLabeling.IsDistinguishing.compRight_of_injective`,
  `PaperLib.SimpleGraph.isEdgeDistinguishable_def`,
  `PaperLib.SimpleGraph.IsEdgeDistinguishable.mono`,
  `PaperLib.SimpleGraph.isEdgeDistinguishable_iff_le`,
  `PaperLib.SimpleGraph.Iso.isEdgeDistinguishable_iff`,
  `PaperLib.SimpleGraph.isEdgeDistinguishable_one_iff`,
  `PaperLib.SimpleGraph.distinguishingIndex_def`,
  `PaperLib.SimpleGraph.distinguishingIndex_le_coe_iff`,
  `PaperLib.SimpleGraph.distinguishingIndex_le_ofNat_iff`,
  `PaperLib.SimpleGraph.distinguishingIndex_le_of_exists_fin`,
  `PaperLib.SimpleGraph.Iso.distinguishingIndex_eq`,
  `PaperLib.SimpleGraph.distinguishingIndex_ne_top_iff`,
  `PaperLib.SimpleGraph.distinguishingIndex_eq_zero_iff`,
  `PaperLib.SimpleGraph.one_le_distinguishingIndex`,
  `PaperLib.SimpleGraph.distinguishingIndex_eq_one_iff`,
  `PaperLib.SimpleGraph.distinguishingIndex_le_two_of_le_of_isAsymmetric`.
- **Benchmark witnesses**: `PaperLib.SimpleGraph.distinguishingIndex_bot_unit`,
  `PaperLib.SimpleGraph.distinguishingIndex_top_fin_two`,
  `PaperLib.SimpleGraph.distinguishingIndex_bot_fin_two`,
  `PaperLib.SimpleGraph.distinguishingIndex_pathGraph_three`.

## References

- M. O. Albertson and K. L. Collins, *Symmetry Breaking in Graphs*, Electronic Journal of
  Combinatorics **3** (1996), R18, DOI: `10.37236/1242`.
- W. Imrich, S. Klavžar, and V. Trofimov, *Distinguishing Infinite Graphs*, Electronic Journal of
  Combinatorics **14** (2007), no. 1, DOI: `10.37236/954`.
- R. Kalinowski and M. Pilśniak, *Distinguishing graphs by edge-colourings*, European Journal of
  Combinatorics **45** (2015), 124–131, DOI: `10.1016/j.ejc.2014.11.003`.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2017,
  DOI: `10.1007/978-3-662-53622-3`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  DOI: `10.1007/978-1-4612-0619-4`.
* Marcin Stawiski, Trevor M. Wilson, *The distinguishing index of graphs with infinite minimum
  degree*, arXiv:2208.08271 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open scoped Cardinal

universe u

/-! ### 1. Cardinal Degrees and Cardinal Regularity -/

section CardinalDegree

variable {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- The cardinal degree of a vertex `v` in a simple graph `G`, defined as `#(G.neighborSet v)`. -/
@[expose] noncomputable def cardinalDegree (G : SimpleGraph V) (v : V) : Cardinal.{u} :=
  #(G.neighborSet v)

/-- Definitional unfolding of `PaperLib.SimpleGraph.cardinalDegree`. -/
lemma cardinalDegree_def (G : SimpleGraph V) (v : V) : cardinalDegree G v = #(G.neighborSet v) :=
  rfl

@[simp]
theorem cardinalDegree_bot (v : V) : cardinalDegree (⊥ : SimpleGraph V) v = 0 := by
  simp [cardinalDegree_def]

/-- Graph isomorphisms preserve cardinal vertex degrees. -/
theorem Iso.cardinalDegree_eq (e : G ≃g G') (v : V) :
    cardinalDegree G v = cardinalDegree G' (e v) :=
  Cardinal.mk_congr (e.mapNeighborSet v)

/-- Monotonicity of `PaperLib.SimpleGraph.cardinalDegree` with respect to subgraph inclusion. -/
theorem cardinalDegree_mono {H : SimpleGraph V} (hle : G ≤ H) (v : V) :
    cardinalDegree G v ≤ cardinalDegree H v :=
  (Set.embeddingOfSubset _ _ (G.neighborSet_mono hle v)).cardinal_le

/-- At a locally finite vertex, `PaperLib.SimpleGraph.cardinalDegree` agrees with the cast of
`SimpleGraph.degree`. -/
theorem cardinalDegree_eq_natCast_degree (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    cardinalDegree G v = G.degree v := by
  rw [cardinalDegree_def, Cardinal.mk_fintype, G.card_neighborSet_eq_degree]

/-- The minimum cardinal degree $\delta(G) = \inf_{v \in V} d_G(v)$ of a simple graph `G`
(equal to `0` when `V` is empty). -/
@[expose] noncomputable def minCardinalDegree (G : SimpleGraph V) : Cardinal.{u} :=
  sInf (Set.range (cardinalDegree G))

/-- Definitional unfolding of `PaperLib.SimpleGraph.minCardinalDegree`. -/
lemma minCardinalDegree_def (G : SimpleGraph V) :
    minCardinalDegree G = sInf (Set.range (cardinalDegree G)) := rfl

/-- The minimum cardinal degree is at most the cardinal degree of every vertex. -/
theorem minCardinalDegree_le_cardinalDegree (G : SimpleGraph V) (v : V) :
    minCardinalDegree G ≤ cardinalDegree G v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, rfl⟩

/-- Every nonempty simple graph attains its minimum cardinal degree at some vertex. -/
theorem exists_cardinalDegree_eq_minCardinalDegree (G : SimpleGraph V) [Nonempty V] :
    ∃ v : V, cardinalDegree G v = minCardinalDegree G :=
  csInf_mem (Set.range_nonempty (cardinalDegree G))

/-- On a nonempty vertex type, a cardinal bounds `minCardinalDegree G` from below iff it bounds
every vertex's cardinal degree from below. -/
theorem le_minCardinalDegree_iff [Nonempty V] {α : Cardinal.{u}} :
    α ≤ minCardinalDegree G ↔ ∀ v : V, α ≤ cardinalDegree G v :=
  ⟨fun h v ↦ h.trans (minCardinalDegree_le_cardinalDegree G v),
    fun h ↦ le_csInf (Set.range_nonempty (cardinalDegree G)) (by rintro _ ⟨v, rfl⟩; exact h v)⟩

/-- A simple graph has infinite minimum cardinal degree ($\aleph_0 \le \delta(G)$) iff its vertex
type is nonempty and every vertex has infinite cardinal degree. -/
theorem aleph0_le_minCardinalDegree_iff :
    Cardinal.aleph0 ≤ minCardinalDegree G ↔
      Nonempty V ∧ ∀ v : V, Cardinal.aleph0 ≤ cardinalDegree G v := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hempty : Set.range (cardinalDegree G) = ∅ := Set.range_eq_empty (cardinalDegree G)
    rw [minCardinalDegree_def, hempty, Cardinal.sInf_empty]
    exact ⟨fun h ↦ absurd h Cardinal.aleph0_pos.not_ge, fun ⟨h, _⟩ ↦ (hE.false h.some).elim⟩
  · exact ⟨fun h ↦ ⟨hNE, le_minCardinalDegree_iff.mp h⟩,
      fun ⟨_, h⟩ ↦ le_minCardinalDegree_iff.mpr h⟩

/-- Graph isomorphisms preserve the minimum cardinal degree. -/
theorem Iso.minCardinalDegree_eq (e : G ≃g G') : minCardinalDegree G = minCardinalDegree G' := by
  rw [minCardinalDegree_def, minCardinalDegree_def]
  congr 1; ext α; simp only [Set.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (Iso.cardinalDegree_eq e v).symm.trans hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w, (Iso.cardinalDegree_eq e.symm w).symm.trans hw⟩⟩

/-- On a finite graph with decidable adjacency, `PaperLib.SimpleGraph.minCardinalDegree` agrees
with the cast of `SimpleGraph.minDegree`. -/
theorem minCardinalDegree_eq_natCast_minDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    minCardinalDegree G = G.minDegree := by
  rcases isEmpty_or_nonempty V with hE | _
  · have hempty : Set.range (cardinalDegree G) = ∅ := Set.range_eq_empty (cardinalDegree G)
    rw [minCardinalDegree_def, hempty, Cardinal.sInf_empty, G.minDegree_of_subsingleton,
      Nat.cast_zero]
  · refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv, ← cardinalDegree_eq_natCast_degree G v]
      exact minCardinalDegree_le_cardinalDegree G v
    · refine le_minCardinalDegree_iff.mpr fun v ↦ ?_
      rw [cardinalDegree_eq_natCast_degree G v]
      exact Nat.cast_le.mpr (G.minDegree_le_degree v)

/-- A simple graph `G` is $\alpha$-cardinal-regular if every vertex has cardinal degree `α`. -/
@[expose] def IsCardinalRegular (G : SimpleGraph V) (α : Cardinal.{u}) : Prop :=
  ∀ v : V, cardinalDegree G v = α

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCardinalRegular`. -/
lemma isCardinalRegular_def (G : SimpleGraph V) (α : Cardinal.{u}) :
    IsCardinalRegular G α = (∀ v : V, cardinalDegree G v = α) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCardinalRegular`: every vertex has cardinal degree
`α`. -/
@[grind =]
theorem isCardinalRegular_iff {α : Cardinal.{u}} :
    IsCardinalRegular G α ↔ ∀ v : V, cardinalDegree G v = α := Iff.rfl

/-- Every vertex of an `α`-cardinal-regular graph has cardinal degree `α`. -/
theorem IsCardinalRegular.cardinalDegree_eq {α : Cardinal.{u}} (h : IsCardinalRegular G α)
    (v : V) : cardinalDegree G v = α := h v

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsCardinalRegular`. -/
theorem Iso.isCardinalRegular_iff (e : G ≃g G') {α : Cardinal.{u}} :
    IsCardinalRegular G α ↔ IsCardinalRegular G' α :=
  ⟨fun h w ↦ (Iso.cardinalDegree_eq e.symm w).trans (h (e.symm w)),
    fun h v ↦ (Iso.cardinalDegree_eq e v).trans (h (e v))⟩

/-- For a locally finite graph and natural number `d`, `IsCardinalRegular d` is equivalent to
`IsRegularOfDegree d`. -/
theorem isCardinalRegular_natCast_iff [G.LocallyFinite] {d : ℕ} :
    IsCardinalRegular G d ↔ G.IsRegularOfDegree d := by
  simp only [isCardinalRegular_iff, IsRegularOfDegree, cardinalDegree_eq_natCast_degree,
    Nat.cast_inj]

/-- Neighbor sets in a connected-component subgraph `c.toSimpleGraph` biject with neighbor sets in
the ambient graph `G`. -/
private def connectedComponentNeighborEquiv (c : G.ConnectedComponent) (v : c) :
    c.toSimpleGraph.neighborSet v ≃ G.neighborSet v.val where
  toFun u := ⟨u.val.val, u.property⟩
  invFun w := ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restricting to a connected component preserves cardinal vertex degrees. -/
theorem ConnectedComponent.cardinalDegree_toSimpleGraph (c : G.ConnectedComponent) (v : c) :
    cardinalDegree c.toSimpleGraph v = cardinalDegree G v.val :=
  Cardinal.mk_congr (connectedComponentNeighborEquiv c v)

/-- Every connected component of an `α`-cardinal-regular graph is `α`-cardinal-regular. -/
theorem ConnectedComponent.isCardinalRegular_toSimpleGraph {α : Cardinal.{u}}
    (h : IsCardinalRegular G α) (c : G.ConnectedComponent) :
    IsCardinalRegular c.toSimpleGraph α :=
  fun v ↦ (ConnectedComponent.cardinalDegree_toSimpleGraph c v).trans (h v.val)

private def walkStepSet (G : SimpleGraph V) (v₀ : V) : ℕ → Set V
  | 0 => {v₀}
  | n + 1 => {w : V | ∃ u ∈ walkStepSet G v₀ n, G.Adj u w}

private lemma mem_walkStepSet_of_walk {v₀ : V} :
    ∀ {v : V} (q : G.Walk v v₀), v ∈ walkStepSet G v₀ q.length
  | _, .nil => rfl
  | _, .cons hadj q => ⟨_, mem_walkStepSet_of_walk q, hadj.symm⟩

/-- Every connected $\alpha$-cardinal-regular graph of infinite degree ($\aleph_0 \le \alpha$) has
vertex cardinality `#V = α`. -/
theorem Connected.mk_eq_of_isCardinalRegular (hconn : G.Connected) {α : Cardinal.{u}}
    (hα : Cardinal.aleph0 ≤ α) (hreg : IsCardinalRegular G α) :
    #V = α := by
  obtain ⟨v₀⟩ := hconn.nonempty
  refine le_antisymm ?_ ?_
  · let B : ℕ → Set V := walkStepSet G v₀
    have hB : ∀ n : ℕ, #(B n) ≤ α := by
      intro n
      induction n with
      | zero =>
        change #({v₀} : Set V) ≤ α
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_le_aleph0.trans hα
      | succ n ih =>
        have hsurj : Function.Surjective
            (fun p : Σ u : B n, G.neighborSet u.val ↦
              (⟨p.2.val, p.1.val, p.1.property, p.2.property⟩ : B (n + 1))) := by
          rintro ⟨w, u, hu, hadj⟩
          exact ⟨⟨⟨u, hu⟩, ⟨w, hadj⟩⟩, rfl⟩
        have heq_out : ∀ u : B n, Nonempty (G.neighborSet u.val ≃ α.out) := fun u ↦
          Cardinal.eq.mp ((hreg u.val).trans (Cardinal.mk_out α).symm)
        let e : (Σ u : B n, G.neighborSet u.val) ≃ B n × α.out :=
          (Equiv.sigmaCongrRight fun u ↦ Classical.choice (heq_out u)).trans
            (Equiv.sigmaEquivProd (B n) α.out)
        calc
          #(B (n + 1)) ≤ #(Σ u : B n, G.neighborSet u.val) := Cardinal.mk_le_of_surjective hsurj
          _ = #(B n × α.out) := Cardinal.mk_congr e
          _ = #(B n) * α := by simp [Cardinal.mk_prod, Cardinal.mk_out]
          _ ≤ α := Cardinal.mul_le_of_le hα ih le_rfl
    have hcov : Function.Surjective
        (fun x : Σ n : ULift.{u} ℕ, B n.down ↦ x.2.val) := fun v ↦ by
      obtain ⟨q⟩ := hconn.preconnected v v₀
      exact ⟨⟨ULift.up q.length, ⟨v, mem_walkStepSet_of_walk q⟩⟩, rfl⟩
    have hemb : ∀ n : ULift.{u} ℕ, Nonempty (B n.down ↪ α.out) := fun n ↦
      Cardinal.le_def _ _ |>.mp ((hB n.down).trans_eq (Cardinal.mk_out α).symm)
    let f : (Σ n : ULift.{u} ℕ, B n.down) → ULift.{u} ℕ × α.out :=
      fun x ↦ (x.1, Classical.choice (hemb x.1) x.2)
    have hf : Function.Injective f := by
      rintro ⟨n₁, v₁⟩ ⟨n₂, v₂⟩ h
      have hn : n₁ = n₂ := congrArg Prod.fst h
      subst hn
      exact Sigma.ext rfl <| heq_of_eq <|
        (Classical.choice (hemb n₁)).injective (congrArg Prod.snd h)
    calc
      #V ≤ #(Σ n : ULift.{u} ℕ, B n.down) := Cardinal.mk_le_of_surjective hcov
      _ ≤ #(ULift.{u} ℕ × α.out) := Cardinal.mk_le_of_injective hf
      _ = Cardinal.aleph0 * α := by simp [Cardinal.mk_prod, Cardinal.mk_out]
      _ = α := Cardinal.aleph0_mul_eq hα
  · rw [← hreg v₀, cardinalDegree_def]
    exact Cardinal.mk_set_le (G.neighborSet v₀)

end CardinalDegree

/-! ### 2. Isolated Vertices, Isolated Edges, Asymmetric Graphs, and `sigmaGraph` Bridges -/

section StructureAndSigma

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Equivalence between `SimpleGraph.HasNoIsolatedVertices` and nonemptiness of every vertex
neighbor set. -/
theorem hasNoIsolatedVertices_iff_neighborSet_nonempty :
    G.HasNoIsolatedVertices ↔ ∀ v : V, (G.neighborSet v).Nonempty :=
  G.hasNoIsolatedVertices_iff

/-- Every connected graph on at least two vertices has no isolated vertices. -/
theorem hasNoIsolatedVertices_of_connected_nontrivial [Nontrivial V] (h : G.Connected) :
    G.HasNoIsolatedVertices := by
  rw [_root_.SimpleGraph.hasNoIsolatedVertices_iff]
  intro v
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | cons hadj _ => exact ⟨_, hadj⟩

/-- A simple graph `G` has an **isolated edge** (a $K_2$ connected component) if there exist
adjacent vertices `u` and `v` whose neighbor sets are `{v}` and `{u}` respectively. -/
@[expose] def HasIsolatedEdge (G : SimpleGraph V) : Prop :=
  ∃ u v : V, G.Adj u v ∧ G.neighborSet u = {v} ∧ G.neighborSet v = {u}

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasIsolatedEdge`. -/
lemma hasIsolatedEdge_def (G : SimpleGraph V) :
    HasIsolatedEdge G =
      (∃ u v : V, G.Adj u v ∧ G.neighborSet u = {v} ∧ G.neighborSet v = {u}) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasIsolatedEdge`. -/
@[grind =]
theorem hasIsolatedEdge_iff :
    HasIsolatedEdge G ↔
      ∃ u v : V, G.Adj u v ∧ G.neighborSet u = {v} ∧ G.neighborSet v = {u} := Iff.rfl

private lemma Iso.hasIsolatedEdge_imp (e : G ≃g H) (h : HasIsolatedEdge G) :
    HasIsolatedEdge H := by
  obtain ⟨u, v, hadj, hu, hv⟩ := h
  refine ⟨e u, e v, e.map_adj_iff.mpr hadj, ?_, ?_⟩
  · rw [← e.image_neighborSet, hu, Set.image_singleton]
  · rw [← e.image_neighborSet, hv, Set.image_singleton]

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.HasIsolatedEdge`. -/
theorem Iso.hasIsolatedEdge_iff (e : G ≃g H) :
    HasIsolatedEdge G ↔ HasIsolatedEdge H :=
  ⟨Iso.hasIsolatedEdge_imp e, Iso.hasIsolatedEdge_imp e.symm⟩

/-- A graph in which every vertex has cardinal degree at least `2` has no isolated edge. -/
theorem not_hasIsolatedEdge_of_forall_two_le_cardinalDegree {V : Type u} {G : SimpleGraph V}
    (h : ∀ v : V, 2 ≤ cardinalDegree G v) : ¬HasIsolatedEdge G := by
  rintro ⟨u, v, _, hu, _⟩
  have hle := h u
  rw [cardinalDegree_def, hu, Cardinal.mk_singleton] at hle
  norm_num at hle

/-- A simple graph `G` is **asymmetric** if its automorphism group `G ≃g G` is a subsingleton. -/
@[expose] def IsAsymmetric (G : SimpleGraph V) : Prop := Subsingleton (G ≃g G)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsAsymmetric`. -/
lemma isAsymmetric_def (G : SimpleGraph V) : IsAsymmetric G = Subsingleton (G ≃g G) := rfl

/-- A simple graph is asymmetric iff every graph automorphism equals `1`. -/
theorem isAsymmetric_iff_forall_eq_one : IsAsymmetric G ↔ ∀ φ : G ≃g G, φ = 1 :=
  ⟨fun h φ ↦ @Subsingleton.elim _ h φ 1, fun h ↦ ⟨fun φ ψ ↦ (h φ).trans (h ψ).symm⟩⟩

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsAsymmetric`. -/
theorem Iso.isAsymmetric_iff (e : G ≃g H) :
    IsAsymmetric G ↔ IsAsymmetric H := by
  rw [isAsymmetric_def, isAsymmetric_def]
  refine Equiv.subsingleton_congr
    { toFun := fun φ ↦ (e.symm.trans φ).trans e
      invFun := fun ψ ↦ (e.trans ψ).trans e.symm
      left_inv := fun φ ↦ by ext v; simp
      right_inv := fun ψ ↦ by ext w; simp }

private def sigmaFiberEmbedding {ι : Type*} {U : ι → Type*} (F : ∀ i, SimpleGraph (U i))
    (i : ι) : F i ↪g sigmaGraph F where
  toEmbedding := ⟨Sigma.mk i, sigma_mk_injective⟩
  map_rel_iff' := sigmaGraph_adj_mk_mk F _ _

private def sigmaFiberInduceIso {ι : Type*} {U : ι → Type*} (F : ∀ i, SimpleGraph (U i))
    (i : ι) : (sigmaGraph F).induce {z : Σ j, U j | z.1 = i} ≃g F i where
  toFun z := z.property ▸ z.val.2
  invFun u := ⟨⟨i, u⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j, u⟩, hj⟩
    change j = i at hj
    subst hj
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨j₁, u₁⟩, hj₁⟩ ⟨⟨j₂, u₂⟩, hj₂⟩
    change j₁ = i at hj₁
    change j₂ = i at hj₂
    subst hj₁
    subst hj₂
    exact (sigmaGraph_adj_mk_mk F u₁ u₂).symm

private lemma sigmaGraph_fst_eq_of_walk {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} :
    ∀ {x y : Σ i, U i} (_ : (sigmaGraph F).Walk x y), x.1 = y.1
  | _, _, .nil => rfl
  | _, _, .cons hadj p => ((sigmaGraph_adj_iff F _ _).mp hadj).1.trans
      (sigmaGraph_fst_eq_of_walk p)

private lemma sigmaGraph_fst_eq_of_mem_support {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} {x y z : Σ i, U i} (p : (sigmaGraph F).Walk x y)
    (hz : z ∈ p.support) : z.1 = x.1 := by
  obtain ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp hz
  exact (sigmaGraph_fst_eq_of_walk q).symm

/-- An indexed disjoint union `sigmaGraph H` is acyclic iff every summand `H i` is acyclic. -/
theorem isAcyclic_sigmaGraph_iff {ι : Type*} {U : ι → Type*} {F : ∀ i, SimpleGraph (U i)} :
    (sigmaGraph F).IsAcyclic ↔ ∀ i, (F i).IsAcyclic := by
  refine ⟨fun h i ↦ h.embedding (sigmaFiberEmbedding F i), fun h x c hc ↦ ?_⟩
  let S : Set (Σ j, U j) := {z | z.1 = x.1}
  have hmem : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ sigmaGraph_fst_eq_of_mem_support c hz
  let c' := c.induce S hmem
  have hc' : c'.IsCycle := Walk.IsCycle.of_map (f := (Embedding.induce S).toHom)
    (by rwa [Walk.map_induce])
  exact h x.1 (c'.map (sigmaFiberInduceIso F x.1).toHom)
    (hc'.map (sigmaFiberInduceIso F x.1).injective)

/-- An indexed disjoint union `sigmaGraph H` has no isolated vertices iff every summand `H i`
has no isolated vertices. -/
theorem hasNoIsolatedVertices_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    {F : ∀ i, SimpleGraph (U i)} :
    (sigmaGraph F).HasNoIsolatedVertices ↔ ∀ i, (F i).HasNoIsolatedVertices := by
  simp only [_root_.SimpleGraph.hasNoIsolatedVertices_iff]
  refine ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · obtain ⟨⟨j, v⟩, hadj⟩ := h ⟨i, u⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk F u v).mp hadj
    exact ⟨v, hadj'⟩
  · obtain ⟨v, hadj⟩ := h i u
    exact ⟨⟨i, v⟩, (sigmaGraph_adj_mk_mk F u v).mpr hadj⟩

private lemma sigma_mk_cast_snd {ι : Type*} {U : ι → Type*} {p : Σ k, U k} {j : ι}
    (hp : p.1 = j) : (⟨j, hp ▸ p.2⟩ : Σ k, U k) = p := by
  rcases p with ⟨k, x⟩
  subst hp
  rfl

/-- An indexed disjoint union of connected, asymmetric, pairwise non-isomorphic graphs is
asymmetric. -/
theorem isAsymmetric_sigmaGraph_of_connected_of_pairwise_isEmpty_iso {ι : Type*}
    {U : ι → Type*} {F : ∀ i, SimpleGraph (U i)} (hconn : ∀ i, (F i).Connected)
    (hasym : ∀ i, IsAsymmetric (F i)) (hpair : Pairwise fun i j ↦ IsEmpty (F i ≃g F j)) :
    IsAsymmetric (sigmaGraph F) := by
  rw [isAsymmetric_iff_forall_eq_one]
  intro φ
  refine RelIso.ext fun ⟨i, u⟩ ↦ ?_
  rcases hφiu : φ ⟨i, u⟩ with ⟨j, v⟩
  have hφ_fst : ∀ w : U i, (φ ⟨i, w⟩).1 = j := fun w ↦ by
    obtain ⟨p⟩ := (hconn i).preconnected u w
    have hp := (p.map (sigmaFiberEmbedding F i).toHom).map φ.toHom
    exact (sigmaGraph_fst_eq_of_walk hp).symm.trans (congrArg Sigma.fst hφiu)
  have hsymm_fst : ∀ z : U j, (φ.symm ⟨j, z⟩).1 = i := fun z ↦ by
    obtain ⟨q⟩ := (hconn j).preconnected v z
    have hq := (q.map (sigmaFiberEmbedding F j).toHom).map φ.symm.toHom
    have hstart : φ.symm ⟨j, v⟩ = ⟨i, u⟩ := by
      rw [← hφiu, φ.symm_apply_apply]
    exact (sigmaGraph_fst_eq_of_walk hq).symm.trans (congrArg Sigma.fst hstart)
  let toF : U i → U j := fun w ↦ hφ_fst w ▸ (φ ⟨i, w⟩).2
  let invF : U j → U i := fun z ↦ hsymm_fst z ▸ (φ.symm ⟨j, z⟩).2
  have htoF : ∀ w : U i, (⟨j, toF w⟩ : Σ k, U k) = φ ⟨i, w⟩ :=
    fun w ↦ sigma_mk_cast_snd (hφ_fst w)
  have hinvF : ∀ z : U j, (⟨i, invF z⟩ : Σ k, U k) = φ.symm ⟨j, z⟩ :=
    fun z ↦ sigma_mk_cast_snd (hsymm_fst z)
  let ψ : F i ≃g F j :=
    { toEquiv :=
        { toFun := toF
          invFun := invF
          left_inv := fun w ↦ by
            have heq : (⟨i, invF (toF w)⟩ : Σ k, U k) = ⟨i, w⟩ := by
              rw [hinvF, htoF, φ.symm_apply_apply]
            exact eq_of_heq (Sigma.mk.inj heq).2
          right_inv := fun z ↦ by
            have heq : (⟨j, toF (invF z)⟩ : Σ k, U k) = ⟨j, z⟩ := by
              rw [htoF, hinvF, φ.apply_symm_apply]
            exact eq_of_heq (Sigma.mk.inj heq).2 }
      map_rel_iff' := fun {w₁ w₂} ↦ by
        dsimp only [Equiv.coe_fn_mk]
        rw [← sigmaGraph_adj_mk_mk F (toF w₁) (toF w₂), htoF, htoF, φ.map_adj_iff,
          sigmaGraph_adj_mk_mk] }
  have hij : i = j := by_contra fun hne ↦ (hpair hne).false ψ
  subst hij
  have hψ : ψ = 1 := isAsymmetric_iff_forall_eq_one.mp (hasym i) ψ
  have hu : toF u = u := DFunLike.congr_fun hψ u
  exact hφiu.symm.trans ((htoF u).symm.trans (congrArg (Sigma.mk i) hu))

end StructureAndSigma

/-! ### 3. Vertex Distinguishing Colorings and the Edge Distinguishing Index -/

section Distinguishing

variable {V V' : Type u} {G : SimpleGraph V} {G' : SimpleGraph V'}

/-- A vertex labeling `c : V → K` of `G` is **distinguishing** if the identity `1` is the only
graph automorphism preserving `c`. -/
@[expose] def IsDistinguishingVertexColoring (G : SimpleGraph V) {K : Type*} (c : V → K) :
    Prop :=
  ∀ φ : G ≃g G, c ∘ φ = c → φ = 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsDistinguishingVertexColoring`. -/
lemma isDistinguishingVertexColoring_def (G : SimpleGraph V) {K : Type*} (c : V → K) :
    IsDistinguishingVertexColoring G c = (∀ φ : G ≃g G, c ∘ φ = c → φ = 1) := rfl

/-- Post-composing a distinguishing vertex coloring with an injective map preserves
distinguishability. -/
theorem IsDistinguishingVertexColoring.comp_of_injective {K K' : Type*} {c : V → K}
    (hc : IsDistinguishingVertexColoring G c) {f : K → K'} (hf : Function.Injective f) :
    IsDistinguishingVertexColoring G (f ∘ c) :=
  fun φ hφ ↦ hc φ (funext fun v ↦ hf (congrFun hφ v))

/-- A simple graph `G` is `d`-vertex-distinguishable if it admits a distinguishing vertex coloring
using a palette `K : Type u` of cardinality `d`. -/
@[expose] def IsVertexDistinguishable (G : SimpleGraph V) (d : Cardinal.{u}) : Prop :=
  ∃ (K : Type u) (c : V → K), #K = d ∧ IsDistinguishingVertexColoring G c

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsVertexDistinguishable`. -/
lemma isVertexDistinguishable_def (G : SimpleGraph V) (d : Cardinal.{u}) :
    IsVertexDistinguishable G d =
      ∃ (K : Type u) (c : V → K), #K = d ∧ IsDistinguishingVertexColoring G c := rfl

private lemma Iso.isVertexDistinguishable_imp (e : G ≃g G') {d : Cardinal.{u}}
    (h : IsVertexDistinguishable G d) : IsVertexDistinguishable G' d := by
  obtain ⟨K, c, rfl, hc⟩ := h
  refine ⟨K, c ∘ e.symm, rfl, fun ψ hψ ↦ ?_⟩
  let φ : G ≃g G := (e.trans ψ).trans e.symm
  have hφ : c ∘ φ = c := funext fun v ↦ by
    simpa [φ, Function.comp_apply] using congrFun hψ (e v)
  have h1 : φ = 1 := hc φ hφ
  ext w
  have hw := DFunLike.congr_fun h1 (e.symm w)
  simpa [φ] using congrArg e hw

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsVertexDistinguishable`. -/
theorem Iso.isVertexDistinguishable_iff (e : G ≃g G') {d : Cardinal.{u}} :
    IsVertexDistinguishable G d ↔ IsVertexDistinguishable G' d :=
  ⟨Iso.isVertexDistinguishable_imp e, Iso.isVertexDistinguishable_imp e.symm⟩

/-- The **vertex distinguishing number** $D(G)$ of a simple graph `G`, valued in `Cardinal.{u}`. -/
@[expose] noncomputable def vertexDistinguishingNumber (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {d : Cardinal.{u} | IsVertexDistinguishable G d}

/-- Definitional unfolding of `PaperLib.SimpleGraph.vertexDistinguishingNumber`. -/
lemma vertexDistinguishingNumber_def (G : SimpleGraph V) :
    vertexDistinguishingNumber G = sInf {d : Cardinal.{u} | IsVertexDistinguishable G d} := rfl

/-- The vertex distinguishing number never exceeds `#V`, since the identity coloring distinguishes
every graph. -/
theorem vertexDistinguishingNumber_le_mk (G : SimpleGraph V) :
    vertexDistinguishingNumber G ≤ #V :=
  csInf_le (OrderBot.bddBelow _) ⟨V, id, rfl, fun φ hφ ↦ by ext v; exact congrFun hφ v⟩

/-- Graph isomorphisms preserve the vertex distinguishing number. -/
theorem Iso.vertexDistinguishingNumber_eq (e : G ≃g G') :
    vertexDistinguishingNumber G = vertexDistinguishingNumber G' := by
  simp only [vertexDistinguishingNumber_def, Iso.isVertexDistinguishable_iff e]

namespace EdgeLabeling

/-- An automorphism `φ : G ≃g G` **preserves** an edge labeling `c : G.EdgeLabeling K` if every
edge has the same label as its image under `φ`. -/
@[expose] def PreservedBy {W : Type*} {H : SimpleGraph W} {K : Type*} (c : H.EdgeLabeling K)
    (φ : H ≃g H) : Prop :=
  ∀ e : H.edgeSet, c (φ.toHom.mapEdgeSet e) = c e

/-- Definitional unfolding of `PaperLib.SimpleGraph.EdgeLabeling.PreservedBy`. -/
lemma preservedBy_def {W : Type*} {H : SimpleGraph W} {K : Type*} (c : H.EdgeLabeling K)
    (φ : H ≃g H) :
    PreservedBy c φ = ∀ e : H.edgeSet, c (φ.toHom.mapEdgeSet e) = c e := rfl

/-- Characterization of `EdgeLabeling.PreservedBy` via `EdgeLabeling.get` on adjacent vertex
pairs. -/
theorem preservedBy_iff_get {W : Type*} {H : SimpleGraph W} {K : Type*}
    {c : H.EdgeLabeling K} {φ : H ≃g H} :
    PreservedBy c φ ↔
      ∀ ⦃u v : W⦄ (h : H.Adj u v), c.get (φ u) (φ v) (φ.map_adj_iff.mpr h) = c.get u v h := by
  refine ⟨fun hp u v h ↦ hp ⟨s(u, v), h⟩, fun hget ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ u v => exact hget he

/-- The identity automorphism preserves every edge labeling. -/
theorem PreservedBy.one {W : Type*} {H : SimpleGraph W} {K : Type*} (c : H.EdgeLabeling K) :
    PreservedBy c 1 := by
  rintro ⟨e, he⟩; congr 1; ext1; exact congrFun Sym2.map_id e

/-- If an automorphism `φ` preserves an edge labeling `c`, then its inverse `φ.symm` also
preserves `c`. -/
theorem PreservedBy.symm {W : Type*} {H : SimpleGraph W} {K : Type*}
    {c : H.EdgeLabeling K} {φ : H ≃g H} (h : PreservedBy c φ) :
    PreservedBy c φ.symm := by
  intro e
  have heq : φ.toHom.mapEdgeSet (φ.symm.toHom.mapEdgeSet e) = e :=
    φ.mapEdgeSet.apply_symm_apply e
  exact (h (φ.symm.toHom.mapEdgeSet e)).symm.trans (congrArg c heq)

/-- An edge labeling `c : G.EdgeLabeling K` is **distinguishing** if `1` is the only graph
automorphism preserving `c`. -/
@[expose] def IsDistinguishing {W : Type*} {H : SimpleGraph W} {K : Type*} (c : H.EdgeLabeling K) :
    Prop :=
  ∀ φ : H ≃g H, PreservedBy c φ → φ = 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.EdgeLabeling.IsDistinguishing`. -/
lemma isDistinguishing_def {W : Type*} {H : SimpleGraph W} {K : Type*} (c : H.EdgeLabeling K) :
    IsDistinguishing c = ∀ φ : H ≃g H, PreservedBy c φ → φ = 1 := rfl

/-- Post-composing a distinguishing edge labeling with an injective map on colors preserves
distinguishability. -/
theorem IsDistinguishing.compRight_of_injective {W : Type*} {H : SimpleGraph W}
    {K K' : Type*} {c : H.EdgeLabeling K} (hc : IsDistinguishing c) {f : K → K'}
    (hf : Function.Injective f) : IsDistinguishing (c.compRight f) :=
  fun φ hp ↦ hc φ fun e ↦ hf (hp e)

end EdgeLabeling

/-- A simple graph `G` is `d`-edge-distinguishable if it admits a distinguishing edge labeling
with a palette `K : Type u` of cardinality `d`. -/
@[expose] def IsEdgeDistinguishable (G : SimpleGraph V) (d : Cardinal.{u}) : Prop :=
  ∃ (K : Type u) (c : G.EdgeLabeling K), #K = d ∧ EdgeLabeling.IsDistinguishing c

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsEdgeDistinguishable`. -/
lemma isEdgeDistinguishable_def (G : SimpleGraph V) (d : Cardinal.{u}) :
    IsEdgeDistinguishable G d =
      ∃ (K : Type u) (c : G.EdgeLabeling K), #K = d ∧ EdgeLabeling.IsDistinguishing c := rfl

/-- Monotonicity of `PaperLib.SimpleGraph.IsEdgeDistinguishable` in the palette cardinality. -/
theorem IsEdgeDistinguishable.mono {d d' : Cardinal.{u}} (h : IsEdgeDistinguishable G d)
    (hle : d ≤ d') : IsEdgeDistinguishable G d' := by
  obtain ⟨K, c, rfl, hc⟩ := h
  obtain ⟨f⟩ := (Cardinal.le_def K d'.out).mp (hle.trans_eq (Cardinal.mk_out d').symm)
  exact ⟨d'.out, c.compRight f, Cardinal.mk_out d',
    EdgeLabeling.IsDistinguishing.compRight_of_injective hc f.injective⟩

/-- `G` is `d`-edge-distinguishable iff it admits a distinguishing edge labeling using at most `d`
colors. -/
theorem isEdgeDistinguishable_iff_le {d : Cardinal.{u}} :
    IsEdgeDistinguishable G d ↔
      ∃ (K : Type u) (c : G.EdgeLabeling K), #K ≤ d ∧ EdgeLabeling.IsDistinguishing c :=
  ⟨fun ⟨K, c, heq, hc⟩ ↦ ⟨K, c, heq.le, hc⟩, fun ⟨K, c, hle, hc⟩ ↦
    IsEdgeDistinguishable.mono (d := #K) ⟨K, c, rfl, hc⟩ hle⟩

private lemma Iso.isEdgeDistinguishable_imp (e : G ≃g G') {d : Cardinal.{u}}
    (h : IsEdgeDistinguishable G d) : IsEdgeDistinguishable G' d := by
  obtain ⟨K, c, rfl, hc⟩ := h
  refine ⟨K, c.pullback e.symm.toHom, rfl, fun ψ hψ ↦ ?_⟩
  let φ : G ≃g G := (e.trans ψ).trans e.symm
  have hp : EdgeLabeling.PreservedBy c φ := by
    rw [EdgeLabeling.preservedBy_iff_get] at hψ ⊢
    intro u v hadj
    have hadj' : G'.Adj (e u) (e v) := e.map_adj_iff.mpr hadj
    have h1 := hψ hadj'
    simpa [_root_.SimpleGraph.EdgeLabeling.get_eq, _root_.SimpleGraph.EdgeLabeling.pullback_apply,
      Hom.mapEdgeSet, φ] using h1
  have hφ : φ = 1 := hc φ hp
  ext w
  have hw := DFunLike.congr_fun hφ (e.symm w)
  simpa [φ] using congrArg e hw

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsEdgeDistinguishable`. -/
theorem Iso.isEdgeDistinguishable_iff (e : G ≃g G') {d : Cardinal.{u}} :
    IsEdgeDistinguishable G d ↔ IsEdgeDistinguishable G' d :=
  ⟨Iso.isEdgeDistinguishable_imp e, Iso.isEdgeDistinguishable_imp e.symm⟩

/-- A simple graph is `1`-edge-distinguishable iff it is asymmetric. -/
theorem isEdgeDistinguishable_one_iff :
    IsEdgeDistinguishable G 1 ↔ IsAsymmetric G := by
  refine ⟨fun ⟨K, c, hK, hc⟩ ↦ isAsymmetric_iff_forall_eq_one.mpr fun φ ↦ ?_,
    fun hasym ↦ ⟨PUnit.{u + 1}, fun _ ↦ PUnit.unit, Cardinal.mk_punit,
      fun φ _ ↦ isAsymmetric_iff_forall_eq_one.mp hasym φ⟩⟩
  have hsub : Subsingleton K := Cardinal.le_one_iff_subsingleton.mp hK.le
  exact hc φ fun _ ↦ Subsingleton.elim _ _

/-- The **edge distinguishing index** $D'(G)$ of a simple graph `G`, valued in
`WithTop Cardinal.{u}` (`⊤` when no distinguishing edge labeling exists). -/
@[expose] noncomputable def distinguishingIndex (G : SimpleGraph V) : WithTop Cardinal.{u} :=
  ⨅ d ∈ {d : Cardinal.{u} | IsEdgeDistinguishable G d}, (d : WithTop Cardinal.{u})

/-- Definitional unfolding of `PaperLib.SimpleGraph.distinguishingIndex`. -/
lemma distinguishingIndex_def (G : SimpleGraph V) :
    distinguishingIndex G =
      ⨅ d ∈ {d : Cardinal.{u} | IsEdgeDistinguishable G d}, (d : WithTop Cardinal.{u}) := rfl

@[simp]
theorem distinguishingIndex_le_coe_iff {d : Cardinal.{u}} :
    distinguishingIndex G ≤ (d : WithTop Cardinal.{u}) ↔ IsEdgeDistinguishable G d := by
  refine ⟨fun hle ↦ ?_, fun hd ↦ biInf_le _ hd⟩
  let S : Set Cardinal.{u} := {k | IsEdgeDistinguishable G k}
  rcases S.eq_empty_or_nonempty with hempty | hne
  · have htop : distinguishingIndex G = ⊤ := by simp [distinguishingIndex_def, S, hempty]
    rw [htop, top_le_iff] at hle
    exact absurd hle (WithTop.coe_ne_top (a := d))
  · have hd₀ : sInf S ∈ S := csInf_mem hne
    have hmin : ((sInf S : Cardinal.{u}) : WithTop Cardinal.{u}) ≤ distinguishingIndex G :=
      le_iInf₂ fun k hk ↦ WithTop.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) hk)
    exact hd₀.mono (WithTop.coe_le_coe.mp (hmin.trans hle))

/-- Natural-number upper bound characterization of `PaperLib.SimpleGraph.distinguishingIndex`. -/
theorem distinguishingIndex_le_ofNat_iff (n : ℕ) :
    distinguishingIndex G ≤ n ↔ IsEdgeDistinguishable G n := by
  rw [← WithTop.coe_natCast, distinguishingIndex_le_coe_iff]

/-- Exhibiting a distinguishing edge labeling with colors in `Fin n` bounds
`distinguishingIndex G` above by `n`. -/
theorem distinguishingIndex_le_of_exists_fin {n : ℕ} (c : G.EdgeLabeling (Fin n))
    (hc : EdgeLabeling.IsDistinguishing c) : distinguishingIndex G ≤ n :=
  (distinguishingIndex_le_ofNat_iff (G := G) n).mpr
    ⟨ULift.{u} (Fin n), c.compRight ULift.up, by simp,
      EdgeLabeling.IsDistinguishing.compRight_of_injective hc ULift.up_injective⟩

/-- Graph isomorphisms preserve the edge distinguishing index. -/
theorem Iso.distinguishingIndex_eq (e : G ≃g G') :
    distinguishingIndex G = distinguishingIndex G' := by
  simp only [distinguishingIndex_def, Iso.isEdgeDistinguishable_iff e]

private lemma swap_sym2_of_isolatedEdge [DecidableEq V] {u v : V}
    (hu : G.neighborSet u = {v}) (hv : G.neighborSet v = {u}) {x y : V} (hxy : G.Adj x y) :
    Sym2.map (Equiv.swap u v) s(x, y) = s(x, y) := by
  by_cases hxu : x = u
  · subst hxu
    have hyv : y = v := Set.mem_singleton_iff.mp (hu ▸ hxy)
    subst hyv
    simp [Sym2.eq_swap]
  · by_cases hxv : x = v
    · subst hxv
      have hyu : y = u := Set.mem_singleton_iff.mp (hv ▸ hxy)
      subst hyu
      simp [Sym2.eq_swap]
    · have hyu : y ≠ u := fun hy ↦ hxv (Set.mem_singleton_iff.mp (hu ▸ (hy ▸ hxy.symm)))
      have hyv : y ≠ v := fun hy ↦ hxu (Set.mem_singleton_iff.mp (hv ▸ (hy ▸ hxy.symm)))
      simp [Equiv.swap_apply_of_ne_of_ne hxu hxv, Equiv.swap_apply_of_ne_of_ne hyu hyv]

private lemma swap_adj_of_isolatedEdge [DecidableEq V] {u v : V}
    (hu : G.neighborSet u = {v}) (hv : G.neighborSet v = {u}) {x y : V} (hxy : G.Adj x y) :
    G.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
  rw [← mem_edgeSet] at hxy ⊢
  change Sym2.map (Equiv.swap u v) s(x, y) ∈ G.edgeSet
  rwa [swap_sym2_of_isolatedEdge hu hv hxy]

/-- **Kalinowski–Pilśniak Existence Criterion**: a simple graph `G` admits a distinguishing edge
labeling ($D'(G) \ne \top$) if and only if `G` has no isolated edge ($K_2$ component) and at most
one isolated vertex. -/
theorem distinguishingIndex_ne_top_iff :
    distinguishingIndex G ≠ ⊤ ↔
      ¬HasIsolatedEdge G ∧ Subsingleton {v : V // G.neighborSet v = ∅} := by
  classical
  refine ⟨fun hne ↦ ?_, fun ⟨hniso, hsub⟩ ↦ ?_⟩
  · obtain ⟨d, hd_eq⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨K, c, _, hc⟩ := (distinguishingIndex_le_coe_iff (G := G)).mp hd_eq.symm.le
    refine ⟨?_, ⟨?_⟩⟩
    · rintro ⟨u, v, hadj, hu, hv⟩
      let φ : G ≃g G :=
        { toEquiv := Equiv.swap u v
          map_rel_iff' := fun {x y} ↦
            ⟨fun h ↦ by simpa [Equiv.swap_apply_self] using swap_adj_of_isolatedEdge hu hv h,
              swap_adj_of_isolatedEdge hu hv⟩ }
      have hp : EdgeLabeling.PreservedBy c φ := by
        rintro ⟨e, he⟩; congr 1; ext1
        induction e using Sym2.inductionOn with
        | _ x y => exact swap_sym2_of_isolatedEdge hu hv he
      have hvu : v = u := by simpa [φ] using DFunLike.congr_fun (hc φ hp) u
      exact hadj.ne hvu.symm
    · rintro ⟨u, hu⟩ ⟨v, hv⟩
      ext
      by_contra huv
      have hnot_adj : ∀ {x y : V}, G.Adj x y → x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v := fun {x y} hxy ↦
        ⟨by rintro rfl; exact Set.notMem_empty y (hu ▸ hxy),
          by rintro rfl; exact Set.notMem_empty y (hv ▸ hxy),
          by rintro rfl; exact Set.notMem_empty x (hu ▸ hxy.symm),
          by rintro rfl; exact Set.notMem_empty x (hv ▸ hxy.symm)⟩
      have hswap : ∀ {x y : V}, G.Adj x y → G.Adj (Equiv.swap u v x) (Equiv.swap u v y) := by
        intro x y hxy
        obtain ⟨h1, h2, h3, h4⟩ := hnot_adj hxy
        rwa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      let φ : G ≃g G :=
        { toEquiv := Equiv.swap u v
          map_rel_iff' := ⟨fun h ↦ by simpa [Equiv.swap_apply_self] using hswap h, hswap⟩ }
      have hp : EdgeLabeling.PreservedBy c φ := by
        rintro ⟨e, he⟩; congr 1; ext1
        induction e using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨h1, h2, h3, h4⟩ := hnot_adj he
          simp [φ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
      have hvu : v = u := by simpa [φ] using DFunLike.congr_fun (hc φ hp) u
      exact huv hvu.symm
  · let cid : G.EdgeLabeling G.edgeSet := id
    have hid : EdgeLabeling.IsDistinguishing cid := by
      intro φ hp
      have hedge : ∀ {a b : V}, G.Adj a b → (φ a = a ∧ φ b = b) ∨ (φ a = b ∧ φ b = a) := by
        intro a b hab
        have heq := congrArg Subtype.val (hp ⟨s(a, b), hab⟩)
        simpa [cid, Hom.mapEdgeSet, Sym2.eq_iff] using heq
      ext x
      rcases (G.neighborSet x).eq_empty_or_nonempty with hx0 | ⟨y, hxy⟩
      · have hφx0 : G.neighborSet (φ x) = ∅ := by
          rw [← φ.image_neighborSet, hx0, Set.image_empty]
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨φ x, hφx0⟩ ⟨x, hx0⟩)
      · rcases hedge hxy with ⟨hφx, _⟩ | ⟨hφx, hφy⟩
        · exact hφx
        · exfalso
          apply hniso
          refine ⟨x, y, hxy, ?_, ?_⟩
          · ext z
            simp only [mem_neighborSet, Set.mem_singleton_iff]
            refine ⟨fun hxz ↦ ?_, fun hzy ↦ hzy ▸ hxy⟩
            rcases hedge hxz with ⟨hφx', _⟩ | ⟨hφx', _⟩
            · exact absurd (hφx.symm.trans hφx') hxy.ne.symm
            · exact (hφx.symm.trans hφx').symm
          · ext w
            simp only [mem_neighborSet, Set.mem_singleton_iff]
            refine ⟨fun hyw ↦ ?_, fun hwx ↦ hwx ▸ hxy.symm⟩
            rcases hedge hyw with ⟨hφy', _⟩ | ⟨hφy', _⟩
            · exact absurd (hφy.symm.trans hφy') hxy.ne
            · exact (hφy.symm.trans hφy').symm
    have hle : distinguishingIndex G ≤ (#G.edgeSet : WithTop Cardinal.{u}) :=
      (distinguishingIndex_le_coe_iff (G := G)).mpr ⟨G.edgeSet, cid, rfl, hid⟩
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle

/-- The edge distinguishing index of `G` is `0` iff `V` is a subsingleton (`|V| ≤ 1`). -/
theorem distinguishingIndex_eq_zero_iff :
    distinguishingIndex G = 0 ↔ Subsingleton V := by
  have h0 : distinguishingIndex G = 0 ↔ IsEdgeDistinguishable G 0 :=
    ⟨fun hz ↦ (distinguishingIndex_le_coe_iff (G := G)).mp (by simp [hz]),
      fun hd ↦ le_antisymm (by simpa using (distinguishingIndex_le_coe_iff (G := G)).mpr hd)
        (by simp)⟩
  refine ⟨fun hz ↦ ?_, fun hsub ↦ h0.mpr ?_⟩
  · obtain ⟨K, c, hK, _⟩ := h0.mp hz
    have hK_empty : IsEmpty K := Cardinal.mk_eq_zero_iff.mp hK
    have hno_adj : ∀ v : V, G.neighborSet v = ∅ := fun v ↦ by
      ext w
      simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun hadj ↦ hK_empty.false (c ⟨s(v, w), hadj⟩)
    have hne_top : distinguishingIndex G ≠ ⊤ := by rw [hz]; exact WithTop.zero_ne_top
    have hsub_iso := ((distinguishingIndex_ne_top_iff (G := G)).mp hne_top).2
    exact ⟨fun u v ↦
      congrArg Subtype.val (@Subsingleton.elim _ hsub_iso ⟨u, hno_adj u⟩ ⟨v, hno_adj v⟩)⟩
  · have hedge_empty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      induction e using Sym2.inductionOn with
      | _ u v => exact he.ne (Subsingleton.elim u v)⟩
    exact ⟨ULift.{u} Empty, fun e ↦ (hedge_empty.false e).elim, by simp,
      fun φ _ ↦ by ext v; exact Subsingleton.elim _ _⟩

/-- Every graph on at least two vertices has edge distinguishing index at least `1`. -/
theorem one_le_distinguishingIndex [Nontrivial V] :
    1 ≤ distinguishingIndex G := by
  refine le_iInf₂ fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hz : distinguishingIndex G = 0 :=
      le_antisymm (by simpa using (distinguishingIndex_le_coe_iff (G := G)).mpr hd) (by simp)
    exact not_subsingleton V ((distinguishingIndex_eq_zero_iff (G := G)).mp hz)
  exact (WithTop.coe_one (α := Cardinal.{u})) ▸
    WithTop.coe_le_coe.mpr (Cardinal.one_le_iff_ne_zero.mpr hd0)

/-- On a vertex type with at least two vertices, the edge distinguishing index equals `1` iff `G`
is asymmetric. -/
theorem distinguishingIndex_eq_one_iff [Nontrivial V] :
    distinguishingIndex G = 1 ↔ IsAsymmetric G := by
  refine ⟨fun h1 ↦ (isEdgeDistinguishable_one_iff (G := G)).mp ?_,
    fun hasym ↦ le_antisymm ?_ (one_le_distinguishingIndex (G := G))⟩
  · exact (distinguishingIndex_le_coe_iff (G := G)).mp (by simp [h1])
  · exact (distinguishingIndex_le_coe_iff (G := G)).mpr
      ((isEdgeDistinguishable_one_iff (G := G)).mpr hasym)

/-- If `G` contains an asymmetric spanning subgraph `F ≤ G`, then $D'(G) \le 2$: coloring edges of
`F` with `1` and remaining edges of `G` with `0` forces every color-preserving automorphism of `G`
to restrict to an automorphism of `F`. -/
theorem distinguishingIndex_le_two_of_le_of_isAsymmetric {F : SimpleGraph V} (hle : F ≤ G)
    (hasym : IsAsymmetric F) : distinguishingIndex G ≤ 2 := by
  classical
  let c : G.EdgeLabeling (Fin 2) :=
    _root_.SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if F.Adj u v then 1 else 0)
      (by intro u v _; simp [F.adj_comm])
  have hc_step : ∀ {θ : G ≃g G}, EdgeLabeling.PreservedBy c θ →
      ∀ {u v : V}, F.Adj u v → F.Adj (θ u) (θ v) := by
    intro θ hθ u v hF
    have hG : G.Adj u v := hle hF
    have hget := EdgeLabeling.preservedBy_iff_get.mp hθ hG
    simp only [c, _root_.SimpleGraph.EdgeLabeling.get_mk, hF, ↓reduceIte] at hget
    by_contra hnF
    simp only [hnF, ↓reduceIte] at hget
    exact Fin.zero_ne_one hget
  have hc : EdgeLabeling.IsDistinguishing c := by
    intro φ hp
    let ψ : F ≃g F :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := fun {u v} ↦
          ⟨fun h ↦ by simpa using hc_step (EdgeLabeling.PreservedBy.symm hp) h,
            fun h ↦ hc_step hp h⟩ }
    have hψ : ψ = 1 := isAsymmetric_iff_forall_eq_one.mp hasym ψ
    ext v
    exact DFunLike.congr_fun hψ v
  exact (distinguishingIndex_le_of_exists_fin (G := G) c hc).trans_eq (by norm_cast)

end Distinguishing

/-! ### 4. Concrete Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Positive subsingleton witness: the edgeless graph on `Unit` has $D'(K_1) = 0$. -/
theorem distinguishingIndex_bot_unit :
    distinguishingIndex (⊥ : SimpleGraph Unit) = 0 :=
  distinguishingIndex_eq_zero_iff.mpr inferInstance

/-- Obstruction witness (isolated edge): $D'(K_2) = \top$. -/
theorem distinguishingIndex_top_fin_two :
    distinguishingIndex (⊤ : SimpleGraph (Fin 2)) = ⊤ := by
  by_contra hne
  have hniso := ((distinguishingIndex_ne_top_iff (G := (⊤ : SimpleGraph (Fin 2)))).mp hne).1
  refine hniso ⟨0, 1, by decide, ?_, ?_⟩
  · ext x; fin_cases x <;> simp
  · ext x; fin_cases x <;> simp

/-- Obstruction witness (two isolated vertices): $D'(\overline{K_2}) = \top$. -/
theorem distinguishingIndex_bot_fin_two :
    distinguishingIndex (⊥ : SimpleGraph (Fin 2)) = ⊤ := by
  by_contra hne
  have hsub := ((distinguishingIndex_ne_top_iff (G := (⊥ : SimpleGraph (Fin 2)))).mp hne).2
  have heq : (0 : Fin 2) = 1 :=
    congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨0, by simp⟩ ⟨1, by simp⟩)
  exact absurd heq (by decide)

/-- Positive nontrivial witness: the 3-vertex path graph $P_3$ satisfies $D'(P_3) = 2$. -/
theorem distinguishingIndex_pathGraph_three :
    distinguishingIndex (pathGraph 3) = 2 := by
  let c : (pathGraph 3).EdgeLabeling (Fin 2) :=
    _root_.SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ if u.val + v.val = 1 then 0 else 1)
      (by intro u v _; simp [Nat.add_comm])
  have hc : EdgeLabeling.IsDistinguishing c := by
    intro φ hp
    have h01 : (pathGraph 3).Adj 0 1 := by decide
    have h12 : (pathGraph 3).Adj 1 2 := by decide
    have hφ01 : (pathGraph 3).Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr h01
    have hφ12 : (pathGraph 3).Adj (φ 1) (φ 2) := φ.map_adj_iff.mpr h12
    have hne02 : φ 0 ≠ φ 2 := φ.injective.ne (by decide)
    have hget := EdgeLabeling.preservedBy_iff_get.mp hp h01
    simp only [c, _root_.SimpleGraph.EdgeLabeling.get_mk] at hget
    have habd : φ 0 = 0 ∧ φ 1 = 1 ∧ φ 2 = 2 := by
      revert hφ01 hφ12 hne02 hget
      generalize φ 0 = a; generalize φ 1 = b; generalize φ 2 = d
      fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
    refine RelIso.ext fun x ↦ ?_
    fin_cases x
    · exact habd.1
    · exact habd.2.1
    · exact habd.2.2
  have hle2 : distinguishingIndex (pathGraph 3) ≤ (2 : ℕ) :=
    distinguishingIndex_le_of_exists_fin (G := pathGraph 3) c hc
  have hnot_asym : ¬IsAsymmetric (pathGraph 3) := fun h ↦ by
    have hrev := DFunLike.congr_fun (isAsymmetric_iff_forall_eq_one.mp h
      (TauCeti.pathGraphRevIso 3)) 0
    simp at hrev
  have hne1 : distinguishingIndex (pathGraph 3) ≠ 1 :=
    mt (distinguishingIndex_eq_one_iff (G := pathGraph 3)).mp hnot_asym
  have hge1 : 1 ≤ distinguishingIndex (pathGraph 3) := one_le_distinguishingIndex (G := pathGraph 3)
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (WithTop.natCast_ne_top 2) hle2)
  rw [← hd] at hle2 hge1 hne1 ⊢
  have hd2 : d ≤ 2 := WithTop.coe_le_coe.mp (by simpa [WithTop.coe_ofNat] using hle2)
  have hd1 : 1 ≤ d := WithTop.coe_le_coe.mp (by simpa using hge1)
  have hd_ne1 : d ≠ 1 := fun h1 ↦ hne1 (by simp [h1])
  obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp (hd2.trans_lt (Cardinal.natCast_lt_aleph0 (n := 2)))
  have hk2 : k ≤ 2 ∧ 1 ≤ k ∧ k ≠ 1 :=
    ⟨by exact_mod_cast hd2, by exact_mod_cast hd1, fun hk ↦ hd_ne1 (by exact_mod_cast hk)⟩
  obtain rfl : k = 2 := by omega
  simp

end Witnesses

end PaperLib.SimpleGraph
