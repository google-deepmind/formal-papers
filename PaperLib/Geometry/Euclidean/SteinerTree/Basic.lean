/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.Geometry.Euclidean.FermatTorricelli

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Euclidean Steiner Trees: Definitions, Convex Hull Containment, and Local Angles

This module develops the foundational structural theory of Euclidean Steiner trees on finite
terminal configurations `P : Finset E` in real inner product spaces `E`, proved under standard
Lean axioms:

1. **Metric Steiner trees and fixed-topology realizations**:
   `PaperLib.EuclideanGeometry.SteinerTree` (finite vertex superset `vertices ⊇ P` equipped with a
   tree `graph : SimpleGraph ↥vertices`), Steiner point set `steinerPoints`, vertex degree
   `vertexDegree`, total Euclidean length `cost`, optimal and full predicates (`IsOptimal`,
   `IsFull`), candidate-optimal `120°` degree-`3` trees (`IsCandidateOptimal`), infimal Steiner and
   spanning-tree costs (`infSteinerCost`, `infSpanningTreeCost`, `steinerRatio`), and fixed-topology
   realizations (`evalPlacement`, `topologyLength`, `IsMinTopology`).
2. **Pruning, degree-count bounds, and existence of optimal Steiner trees**:
   metric pruning of degree-`≤ 2` Steiner vertices without increasing cost
   (`exists_pruned_steinerTree_le_cost`), the `n - 2` upper bound on the number of degree-`≥ 3`
   Steiner points (`card_steinerPoints_le_of_three_le_degree`), the equivalence between `IsFull`
   and all terminals having degree `1` on degree-`3` Steiner trees
   (`isFull_iff_forall_terminal_vertexDegree_eq_one`), Hilbert projection onto
   `convexHull ℝ (P : Set E)` in arbitrary real inner product spaces, existence of minimal
   fixed-topology realizations (`exists_isMinTopology`), existence of globally optimal Euclidean
   Steiner trees (`exists_isOptimal_steinerTree`), and convex-hull containment
   (`vertices_subset_convexHull`, `steinerPoints_subset_convexHull`).
3. **Jarník–Kössler and Gilbert–Pollak local angle, degree, and coplanarity theorems**:
   the `2π / 3` (`120°`) wedge theorem at every vertex of a cost-minimizing Steiner tree
   (`two_pi_div_three_le_angle`), the universal degree-`≤ 3` bound (`vertexDegree_le_three`),
   exact degree `3`, `2π / 3` angles, balanced unit-vector equilibrium, and coplanarity at every
   Steiner point (`vertexDegree_eq_three_of_notMem`,
   `angle_eq_two_pi_div_three_of_isCandidateOptimal`,
   `coplanar_insert_neighbors_of_isCandidateOptimal`, `IsOptimal.isCandidateOptimal`), and the
   nonnegative inner-product terminal leaf criterion (`vertexDegree_eq_one_of_inner_nonneg`).

## Main definitions

* `PaperLib.EuclideanGeometry.edgeLength`: symmetric metric edge length along a vertex map.
* `PaperLib.EuclideanGeometry.SteinerTree`: a Steiner tree connecting a finite terminal set `P`.
* `PaperLib.EuclideanGeometry.SteinerTree.steinerPoints`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertexDegree`,
  `PaperLib.EuclideanGeometry.SteinerTree.cost`,
  `PaperLib.EuclideanGeometry.SteinerTree.IsOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.IsFull`,
  `PaperLib.EuclideanGeometry.SteinerTree.IsCandidateOptimal`.
* `PaperLib.EuclideanGeometry.infSteinerCost`, `PaperLib.EuclideanGeometry.infSpanningTreeCost`,
  `PaperLib.EuclideanGeometry.steinerRatio`.
* `PaperLib.EuclideanGeometry.evalPlacement`, `PaperLib.EuclideanGeometry.topologyLength`,
  `PaperLib.EuclideanGeometry.IsMinTopology`.

## Main results

* `PaperLib.EuclideanGeometry.exists_spanning_steinerTree`,
  `PaperLib.EuclideanGeometry.exists_pruned_steinerTree_le_cost`,
  `PaperLib.EuclideanGeometry.SteinerTree.card_steinerPoints_le_of_three_le_degree`,
  `PaperLib.EuclideanGeometry.SteinerTree.isFull_iff_forall_terminal_vertexDegree_eq_one`.
* `PaperLib.EuclideanGeometry.exists_isMinTopology`,
  `PaperLib.EuclideanGeometry.exists_isOptimal_steinerTree`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertices_subset_convexHull`,
  `PaperLib.EuclideanGeometry.SteinerTree.steinerPoints_subset_convexHull`.
* `PaperLib.EuclideanGeometry.SteinerTree.two_pi_div_three_le_angle`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertexDegree_le_three_of_angle`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertexDegree_le_three`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertexDegree_eq_three_of_notMem`,
  `PaperLib.EuclideanGeometry.SteinerTree.IsOptimal.isCandidateOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.card_steinerPoints_le_of_isOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.sum_unitVec_and_angle_of_isCandidateOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.angle_eq_two_pi_div_three_of_isCandidateOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.exists_pos_neighbor_combo_of_isCandidateOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.coplanar_insert_neighbors_of_isCandidateOptimal`,
  `PaperLib.EuclideanGeometry.SteinerTree.vertexDegree_eq_one_of_inner_nonneg`.

## References

* [V. Jarník and M. Kössler, *O minimálních grafech, obsahujících n daných bodů*][JarnikKossler1934]
  (1934), Časopis pro pěstování matematiky a fysiky 63(8), 223–235.
* [E. N. Gilbert and H. O. Pollak, *Steiner minimal trees*][GilbertPollak1968] (1968),
  SIAM Journal on Applied Mathematics 16(1), 1–29, doi:10.1137/0116001.
* [F. K. Hwang, D. S. Richards, and P. Winter, *The Steiner Tree Problem*][HwangRichardsWinter1992]
  (1992), Annals of Discrete Mathematics 53, North-Holland, ISBN 978-0-444-89098-6.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (CC BY 4.0).

## Tags

Euclidean Steiner tree, Steiner point, Fermat-Torricelli point, Steiner ratio, convex hull
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

noncomputable section

namespace PaperLib

namespace EuclideanGeometry

/-! ### 1. Metric Steiner Trees, Degrees, Cost, and Pruning -/

section MetricSteinerTree

variable {E : Type*} [PseudoMetricSpace E]

/-- Symmetric edge length functional induced by `dist` along a vertex map `f : V → E`. -/
def edgeLength {V : Type*} (f : V → E) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (f u) (f v), fun u v ↦ dist_comm (f u) (f v)⟩ e

@[simp]
theorem edgeLength_mk {V : Type*} (f : V → E) (u v : V) :
    edgeLength f s(u, v) = dist (f u) (f v) := by
  rfl

/-- Every edge length is nonnegative. -/
theorem edgeLength_nonneg {V : Type*} (f : V → E) (e : Sym2 V) :
    0 ≤ edgeLength f e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

/-- A Steiner tree on a finite set of terminals `P : Finset E` consists of a finite vertex set
`vertices ⊇ P` in the ambient space `E` together with a tree `graph` on `↥vertices`. -/
structure SteinerTree (P : Finset E) where
  /-- Total finite set of vertices (terminals and Steiner points) in `E`. -/
  vertices : Finset E
  /-- Every terminal in `P` belongs to `vertices`. -/
  subset_vertices : P ⊆ vertices
  /-- Simple graph structure on `↥vertices`. -/
  graph : SimpleGraph ↥vertices
  /-- Proof that `graph` is connected and acyclic. -/
  isTree : graph.IsTree

namespace SteinerTree

variable {P : Finset E}

section PureGraph

omit [PseudoMetricSpace E]

/-- The finite set of Steiner points `T.vertices \ P` of a Steiner tree `T`. -/
def steinerPoints (T : SteinerTree P) : Finset E := by
  classical exact T.vertices \ P

/-- Membership characterization of `SteinerTree.steinerPoints`. -/
theorem mem_steinerPoints {T : SteinerTree P} {x : E} :
    x ∈ T.steinerPoints ↔ x ∈ T.vertices ∧ x ∉ P := by
  classical simp [steinerPoints]

/-- Set-difference characterization of `SteinerTree.steinerPoints`. -/
theorem steinerPoints_eq_sdiff [DecidableEq E] (T : SteinerTree P) :
    T.steinerPoints = T.vertices \ P := by
  ext x; simp [mem_steinerPoints]

/-- The total vertex count decomposes as `P.card + T.steinerPoints.card`. -/
theorem card_vertices_eq_add (T : SteinerTree P) :
    T.vertices.card = P.card + T.steinerPoints.card := by
  classical
  rw [steinerPoints, add_comm, Finset.card_sdiff_add_card_eq_card T.subset_vertices]

/-- Degree of a vertex `v : ↥T.vertices` in `T.graph`. -/
def vertexDegree (T : SteinerTree P) (v : ↥T.vertices) : ℕ := by
  classical exact T.graph.degree v

/-- Classical graph-degree expansion of `SteinerTree.vertexDegree`. -/
theorem vertexDegree_eq_degree (T : SteinerTree P) (v : ↥T.vertices) :
    T.vertexDegree v = (by classical exact T.graph.degree v) := by rfl

/-- `vertexDegree` equals the `Set.ncard` of `T.graph.neighborSet v`. -/
theorem vertexDegree_eq_ncard_neighborSet (T : SteinerTree P) (v : ↥T.vertices) :
    T.vertexDegree v = (T.graph.neighborSet v).ncard := by
  classical
  have hncard : (T.graph.neighborFinset v).card = (T.graph.neighborSet v).ncard := by
    rw [← Set.ncard_coe_finset, T.graph.coe_neighborFinset]
  rw [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree, hncard]

end PureGraph

/-- Total Euclidean length of all edges in `T`. -/
def cost (T : SteinerTree P) : ℝ := by
  classical exact ∑ e ∈ T.graph.edgeFinset, edgeLength (Subtype.val : ↥T.vertices → E) e

/-- Edge-sum expansion of `SteinerTree.cost`. -/
theorem cost_eq_sum (T : SteinerTree P) :
    T.cost = (by
      classical
      exact ∑ e ∈ T.graph.edgeFinset, edgeLength (Subtype.val : ↥T.vertices → E) e) := by rfl

/-- The cost of any Steiner tree is nonnegative. -/
theorem cost_nonneg (T : SteinerTree P) : 0 ≤ T.cost := by
  classical exact Finset.sum_nonneg fun e _ ↦ edgeLength_nonneg _ e

/-- A Steiner tree `T` is *optimal* if it globally minimizes `cost` among all Steiner trees on `P`
and contains no degree-`2` Steiner points subdividing an edge. -/
@[expose]
def IsOptimal (T : SteinerTree P) : Prop :=
  (∀ T' : SteinerTree P, T.cost ≤ T'.cost) ∧
    ∀ v : ↥T.vertices, (v : E) ∉ P → T.vertexDegree v ≠ 2

/-- Characterization of `SteinerTree.IsOptimal`. -/
theorem isOptimal_iff (T : SteinerTree P) :
    T.IsOptimal ↔
      (∀ T' : SteinerTree P, T.cost ≤ T'.cost) ∧
        ∀ v : ↥T.vertices, (v : E) ∉ P → T.vertexDegree v ≠ 2 := by rfl

section DegreeCounting

omit [PseudoMetricSpace E]

/-- A Steiner tree `T` on `P` (`2 ≤ P.card`) is *full* if it has `P.card - 2` Steiner points. -/
@[expose]
def IsFull (T : SteinerTree P) : Prop :=
  2 ≤ P.card ∧ T.steinerPoints.card = P.card - 2

/-- Characterization of `SteinerTree.IsFull`. -/
theorem isFull_iff (T : SteinerTree P) :
    T.IsFull ↔ 2 ≤ P.card ∧ T.steinerPoints.card = P.card - 2 := by rfl

/-- Every Steiner tree has a nonempty vertex set. -/
theorem vertices_nonempty (T : SteinerTree P) : T.vertices.Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := T.isTree.connected.nonempty
  exact ⟨v, hv⟩

/-- Handshaking identity on a Steiner tree: the sum of vertex degrees is `2 * (|V| - 1)`. -/
theorem sum_vertexDegree_eq (T : SteinerTree P) :
    ∑ v : ↥T.vertices, T.vertexDegree v = 2 * (T.vertices.card - 1) := by
  classical
  have hcard : T.graph.edgeFinset.card + 1 = Fintype.card ↥T.vertices := T.isTree.card_edgeFinset
  have hhs : ∑ v : ↥T.vertices, T.graph.degree v = 2 * T.graph.edgeFinset.card :=
    T.graph.sum_degrees_eq_twice_card_edges
  simp only [vertexDegree, hhs, Fintype.card_coe] at hcard ⊢
  omega

/-- Every vertex of a Steiner tree on at least two vertices has degree at least `1`. -/
theorem one_le_vertexDegree_of_two_le_card (T : SteinerTree P) (hcard : 2 ≤ T.vertices.card)
    (v : ↥T.vertices) : 1 ≤ T.vertexDegree v := by
  classical
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne hcard (v : E)
  let u' : ↥T.vertices := ⟨u, hu⟩
  have hne : v ≠ u' := fun h ↦ huv (congrArg Subtype.val h).symm
  obtain ⟨p⟩ := T.isTree.connected v u'
  have hwalk : ∀ (a b : ↥T.vertices), T.graph.Walk a b → a ≠ b → 1 ≤ T.vertexDegree a := by
    intro a b wk hab
    cases wk with
    | nil => exact (hab rfl).elim
    | @cons _ w _ hadj _ =>
      rw [vertexDegree, ← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (T.graph.mem_neighborFinset _ _).mpr hadj⟩
  exact hwalk v u' p hne

private lemma terminal_steiner_partition [DecidableEq E] (T : SteinerTree P) :
    let TP : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∈ P
    let TS : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∉ P
    (Finset.univ : Finset ↥T.vertices) = TP ∪ TS ∧
      Disjoint TP TS ∧ TP.card = P.card ∧ TS.card = T.steinerPoints.card := by
  intro TP TS
  have hpart : (Finset.univ : Finset ↥T.vertices) = TP ∪ TS := by ext v; simp [TP, TS, em]
  have hdisj : Disjoint TP TS := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hTP_card : TP.card = P.card :=
    Finset.card_bij (fun v _ ↦ (v : E)) (fun _ hv ↦ (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun p hp ↦
        ⟨⟨p, T.subset_vertices hp⟩, by simp [TP, hp], rfl⟩
  have h1 := congrArg Finset.card hpart
  rw [Finset.card_univ, Fintype.card_coe, Finset.card_union_of_disjoint hdisj,
    hTP_card, T.card_vertices_eq_add] at h1
  exact ⟨hpart, hdisj, hTP_card, by omega⟩

/-- In any Steiner tree on `P` (`2 ≤ P.card`) whose Steiner points all have degree at least `3`,
there are at most `P.card - 2` Steiner points. -/
theorem card_steinerPoints_le_of_three_le_degree (T : SteinerTree P) (hP : 2 ≤ P.card)
    (hdeg : ∀ s : ↥T.vertices, (s : E) ∉ P → 3 ≤ T.vertexDegree s) :
    T.steinerPoints.card ≤ P.card - 2 := by
  classical
  have hV : 2 ≤ T.vertices.card := hP.trans (Finset.card_le_card T.subset_vertices)
  have hsum := T.sum_vertexDegree_eq
  let TP : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∈ P
  let TS : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∉ P
  obtain ⟨hpart, hdisj, hTP_card, hTS_card⟩ :
      (Finset.univ : Finset ↥T.vertices) = TP ∪ TS ∧
        Disjoint TP TS ∧ TP.card = P.card ∧ TS.card = T.steinerPoints.card :=
    T.terminal_steiner_partition
  have hlowP : P.card ≤ ∑ v ∈ TP, T.vertexDegree v := by
    calc P.card = ∑ _ ∈ TP, 1 := by simp [← hTP_card]
      _ ≤ ∑ v ∈ TP, T.vertexDegree v :=
        Finset.sum_le_sum fun v _ ↦ T.one_le_vertexDegree_of_two_le_card hV v
  have hlowS : 3 * T.steinerPoints.card ≤ ∑ v ∈ TS, T.vertexDegree v := by
    calc 3 * T.steinerPoints.card = ∑ _ ∈ TS, 3 := by simp [← hTS_card, Nat.mul_comm]
      _ ≤ ∑ v ∈ TS, T.vertexDegree v :=
        Finset.sum_le_sum fun v hv ↦ hdeg v (Finset.mem_filter.mp hv).2
  rw [hpart, Finset.sum_union hdisj, T.card_vertices_eq_add] at hsum
  omega

/-- On a Steiner tree with `2 ≤ P.card` whose Steiner points all have degree `3`, `T` is full if
and only if every terminal has degree `1`. -/
theorem isFull_iff_forall_terminal_vertexDegree_eq_one (T : SteinerTree P) (hP : 2 ≤ P.card)
    (hdeg : ∀ s : ↥T.vertices, (s : E) ∉ P → T.vertexDegree s = 3) :
    T.IsFull ↔ ∀ v : ↥T.vertices, (v : E) ∈ P → T.vertexDegree v = 1 := by
  classical
  have hV : 2 ≤ T.vertices.card := hP.trans (Finset.card_le_card T.subset_vertices)
  have hsum := T.sum_vertexDegree_eq
  let TP : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∈ P
  let TS : Finset ↥T.vertices := Finset.univ.filter fun v : ↥T.vertices ↦ (v : E) ∉ P
  obtain ⟨hpart, hdisj, hTP_card, hTS_card⟩ :
      (Finset.univ : Finset ↥T.vertices) = TP ∪ TS ∧
        Disjoint TP TS ∧ TP.card = P.card ∧ TS.card = T.steinerPoints.card :=
    T.terminal_steiner_partition
  have hsumS : ∑ v ∈ TS, T.vertexDegree v = 3 * T.steinerPoints.card := by
    calc ∑ v ∈ TS, T.vertexDegree v = ∑ _ ∈ TS, 3 :=
          Finset.sum_congr rfl fun v hv ↦ hdeg v (Finset.mem_filter.mp hv).2
      _ = 3 * T.steinerPoints.card := by simp [← hTS_card, Nat.mul_comm]
  rw [hpart, Finset.sum_union hdisj, hsumS, T.card_vertices_eq_add] at hsum
  rw [isFull_iff]
  constructor
  · rintro ⟨_, hfull⟩ v hvP
    have hsumP : ∑ u ∈ TP, T.vertexDegree u = ∑ _ ∈ TP, 1 := by
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hTP_card]; omega
    have hvTP : v ∈ TP := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvP⟩
    by_contra hne
    have hgt : 1 < T.vertexDegree v :=
      lt_of_le_of_ne (T.one_le_vertexDegree_of_two_le_card hV v) (Ne.symm hne)
    have hlt : ∑ _ ∈ TP, 1 < ∑ u ∈ TP, T.vertexDegree u :=
      Finset.sum_lt_sum (fun u _ ↦ T.one_le_vertexDegree_of_two_le_card hV u) ⟨v, hvTP, hgt⟩
    omega
  · intro hall
    refine ⟨hP, ?_⟩
    have hsumP : ∑ u ∈ TP, T.vertexDegree u = P.card := by
      calc ∑ u ∈ TP, T.vertexDegree u = ∑ _ ∈ TP, 1 :=
            Finset.sum_congr rfl fun u hu ↦ hall u (Finset.mem_filter.mp hu).2
        _ = P.card := by simp [hTP_card]
    omega

end DegreeCounting

end SteinerTree

/-- Infimal Steiner tree cost over all Steiner trees connecting `P`. -/
@[expose]
def infSteinerCost (P : Finset E) : ℝ :=
  sInf (Set.range (SteinerTree.cost (P := P)))

/-- Infimal spanning-tree cost over all trees whose vertex set is `P` (zero Steiner points). -/
@[expose]
def infSpanningTreeCost (P : Finset E) : ℝ :=
  sInf {c : ℝ | ∃ T : SteinerTree P, T.vertices = P ∧ T.cost = c}

/-- Infimum characterization of `infSpanningTreeCost`. -/
theorem infSpanningTreeCost_eq_sInf (P : Finset E) :
    infSpanningTreeCost P = sInf {c : ℝ | ∃ T : SteinerTree P, T.vertices = P ∧ T.cost = c} := by
  rfl

/-- The Steiner ratio `infSteinerCost P / infSpanningTreeCost P` of a terminal configuration `P`. -/
@[expose]
def steinerRatio (P : Finset E) : ℝ :=
  infSteinerCost P / infSpanningTreeCost P

/-- Extract a spanning tree `T ≤ H` from any finite connected simple graph `H`. -/
private lemma exists_spanning_isTree_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.Connected) : ∃ T : SimpleGraph W, T ≤ H ∧ T.IsTree := by
  classical
  cases nonempty_fintype W
  let S : Finset (SimpleGraph W) := Finset.univ.filter fun G : SimpleGraph W ↦ G ≤ H ∧ G.Connected
  have hmem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H, le_rfl, hH⟩
  obtain ⟨T, hTS, hmin⟩ := S.exists_minimal ⟨H, hmem⟩
  obtain ⟨_, hTH, hTconn⟩ := Finset.mem_filter.mp hTS
  refine ⟨T, hTH, SimpleGraph.isTree_of_minimal_connected ⟨hTconn, fun G hG hGT ↦ ?_⟩⟩
  have hGS : G ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGT.trans hTH, hG⟩
  exact hmin hGS hGT

/-- Push a finite connected graph `G : SimpleGraph W` forward along a vertex map `f : W → E` whose
image contains `P`, yielding a `SteinerTree P` of cost at most the `G`-edge length sum. -/
private lemma exists_steinerTree_of_graph_map {W : Type*} [Fintype W] {P : Finset E}
    (G : SimpleGraph W) (hG : G.Connected) (f : W → E)
    (hP : ∀ p ∈ P, ∃ w : W, f w = p) :
    ∃ T : SteinerTree P,
      (∀ x ∈ T.vertices, ∃ w : W, f w = x) ∧
      T.vertices.card ≤ Fintype.card W ∧
      T.cost ≤ (by classical exact ∑ e ∈ G.edgeFinset, edgeLength f e) := by
  classical
  let V : Finset E := Finset.univ.image f
  have hPV : P ⊆ V := fun p hp ↦ by
    obtain ⟨w, rfl⟩ := hP p hp
    exact Finset.mem_image_of_mem f (Finset.mem_univ w)
  let φ : W → ↥V := fun w ↦ ⟨f w, Finset.mem_image_of_mem f (Finset.mem_univ w)⟩
  let H : SimpleGraph ↥V :=
    SimpleGraph.fromRel fun a b ↦ ∃ u v : W, G.Adj u v ∧ φ u = a ∧ φ v = b
  have hH_adj : ∀ {u v : W}, G.Adj u v → φ u ≠ φ v → H.Adj (φ u) (φ v) := fun {u v} huv hne ↦
    ⟨hne, Or.inl ⟨u, v, huv, rfl, rfl⟩⟩
  have hH_reach : ∀ u v : W, G.Reachable u v → H.Reachable (φ u) (φ v) := by
    intro u v hreach
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      by_cases heq : φ a = φ b
      · rwa [heq]
      · exact (SimpleGraph.Adj.reachable (hH_adj hab heq)).trans ih
  have hH_conn : H.Connected := by
    obtain ⟨w₀⟩ := hG.nonempty
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨φ w₀⟩ }
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp a.property
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp b.property
    have hφu : φ u = a := Subtype.ext hu
    have hφv : φ v = b := Subtype.ext hv
    rw [← hφu, ← hφv]
    exact hH_reach u v (hG u v)
  obtain ⟨T_G, hTG_le, hTG_tree⟩ := exists_spanning_isTree_le hH_conn
  have hpre : ∀ e' ∈ H.edgeFinset,
      ∃ e ∈ G.edgeFinset, Sym2.map φ e = e' ∧
        edgeLength (Subtype.val : ↥V → E) e' = edgeLength f e := by
    intro e' he'
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he'
      obtain ⟨_, hrel⟩ := (SimpleGraph.fromRel_adj _ _ _).mp he'
      rcases hrel with ⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩
      · refine ⟨s(u, v), G.mem_edgeFinset.mpr huv, rfl, rfl⟩
      · refine ⟨s(v, u), G.mem_edgeFinset.mpr huv.symm, rfl, rfl⟩
  choose ψ hψ_mem hψ_map hψ_len using fun e' : ↥H.edgeFinset ↦ hpre e'.val e'.property
  have hH_sum : ∑ e' ∈ H.edgeFinset, edgeLength (Subtype.val : ↥V → E) e' ≤
      ∑ e ∈ G.edgeFinset, edgeLength f e := by
    obtain ⟨w₀⟩ := hG.nonempty
    let g : Sym2 ↥V → Sym2 W := fun e' ↦ if h : e' ∈ H.edgeFinset then ψ ⟨e', h⟩ else s(w₀, w₀)
    have hg_eq : ∀ e' (he' : e' ∈ H.edgeFinset), g e' = ψ ⟨e', he'⟩ :=
      fun _ he' ↦ by simp only [g, he', ↓reduceDIte]
    have hg_inj : Set.InjOn g (H.edgeFinset : Set (Sym2 ↥V)) := fun e₁ h₁ e₂ h₂ heq ↦ by
      have h12 : ψ ⟨e₁, h₁⟩ = ψ ⟨e₂, h₂⟩ := by rwa [hg_eq e₁ h₁, hg_eq e₂ h₂] at heq
      exact (hψ_map ⟨e₁, h₁⟩).symm.trans (by rw [h12]; exact hψ_map ⟨e₂, h₂⟩)
    have hg_sub : H.edgeFinset.image g ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      rw [hg_eq e' he']
      exact hψ_mem ⟨e', he'⟩
    calc ∑ e' ∈ H.edgeFinset, edgeLength (Subtype.val : ↥V → E) e'
        = ∑ e' ∈ H.edgeFinset, edgeLength f (g e') :=
          Finset.sum_congr rfl fun e' he' ↦ by rw [hg_eq e' he']; exact hψ_len ⟨e', he'⟩
      _ = ∑ e ∈ H.edgeFinset.image g, edgeLength f e := (Finset.sum_image hg_inj).symm
      _ ≤ ∑ e ∈ G.edgeFinset, edgeLength f e :=
          Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun e _ _ ↦ edgeLength_nonneg f e
  refine ⟨⟨V, hPV, T_G, hTG_tree⟩, ?_, Finset.card_image_le.trans (by simp), ?_⟩
  · intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨w, rfl⟩
  · simp only [SteinerTree.cost]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_mono hTG_le)
      fun e _ _ ↦ edgeLength_nonneg _ e).trans hH_sum

omit [PseudoMetricSpace E] in
/-- Every nonempty finite terminal set `P` admits a spanning tree (`vertices = P`). -/
theorem exists_spanning_steinerTree {P : Finset E} (hP : P.Nonempty) :
    ∃ T : SteinerTree P, T.vertices = P := by
  classical
  have _ : Nonempty ↥P := hP.to_subtype
  obtain ⟨G, _, hG⟩ := exists_spanning_isTree_le (SimpleGraph.connected_top (V := ↥P))
  exact ⟨⟨P, Finset.Subset.refl P, G, hG⟩, rfl⟩

/-- Single-step pruning of a Steiner vertex `s` of degree `1` or `2`: collapses `s` onto an adjacent
vertex without increasing `cost`, strictly decreasing `vertices.card` (and strictly decreasing
`cost` in a `MetricSpace` when `vertexDegree s = 1`). -/
private lemma prune_one_low_degree_steiner [DecidableEq E] {P : Finset E} (hP : P.Nonempty)
    (T : SteinerTree P) {s : ↥T.vertices} (hsP : (s : E) ∉ P) (hdeg : T.vertexDegree s < 3) :
    ∃ T' : SteinerTree P,
      T'.vertices ⊆ T.vertices.erase (s : E) ∧
      (T.vertexDegree s = 1 → ∃ u : ↥T.vertices, T.graph.Adj s u ∧
        T'.cost + dist (s : E) (u : E) ≤ T.cost) ∧
      T'.cost ≤ T.cost := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP
  have hcard2 : 2 ≤ T.vertices.card := by
    have hp₀V : p₀ ∈ T.vertices := T.subset_vertices hp₀
    have hne : (s : E) ≠ p₀ := fun h ↦ hsP (h ▸ hp₀)
    exact Finset.one_lt_card.mpr ⟨(s : E), s.property, p₀, hp₀V, hne⟩
  have h1 : 1 ≤ T.vertexDegree s := T.one_le_vertexDegree_of_two_le_card hcard2 s
  have hdeg12 : T.vertexDegree s = 1 ∨ T.vertexDegree s = 2 := by omega
  have hpos : 0 < (T.graph.neighborFinset s).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    change 1 ≤ T.graph.degree s at h1
    omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hpos
  have hsu : T.graph.Adj s u := (T.graph.mem_neighborFinset _ _).mp hu_mem
  have hus_ne : u ≠ s := T.graph.ne_of_adj hsu.symm
  let f : ↥T.vertices → E := fun x ↦ if x = s then (u : E) else (x : E)
  have hfP : ∀ p ∈ P, ∃ w : ↥T.vertices, f w = p := fun p hp ↦ by
    refine ⟨⟨p, T.subset_vertices hp⟩, ?_⟩
    have hne : (⟨p, T.subset_vertices hp⟩ : ↥T.vertices) ≠ s :=
      fun h ↦ hsP (congrArg Subtype.val h ▸ hp)
    simp [f, hne]
  obtain ⟨T', hT'_sub, _, hT'_cost⟩ :=
    exists_steinerTree_of_graph_map T.graph T.isTree.connected f hfP
  have hsub_erase : T'.vertices ⊆ T.vertices.erase (s : E) := fun x hx ↦ by
    obtain ⟨w, rfl⟩ := hT'_sub x hx
    by_cases hws : w = s
    · subst hws; exact Finset.mem_erase.mpr ⟨fun h ↦ hus_ne (Subtype.ext (by simpa [f] using h)),
        by simp [f]⟩
    · simp only [f, hws, ↓reduceIte]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hws (Subtype.ext h), w.property⟩
  have hkeep : ∀ {e : Sym2 ↥T.vertices}, e ∈ T.graph.edgeFinset →
      (∀ z ∈ T.graph.neighborFinset s, e ≠ s(s, z)) →
      edgeLength f e = edgeLength (Subtype.val : ↥T.vertices → E) e := by
    intro e he hnot
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      have has : a ≠ s := fun h ↦ hnot b ((T.graph.mem_neighborFinset _ _).mpr (h ▸ he)) (h ▸ rfl)
      have hbs : b ≠ s := fun h ↦
        hnot a ((T.graph.mem_neighborFinset _ _).mpr (h ▸ he.symm)) (h ▸ Sym2.eq_swap)
      simp [f, has, hbs]
  rcases hdeg12 with hdeg1 | hdeg2
  · have hc1 : (T.graph.neighborFinset s).card = 1 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr_eq : T.graph.neighborFinset s = {u} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hu_mem, fun _ hz ↦
        Finset.card_le_one_iff.mp hc1.le hz hu_mem⟩
    have he_mem : s(s, u) ∈ T.graph.edgeFinset := T.graph.mem_edgeFinset.mpr hsu
    have hsum_eq : ∑ e ∈ T.graph.edgeFinset, edgeLength f e + dist (s : E) (u : E) = T.cost := by
      simp only [SteinerTree.cost]
      rw [← Finset.add_sum_erase _ _ he_mem, ← Finset.add_sum_erase T.graph.edgeFinset _ he_mem,
        show edgeLength f s(s, u) = 0 by simp [f],
        Finset.sum_congr rfl fun e he ↦ hkeep (Finset.mem_erase.mp he).2 fun z hz ↦ by
          rw [hnbr_eq, Finset.mem_singleton] at hz; exact hz ▸ (Finset.mem_erase.mp he).1]
      simp only [edgeLength_mk]; ring
    refine ⟨T', hsub_erase, fun _ ↦ ⟨u, hsu, by linarith⟩,
      by linarith [(dist_nonneg : 0 ≤ dist (s : E) (u : E))]⟩
  · have hcard_nbr : (T.graph.neighborFinset s).card = 2 := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    obtain ⟨a, b, hab_ne, hnbr_ab⟩ := Finset.card_eq_two.mp hcard_nbr
    have hu_ab : u = a ∨ u = b := by simpa using (hnbr_ab ▸ hu_mem : u ∈ ({a, b} : Finset _))
    obtain ⟨w, hwu_ne, hnbr_uw⟩ : ∃ w : ↥T.vertices, u ≠ w ∧ T.graph.neighborFinset s = {u, w} := by
      rcases hu_ab with rfl | rfl
      · exact ⟨b, hab_ne, hnbr_ab⟩
      · exact ⟨a, hab_ne.symm, by rw [hnbr_ab, Finset.pair_comm]⟩
    have hsw : T.graph.Adj s w := (T.graph.mem_neighborFinset _ _).mp
      (hnbr_uw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have he1 : s(s, u) ∈ T.graph.edgeFinset := T.graph.mem_edgeFinset.mpr hsu
    have he_ne : s(s, w) ≠ s(s, u) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hwu_ne rfl
      · exact hus_ne rfl
    have he2 : s(s, w) ∈ T.graph.edgeFinset.erase s(s, u) :=
      Finset.mem_erase.mpr ⟨he_ne, T.graph.mem_edgeFinset.mpr hsw⟩
    have hsum_le : ∑ e ∈ T.graph.edgeFinset, edgeLength f e ≤ T.cost := by
      simp only [SteinerTree.cost]
      rw [← Finset.add_sum_erase _ _ he1, ← Finset.add_sum_erase _ _ he2,
        ← Finset.add_sum_erase T.graph.edgeFinset _ he1,
        ← Finset.add_sum_erase (T.graph.edgeFinset.erase s(s, u)) _ he2,
        show edgeLength f s(s, u) = 0 by simp [f],
        show edgeLength f s(s, w) = dist (u : E) (w : E) by simp [f, T.graph.ne_of_adj hsw.symm],
        Finset.sum_congr rfl fun e he ↦ hkeep (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2
          fun z hz ↦ by
            rw [hnbr_uw] at hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
            · rw [Finset.mem_singleton.mp hz']; exact (Finset.mem_erase.mp he).1]
      have htri : dist (u : E) (w : E) ≤ dist (s : E) (u : E) + dist (s : E) (w : E) := by
        simpa [dist_comm] using dist_triangle (u : E) (s : E) (w : E)
      simp only [edgeLength_mk]; linarith
    exact ⟨T', hsub_erase, fun _ ↦ by omega, hT'_cost.trans hsum_le⟩

/-- Any Steiner tree `T` on a nonempty terminal set `P` can be pruned without increasing `cost`
to a Steiner tree `T'` with `T'.vertices ⊆ T.vertices` whose Steiner points all have degree at
least `3`. -/
theorem exists_pruned_steinerTree_le_cost {P : Finset E} (hP : P.Nonempty) (T : SteinerTree P) :
    ∃ T' : SteinerTree P,
      T'.vertices ⊆ T.vertices ∧
      T'.cost ≤ T.cost ∧
      ∀ s : ↥T'.vertices, (s : E) ∉ P → 3 ≤ T'.vertexDegree s := by
  classical
  suffices ∀ n : ℕ, ∀ T₀ : SteinerTree P, T₀.vertices.card ≤ n →
      ∃ T' : SteinerTree P, T'.vertices ⊆ T₀.vertices ∧ T'.cost ≤ T₀.cost ∧
        ∀ s : ↥T'.vertices, (s : E) ∉ P → 3 ≤ T'.vertexDegree s by
    exact this T.vertices.card T le_rfl
  intro n
  induction n with
  | zero =>
    intro T₀ h0
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
      T₀.vertices_nonempty).elim
  | succ n ih =>
    intro T₀ hcard
    by_cases hall : ∀ s : ↥T₀.vertices, (s : E) ∉ P → 3 ≤ T₀.vertexDegree s
    · exact ⟨T₀, Finset.Subset.refl _, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨s, hsP, hlt⟩ := hall
      obtain ⟨T₁, hsub₁, _, hcost₁⟩ := prune_one_low_degree_steiner hP T₀ hsP hlt
      have hcard₁ : T₁.vertices.card ≤ n := by
        have h1 : T₁.vertices.card ≤ (T₀.vertices.erase (s : E)).card := Finset.card_le_card hsub₁
        have h2 : (T₀.vertices.erase (s : E)).card + 1 = T₀.vertices.card :=
          Finset.card_erase_add_one s.property
        omega
      obtain ⟨T', hsub', hcost', hall'⟩ := ih T₁ hcard₁
      exact ⟨T', hsub'.trans (hsub₁.trans (Finset.erase_subset _ _)), hcost'.trans hcost₁, hall'⟩

end MetricSteinerTree

/-! ### 2. Fixed-Topology Realizations, Convex Hull Projection, and Existence -/

section FixedTopologyAndExistence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluate a vertex of a fixed topology `↥P ⊕ S` in `E`, sending terminals `.inl p` to `(p : E)`
and Steiner labels `.inr s` to `x s`. -/
def evalPlacement (P : Finset E) {S : Type*} (x : S → E) : ↥P ⊕ S → E
  | .inl p => (p : E)
  | .inr s => x s

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp]
theorem evalPlacement_inl (P : Finset E) {S : Type*} (x : S → E) (p : ↥P) :
    evalPlacement P x (.inl p) = (p : E) := by rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
@[simp]
theorem evalPlacement_inr (P : Finset E) {S : Type*} (x : S → E) (s : S) :
    evalPlacement P x (.inr s) = x s := by rfl

/-- Total Euclidean length of a fixed-topology graph `G : SimpleGraph (↥P ⊕ S)` under Steiner
point placement `x : S → E`. -/
def topologyLength (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) (x : S → E) : ℝ := by
  classical exact ∑ e ∈ G.edgeFinset, edgeLength (evalPlacement P x) e

omit [InnerProductSpace ℝ E] in
/-- Edge-sum expansion of `topologyLength`. -/
theorem topologyLength_eq_sum (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) (x : S → E) :
    topologyLength P G x =
      (by classical exact ∑ e ∈ G.edgeFinset, edgeLength (evalPlacement P x) e) := by rfl

/-- A placement `x : S → E` is a *minimal realization* of topology `G` on `P` if it globally
minimizes `topologyLength P G`. -/
@[expose]
def IsMinTopology (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) (x : S → E) : Prop :=
  ∀ y : S → E, topologyLength P G x ≤ topologyLength P G y

omit [InnerProductSpace ℝ E] in
/-- Characterization of `IsMinTopology`. -/
theorem isMinTopology_iff (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) (x : S → E) :
    IsMinTopology P G x ↔ ∀ y : S → E, topologyLength P G x ≤ topologyLength P G y := by rfl

omit [InnerProductSpace ℝ E] in
/-- `topologyLength P G` is continuous as a function of `x : S → E`. -/
@[fun_prop]
theorem continuous_topologyLength (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) : Continuous (topologyLength P G) := by
  classical
  unfold topologyLength
  refine Finset.induction_on G.edgeFinset (by simpa using continuous_const) fun e s he ih ↦ ?_
  have he_cont : Continuous fun x : S → E ↦ edgeLength (evalPlacement P x) e := by
    induction e using Sym2.ind with
    | _ u v =>
      simp only [edgeLength_mk]
      have hu : Continuous fun x : S → E ↦ evalPlacement P x u := by
        cases u with | inl _ => exact continuous_const | inr s => exact continuous_apply s
      have hv : Continuous fun x : S → E ↦ evalPlacement P x v := by
        cases v with | inl _ => exact continuous_const | inr s => exact continuous_apply s
      exact Continuous.dist hu hv
  have hadd : (fun x : S → E ↦ ∑ e' ∈ insert e s, edgeLength (evalPlacement P x) e') =
      (fun x ↦ edgeLength (evalPlacement P x) e) +
        fun x ↦ ∑ e' ∈ s, edgeLength (evalPlacement P x) e' := by
    ext x; exact Finset.sum_insert he
  rw [hadd]
  exact he_cont.add ih

/-- Convexity inequality for `topologyLength P G` along segments in `S → E`. -/
theorem topologyLength_combo_le (P : Finset E) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) (x₁ x₂ : S → E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    topologyLength P G (a • x₁ + b • x₂) ≤
      a * topologyLength P G x₁ + b * topologyLength P G x₂ := by
  classical
  simp only [topologyLength, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeLength_mk]
    have hdiff : evalPlacement P (a • x₁ + b • x₂) u - evalPlacement P (a • x₁ + b • x₂) v =
        a • (evalPlacement P x₁ u - evalPlacement P x₁ v) +
          b • (evalPlacement P x₂ u - evalPlacement P x₂ v) := by
      rcases u with p | s₁ <;> rcases v with q | s₂ <;>
        simp only [evalPlacement_inl, evalPlacement_inr, Pi.add_apply, Pi.smul_apply]
      · rw [← add_smul, hab, one_smul]
      · calc (p : E) - (a • x₁ s₂ + b • x₂ s₂)
            = (a + b) • (p : E) - (a • x₁ s₂ + b • x₂ s₂) := by rw [hab, one_smul]
          _ = a • ((p : E) - x₁ s₂) + b • ((p : E) - x₂ s₂) := by module
      · calc (a • x₁ s₁ + b • x₂ s₁) - (q : E)
            = (a • x₁ s₁ + b • x₂ s₁) - (a + b) • (q : E) := by rw [hab, one_smul]
          _ = a • (x₁ s₁ - (q : E)) + b • (x₂ s₁ - (q : E)) := by module
      · module
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hdiff]
    calc ‖a • (evalPlacement P x₁ u - evalPlacement P x₁ v) +
            b • (evalPlacement P x₂ u - evalPlacement P x₂ v)‖
        ≤ ‖a • (evalPlacement P x₁ u - evalPlacement P x₁ v)‖ +
            ‖b • (evalPlacement P x₂ u - evalPlacement P x₂ v)‖ := norm_add_le _ _
      _ = a * ‖evalPlacement P x₁ u - evalPlacement P x₁ v‖ +
            b * ‖evalPlacement P x₂ u - evalPlacement P x₂ v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Orthogonal/metric projection onto the compact convex hull `convexHull ℝ (P : Set E)` of a
nonempty finite point set `P` in any real inner product space `E`. -/
private lemma exists_convexHull_projection {P : Finset E} (hP : P.Nonempty) :
    ∃ π : E → E,
      (∀ u : E, π u ∈ convexHull ℝ (P : Set E)) ∧
      (∀ u ∈ convexHull ℝ (P : Set E), π u = u) ∧
      (∀ u v : E, dist (π u) (π v) ≤ dist u v) ∧
      (∀ u v : E, u ∉ convexHull ℝ (P : Set E) → v ∈ convexHull ℝ (P : Set E) →
        dist (π u) (π v) < dist u v) := by
  let K : Set E := convexHull ℝ (P : Set E)
  have hK_ne : K.Nonempty := (Finset.coe_nonempty.mpr hP).convexHull
  have hK_comp : IsCompact K := P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hK_compl : IsComplete K := hK_comp.isComplete
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (P : Set E)
  choose π hπ_mem hπ_norm using exists_norm_eq_iInf_of_complete_convex hK_ne hK_compl hK_conv
  have hπ_inner : ∀ u : E, ∀ w ∈ K, ⟪u - π u, w - π u⟫ ≤ 0 := fun u ↦
    (norm_eq_iInf_iff_real_inner_le_zero hK_conv (hπ_mem u)).mp (hπ_norm u)
  have hπ_fix : ∀ u ∈ K, π u = u := by
    intro u hu
    have h1 := hπ_inner u u hu
    rw [real_inner_self_eq_norm_sq] at h1
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm h1 (sq_nonneg _))))).symm
  have hπ_lip : ∀ u v : E, dist (π u) (π v) ≤ dist u v := by
    intro u v
    have h1 : ⟪u - π u, π v - π u⟫ ≤ 0 := hπ_inner u (π v) (hπ_mem v)
    have h2 : ⟪v - π v, π u - π v⟫ ≤ 0 := hπ_inner v (π u) (hπ_mem u)
    have hsum : ⟪(u - v) - (π u - π v), π u - π v⟫ ≥ 0 := by
      have : (u - v) - (π u - π v) = (u - π u) - (v - π v) := by abel
      rw [this, inner_sub_left]
      have h1' : ⟪u - π u, π u - π v⟫ ≥ 0 := by
        have : π u - π v = -(π v - π u) := by abel
        rw [this, inner_neg_right]
        linarith
      linarith
    have hcs : ‖π u - π v‖ ^ 2 ≤ ⟪u - v, π u - π v⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hsum
      linarith
    have hle : ‖π u - π v‖ ^ 2 ≤ ‖u - v‖ * ‖π u - π v‖ :=
      hcs.trans (real_inner_le_norm (u - v) (π u - π v))
    rw [dist_eq_norm, dist_eq_norm]
    by_cases h0 : ‖π u - π v‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖π u - π v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hπ_strict : ∀ u v : E, u ∉ K → v ∈ K → dist (π u) (π v) < dist u v := by
    intro u v hu hv
    rw [hπ_fix v hv, dist_eq_norm, dist_eq_norm]
    have hne : u - π u ≠ 0 := fun h ↦ hu (sub_eq_zero.mp h ▸ hπ_mem u)
    have hpos : 0 < ‖u - π u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have h1 : ⟪u - π u, v - π u⟫ ≤ 0 := hπ_inner u v hv
    have hexp : ‖u - v‖ ^ 2 = ‖u - π u‖ ^ 2 + ‖π u - v‖ ^ 2 - 2 * ⟪u - π u, v - π u⟫ := by
      have : u - v = (u - π u) - (v - π u) := by abel
      rw [this, norm_sub_sq_real, norm_sub_rev (v) (π u)]
      ring
    have hsq_lt : ‖π u - v‖ ^ 2 < ‖u - v‖ ^ 2 := by linarith
    by_contra! hge
    have : ‖u - v‖ ^ 2 ≤ ‖π u - v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hge 2
    linarith [hsq_lt]
  exact ⟨π, hπ_mem, hπ_fix, hπ_lip, hπ_strict⟩

/-- Every fixed topology `G : SimpleGraph (↥P ⊕ S)` on a nonempty finite terminal set `P` admits a
minimal-length realization `x : S → E` with `x s ∈ convexHull ℝ (P : Set E)` for all `s : S`. -/
theorem exists_isMinTopology {P : Finset E} (hP : P.Nonempty) {S : Type*} [Fintype S]
    (G : SimpleGraph (↥P ⊕ S)) :
    ∃ x : S → E, IsMinTopology P G x ∧ ∀ s : S, x s ∈ convexHull ℝ (P : Set E) := by
  let K : Set E := convexHull ℝ (P : Set E)
  have hK_ne : K.Nonempty := (Finset.coe_nonempty.mpr hP).convexHull
  have hK_comp : IsCompact K := P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let KS : Set (S → E) := Set.univ.pi fun _ : S ↦ K
  have hKS_comp : IsCompact KS := isCompact_univ_pi fun _ ↦ hK_comp
  have hKS_ne : KS.Nonempty := ⟨fun _ ↦ hK_ne.some, fun _ _ ↦ hK_ne.some_mem⟩
  obtain ⟨x, hx_mem, hx_min⟩ :=
    hKS_comp.exists_isMinOn hKS_ne (continuous_topologyLength P G).continuousOn
  obtain ⟨π, hπ_mem, hπ_fix, hπ_lip, _⟩ := exists_convexHull_projection hP
  refine ⟨x, fun y ↦ ?_, fun s ↦ hx_mem s (Set.mem_univ s)⟩
  have hπy_mem : (fun s ↦ π (y s)) ∈ KS := fun s _ ↦ hπ_mem (y s)
  calc topologyLength P G x ≤ topologyLength P G (fun s ↦ π (y s)) := hx_min hπy_mem
    _ ≤ topologyLength P G y := by
      classical
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        simp only [edgeLength_mk]
        have heq_u : π (evalPlacement P y u) = evalPlacement P (fun s ↦ π (y s)) u := by
          cases u with
          | inl p => exact hπ_fix (p : E) (subset_convexHull ℝ (P : Set E) p.property)
          | inr s => rfl
        have heq_v : π (evalPlacement P y v) = evalPlacement P (fun s ↦ π (y s)) v := by
          cases v with
          | inl p => exact hπ_fix (p : E) (subset_convexHull ℝ (P : Set E) p.property)
          | inr s => rfl
        rw [← heq_u, ← heq_v]
        exact hπ_lip _ _

/-- **Gilbert–Pollak Convex Hull Theorem**: in any cost-minimizing Steiner tree `T` of a nonempty
terminal set `P`, every vertex of `T` lies in `convexHull ℝ (P : Set E)`. -/
theorem SteinerTree.vertices_subset_convexHull {P : Finset E} (hP : P.Nonempty)
    (T : SteinerTree P) (hmin : ∀ T' : SteinerTree P, T.cost ≤ T'.cost) :
    (T.vertices : Set E) ⊆ convexHull ℝ (P : Set E) := by
  classical
  obtain ⟨π, _, hπ_fix, hπ_lip, hπ_strict⟩ := exists_convexHull_projection hP
  intro z hz
  by_contra hz_not
  obtain ⟨p₀, hp₀⟩ := hP
  let z' : ↥T.vertices := ⟨z, hz⟩
  let p₀' : ↥T.vertices := ⟨p₀, T.subset_vertices hp₀⟩
  have hp₀_mem : (p₀' : E) ∈ convexHull ℝ (P : Set E) :=
    subset_convexHull ℝ (P : Set E) hp₀
  obtain ⟨walk⟩ := T.isTree.connected z' p₀'
  have hex_edge : ∃ u v : ↥T.vertices, T.graph.Adj u v ∧
      (u : E) ∉ convexHull ℝ (P : Set E) ∧ (v : E) ∈ convexHull ℝ (P : Set E) := by
    have hwalk : ∀ (a b : ↥T.vertices), T.graph.Walk a b →
        (a : E) ∉ convexHull ℝ (P : Set E) → (b : E) ∈ convexHull ℝ (P : Set E) →
        ∃ u v : ↥T.vertices, T.graph.Adj u v ∧
          (u : E) ∉ convexHull ℝ (P : Set E) ∧ (v : E) ∈ convexHull ℝ (P : Set E) := by
      intro a b wk ha hb
      induction wk with
      | nil => exact (ha hb).elim
      | @cons a b c hab _ ih =>
        by_cases hb' : (b : E) ∈ convexHull ℝ (P : Set E)
        · exact ⟨a, b, hab, ha, hb'⟩
        · exact ih hb' hb
    exact hwalk z' p₀' walk hz_not hp₀_mem
  obtain ⟨u₀, v₀, huv₀, hu₀_not, hv₀_in⟩ := hex_edge
  let f : ↥T.vertices → E := fun w ↦ π (w : E)
  have hfP : ∀ p ∈ P, ∃ w : ↥T.vertices, f w = p := fun p hp ↦
    ⟨⟨p, T.subset_vertices hp⟩, hπ_fix p (subset_convexHull ℝ (P : Set E) hp)⟩
  obtain ⟨T', _, _, hT'_cost⟩ :=
    exists_steinerTree_of_graph_map T.graph T.isTree.connected f hfP
  have hlt : ∑ e ∈ T.graph.edgeFinset, edgeLength f e < T.cost := by
    simp only [SteinerTree.cost]
    refine Finset.sum_lt_sum (fun e _ ↦ ?_) ⟨s(u₀, v₀), T.graph.mem_edgeFinset.mpr huv₀, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact hπ_lip (a : E) (b : E)
    · exact hπ_strict (u₀ : E) (v₀ : E) hu₀_not hv₀_in
  exact not_lt_of_ge (hmin T') (hT'_cost.trans_lt hlt)

/-- **Gilbert–Pollak Convex Hull Theorem (Steiner points)**: all Steiner points of any
cost-minimizing Steiner tree on a nonempty terminal set `P` lie in `convexHull ℝ (P : Set E)`. -/
theorem SteinerTree.steinerPoints_subset_convexHull {P : Finset E} (hP : P.Nonempty)
    (T : SteinerTree P) (hmin : ∀ T' : SteinerTree P, T.cost ≤ T'.cost) :
    (T.steinerPoints : Set E) ⊆ convexHull ℝ (P : Set E) := by
  intro s hs
  rw [Finset.mem_coe, SteinerTree.mem_steinerPoints] at hs
  exact T.vertices_subset_convexHull hP hmin hs.1

/-- **Existence of an optimal Euclidean Steiner tree**: every nonempty finite terminal set `P` in a
real inner product space `E` admits an optimal Steiner tree (`IsOptimal`, with every Steiner point
of degree at least `3` and inside `convexHull ℝ (P : Set E)`). -/
theorem exists_isOptimal_steinerTree {P : Finset E} (hP : P.Nonempty) :
    ∃ T : SteinerTree P, T.IsOptimal := by
  classical
  by_cases hcard : P.card < 2
  · have ⟨p₀, hp₀⟩ := hP
    have hP_eq : P = {p₀} := by
      have h1 : P.card = 1 := Nat.le_antisymm (by omega) (Finset.card_pos.mpr hP)
      obtain ⟨q, hPq⟩ := Finset.card_eq_one.mp h1
      subst hPq
      rw [Finset.mem_singleton.mp hp₀]
    obtain ⟨T₀, hT₀_V⟩ := exists_spanning_steinerTree hP
    have h0 : T₀.cost = 0 := by
      simp only [SteinerTree.cost]
      apply Finset.sum_eq_zero
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hu : (u : E) = p₀ := by simpa [hT₀_V, hP_eq] using u.property
        have hv : (v : E) = p₀ := by simpa [hT₀_V, hP_eq] using v.property
        exact (T₀.graph.ne_of_adj he (Subtype.ext (hu.trans hv.symm))).elim
    refine ⟨T₀, ⟨fun T' ↦ h0 ▸ T'.cost_nonneg, fun v hvP ↦ ?_⟩⟩
    exact (hvP (by simpa [hT₀_V] using v.property)).elim
  · push Not at hcard
    let TopIdx := Σ k : Fin (P.card - 1),
      {G : SimpleGraph (↥P ⊕ Fin k.val) // G.IsTree}
    obtain ⟨T_span, hT_span_V⟩ := exists_spanning_steinerTree hP
    let e_span : ↥T_span.vertices ≃ ↥P ⊕ Fin 0 :=
      { toFun := fun v ↦ .inl ⟨v.val, by
          let y : E := v.val; have h : y ∈ T_span.vertices := v.property; rwa [hT_span_V] at h⟩
        invFun := fun w ↦ match w with
          | .inl p => ⟨p.val, by
              let y : E := p.val; have h : y ∈ P := p.property; rwa [← hT_span_V] at h⟩
          | .inr i => i.elim0
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by cases w with | inl _ => rfl | inr i => exact i.elim0 }
    let G_span : SimpleGraph (↥P ⊕ Fin 0) := T_span.graph.comap e_span.symm
    have hG_span_tree : G_span.IsTree := by
      have hiso : G_span ≃g T_span.graph :=
        { toEquiv := e_span.symm
          map_rel_iff' := Iff.rfl }
      exact hiso.isTree_iff.mpr T_span.isTree
    have hpos_bound : 0 < P.card - 1 := by omega
    let idx₀ : TopIdx := ⟨⟨0, hpos_bound⟩, ⟨G_span, hG_span_tree⟩⟩
    have _ : Nonempty TopIdx := ⟨idx₀⟩
    let _ : Fintype TopIdx := inferInstance
    choose x_min hx_min _ using fun idx : TopIdx ↦ exists_isMinTopology hP idx.2.val
    obtain ⟨idx_opt, _, hidx_le⟩ :=
      (Finset.univ : Finset TopIdx).exists_min_image
        (fun idx : TopIdx ↦ topologyLength P idx.2.val (x_min idx)) ⟨idx₀, Finset.mem_univ idx₀⟩
    have hfP : ∀ p ∈ P, ∃ w : ↥P ⊕ Fin idx_opt.1.val,
        evalPlacement P (x_min idx_opt) w = p := fun p hp ↦ ⟨.inl ⟨p, hp⟩, rfl⟩
    obtain ⟨T_raw, _, _, hT_raw_cost⟩ :=
      exists_steinerTree_of_graph_map idx_opt.2.val idx_opt.2.property.connected
        (evalPlacement P (x_min idx_opt)) hfP
    obtain ⟨T_opt, _, hT_opt_le, hT_opt_deg⟩ := exists_pruned_steinerTree_le_cost hP T_raw
    refine ⟨T_opt, ⟨fun T' ↦ ?_, fun v hvP ↦ by have := hT_opt_deg v hvP; omega⟩⟩
    obtain ⟨T'', _, hT''_le, hT''_deg⟩ := exists_pruned_steinerTree_le_cost hP T'
    have hk_le : T''.steinerPoints.card ≤ P.card - 2 :=
      T''.card_steinerPoints_le_of_three_le_degree hcard hT''_deg
    have hk_lt : T''.steinerPoints.card < P.card - 1 := by omega
    let eS : ↥T''.steinerPoints ≃ Fin T''.steinerPoints.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe _)
    let φV : ↥T''.vertices ≃ ↥P ⊕ Fin T''.steinerPoints.card :=
      { toFun := fun v ↦
          if hv : (v : E) ∈ P then .inl ⟨(v : E), hv⟩
          else .inr (eS ⟨(v : E), T''.mem_steinerPoints.mpr ⟨v.property, hv⟩⟩)
        invFun := fun w ↦ match w with
          | .inl p => ⟨(p : E), T''.subset_vertices p.property⟩
          | .inr i => ⟨((eS.symm i) : E), (T''.mem_steinerPoints.mp (eS.symm i).property).1⟩
        left_inv := fun v ↦ by dsimp; split_ifs with hv <;> simp
        right_inv := fun w ↦ by
          cases w with
          | inl p => simp [p.property]
          | inr i => simp [(T''.mem_steinerPoints.mp (eS.symm i).property).2] }
    let G_iso : SimpleGraph (↥P ⊕ Fin T''.steinerPoints.card) := T''.graph.comap φV.symm
    have hiso'' : G_iso ≃g T''.graph := { toEquiv := φV.symm, map_rel_iff' := Iff.rfl }
    have hG_iso_tree : G_iso.IsTree := hiso''.isTree_iff.mpr T''.isTree
    let idx'' : TopIdx := ⟨⟨T''.steinerPoints.card, hk_lt⟩, ⟨G_iso, hG_iso_tree⟩⟩
    let y'' : Fin T''.steinerPoints.card → E := fun i ↦ ((eS.symm i) : E)
    have heval_eq : ∀ w, evalPlacement P y'' w = ((φV.symm w) : E) := fun w ↦ by
      cases w <;> rfl
    have hlen_eq : topologyLength P G_iso y'' = T''.cost := by
      simp only [topologyLength, SteinerTree.cost]
      refine Finset.sum_bij (fun e _ ↦ Sym2.map φV.symm e)
        (fun e he ↦ by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ a b => exact he)
        (fun _ _ _ _ h ↦ Sym2.map.injective φV.symm.injective h)
        (fun e he ↦ ⟨Sym2.map φV e, by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ a b => simpa [G_iso, φV.symm_apply_apply] using he,
          by simp [Sym2.map_map]⟩)
        (fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp [heval_eq])
    calc T_opt.cost ≤ T_raw.cost := hT_opt_le
      _ ≤ topologyLength P idx_opt.2.val (x_min idx_opt) := hT_raw_cost
      _ ≤ topologyLength P idx''.2.val (x_min idx'') := hidx_le idx'' (Finset.mem_univ idx'')
      _ ≤ topologyLength P G_iso y'' := hx_min idx'' y''
      _ = T''.cost := hlen_eq
      _ ≤ T'.cost := hT''_le

end FixedTopologyAndExistence

/-! ### 3. Local Angle, Degree, Coplanarity, and Leaf Constraints -/

section LocalStructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SteinerTree

/-- A Steiner tree `T` is *candidate-optimal* if every pair of distinct edges sharing a vertex
meets at angle at least `2π / 3` (`120°`) and every Steiner point has degree `3`. -/
@[expose]
def IsCandidateOptimal {P : Finset E} (T : SteinerTree P) : Prop :=
  (∀ v u w : ↥T.vertices, T.graph.Adj v u → T.graph.Adj v w → u ≠ w →
      2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E)) ∧
    ∀ s : ↥T.vertices, (s : E) ∉ P → T.vertexDegree s = 3

/-- Characterization of `SteinerTree.IsCandidateOptimal`. -/
theorem isCandidateOptimal_iff {P : Finset E} (T : SteinerTree P) :
    T.IsCandidateOptimal ↔
      (∀ v u w : ↥T.vertices, T.graph.Adj v u → T.graph.Adj v w → u ≠ w →
          2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E)) ∧
        ∀ s : ↥T.vertices, (s : E) ∉ P → T.vertexDegree s = 3 := by
  rfl

private lemma cos_two_pi_div_three_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_angle_le_neg_half_of_two_pi_div_three_le {x y z : E}
    (h : 2 * Real.pi / 3 ≤ ∠ x y z) :
    Real.cos (∠ x y z) ≤ -(1 / 2) := by
  rw [← cos_two_pi_div_three_eq]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _, _root_.EuclideanGeometry.angle_le_pi _ _ _⟩ h

/-- **Jarník–Kössler / Gilbert–Pollak `120°` Wedge Theorem**: in any cost-minimizing Steiner tree
`T`, any two distinct edges incident to a common vertex `v` include an angle of at least
`2π / 3`. -/
theorem two_pi_div_three_le_angle {P : Finset E} (T : SteinerTree P)
    (hmin : ∀ T' : SteinerTree P, T.cost ≤ T'.cost)
    {v u w : ↥T.vertices} (hvu : T.graph.Adj v u) (hvw : T.graph.Adj v w) (huw : u ≠ w) :
    2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E) := by
  classical
  by_contra! hlt
  have hvu_ne : (v : E) ≠ (u : E) := fun h ↦ T.graph.ne_of_adj hvu (Subtype.ext h)
  have hvw_ne : (v : E) ≠ (w : E) := fun h ↦ T.graph.ne_of_adj hvw (Subtype.ext h)
  have huw_ne : (u : E) ≠ (w : E) := fun h ↦ huw (Subtype.ext h)
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos (∠ (u : E) (v : E) (w : E)) := by
    rw [← cos_two_pi_div_three_eq]
    exact Real.strictAntiOn_cos
      ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _,
        le_of_lt (hlt.trans (by linarith [Real.pi_pos]))⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
  let p : Fin 3 → E := ![(v : E), (u : E), (w : E)]
  have hdistinct : ∀ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, p 0 ≠ p j := by
    intro j hj
    fin_cases j
    · simp at hj
    · exact hvu_ne
    · exact hvw_ne
  have hgt1 : 1 < ‖∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      (unitVec (p 0) (p j) : E)‖ := by
    have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [herase, Finset.sum_pair (by decide)]
    let e₁ : E := unitVec (v : E) (u : E)
    let e₂ : E := unitVec (v : E) (w : E)
    change 1 < ‖e₁ + e₂‖
    have he₁ : ‖e₁‖ = 1 := norm_unitVec hvu_ne
    have he₂ : ‖e₂‖ = 1 := norm_unitVec hvw_ne
    have hinner : ⟪e₁, e₂⟫ = Real.cos (∠ (u : E) (v : E) (w : E)) :=
      inner_unitVec_eq_cos_angle hvu_ne hvw_ne
    have hsq : 1 < ‖e₁ + e₂‖ ^ 2 := by
      rw [norm_add_sq_real, he₁, he₂, hinner]
      linarith
    nlinarith [norm_nonneg (e₁ + e₂)]
  have hnot_fermat := not_isFermatPoint_of_one_lt_norm_sum_unitVec
    (V := E) (P := E) p 0 hdistinct hgt1
  rw [isFermatPoint_iff] at hnot_fermat
  push Not at hnot_fermat
  obtain ⟨q, hq_lt⟩ := hnot_fermat
  simp only [fermatObjective_eq_sum, Fin.sum_univ_three, p,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_self, zero_add] at hq_lt
  let W := Option ↥T.vertices
  let f : W → E
    | none => q
    | some x => (x : E)
  let H : SimpleGraph W := SimpleGraph.fromRel fun a b ↦
    match a, b with
    | none, some x => x = v ∨ x = u ∨ x = w
    | some x, none => x = v ∨ x = u ∨ x = w
    | some x, some y => T.graph.Adj x y ∧ s(x, y) ≠ s(v, u) ∧ s(x, y) ≠ s(v, w)
    | none, none => False
  have hH_none : ∀ x : ↥T.vertices, x = v ∨ x = u ∨ x = w → H.Adj none (some x) :=
    fun x hx ↦ ⟨by simp, Or.inl hx⟩
  have hH_conn : H.Connected := by
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨none⟩ }
    have hsome : ∀ x y : ↥T.vertices, T.graph.Reachable x y → H.Reachable (some x) (some y) := by
      intro x y hr
      obtain ⟨walk⟩ := hr
      induction walk with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        by_cases h1 : s(x₁, x₂) = s(v, u)
        · rcases Sym2.eq_iff.mp h1 with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
          · rw [hx1]; rw [hx2] at ih
            exact ((hH_none v (Or.inl rfl)).symm.reachable.trans
              (hH_none u (Or.inr (Or.inl rfl))).reachable).trans ih
          · rw [hx1]; rw [hx2] at ih
            exact ((hH_none u (Or.inr (Or.inl rfl))).symm.reachable.trans
              (hH_none v (Or.inl rfl)).reachable).trans ih
        · by_cases h2 : s(x₁, x₂) = s(v, w)
          · rcases Sym2.eq_iff.mp h2 with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · rw [hx1]; rw [hx2] at ih
              exact ((hH_none v (Or.inl rfl)).symm.reachable.trans
                (hH_none w (Or.inr (Or.inr rfl))).reachable).trans ih
            · rw [hx1]; rw [hx2] at ih
              exact ((hH_none w (Or.inr (Or.inr rfl))).symm.reachable.trans
                (hH_none v (Or.inl rfl)).reachable).trans ih
          · have hne : (some x₁ : W) ≠ some x₂ :=
              fun h ↦ T.graph.ne_of_adj hadj (Option.some.inj h)
            have hadj' : H.Adj (some x₁) (some x₂) := ⟨hne, Or.inl ⟨hadj, h1, h2⟩⟩
            exact hadj'.reachable.trans ih
    have hnone_v : H.Reachable none (some v) := (hH_none v (Or.inl rfl)).reachable
    cases a with
    | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.refl _
      | some y => exact hnone_v.trans (hsome v y (T.isTree.connected v y))
    | some x =>
      cases b with
      | none => exact (hsome x v (T.isTree.connected x v)).trans hnone_v.symm
      | some y => exact hsome x y (T.isTree.connected x y)
  have hfP : ∀ p₀ ∈ P, ∃ z : W, f z = p₀ := fun p₀ hp₀ ↦
    ⟨some ⟨p₀, T.subset_vertices hp₀⟩, rfl⟩
  obtain ⟨T', _, _, hT'_cost⟩ := exists_steinerTree_of_graph_map H hH_conn f hfP
  let E_old : Finset (Sym2 ↥T.vertices) := (T.graph.edgeFinset.erase s(v, u)).erase s(v, w)
  let E_new : Finset (Sym2 W) :=
    insert s(none, some v) (insert s(none, some u) (insert s(none, some w)
      (E_old.image (Sym2.map Option.some))))
  have hH_sub : H.edgeFinset ⊆ E_new := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨hne, hrel⟩ := (SimpleGraph.fromRel_adj _ _ _).mp he
      cases a with
      | none =>
        cases b with
        | none => exact (hne rfl).elim
        | some y =>
          have hy : y = v ∨ y = u ∨ y = w := by rcases hrel with h | h <;> exact h
          rcases hy with rfl | rfl | rfl <;> simp [E_new]
      | some x =>
        cases b with
        | none =>
          have hx : x = v ∨ x = u ∨ x = w := by rcases hrel with h | h <;> exact h
          rcases hx with rfl | rfl | rfl <;> (rw [Sym2.eq_swap]; simp [E_new])
        | some y =>
          have hxy : T.graph.Adj x y ∧ s(x, y) ≠ s(v, u) ∧ s(x, y) ≠ s(v, w) := by
            rcases hrel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact ⟨h1, h2, h3⟩
            · exact ⟨h1.symm, fun h ↦ h2 (Sym2.eq_swap.trans h),
                fun h ↦ h3 (Sym2.eq_swap.trans h)⟩
          have hmem_old : s(x, y) ∈ E_old :=
            Finset.mem_erase.mpr ⟨hxy.2.2,
              Finset.mem_erase.mpr ⟨hxy.2.1, T.graph.mem_edgeFinset.mpr hxy.1⟩⟩
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨s(x, y), hmem_old, rfl⟩)))
  have he1 : s(v, u) ∈ T.graph.edgeFinset := T.graph.mem_edgeFinset.mpr hvu
  have he_ne : s(v, w) ≠ s(v, u) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact huw h.symm
    · exact T.graph.ne_of_adj hvu h
  have he2 : s(v, w) ∈ T.graph.edgeFinset.erase s(v, u) :=
    Finset.mem_erase.mpr ⟨he_ne, T.graph.mem_edgeFinset.mpr hvw⟩
  have hsum_old : ∑ e ∈ E_old.image (Sym2.map Option.some), edgeLength f e =
      T.cost - dist (v : E) (u : E) - dist (v : E) (w : E) := by
    rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ Sym2.map.injective (Option.some_injective _) h)]
    have heq_f : ∑ e ∈ E_old, edgeLength f (Sym2.map Option.some e) =
        ∑ e ∈ E_old, edgeLength (Subtype.val : ↥T.vertices → E) e := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ x y => rfl
    rw [heq_f]
    have hcost_split : T.cost = dist (v : E) (u : E) + dist (v : E) (w : E) +
        ∑ e ∈ E_old, edgeLength (Subtype.val : ↥T.vertices → E) e := by
      simp only [SteinerTree.cost, E_old]
      rw [← Finset.add_sum_erase _ _ he1, ← Finset.add_sum_erase _ _ he2]
      simp only [edgeLength_mk]; ring
    linarith
  have hins : ∀ (a : Sym2 W) (S₀ : Finset (Sym2 W)),
      ∑ e ∈ insert a S₀, edgeLength f e ≤ edgeLength f a + ∑ e ∈ S₀, edgeLength f e := by
    intro a S₀
    by_cases ha : a ∈ S₀
    · rw [Finset.insert_eq_of_mem ha]; linarith [edgeLength_nonneg f a]
    · rw [Finset.sum_insert ha]
  have hsum_new : ∑ e ∈ E_new, edgeLength f e ≤
      dist q (v : E) + dist q (u : E) + dist q (w : E) +
        ∑ e ∈ E_old.image (Sym2.map Option.some), edgeLength f e := by
    have h1 := hins s(none, some v)
      (insert s(none, some u) (insert s(none, some w) (E_old.image (Sym2.map Option.some))))
    have h2 := hins s(none, some u) (insert s(none, some w) (E_old.image (Sym2.map Option.some)))
    have h3 := hins s(none, some w) (E_old.image (Sym2.map Option.some))
    simp only [edgeLength_mk, f] at h1 h2 h3
    linarith
  have hH_lt : ∑ e ∈ H.edgeFinset, edgeLength f e < T.cost := by
    calc ∑ e ∈ H.edgeFinset, edgeLength f e
        ≤ ∑ e ∈ E_new, edgeLength f e :=
          Finset.sum_le_sum_of_subset_of_nonneg hH_sub fun e _ _ ↦ edgeLength_nonneg f e
      _ ≤ dist q (v : E) + dist q (u : E) + dist q (w : E) +
            (T.cost - dist (v : E) (u : E) - dist (v : E) (w : E)) := by
          rw [← hsum_old]; exact hsum_new
      _ < T.cost := by linarith
  have hT'_cost' : T'.cost ≤ ∑ e ∈ H.edgeFinset, edgeLength f e := by
    convert hT'_cost using 2
    ext e; simp [SimpleGraph.mem_edgeFinset]
  exact not_lt_of_ge (hmin T') (hT'_cost'.trans_lt hH_lt)

/-- In any Steiner tree whose incident edge pairs meet at angle at least `2π / 3`, every vertex has
degree at most `3`. -/
theorem vertexDegree_le_three_of_angle {P : Finset E} (T : SteinerTree P)
    (hang : ∀ v u w : ↥T.vertices, T.graph.Adj v u → T.graph.Adj v w → u ≠ w →
      2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E))
    (v : ↥T.vertices) : T.vertexDegree v ≤ 3 := by
  classical
  by_contra! hgt
  have h4 : 4 ≤ (T.graph.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    change 3 < T.graph.degree v at hgt
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h4
  let e : Fin 4 ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS_card)).symm
  let w : Fin 4 → ↥T.vertices := fun i ↦ (e i).val
  have hw_adj : ∀ i : Fin 4, T.graph.Adj v (w i) := fun i ↦
    (T.graph.mem_neighborFinset _ _).mp (hS_sub (e i).property)
  have hw_inj : Function.Injective w := fun i j h ↦ e.injective (Subtype.ext h)
  let u : Fin 4 → E := fun i ↦ unitVec (v : E) (w i : E)
  have hu_norm : ∀ i : Fin 4, ‖u i‖ = 1 := fun i ↦
    norm_unitVec (fun h ↦ T.graph.ne_of_adj (hw_adj i) (Subtype.ext h))
  have hu_inner : ∀ i j : Fin 4, i ≠ j → ⟪u i, u j⟫ ≤ -(1 / 2) := by
    intro i j hij
    have hvwi : (v : E) ≠ (w i : E) := fun h ↦ T.graph.ne_of_adj (hw_adj i) (Subtype.ext h)
    have hvwj : (v : E) ≠ (w j : E) := fun h ↦ T.graph.ne_of_adj (hw_adj j) (Subtype.ext h)
    rw [inner_unitVec_eq_cos_angle hvwi hvwj]
    exact cos_angle_le_neg_half_of_two_pi_div_three_le
      (hang v (w i) (w j) (hw_adj i) (hw_adj j) (fun h ↦ hij (hw_inj h)))
  have hnonneg : 0 ≤ ‖u 0 + u 1 + u 2 + u 3‖ ^ 2 := sq_nonneg _
  have hexp : ‖u 0 + u 1 + u 2 + u 3‖ ^ 2 =
      ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 +
        2 * (⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 0, u 3⟫ + ⟪u 1, u 2⟫ + ⟪u 1, u 3⟫ + ⟪u 2, u 3⟫) := by
    simp only [norm_add_sq_real, inner_add_left]
    ring
  rw [hexp, hu_norm 0, hu_norm 1, hu_norm 2, hu_norm 3] at hnonneg
  have h01 := hu_inner 0 1 (by decide)
  have h02 := hu_inner 0 2 (by decide)
  have h03 := hu_inner 0 3 (by decide)
  have h12 := hu_inner 1 2 (by decide)
  have h13 := hu_inner 1 3 (by decide)
  have h23 := hu_inner 2 3 (by decide)
  linarith

/-- Every vertex in a cost-minimizing Steiner tree has degree at most `3`. -/
theorem vertexDegree_le_three {P : Finset E} (T : SteinerTree P)
    (hmin : ∀ T' : SteinerTree P, T.cost ≤ T'.cost) (v : ↥T.vertices) :
    T.vertexDegree v ≤ 3 :=
  T.vertexDegree_le_three_of_angle (fun _ _ _ ↦ T.two_pi_div_three_le_angle hmin) v

/-- **Gilbert–Pollak Degree-`3` Theorem**: in an optimal Steiner tree `T` on a nonempty terminal
set `P`, every Steiner point has degree `3`. -/
theorem vertexDegree_eq_three_of_notMem {P : Finset E} (hP : P.Nonempty) (T : SteinerTree P)
    (hopt : T.IsOptimal) {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    T.vertexDegree s = 3 := by
  classical
  have ⟨p₀, hp₀⟩ := hP
  have hcard2 : 2 ≤ T.vertices.card := by
    have hne : (s : E) ≠ p₀ := fun h ↦ hsP (h ▸ hp₀)
    exact Finset.one_lt_card.mpr ⟨(s : E), s.property, p₀, T.subset_vertices hp₀, hne⟩
  have hge1 : 1 ≤ T.vertexDegree s := T.one_le_vertexDegree_of_two_le_card hcard2 s
  have hle3 : T.vertexDegree s ≤ 3 := T.vertexDegree_le_three hopt.1 s
  have hne2 : T.vertexDegree s ≠ 2 := hopt.2 s hsP
  have hne1 : T.vertexDegree s ≠ 1 := by
    intro h1
    obtain ⟨T', _, hdeg1_step, _⟩ := prune_one_low_degree_steiner hP T hsP (by omega)
    obtain ⟨u, hsu, hcost_add⟩ := hdeg1_step h1
    have hdist_pos : 0 < dist (s : E) (u : E) :=
      dist_pos.mpr (fun h ↦ T.graph.ne_of_adj hsu (Subtype.ext h))
    exact not_lt_of_ge (hopt.1 T') (by linarith)
  omega

/-- Every optimal Steiner tree on a nonempty terminal set `P` is candidate-optimal. -/
theorem IsOptimal.isCandidateOptimal {P : Finset E} (hP : P.Nonempty) {T : SteinerTree P}
    (hopt : T.IsOptimal) : T.IsCandidateOptimal :=
  ⟨fun _ _ _ ↦ T.two_pi_div_three_le_angle hopt.1,
    fun _ hs ↦ T.vertexDegree_eq_three_of_notMem hP hopt hs⟩

/-- **Gilbert–Pollak `n - 2` Steiner Point Bound**: an optimal Steiner tree on `P` (`2 ≤ P.card`)
contains at most `P.card - 2` Steiner points. -/
theorem card_steinerPoints_le_of_isOptimal {P : Finset E} (hP : 2 ≤ P.card) (T : SteinerTree P)
    (hopt : T.IsOptimal) : T.steinerPoints.card ≤ P.card - 2 := by
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  exact T.card_steinerPoints_le_of_three_le_degree hP fun s hs ↦
    (T.vertexDegree_eq_three_of_notMem hne hopt hs).ge

/-- At any Steiner point `s` of a candidate-optimal Steiner tree `T`, the unit direction vectors to
its three neighbors sum to `0`,
  and every pair of distinct incident edges meets at angle `2π / 3`. -/
theorem sum_unitVec_and_angle_of_isCandidateOptimal {P : Finset E} {T : SteinerTree P}
    (hcand : T.IsCandidateOptimal) {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    (by
      classical
      exact ∑ w ∈ T.graph.neighborFinset s, (unitVec (s : E) (w : E) : E)) = (0 : E) ∧
      ∀ u w : ↥T.vertices, T.graph.Adj s u → T.graph.Adj s w → u ≠ w →
        ∠ (u : E) (s : E) (w : E) = 2 * Real.pi / 3 := by
  classical
  have hcard3 : (T.graph.neighborFinset s).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hcand.2 s hsP
  let e : Fin 3 ≃ ↥(T.graph.neighborFinset s) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hcard3)).symm
  let w : Fin 3 → ↥T.vertices := fun i ↦ (e i).val
  have hw_adj : ∀ i : Fin 3, T.graph.Adj s (w i) := fun i ↦
    (T.graph.mem_neighborFinset _ _).mp (e i).property
  have hw_inj : Function.Injective w := fun i j h ↦ e.injective (Subtype.ext h)
  let u : Fin 3 → E := fun i ↦ unitVec (s : E) (w i : E)
  have hsw_ne : ∀ i : Fin 3, (s : E) ≠ (w i : E) := fun i h ↦
    T.graph.ne_of_adj (hw_adj i) (Subtype.ext h)
  have hu_norm : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦
    norm_unitVec (hsw_ne i)
  have hu_le : ∀ i j : Fin 3, i ≠ j → ⟪u i, u j⟫ ≤ -(1 / 2) := fun i j hij ↦ by
    rw [inner_unitVec_eq_cos_angle (hsw_ne i) (hsw_ne j)]
    exact cos_angle_le_neg_half_of_two_pi_div_three_le
      (hcand.1 s (w i) (w j) (hw_adj i) (hw_adj j) (fun h ↦ hij (hw_inj h)))
  have h01 := hu_le 0 1 (by decide)
  have h02 := hu_le 0 2 (by decide)
  have h12 := hu_le 1 2 (by decide)
  have hnonneg : 0 ≤ ‖u 0 + u 1 + u 2‖ ^ 2 := sq_nonneg _
  have hexp : ‖u 0 + u 1 + u 2‖ ^ 2 =
      3 + 2 * (⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 1, u 2⟫) := by
    calc ‖u 0 + u 1 + u 2‖ ^ 2
        = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 + 2 * (⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 1, u 2⟫) := by
            simp only [norm_add_sq_real, inner_add_left]; ring
      _ = 3 + 2 * (⟪u 0, u 1⟫ + ⟪u 0, u 2⟫ + ⟪u 1, u 2⟫) := by
            rw [hu_norm 0, hu_norm 1, hu_norm 2]; ring
  have hsum_zero : u 0 + u 1 + u 2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h01_eq : ⟪u 0, u 1⟫ = -(1 / 2) := by linarith
  have h02_eq : ⟪u 0, u 2⟫ = -(1 / 2) := by linarith
  have h12_eq : ⟪u 1, u 2⟫ = -(1 / 2) := by linarith
  have hfin_sum : ∑ z ∈ T.graph.neighborFinset s,
      (unitVec (s : E) (z : E) : E) = u 0 + u 1 + u 2 := by
    rw [← Finset.sum_coe_sort (T.graph.neighborFinset s)]
    calc ∑ z : ↥(T.graph.neighborFinset s),
          (unitVec (s : E) (z.val : E) : E)
        = ∑ i : Fin 3, u i :=
          (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = u 0 + u 1 + u 2 := Fin.sum_univ_three u
  refine ⟨hfin_sum.trans hsum_zero, fun a b hsa hsb hab ↦ ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, w i = a :=
    ⟨e.symm ⟨a, (T.graph.mem_neighborFinset _ _).mpr hsa⟩, by simp [w]⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, w j = b :=
    ⟨e.symm ⟨b, (T.graph.mem_neighborFinset _ _).mpr hsb⟩, by simp [w]⟩
  have hij : i ≠ j := fun h ↦ hab (by rw [← hi, ← hj, h])
  have heq_ij : ⟪u i, u j⟫ = -(1 / 2) := by
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
    all_goals first | exact (hij rfl).elim | exact h01_eq | exact h02_eq | exact h12_eq |
      (rw [real_inner_comm]; first | exact h01_eq | exact h02_eq | exact h12_eq)
  rw [← hi, ← hj]
  have hcos_eq : Real.cos (∠ (w i : E) (s : E) (w j : E)) = Real.cos (2 * Real.pi / 3) := by
    rw [← inner_unitVec_eq_cos_angle (hsw_ne i) (hsw_ne j),
      cos_two_pi_div_three_eq]
    exact heq_ij
  exact Real.injOn_cos
    ⟨_root_.EuclideanGeometry.angle_nonneg _ _ _, _root_.EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos_eq

/-- At any Steiner point `s` of a candidate-optimal Steiner tree `T`, every pair of distinct
incident edges meets at exact angle `2π / 3`. -/
theorem angle_eq_two_pi_div_three_of_isCandidateOptimal {P : Finset E} {T : SteinerTree P}
    (hcand : T.IsCandidateOptimal) {s u w : ↥T.vertices} (hsP : (s : E) ∉ P)
    (hsu : T.graph.Adj s u) (hsw : T.graph.Adj s w) (huw : u ≠ w) :
    ∠ (u : E) (s : E) (w : E) = 2 * Real.pi / 3 :=
  (T.sum_unitVec_and_angle_of_isCandidateOptimal hcand hsP).2 u w hsu hsw huw

/-- Every Steiner point `s` of a candidate-optimal Steiner tree `T` is a strict convex combination
of its three neighbors in `T`, with positive weights proportional to inverse edge lengths. -/
theorem exists_pos_neighbor_combo_of_isCandidateOptimal {P : Finset E} {T : SteinerTree P}
    (hcand : T.IsCandidateOptimal) {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    ∃ α : ↥T.vertices → ℝ,
      (∀ w : ↥T.vertices, T.graph.Adj s w → 0 < α w) ∧
      (∀ w : ↥T.vertices, ¬ T.graph.Adj s w → α w = 0) ∧
      ∑ w : ↥T.vertices, α w = 1 ∧
      ∑ w : ↥T.vertices, α w • (w : E) = (s : E) := by
  classical
  have hsum0 := (T.sum_unitVec_and_angle_of_isCandidateOptimal hcand hsP).1
  let N : Finset ↥T.vertices := T.graph.neighborFinset s
  have hN_card : N.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hcand.2 s hsP
  have hN_pos : ∀ w ∈ N, 0 < (dist (s : E) (w : E))⁻¹ := fun w hw ↦
    inv_pos.mpr (dist_pos.mpr fun h ↦
      T.graph.ne_of_adj ((T.graph.mem_neighborFinset _ _).mp hw) (Subtype.ext h))
  let D : ℝ := ∑ w ∈ N, (dist (s : E) (w : E))⁻¹
  have hD_pos : 0 < D :=
    Finset.sum_pos hN_pos (Finset.card_pos.mp (by omega))
  let α : ↥T.vertices → ℝ := fun w ↦
    if T.graph.Adj s w then (dist (s : E) (w : E))⁻¹ / D else 0
  refine ⟨α, fun w hw ↦ ?_, fun w hw ↦ by simp [α, hw], ?_, ?_⟩
  · simp only [α, hw, ↓reduceIte]
    exact div_pos (hN_pos w ((T.graph.mem_neighborFinset _ _).mpr hw)) hD_pos
  · have hsub : ∑ w : ↥T.vertices, α w = ∑ w ∈ N, (dist (s : E) (w : E))⁻¹ / D := by
      rw [← Finset.sum_subset (Finset.subset_univ N)]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hadj : T.graph.Adj s w := (T.graph.mem_neighborFinset _ _).mp hw
        simp [α, hadj]
      · intro w _ hw
        have hnadj : ¬ T.graph.Adj s w := fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h)
        simp [α, hnadj]
    rw [hsub, ← Finset.sum_div, div_self hD_pos.ne']
  · have hvec : ∑ w ∈ N, (dist (s : E) (w : E))⁻¹ • ((w : E) - (s : E)) = 0 := by
      simpa [unitVec_eq_smul_sub] using hsum0
    have hexp : ∑ w ∈ N, (dist (s : E) (w : E))⁻¹ • (w : E) = D • (s : E) := by
      simp_rw [smul_sub] at hvec
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at hvec
      exact sub_eq_zero.mp hvec
    have hsub : ∑ w : ↥T.vertices, α w • (w : E) =
        D⁻¹ • ∑ w ∈ N, (dist (s : E) (w : E))⁻¹ • (w : E) := by
      rw [Finset.smul_sum, ← Finset.sum_subset (Finset.subset_univ N)]
      · refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hadj : T.graph.Adj s w := (T.graph.mem_neighborFinset _ _).mp hw
        simp only [α, hadj, ↓reduceIte, div_eq_inv_mul, mul_smul]
      · intro w _ hw
        have hnadj : ¬ T.graph.Adj s w := fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h)
        simp [α, hnadj]
    rw [hsub, hexp, inv_smul_smul₀ hD_pos.ne']

/-- **Gilbert–Pollak Coplanarity Corollary**: at every Steiner point `s` of a candidate-optimal
Steiner tree `T`, `s` and its three neighbors in `T` are coplanar. -/
theorem coplanar_insert_neighbors_of_isCandidateOptimal {P : Finset E} {T : SteinerTree P}
    (hcand : T.IsCandidateOptimal) {s : ↥T.vertices} (hsP : (s : E) ∉ P) :
    Coplanar ℝ (insert (s : E) ((Subtype.val : ↥T.vertices → E) '' T.graph.neighborSet s)) := by
  classical
  have hcard3 : (T.graph.neighborFinset s).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hcand.2 s hsP
  obtain ⟨a, b, c, _, _, _, hN_eq⟩ := Finset.card_eq_three.mp hcard3
  have himg : ((Subtype.val : ↥T.vertices → E) '' T.graph.neighborSet s) =
      {(a : E), (b : E), (c : E)} := by
    rw [← T.graph.coe_neighborFinset s, hN_eq]
    simp
  obtain ⟨α, hα_pos, hα_zero, hα_sum, hα_eq⟩ :=
    T.exists_pos_neighbor_combo_of_isCandidateOptimal hcand hsP
  have hα_nonneg : ∀ w : ↥(T.graph.neighborFinset s), 0 ≤ α w.val := fun w ↦
    (hα_pos w.val ((T.graph.mem_neighborFinset _ _).mp w.property)).le
  have hα_sum_N : ∑ w : ↥(T.graph.neighborFinset s), α w.val = 1 := by
    rw [Finset.sum_coe_sort (T.graph.neighborFinset s), ← hα_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦
      hα_zero w (fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h))
  have hα_eq_N : ∑ w : ↥(T.graph.neighborFinset s), α w.val • (w.val : E) = (s : E) := by
    rw [Finset.sum_coe_sort (T.graph.neighborFinset s) (fun w : ↥T.vertices ↦ α w • (w : E)),
      ← hα_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
      rw [hα_zero w (fun h ↦ hw ((T.graph.mem_neighborFinset _ _).mpr h)), zero_smul]
  have hconv : (s : E) ∈ convexHull ℝ ({(a : E), (b : E), (c : E)} : Set E) := by
    refine mem_convexHull_of_exists_fintype
      (fun w : ↥(T.graph.neighborFinset s) ↦ α w.val)
      (fun w : ↥(T.graph.neighborFinset s) ↦ (w.val : E))
      hα_nonneg hα_sum_N (fun w ↦ ?_) hα_eq_N
    have hw : (w.val : E) ∈ ((Subtype.val : ↥T.vertices → E) '' T.graph.neighborSet s) :=
      ⟨w.val, (T.graph.mem_neighborFinset _ _).mp w.property, rfl⟩
    rwa [himg] at hw
  have hs_aff : (s : E) ∈ affineSpan ℝ ({(a : E), (b : E), (c : E)} : Set E) :=
    convexHull_subset_affineSpan _ hconv
  rw [himg, coplanar_insert_iff_of_mem_affineSpan hs_aff]
  exact coplanar_triple ℝ (a : E) (b : E) (c : E)

/-- **Nonnegative Inner-Product Leaf Criterion**: if `2 ≤ P.card`, every incident edge pair at `v`
meets at angle at least `2π / 3`, and any two distinct neighbors `u, w` of `v` satisfy
`0 ≤ ⟪(u : E) - (v : E), (w : E) - (v : E)⟫`, then `v` is a leaf (`vertexDegree v = 1`). -/
theorem vertexDegree_eq_one_of_inner_nonneg {P : Finset E} (hP : 2 ≤ P.card)
    (T : SteinerTree P) {v : ↥T.vertices}
    (hang : ∀ u w : ↥T.vertices, T.graph.Adj v u → T.graph.Adj v w → u ≠ w →
      2 * Real.pi / 3 ≤ ∠ (u : E) (v : E) (w : E))
    (hinner : ∀ u w : ↥T.vertices, T.graph.Adj v u → T.graph.Adj v w → u ≠ w →
      0 ≤ ⟪(u : E) - (v : E), (w : E) - (v : E)⟫) :
    T.vertexDegree v = 1 := by
  classical
  have hV : 2 ≤ T.vertices.card := hP.trans (Finset.card_le_card T.subset_vertices)
  have h1 : 1 ≤ T.vertexDegree v := T.one_le_vertexDegree_of_two_le_card hV v
  by_contra hne
  have h2 : 2 ≤ (T.graph.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have : 2 ≤ T.vertexDegree v := by omega
    simpa [vertexDegree] using this
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨u, w, huw, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hvu : T.graph.Adj v u :=
    (T.graph.mem_neighborFinset _ _).mp (hS_sub (hS_eq ▸ Finset.mem_insert_self u {w}))
  have hvw : T.graph.Adj v w :=
    (T.graph.mem_neighborFinset _ _).mp
      (hS_sub (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
  have hvu_ne : (v : E) ≠ (u : E) := fun h ↦ T.graph.ne_of_adj hvu (Subtype.ext h)
  have hvw_ne : (v : E) ≠ (w : E) := fun h ↦ T.graph.ne_of_adj hvw (Subtype.ext h)
  have hcos_le : Real.cos (∠ (u : E) (v : E) (w : E)) ≤ -(1 / 2) :=
    cos_angle_le_neg_half_of_two_pi_div_three_le (hang u w hvu hvw huw)
  have hcos_nonneg : 0 ≤ Real.cos (∠ (u : E) (v : E) (w : E)) := by
    rw [← inner_unitVec_eq_cos_angle hvu_ne hvw_ne,
      unitVec_eq_smul_sub, unitVec_eq_smul_sub,
      real_inner_smul_left, real_inner_smul_right]
    have hd1 : 0 ≤ (dist (v : E) (u : E))⁻¹ := inv_nonneg.mpr dist_nonneg
    have hd2 : 0 ≤ (dist (v : E) (w : E))⁻¹ := inv_nonneg.mpr dist_nonneg
    exact mul_nonneg hd1 (mul_nonneg hd2 (hinner u w hvu hvw huw))
  linarith


end SteinerTree

end LocalStructure

end EuclideanGeometry

end PaperLib
