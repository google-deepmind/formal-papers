module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Metric Spheres, Wedge Sets, Clustering Coefficients, and 2-Ball Identities

This module develops metric spheres, induced metric balls and boundary graphs, wedge sets and
induced wedge sets, local and global clustering coefficients, acyclic 2-ball counting identities,
and a deterministic fourth-degree-moment tail bound for radius-2 balls on `SimpleGraph V`:

1. **Common neighbors**: `commonNeighborFinset` and `commonNeighborCount`, symmetry, degree bounds,
   triangle-freeness of acyclic graphs, and midpoint uniqueness at extended distance $2$.
2. **Metric spheres & induced subgraphs**: `closedBallSet`, `sphereSet`, `sphereFinset`,
   `inducedBall`, and `inducedSphere`, with radii $0, 1, 2$ characterizations and shell splits.
3. **Wedge sets & induced wedge sets**: `wedgeSet`, `wedgeFinset`, `inducedWedgeSet`, and
   `inducedWedgeFinset`, symmetry, and unit-sphere wedges as non-adjacent distinct neighbor pairs.
4. **Wedge/triangle counts & clustering**: `wedgeCount`, `triangleCountAt`, `orderedTriangleCount`,
   `vertexClusteringCoeff`, `localClusteringCoeff`, and `globalClusteringCoeff`, triple and
   degree-square identities, $[0, 1]$ bounds, acyclic/complete evaluations, and $P_3$/$K_3$
   witnesses.
5. **Acyclic 2-ball identities**: sphere independence at radii $1$ and $2$, unique unit-sphere
   parent, induced-ball degree $1$ and induced-sphere degree $0$, empty cross-sphere wedges, and
   exact $N, M, P$ counts.
6. **Deterministic 2-ball degree-4 bound**: `highDegreeNeighborSum` and Cauchy--Schwarz tail bounds
   for squared radius-$2$ ball volumes in terms of the truncated fourth degree moment.

## Main declarations

- `SimpleGraph.commonNeighborFinset`, `SimpleGraph.commonNeighborCount`,
  `SimpleGraph.IsAcyclic.commonNeighborCount_eq_one_of_edist_eq_two`
- `SimpleGraph.closedBallSet`, `SimpleGraph.sphereSet`, `SimpleGraph.sphereFinset`,
  `SimpleGraph.inducedBall`, `SimpleGraph.inducedSphere`
- `SimpleGraph.wedgeSet`, `SimpleGraph.wedgeFinset`, `SimpleGraph.inducedWedgeSet`,
  `SimpleGraph.inducedWedgeFinset`, `SimpleGraph.inducedWedgeSet_sphereSet_one`
- `SimpleGraph.wedgeCount`, `SimpleGraph.wedgeCount_eq_card_ordered_triples`,
  `SimpleGraph.wedgeCount_add_two_mul_card_edgeFinset`, `SimpleGraph.triangleCountAt`,
  `SimpleGraph.triangleCountAt_eq_two_mul_card_edgeFinset_induce`,
  `SimpleGraph.orderedTriangleCount`,
  `SimpleGraph.vertexClusteringCoeff`, `SimpleGraph.localClusteringCoeff`,
  `SimpleGraph.globalClusteringCoeff`
- `SimpleGraph.IsAcyclic.card_sphereFinset_two_eq_sum_degree_sub`,
  `SimpleGraph.sum_degree_sq_sub_eq_sum_falling_two`,
  `SimpleGraph.IsAcyclic.two_mul_card_inducedWedgeFinset_sphereFinset_one`,
  `SimpleGraph.IsAcyclic.inducedWedgeFinset_sphereFinset_one_two`,
  `SimpleGraph.IsAcyclic.mem_inducedWedgeSet_sphereSet_two_iff`,
  `SimpleGraph.IsAcyclic.two_mul_card_inducedWedgeFinset_sphereFinset_two`
- `SimpleGraph.highDegreeNeighborSum`,
  `SimpleGraph.card_closedBallFinset_two_le_one_add_sum_degree`,
  `SimpleGraph.one_add_sum_degree_le_one_add_sq_add_highDegreeNeighborSum`,
  `SimpleGraph.sum_sq_highDegreeNeighborSum_real_le`,
  `SimpleGraph.sum_sq_card_closedBallFinset_two_tail_real_le`

## References

* Jonas Berx, *Hierarchical deposition and scale-free networks: a visibility algorithm
  approach*, arXiv:2202.05125 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Common Neighbors and Acyclic Midpoint Uniqueness -/

section CommonNeighbors
variable {V : Type*}

/-- The finite set of common neighbors of vertices `u` and `v` in a finite simple graph `G`. -/
def commonNeighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    Finset V := Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w

theorem commonNeighborFinset_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.commonNeighborFinset u v = Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w := rfl

@[simp, grind =] theorem mem_commonNeighborFinset {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {u v w : V} :
    w ∈ G.commonNeighborFinset u v ↔ G.Adj u w ∧ G.Adj v w := by simp [commonNeighborFinset]

theorem coe_commonNeighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    (G.commonNeighborFinset u v : Set V) = G.commonNeighbors u v := by
  ext w; simp [mem_commonNeighbors]

theorem commonNeighborFinset_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.commonNeighborFinset u v = G.commonNeighborFinset v u := by ext w; simp [and_comm]

theorem commonNeighborFinset_eq_inter (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    G.commonNeighborFinset u v = G.neighborFinset u ∩ G.neighborFinset v := by
  ext w; simp [mem_neighborFinset]

/-- The number of common neighbors of vertices `u` and `v` in a finite simple graph `G`. -/
def commonNeighborCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) : ℕ :=
  (G.commonNeighborFinset u v).card

theorem commonNeighborCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.commonNeighborCount u v = (G.commonNeighborFinset u v).card := rfl

theorem commonNeighborCount_eq_card_filter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) :
    G.commonNeighborCount u v = (Finset.univ.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := rfl

theorem commonNeighborCount_eq_fintype_card (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : G.commonNeighborCount u v = Fintype.card (G.commonNeighbors u v) := by
  rw [commonNeighborCount, ← Set.toFinset_card]; congr 1; ext w; simp [mem_commonNeighbors]

/-- `SimpleGraph.commonNeighborCount` is symmetric in its two vertex arguments. -/
theorem commonNeighborCount_symm (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (u v : V) :
    G.commonNeighborCount u v = G.commonNeighborCount v u := by
  rw [commonNeighborCount, commonNeighborFinset_symm, ← commonNeighborCount]

theorem commonNeighborCount_le_degree_left (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : G.commonNeighborCount u v ≤ G.degree u :=
  (G.commonNeighborCount_eq_fintype_card u v).trans_le (G.card_commonNeighbors_le_degree_left u v)

theorem commonNeighborCount_le_degree_right (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (u v : V) : G.commonNeighborCount u v ≤ G.degree v :=
  (G.commonNeighborCount_symm u v).trans_le (G.commonNeighborCount_le_degree_left v u)

/-- An acyclic simple graph contains no triangles. -/
theorem IsAcyclic.not_adj_of_commonNeighbor {G : SimpleGraph V} (hG : G.IsAcyclic) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := fun hwu ↦ by
  let p₁ : G.Path u v := Path.singleton huv
  let p₂ : G.Path u v := ⟨Walk.cons hwu.symm (Walk.cons hvw.symm Walk.nil), by
    rw [Walk.isPath_def]; simp [hwu.ne.symm, hvw.ne.symm, huv.ne]⟩
  have hlen := congrArg (fun p : G.Path u v ↦ p.val.length) ((hG.subsingleton_path u v).elim p₁ p₂)
  simp [p₁, p₂] at hlen

/-- In an acyclic graph, any two distinct vertices have at most one common neighbor. -/
theorem IsAcyclic.subsingleton_commonNeighbors {G : SimpleGraph V} (hG : G.IsAcyclic) {u v : V}
    (huv : u ≠ v) : (G.commonNeighbors u v).Subsingleton := fun w₁ hw₁ w₂ hw₂ ↦ by
  rw [G.mem_commonNeighbors] at hw₁ hw₂
  let p₁ : G.Path u v := ⟨Walk.cons hw₁.1 (Walk.cons hw₁.2.symm Walk.nil), by
    rw [Walk.isPath_def]; simp [hw₁.1.ne, hw₁.2.ne.symm, huv]⟩
  let p₂ : G.Path u v := ⟨Walk.cons hw₂.1 (Walk.cons hw₂.2.symm Walk.nil), by
    rw [Walk.isPath_def]; simp [hw₂.1.ne, hw₂.2.ne.symm, huv]⟩
  simpa [p₁, p₂] using
    congrArg (fun p : G.Path u v ↦ p.val.snd) ((hG.subsingleton_path u v).elim p₁ p₂)

/-- In an acyclic graph, any two vertices at extended distance `2` have a unique common neighbor. -/
theorem IsAcyclic.existsUnique_commonNeighbor_of_edist_eq_two {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u v : V} (h : G.edist u v = 2) : ∃! w : V, w ∈ G.commonNeighbors u v := by
  obtain ⟨huv, -, w, hw⟩ := edist_eq_two_iff.mp h
  exact ⟨w, hw, fun w' hw' ↦ hG.subsingleton_commonNeighbors huv hw' hw⟩

/-- In a finite acyclic graph, vertices at extended distance `2` have `commonNeighborCount = 1`. -/
theorem IsAcyclic.commonNeighborCount_eq_one_of_edist_eq_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.IsAcyclic) {u v : V} (h : G.edist u v = 2) :
    G.commonNeighborCount u v = 1 := by
  obtain ⟨w, hw, huniq⟩ := hG.existsUnique_commonNeighbor_of_edist_eq_two h
  have hset : G.commonNeighborFinset u v = {w} := by
    ext x; simp only [mem_commonNeighborFinset, Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x (G.mem_commonNeighbors.mpr hx), fun hxw ↦ hxw ▸ hw⟩
  rw [commonNeighborCount, hset, Finset.card_singleton]

end CommonNeighbors

/-! ### Metric Spheres and Induced Balls and Spheres -/

section MetricSpheres
variable {V : Type*}

/-- The closed extended-metric ball `{u : V | G.edist v u ≤ r}` of radius `r : ℕ` around `v`. -/
def closedBallSet (G : SimpleGraph V) (v : V) (r : ℕ) : Set V := {u | G.edist v u ≤ r}

theorem closedBallSet_def (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.closedBallSet v r = {u | G.edist v u ≤ r} := rfl

@[simp, grind =] theorem mem_closedBallSet {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ G.closedBallSet v r ↔ G.edist v u ≤ r := Iff.rfl

theorem closedBallSet_eq_ball_succ (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.closedBallSet v r = G.ball v (r + 1) := by
  ext u; rw [mem_closedBallSet, mem_ball, edist_comm, ENat.lt_add_one_iff (ENat.natCast_ne_top r)]

@[simp] theorem closedBallSet_zero (G : SimpleGraph V) (v : V) : G.closedBallSet v 0 = {v} := by
  ext u; simp only [mem_closedBallSet, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff,
    Set.mem_singleton_iff]; exact eq_comm

@[simp] theorem closedBallSet_one (G : SimpleGraph V) (v : V) :
    G.closedBallSet v 1 = insert v (G.neighborSet v) := by
  ext u; simp [edist_le_one_iff_adj_or_eq, mem_neighborSet, eq_comm, or_comm]

/-- The extended-metric sphere `{u : V | G.edist v u = r}` of radius `r : ℕ` around `v`. -/
def sphereSet (G : SimpleGraph V) (v : V) (r : ℕ) : Set V := {u | G.edist v u = r}

theorem sphereSet_def (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.sphereSet v r = {u | G.edist v u = r} := rfl

@[simp, grind =] theorem mem_sphereSet {G : SimpleGraph V} {v u : V} {r : ℕ} :
    u ∈ G.sphereSet v r ↔ G.edist v u = r := Iff.rfl

/-- The sphere of radius `0` around `v` is `{v}`. -/
@[simp] theorem sphereSet_zero (G : SimpleGraph V) (v : V) : G.sphereSet v 0 = {v} := by
  ext u; simp only [mem_sphereSet, Nat.cast_zero, edist_eq_zero_iff, Set.mem_singleton_iff]
  exact eq_comm

/-- The sphere of radius `1` around `v` is `G.neighborSet v`. -/
@[simp] theorem sphereSet_one (G : SimpleGraph V) (v : V) : G.sphereSet v 1 = G.neighborSet v := by
  ext u; simp [mem_neighborSet]

theorem mem_sphereSet_two_iff {G : SimpleGraph V} {v u : V} :
    u ∈ G.sphereSet v 2 ↔ u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u := by
  rw [mem_sphereSet, Nat.cast_ofNat, edist_eq_two_iff]
  exact ⟨fun ⟨hvu, hna, w, hw⟩ ↦ ⟨hvu.symm, hna, w, hw.1, hw.2.symm⟩,
    fun ⟨huv, hna, w, hvw, hwu⟩ ↦ ⟨huv.symm, hna, w, hvw, hwu.symm⟩⟩

/-- Set-level description of `G.sphereSet v 2`. -/
theorem sphereSet_two (G : SimpleGraph V) (v : V) :
    G.sphereSet v 2 = {u | u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u} := by
  ext u; exact mem_sphereSet_two_iff

theorem sphereSet_subset_closedBallSet (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.sphereSet v r ⊆ G.closedBallSet v r := fun _ hu ↦ le_of_eq hu

theorem disjoint_sphereSet (G : SimpleGraph V) (v : V) {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (G.sphereSet v r₁) (G.sphereSet v r₂) :=
  Set.disjoint_left.mpr fun _ hu₁ hu₂ ↦
    h (Nat.cast_injective ((mem_sphereSet.mp hu₁).symm.trans (mem_sphereSet.mp hu₂)))

theorem closedBallSet_succ (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.closedBallSet v (r + 1) = G.closedBallSet v r ∪ G.sphereSet v (r + 1) := by
  ext u; simp only [mem_closedBallSet, Set.mem_union, mem_sphereSet, Nat.cast_add, Nat.cast_one]
  exact le_iff_lt_or_eq.trans (by rw [ENat.lt_add_one_iff (ENat.natCast_ne_top r)])

/-- The finite extended-metric sphere `{u : V | G.edist v u = r}` of radius `r : ℕ` around `v`. -/
noncomputable def sphereFinset (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ G.edist v u = r

theorem sphereFinset_def (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) :
    G.sphereFinset v r = by classical exact Finset.univ.filter fun u ↦ G.edist v u = r := rfl

@[simp, grind =] theorem mem_sphereFinset {G : SimpleGraph V} [Fintype V] {v u : V} {r : ℕ} :
    u ∈ G.sphereFinset v r ↔ G.edist v u = r := by classical simp [sphereFinset]

theorem coe_sphereFinset (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) :
    (G.sphereFinset v r : Set V) = G.sphereSet v r := by ext u; simp

theorem coe_closedBallFinset_eq_closedBallSet (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) :
    (G.closedBallFinset v r : Set V) = G.closedBallSet v r := by ext u; simp

/-- The finite sphere of radius `0` around `v` is `{v}`. -/
@[simp] theorem sphereFinset_zero (G : SimpleGraph V) [Fintype V] (v : V) :
    G.sphereFinset v 0 = {v} := by
  ext u; simp only [mem_sphereFinset, Nat.cast_zero, edist_eq_zero_iff, Finset.mem_singleton]
  exact eq_comm

/-- The finite sphere of radius `1` around `v` equals `G.neighborFinset v`. -/
@[simp] theorem sphereFinset_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.sphereFinset v 1 = G.neighborFinset v := by ext u; simp [mem_neighborFinset]

theorem mem_sphereFinset_two_iff {G : SimpleGraph V} [Fintype V] {v u : V} :
    u ∈ G.sphereFinset v 2 ↔ u ≠ v ∧ ¬ G.Adj v u ∧ ∃ w, G.Adj v w ∧ G.Adj w u :=
  mem_sphereFinset.trans mem_sphereSet_two_iff

theorem sphereFinset_subset_closedBallFinset (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) :
    G.sphereFinset v r ⊆ G.closedBallFinset v r :=
  fun _ hu ↦ mem_closedBallFinset.mpr (le_of_eq (mem_sphereFinset.mp hu))

theorem disjoint_sphereFinset (G : SimpleGraph V) [Fintype V] (v : V) {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (G.sphereFinset v r₁) (G.sphereFinset v r₂) :=
  Finset.disjoint_left.mpr fun _ hu₁ hu₂ ↦
    h (Nat.cast_injective ((mem_sphereFinset.mp hu₁).symm.trans (mem_sphereFinset.mp hu₂)))

theorem disjoint_closedBallFinset_sphereFinset_succ (G : SimpleGraph V) [Fintype V] (v : V)
    (r : ℕ) : Disjoint (G.closedBallFinset v r) (G.sphereFinset v (r + 1)) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂
  have hle : r + 1 ≤ r := Nat.cast_le.mp ((mem_sphereFinset.mp hu₂) ▸ (mem_closedBallFinset.mp hu₁))
  omega

theorem closedBallFinset_succ (G : SimpleGraph V) [Fintype V] [DecidableEq V] (v : V) (r : ℕ) :
    G.closedBallFinset v (r + 1) = G.closedBallFinset v r ∪ G.sphereFinset v (r + 1) := by
  ext u; simp only [mem_closedBallFinset, Finset.mem_union, mem_sphereFinset, Nat.cast_add,
    Nat.cast_one]
  exact le_iff_lt_or_eq.trans (by rw [ENat.lt_add_one_iff (ENat.natCast_ne_top r)])

theorem card_closedBallFinset_succ (G : SimpleGraph V) [Fintype V] (v : V) (r : ℕ) :
    (G.closedBallFinset v (r + 1)).card =
      (G.closedBallFinset v r).card + (G.sphereFinset v (r + 1)).card := by
  classical rw [closedBallFinset_succ,
    Finset.card_union_of_disjoint (G.disjoint_closedBallFinset_sphereFinset_succ v r)]

theorem card_closedBallFinset_two (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.closedBallFinset v 2).card = 1 + G.degree v + (G.sphereFinset v 2).card := by
  rw [card_closedBallFinset_succ G v 1, card_closedBallFinset_succ G v 0, closedBallFinset_zero,
    Finset.card_singleton, sphereFinset_one, card_neighborFinset_eq_degree]

/-- The induced subgraph of `G` on the closed ball of radius `r` around `v`. -/
def inducedBall (G : SimpleGraph V) (v : V) (r : ℕ) : SimpleGraph (G.closedBallSet v r) :=
  G.induce (G.closedBallSet v r)

theorem inducedBall_def (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.inducedBall v r = G.induce (G.closedBallSet v r) := rfl

@[simp, grind =] theorem inducedBall_adj {G : SimpleGraph V} {v : V} {r : ℕ}
    {x y : G.closedBallSet v r} : (G.inducedBall v r).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.inducedBall`. -/
instance instDecidableRelInducedBallAdj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (r : ℕ) :
    DecidableRel (G.inducedBall v r).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.val y.val))

/-- The induced subgraph of `G` on the sphere (boundary) of radius `r` around `v`. -/
def inducedSphere (G : SimpleGraph V) (v : V) (r : ℕ) : SimpleGraph (G.sphereSet v r) :=
  G.induce (G.sphereSet v r)

theorem inducedSphere_def (G : SimpleGraph V) (v : V) (r : ℕ) :
    G.inducedSphere v r = G.induce (G.sphereSet v r) := rfl

@[simp, grind =] theorem inducedSphere_adj {G : SimpleGraph V} {v : V} {r : ℕ}
    {x y : G.sphereSet v r} : (G.inducedSphere v r).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.inducedSphere`. -/
instance instDecidableRelInducedSphereAdj (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (r : ℕ) : DecidableRel (G.inducedSphere v r).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.val y.val))

end MetricSpheres

/-! ### Wedge Sets and Induced Wedge Sets -/

section WedgeSets
variable {V : Type*}

/-- The wedge set of `G`: unordered pairs `s(u, v)` at extended distance `2` in `G`. -/
def wedgeSet (G : SimpleGraph V) : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.edist u v = 2}

theorem wedgeSet_def (G : SimpleGraph V) :
    G.wedgeSet = {e | ∃ u v, e = s(u, v) ∧ G.edist u v = 2} := rfl

@[simp, grind =] theorem mem_wedgeSet_mk {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ G.wedgeSet ↔ G.edist u v = 2 := by
  refine ⟨fun ⟨a, b, heq, hab⟩ ↦ ?_, fun h ↦ ⟨u, v, rfl, h⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · rwa [edist_comm]

/-- Explicit non-adjacency and common-neighbor characterization of `s(u, v) ∈ G.wedgeSet`. -/
theorem mem_wedgeSet_iff {G : SimpleGraph V} {u v : V} :
    s(u, v) ∈ G.wedgeSet ↔ u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj w v := by
  rw [mem_wedgeSet_mk, edist_eq_two_iff]
  exact ⟨fun ⟨huv, hna, w, hw⟩ ↦ ⟨huv, hna, w, hw.1, hw.2.symm⟩,
    fun ⟨huv, hna, w, huw, hwv⟩ ↦ ⟨huv, hna, w, huw, hwv.symm⟩⟩

theorem not_isDiag_of_mem_wedgeSet {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ G.wedgeSet → ¬ e.IsDiag := fun ⟨_, _, heq, huv⟩ ↦
  heq ▸ Sym2.mk_isDiag_iff.not.mpr (edist_eq_two_iff.mp huv).1

/-- The finite wedge set of a finite simple graph `G`. -/
noncomputable def wedgeFinset (G : SimpleGraph V) [Fintype V] : Finset (Sym2 V) :=
  by classical exact Finset.univ.filter fun e ↦ e ∈ G.wedgeSet

theorem wedgeFinset_def (G : SimpleGraph V) [Fintype V] :
    G.wedgeFinset = by classical exact Finset.univ.filter fun e ↦ e ∈ G.wedgeSet := rfl

@[simp, grind =] theorem mem_wedgeFinset {G : SimpleGraph V} [Fintype V]
    {e : Sym2 V} : e ∈ G.wedgeFinset ↔ e ∈ G.wedgeSet := by classical simp [wedgeFinset]

theorem coe_wedgeFinset (G : SimpleGraph V) [Fintype V] :
    (G.wedgeFinset : Set (Sym2 V)) = G.wedgeSet := by ext e; simp

/-- The wedge set induced by vertex sets `U, W ⊆ V`: wedges with endpoints in `U` and `W`. -/
def inducedWedgeSet (G : SimpleGraph V) (U W : Set V) : Set (Sym2 V) :=
  {e ∈ G.wedgeSet | ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)}

theorem inducedWedgeSet_def (G : SimpleGraph V) (U W : Set V) :
    G.inducedWedgeSet U W = {e ∈ G.wedgeSet | ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)} := rfl

@[simp, grind =] theorem mem_inducedWedgeSet {G : SimpleGraph V} {U W : Set V} {e : Sym2 V} :
    e ∈ G.inducedWedgeSet U W ↔ e ∈ G.wedgeSet ∧ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w) := Iff.rfl

theorem mem_inducedWedgeSet_iff {G : SimpleGraph V} {U W : Set V} {u w : V} :
    s(u, w) ∈ G.inducedWedgeSet U W ↔
      G.edist u w = 2 ∧ ((u ∈ U ∧ w ∈ W) ∨ (w ∈ U ∧ u ∈ W)) := by
  rw [mem_inducedWedgeSet, mem_wedgeSet_mk]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha, b, hb, heq⟩ ↦ ?_, ?_⟩
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hw⟩ | ⟨hw, hu⟩)
    · exact ⟨u, hu, w, hw, rfl⟩
    · exact ⟨w, hw, u, hu, Sym2.eq_swap⟩

theorem mem_inducedWedgeSet_self_mk {G : SimpleGraph V} {U : Set V} {u w : V} :
    s(u, w) ∈ G.inducedWedgeSet U U ↔ G.edist u w = 2 ∧ u ∈ U ∧ w ∈ U := by
  rw [mem_inducedWedgeSet_iff]; tauto

/-- `SimpleGraph.inducedWedgeSet` is symmetric in its two vertex-set arguments. -/
theorem inducedWedgeSet_symm (G : SimpleGraph V) (U W : Set V) :
    G.inducedWedgeSet U W = G.inducedWedgeSet W U := by
  ext e; simp only [mem_inducedWedgeSet]
  exact and_congr_right fun _ ↦ ⟨fun ⟨u, hu, w, hw, he⟩ ↦ ⟨w, hw, u, hu, he.trans Sym2.eq_swap⟩,
    fun ⟨w, hw, u, hu, he⟩ ↦ ⟨u, hu, w, hw, he.trans Sym2.eq_swap⟩⟩

theorem inducedWedgeSet_subset_wedgeSet (G : SimpleGraph V) (U W : Set V) :
    G.inducedWedgeSet U W ⊆ G.wedgeSet := fun _ h ↦ h.1

theorem mem_inducedWedgeSet_sphereSet_one_mk {G : SimpleGraph V} {v u w : V} :
    s(u, w) ∈ G.inducedWedgeSet (G.sphereSet v 1) (G.sphereSet v 1) ↔
      u ∈ G.sphereSet v 1 ∧ w ∈ G.sphereSet v 1 ∧ u ≠ w ∧ ¬ G.Adj u w := by
  rw [mem_inducedWedgeSet_self_mk, edist_eq_two_iff]
  refine ⟨fun ⟨⟨hne, hna, _⟩, hu, hw⟩ ↦ ⟨hu, hw, hne, hna⟩, fun ⟨hu, hw, hne, hna⟩ ↦ ?_⟩
  have hvu : G.Adj v u := by simpa [sphereSet_one, mem_neighborSet] using hu
  have hvw : G.Adj v w := by simpa [sphereSet_one, mem_neighborSet] using hw
  exact ⟨⟨hne, hna, v, hvu.symm, hvw.symm⟩, hu, hw⟩

/-- The induced wedge set on `G.sphereSet v 1` equals the set of all non-adjacent distinct pairs
of vertices in `G.sphereSet v 1`. -/
theorem inducedWedgeSet_sphereSet_one (G : SimpleGraph V) (v : V) :
    G.inducedWedgeSet (G.sphereSet v 1) (G.sphereSet v 1) =
      {e : Sym2 V | ∃ u ∈ G.sphereSet v 1, ∃ w ∈ G.sphereSet v 1,
        u ≠ w ∧ ¬ G.Adj u w ∧ e = s(u, w)} := by
  ext e; refine Sym2.ind (fun u w ↦ ?_) e
  rw [mem_inducedWedgeSet_sphereSet_one_mk, Set.mem_ofPred]
  refine ⟨fun ⟨hu, hw, hne, hna⟩ ↦ ⟨u, hu, w, hw, hne, hna, rfl⟩,
    fun ⟨a, ha, b, hb, hne, hna, heq⟩ ↦ ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ha, hb, hne, hna⟩
  · exact ⟨hb, ha, hne.symm, fun h ↦ hna h.symm⟩

/-- The finite wedge set induced by two vertex finsets `U, W : Finset V`. -/
noncomputable def inducedWedgeFinset (G : SimpleGraph V) [Fintype V]
    (U W : Finset V) : Finset (Sym2 V) := by
  classical exact G.wedgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)

theorem inducedWedgeFinset_def (G : SimpleGraph V) [Fintype V] (U W : Finset V) :
    G.inducedWedgeFinset U W =
      by classical exact G.wedgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w) := rfl

@[simp, grind =] theorem mem_inducedWedgeFinset {G : SimpleGraph V} [Fintype V]
    {U W : Finset V} {e : Sym2 V} :
    e ∈ G.inducedWedgeFinset U W ↔ e ∈ G.wedgeSet ∧ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w) := by
  classical simp [inducedWedgeFinset]

theorem coe_inducedWedgeFinset (G : SimpleGraph V) [Fintype V] (U W : Finset V) :
    (G.inducedWedgeFinset U W : Set (Sym2 V)) = G.inducedWedgeSet (U : Set V) (W : Set V) := by
  ext e; simp

theorem inducedWedgeFinset_symm (G : SimpleGraph V) [Fintype V]
    (U W : Finset V) : G.inducedWedgeFinset U W = G.inducedWedgeFinset W U := by
  rw [← Finset.coe_inj, coe_inducedWedgeFinset, coe_inducedWedgeFinset, inducedWedgeSet_symm]

theorem mem_inducedWedgeFinset_mk {G : SimpleGraph V} [Fintype V]
    {U W : Finset V} {u w : V} :
    s(u, w) ∈ G.inducedWedgeFinset U W ↔
      G.edist u w = 2 ∧ ((u ∈ U ∧ w ∈ W) ∨ (w ∈ U ∧ u ∈ W)) := by
  rw [← Finset.mem_coe, coe_inducedWedgeFinset, mem_inducedWedgeSet_iff]; simp

theorem mem_inducedWedgeFinset_self_mk {G : SimpleGraph V} [Fintype V]
    {U : Finset V} {u w : V} :
    s(u, w) ∈ G.inducedWedgeFinset U U ↔ G.edist u w = 2 ∧ u ∈ U ∧ w ∈ U := by
  rw [mem_inducedWedgeFinset_mk]; tauto

theorem mem_inducedWedgeFinset_sphereFinset_one_mk {G : SimpleGraph V} [Fintype V]
    {v u w : V} :
    s(u, w) ∈ G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1) ↔
      u ∈ G.sphereFinset v 1 ∧ w ∈ G.sphereFinset v 1 ∧ u ≠ w ∧ ¬ G.Adj u w := by
  rw [← Finset.mem_coe, coe_inducedWedgeFinset, coe_sphereFinset,
    mem_inducedWedgeSet_sphereSet_one_mk]; simp

end WedgeSets

/-! ### Wedge Counts, Triangle Counts, and Clustering Coefficients -/

section ClusteringCoefficients
variable {V : Type*}

private lemma two_mul_card_eq_card_ordered_pairs [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) (hnd : ∀ e ∈ S, ¬ e.IsDiag) :
    2 * S.card = (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ S).card := by
  have hfib : (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ S).card =
      ∑ e ∈ S, ((Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ S).filter
        fun p ↦ s(p.1, p.2) = e).card :=
    Finset.card_eq_sum_card_fiberwise fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have htwo : ∀ e ∈ S, ((Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ S).filter
        fun p ↦ s(p.1, p.2) = e).card = 2 := fun e he ↦ by
    refine Sym2.ind (fun a b ↦ ?_) e he; intro hab
    have hne : a ≠ b := Sym2.mk_isDiag_iff.not.mp (hnd s(a, b) hab)
    have hpair : ((Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ S).filter
        fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ hab)
        (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ by rwa [Sym2.eq_swap]), h⟩⟩
    rw [hpair, Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))]
  rw [hfib, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Twice the number of wedges in a finite graph `G`: `∑ v, G.degree v * (G.degree v - 1)`. -/
def wedgeCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.degree v * (G.degree v - 1)

theorem wedgeCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.wedgeCount = ∑ v : V, G.degree v * (G.degree v - 1) := rfl

theorem wedgeCount_eq_sum_ordered_triples (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.wedgeCount =
      ∑ u : V, ∑ v : V, ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj v w then 1 else 0 := by
  rw [Finset.sum_comm (f := fun u v ↦ ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj v w then 1 else 0),
    wedgeCount]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 : (∑ u : V, ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj v w then 1 else 0) =
      ∑ u : V, if G.Adj v u then ∑ w : V, if w ≠ u ∧ G.Adj v w then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hvu
    · exact Finset.sum_congr rfl fun w _ ↦ by simp [hvu.symm, ne_comm]
    · have hnuv : ¬ G.Adj u v := fun h ↦ hvu h.symm
      exact Finset.sum_eq_zero fun w _ ↦ by simp [hnuv]
  have hnb : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
    ext u; simp [mem_neighborFinset]
  have hinner : (∑ u : V, ∑ w : V, if u ≠ w ∧ G.Adj u v ∧ G.Adj v w then 1 else 0) =
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).erase u).card := by
    rw [h1, ← Finset.sum_filter, hnb]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hf : (G.neighborFinset v).erase u = Finset.univ.filter fun w ↦ w ≠ u ∧ G.Adj v w := by
      ext w; simp [mem_neighborFinset]
    rw [hf, Finset.card_filter]
  rw [hinner, Finset.sum_congr rfl fun u hu ↦ by
      rw [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree],
    Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]

/-- `G.wedgeCount` equals the cardinality of ordered triples `(u, v, w)` with `u ≠ w`, `G.Adj u v`,
and `G.Adj v w`. -/
theorem wedgeCount_eq_card_ordered_triples (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    G.wedgeCount = (Finset.univ.filter fun t : V × V × V ↦
      t.1 ≠ t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2).card := by
  rw [wedgeCount_eq_sum_ordered_triples, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_prod_type (f := fun p : V × V ↦
    if u ≠ p.2 ∧ G.Adj u p.1 ∧ G.Adj p.1 p.2 then 1 else 0)).symm

/-- Additive degree-square identity: `G.wedgeCount + 2 * |E(G)| = ∑ v, G.degree v ^ 2`. -/
theorem wedgeCount_add_two_mul_card_edgeFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] : G.wedgeCount + 2 * G.edgeFinset.card = ∑ v : V, G.degree v ^ 2 := by
  have hcard : G.edgeFinset.card = (@edgeFinset V G G.fintypeEdgeSet).card :=
    congrArg (fun inst : Fintype G.edgeSet ↦ (@edgeFinset V G inst).card) (Subsingleton.elim _ _)
  rw [hcard, ← G.sum_degrees_eq_twice_card_edges, wedgeCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  cases G.degree v with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Natural-number subtraction form of the degree-square wedge identity. -/
theorem wedgeCount_eq_sum_degree_sq_sub (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] : G.wedgeCount = (∑ v : V, G.degree v ^ 2) - 2 * G.edgeFinset.card := by
  have h := G.wedgeCount_add_two_mul_card_edgeFinset; omega

/-- Real-valued subtraction form of the degree-square wedge identity. -/
theorem coe_wedgeCount_eq_sum_degree_sq_sub (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Fintype G.edgeSet] :
    (G.wedgeCount : ℝ) = (∑ v : V, (G.degree v : ℝ) ^ 2) - 2 * (G.edgeFinset.card : ℝ) := by
  have h : ((G.wedgeCount + 2 * G.edgeFinset.card : ℕ) : ℝ) =
      ((∑ v : V, G.degree v ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast G.wedgeCount_add_two_mul_card_edgeFinset
  push_cast at h; linarith

/-- Twice the number of triangles containing vertex `v` in a finite simple graph `G`. -/
def triangleCountAt (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u : V, ∑ w : V, if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0

theorem triangleCountAt_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.triangleCountAt v =
      ∑ u : V, ∑ w : V, if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0 := rfl

theorem triangleCountAt_eq_sum_neighborFinset (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : G.triangleCountAt v =
      ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v, if G.Adj u w then 1 else 0 := by
  rw [triangleCountAt]
  have h1 : (∑ u : V, ∑ w : V, if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then 1 else 0) =
      ∑ u : V, if G.Adj v u then ∑ w : V, if G.Adj v w ∧ G.Adj u w then 1 else 0 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hvu
    · exact Finset.sum_congr rfl fun w _ ↦ by simp [hvu.symm, G.adj_comm w u]
    · have hnuv : ¬ G.Adj u v := fun h ↦ hvu h.symm
      exact Finset.sum_eq_zero fun w _ ↦ by simp [hnuv]
  have hnb : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext w; simp [mem_neighborFinset]
  rw [h1, ← Finset.sum_filter, ← hnb]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hnb, Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ ↦ by by_cases hvw : G.Adj v w <;> simp [hvw]

/-- `G.triangleCountAt v` equals twice the number of edges in `G.induce (G.neighborSet v)`. -/
theorem triangleCountAt_eq_two_mul_card_edgeFinset_induce (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v : V) :
    G.triangleCountAt v = 2 * (G.induce (G.neighborSet v)).edgeFinset.card := by
  classical
  rw [two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type,
    triangleCountAt_eq_sum_neighborFinset]
  have hsub : ∀ f : V → ℕ, (∑ x : G.neighborSet v, f x.val) = ∑ u ∈ G.neighborFinset v, f u :=
    fun f ↦ (Finset.sum_attach (s := G.neighborFinset v) f).symm ▸
      Finset.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ (G.mem_neighborFinset v _).symm)
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hrhs : (∑ x : G.neighborSet v, ∑ y : G.neighborSet v,
        if (G.induce (G.neighborSet v)).Adj x y then 1 else 0) =
      ∑ x : G.neighborSet v, ∑ w ∈ G.neighborFinset v, if G.Adj x.val w then 1 else 0 :=
    Finset.sum_congr rfl fun x _ ↦ hsub fun w ↦ if G.Adj x.val w then 1 else 0
  rw [hrhs, ← hsub (fun u ↦ ∑ w ∈ G.neighborFinset v, if G.Adj u w then 1 else 0)]

/-- Decomposition of ordered distinct pairs in `G.sphereFinset v 1` into intra-neighborhood wedges
and triangles containing `v`. -/
theorem two_mul_card_inducedWedgeFinset_sphereFinset_one_add_triangleCountAt (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (v : V) :
    2 * (G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1)).card +
        G.triangleCountAt v = G.degree v * (G.degree v - 1) := by
  classical
  have hnd : ∀ e ∈ G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1), ¬ e.IsDiag :=
    fun e he ↦ G.not_isDiag_of_mem_wedgeSet (mem_inducedWedgeFinset.mp he).1
  rw [two_mul_card_eq_card_ordered_pairs _ hnd, Finset.card_filter, Fintype.sum_prod_type,
    triangleCountAt_eq_sum_neighborFinset]
  have h1 : (∑ u : V, ∑ w : V,
        if s(u, w) ∈ G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1) then 1
        else 0) =
      ∑ u ∈ G.neighborFinset v, ∑ w ∈ G.neighborFinset v,
        if u ≠ w ∧ ¬ G.Adj u w then 1 else 0 := by
    have ha : (∑ u : V, ∑ w : V,
          if s(u, w) ∈ G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1) then 1
          else 0) =
        ∑ u : V, if u ∈ G.neighborFinset v then
          ∑ w : V, if w ∈ G.neighborFinset v ∧ u ≠ w ∧ ¬ G.Adj u w then 1 else 0 else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs with hu
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [if_congr (mem_inducedWedgeFinset_sphereFinset_one_mk (G := G)) rfl rfl]
        simp only [sphereFinset_one, hu, true_and]
      · refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [if_congr (mem_inducedWedgeFinset_sphereFinset_one_mk (G := G)) rfl rfl]
        simp only [sphereFinset_one, hu, false_and, ↓reduceIte]
    rw [ha, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun w ↦ w ∈ G.neighborFinset v ∧ u ≠ w ∧ ¬ G.Adj u w) =
        (G.neighborFinset v).filter fun w ↦ u ≠ w ∧ ¬ G.Adj u w := by ext w; simp
    rw [hf, Finset.sum_filter]
  rw [h1, ← Finset.sum_add_distrib]
  have hrow : ∀ u ∈ G.neighborFinset v,
      (∑ w ∈ G.neighborFinset v, if u ≠ w ∧ ¬ G.Adj u w then 1 else 0) +
        (∑ w ∈ G.neighborFinset v, if G.Adj u w then 1 else 0) = G.degree v - 1 := fun u hu ↦ by
    rw [← Finset.sum_add_distrib]
    have hpt : ∀ w ∈ G.neighborFinset v,
        (if u ≠ w ∧ ¬ G.Adj u w then (1 : ℕ) else 0) + (if G.Adj u w then 1 else 0) =
          if w ≠ u then 1 else 0 := fun w _ ↦ by
      by_cases hwu : w = u
      · subst hwu; simp
      · by_cases hadj : G.Adj u w <;> simp [hadj, hwu, Ne.symm hwu]
    have her : (G.neighborFinset v).filter (fun w ↦ w ≠ u) = (G.neighborFinset v).erase u := by
      ext w; simp [and_comm]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, her, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree]

/-- Twice the number of triangles at `v` is at most `G.degree v * (G.degree v - 1)`. -/
theorem triangleCountAt_le_degree_mul_pred (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : G.triangleCountAt v ≤ G.degree v * (G.degree v - 1) := by
  classical
  have h := G.two_mul_card_inducedWedgeFinset_sphereFinset_one_add_triangleCountAt v; omega

/-- Six times the number of triangles in a finite simple graph `G`: `∑ v, G.triangleCountAt v`. -/
def orderedTriangleCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.triangleCountAt v

theorem orderedTriangleCount_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.orderedTriangleCount = ∑ v : V, G.triangleCountAt v := rfl

/-- `G.orderedTriangleCount` is bounded above by `G.wedgeCount`. -/
theorem triangleCount_le_wedgeCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.orderedTriangleCount ≤ G.wedgeCount :=
  Finset.sum_le_sum fun v _ ↦ G.triangleCountAt_le_degree_mul_pred v

/-- The local clustering coefficient of vertex `v` in `G`, with `0 / 0 = 0` when `degree v ≤ 1`. -/
noncomputable def vertexClusteringCoeff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : ℝ := (G.triangleCountAt v : ℝ) / ((G.degree v * (G.degree v - 1) : ℕ) : ℝ)

theorem vertexClusteringCoeff_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.vertexClusteringCoeff v =
      (G.triangleCountAt v : ℝ) / ((G.degree v * (G.degree v - 1) : ℕ) : ℝ) := rfl

/-- The vertex clustering coefficient is nonnegative. -/
theorem vertexClusteringCoeff_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : 0 ≤ G.vertexClusteringCoeff v := by rw [vertexClusteringCoeff]; positivity

/-- The vertex clustering coefficient is at most `1`. -/
theorem vertexClusteringCoeff_le_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (v : V) : G.vertexClusteringCoeff v ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast G.triangleCountAt_le_degree_mul_pred v) (Nat.cast_nonneg _)

/-- When `G.degree v ≤ 1`, the vertex clustering coefficient of `v` is `0`. -/
theorem vertexClusteringCoeff_eq_zero_of_degree_le_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {v : V} (hv : G.degree v ≤ 1) : G.vertexClusteringCoeff v = 0 := by
  have hzero : G.degree v * (G.degree v - 1) = 0 := by simp [Nat.sub_eq_zero_of_le hv]
  rw [vertexClusteringCoeff, hzero, Nat.cast_zero, div_zero]

/-- The average (local) clustering coefficient of `G`, with `0 / 0 = 0` on an empty vertex type. -/
noncomputable def localClusteringCoeff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, G.vertexClusteringCoeff v) / (Fintype.card V : ℝ)

theorem localClusteringCoeff_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.localClusteringCoeff = (∑ v : V, G.vertexClusteringCoeff v) / (Fintype.card V : ℝ) := rfl

/-- The local clustering coefficient is nonnegative. -/
theorem localClusteringCoeff_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ G.localClusteringCoeff :=
  div_nonneg (Finset.sum_nonneg fun v _ ↦ G.vertexClusteringCoeff_nonneg v) (Nat.cast_nonneg _)

/-- The local clustering coefficient is at most `1`. -/
theorem localClusteringCoeff_le_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.localClusteringCoeff ≤ 1 :=
  div_le_one_of_le₀ ((Finset.sum_le_sum fun v _ ↦ G.vertexClusteringCoeff_le_one v).trans_eq
    (by simp)) (Nat.cast_nonneg _)

/-- The global clustering coefficient (transitivity) `G.orderedTriangleCount / G.wedgeCount`
of `G`. -/
noncomputable def globalClusteringCoeff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : ℝ :=
  (G.orderedTriangleCount : ℝ) / (G.wedgeCount : ℝ)

theorem globalClusteringCoeff_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.globalClusteringCoeff = (G.orderedTriangleCount : ℝ) / (G.wedgeCount : ℝ) := rfl

/-- The global clustering coefficient is nonnegative. -/
theorem globalClusteringCoeff_nonneg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    0 ≤ G.globalClusteringCoeff := by rw [globalClusteringCoeff]; positivity

/-- The global clustering coefficient is at most `1`. -/
theorem globalClusteringCoeff_le_one (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.globalClusteringCoeff ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast G.triangleCount_le_wedgeCount) (Nat.cast_nonneg _)

/-- Every vertex in a finite acyclic graph has `triangleCountAt = 0`. -/
theorem IsAcyclic.triangleCountAt_eq_zero {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (v : V) : G.triangleCountAt v = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs with h
  · exact (hG.not_adj_of_commonNeighbor h.1 h.2.1 h.2.2).elim
  · rfl

/-- Every finite acyclic graph has `orderedTriangleCount = 0`. -/
theorem IsAcyclic.triangleCount_eq_zero {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsAcyclic) : G.orderedTriangleCount = 0 :=
  Finset.sum_eq_zero fun v _ ↦ hG.triangleCountAt_eq_zero v

/-- Every vertex in a finite acyclic graph has vertex clustering coefficient `0`. -/
theorem IsAcyclic.vertexClusteringCoeff_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (v : V) : G.vertexClusteringCoeff v = 0 := by
  rw [vertexClusteringCoeff, hG.triangleCountAt_eq_zero v, Nat.cast_zero, zero_div]

/-- Every finite acyclic graph has local clustering coefficient `0`. -/
theorem IsAcyclic.localClusteringCoeff_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.IsAcyclic) : G.localClusteringCoeff = 0 := by
  rw [localClusteringCoeff,
    Finset.sum_eq_zero fun v _ ↦ hG.vertexClusteringCoeff_eq_zero v, zero_div]

/-- Every finite acyclic graph has global clustering coefficient `0`. -/
theorem IsAcyclic.globalClusteringCoeff_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.IsAcyclic) : G.globalClusteringCoeff = 0 := by
  rw [globalClusteringCoeff, hG.triangleCount_eq_zero, Nat.cast_zero, zero_div]

private lemma degree_top_eq [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 :=
  (degree_eq_card_sub_one (G := (⊤ : SimpleGraph V)) v).mpr fun _ h ↦ h

/-- On the complete graph `⊤`, `triangleCountAt v = (Fintype.card V - 1) * (Fintype.card V - 2)`. -/
theorem triangleCountAt_top [Fintype V] [DecidableEq V] (v : V) :
    (⊤ : SimpleGraph V).triangleCountAt v = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  have h1 :=
    (⊤ : SimpleGraph V).two_mul_card_inducedWedgeFinset_sphereFinset_one_add_triangleCountAt v
  have hempty : (⊤ : SimpleGraph V).inducedWedgeFinset ((⊤ : SimpleGraph V).sphereFinset v 1)
      ((⊤ : SimpleGraph V).sphereFinset v 1) = ∅ := by
    ext e; refine Sym2.ind (fun u w ↦ ?_) e
    simp only [mem_inducedWedgeFinset_sphereFinset_one_mk, top_adj, Finset.notMem_empty, iff_false]
    tauto
  rw [hempty, Finset.card_empty, mul_zero, zero_add] at h1
  rw [h1, degree_top_eq, Nat.sub_sub]

/-- On `⊤` with `3 ≤ Fintype.card V`, every vertex has vertex clustering coefficient `1`. -/
theorem vertexClusteringCoeff_top [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) (v : V) :
    (⊤ : SimpleGraph V).vertexClusteringCoeff v = 1 := by
  rw [vertexClusteringCoeff, triangleCountAt_top, degree_top_eq, Nat.sub_sub]
  have hpos : 0 < (Fintype.card V - 1) * (Fintype.card V - 2) := Nat.mul_pos (by omega) (by omega)
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- On `⊤` with `3 ≤ Fintype.card V`, the local clustering coefficient is `1`. -/
theorem localClusteringCoeff_top [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).localClusteringCoeff = 1 := by
  rw [localClusteringCoeff]
  have hsum : (∑ v : V, (⊤ : SimpleGraph V).vertexClusteringCoeff v) = (Fintype.card V : ℝ) := by
    simp [vertexClusteringCoeff_top hn]
  rw [hsum]; exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- On `⊤` with `3 ≤ Fintype.card V`, the global clustering coefficient is `1`. -/
theorem globalClusteringCoeff_top [Fintype V] [DecidableEq V] (hn : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).globalClusteringCoeff = 1 := by
  rw [globalClusteringCoeff]
  have htri : (⊤ : SimpleGraph V).orderedTriangleCount =
      Fintype.card V * ((Fintype.card V - 1) * (Fintype.card V - 2)) := by
    rw [orderedTriangleCount]; simp [triangleCountAt_top]
  have hwed : (⊤ : SimpleGraph V).wedgeCount =
      Fintype.card V * ((Fintype.card V - 1) * (Fintype.card V - 2)) := by
    rw [wedgeCount, Finset.sum_congr rfl fun v _ ↦ by rw [degree_top_eq, Nat.sub_sub]]; simp
  rw [htri, hwed]
  have hpos : 0 < Fintype.card V * ((Fintype.card V - 1) * (Fintype.card V - 2)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- Specialization of `SimpleGraph.triangleCountAt_top` to `Fin n`. -/
theorem triangleCountAt_top_fin {n : ℕ} (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).triangleCountAt v = (n - 1) * (n - 2) := by
  simpa using triangleCountAt_top v

/-- Specialization of `SimpleGraph.vertexClusteringCoeff_top` to `Fin n` for `3 ≤ n`. -/
theorem vertexClusteringCoeff_top_fin {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (⊤ : SimpleGraph (Fin n)).vertexClusteringCoeff v = 1 :=
  vertexClusteringCoeff_top (by simpa using hn) v

/-- Specialization of `SimpleGraph.localClusteringCoeff_top` to `Fin n` for `3 ≤ n`. -/
theorem localClusteringCoeff_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).localClusteringCoeff = 1 :=
  localClusteringCoeff_top (by simpa using hn)

/-- Specialization of `SimpleGraph.globalClusteringCoeff_top` to `Fin n` for `3 ≤ n`. -/
theorem globalClusteringCoeff_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).globalClusteringCoeff = 1 :=
  globalClusteringCoeff_top (by simpa using hn)

/-- Concrete nontrivial witness on `pathGraph 3`: endpoints `0` and `2` form a wedge with unique
common neighbor `1`, while both clustering coefficients vanish. -/
theorem pathGraph_three_wedge_and_clustering_witness :
    s((0 : Fin 3), (2 : Fin 3)) ∈ (pathGraph 3).wedgeSet ∧
      (pathGraph 3).commonNeighborCount 0 2 = 1 ∧
      (pathGraph 3).localClusteringCoeff = 0 ∧ (pathGraph 3).globalClusteringCoeff = 0 := by
  have hed : (pathGraph 3).edist 0 2 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, by simp [pathGraph_adj], 1, by simp [pathGraph_adj], by simp [pathGraph_adj]⟩
  have hacyc : (pathGraph 3).IsAcyclic := isAcyclic_pathGraph 3
  exact ⟨mem_wedgeSet_mk.mpr hed, hacyc.commonNeighborCount_eq_one_of_edist_eq_two hed,
    hacyc.localClusteringCoeff_eq_zero, hacyc.globalClusteringCoeff_eq_zero⟩

/-- Concrete nontrivial witness on `⊤ : SimpleGraph (Fin 3)`: empty wedge set and unit local and
global clustering coefficients. -/
theorem top_fin_three_clustering_witness :
    (⊤ : SimpleGraph (Fin 3)).wedgeSet = ∅ ∧
      (⊤ : SimpleGraph (Fin 3)).localClusteringCoeff = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).globalClusteringCoeff = 1 := by
  refine ⟨?_, localClusteringCoeff_top_fin le_rfl, globalClusteringCoeff_top_fin le_rfl⟩
  ext e; refine Sym2.ind (fun u w ↦ ?_) e
  simp only [mem_wedgeSet_iff, top_adj, Set.mem_empty_iff_false, iff_false]; tauto

end ClusteringCoefficients

/-! ### Tree 2-Ball Identities -/

section TreeTwoBall
variable {V : Type*}

/-- In an acyclic graph, no two vertices in `G.sphereSet v 1` are adjacent. -/
theorem IsAcyclic.not_adj_of_mem_sphereSet_one {G : SimpleGraph V} (hG : G.IsAcyclic) {v u w : V}
    (hu : u ∈ G.sphereSet v 1) (hw : w ∈ G.sphereSet v 1) : ¬ G.Adj u w := by
  rw [sphereSet_one, mem_neighborSet] at hu hw
  exact fun huw ↦ hG.not_adj_of_commonNeighbor hu huw hw.symm

/-- In an acyclic graph, no two vertices in `G.sphereSet v 2` are adjacent. -/
theorem IsAcyclic.not_adj_of_mem_sphereSet_two {G : SimpleGraph V} (hG : G.IsAcyclic) {v x y : V}
    (hx : x ∈ G.sphereSet v 2) (hy : y ∈ G.sphereSet v 2) : ¬ G.Adj x y := fun hxy ↦ by
  obtain ⟨hxv, -, ux, hvux, huxx⟩ := mem_sphereSet_two_iff.mp hx
  obtain ⟨hyv, -, uy, hvuy, huyy⟩ := mem_sphereSet_two_iff.mp hy
  by_cases huxy : ux = uy
  · subst huxy; exact hG.not_adj_of_commonNeighbor huxx hxy huyy.symm
  · have hux_ne_y : ux ≠ y := fun h ↦ by
      have h12 : (1 : ℕ∞) = 2 :=
        (edist_eq_one_iff_adj.mpr hvux).symm.trans (h ▸ mem_sphereSet.mp hy)
      norm_num at h12
    let p₁ : G.Path v y := ⟨Walk.cons hvuy (Walk.cons huyy Walk.nil), by
      rw [Walk.isPath_def]; simp [hvuy.ne, hyv.symm, huyy.ne]⟩
    let p₂ : G.Path v y := ⟨Walk.cons hvux (Walk.cons huxx (Walk.cons hxy Walk.nil)), by
      rw [Walk.isPath_def]; simp [hvux.ne, hxv.symm, hyv.symm, huxx.ne, hux_ne_y, hxy.ne]⟩
    have hlen := congrArg (fun p : G.Path v y ↦ p.val.length)
        ((hG.subsingleton_path v y).elim p₁ p₂)
    simp [p₁, p₂] at hlen

/-- In an acyclic graph, `G.inducedSphere v 1` has empty edge set. -/
theorem IsAcyclic.edgeSet_inducedSphere_one {G : SimpleGraph V} (hG : G.IsAcyclic) (v : V) :
    (G.inducedSphere v 1).edgeSet = ∅ := by
  ext e; refine Sym2.ind
      (fun x y ↦ ?_) e; simp [hG.not_adj_of_mem_sphereSet_one x.property y.property]

/-- In an acyclic graph, `G.inducedSphere v 2` has empty edge set. -/
theorem IsAcyclic.edgeSet_inducedSphere_two {G : SimpleGraph V} (hG : G.IsAcyclic) (v : V) :
    (G.inducedSphere v 2).edgeSet = ∅ := by
  ext e; refine Sym2.ind
      (fun x y ↦ ?_) e; simp [hG.not_adj_of_mem_sphereSet_two x.property y.property]

/-- In an acyclic graph, every `w ∈ G.sphereSet v 2` has a unique neighbor in `G.sphereSet v 1`. -/
theorem IsAcyclic.existsUnique_adj_sphereSet_one_of_mem_sphereSet_two {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v w : V} (hw : w ∈ G.sphereSet v 2) :
    ∃! u : V, u ∈ G.sphereSet v 1 ∧ G.Adj u w := by
  obtain ⟨u, hu, huniq⟩ := hG.existsUnique_commonNeighbor_of_edist_eq_two (mem_sphereSet.mp hw)
  exact ⟨u, ⟨by simpa [sphereSet_one, mem_neighborSet] using hu.1, hu.2.symm⟩, fun u' ⟨hu', hu'w⟩ ↦
    huniq u' ⟨by simpa [sphereSet_one, mem_neighborSet] using hu', hu'w.symm⟩⟩

/-- In an acyclic graph, every `w ∈ G.sphereSet v 2` has degree `1` in `G.inducedBall v 2`. -/
theorem IsAcyclic.degree_inducedBall_two_eq_one_of_mem_sphereSet_two {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v w : V} (hw : w ∈ G.sphereSet v 2)
    [Fintype ((G.inducedBall v 2).neighborSet ⟨w, G.sphereSet_subset_closedBallSet v 2 hw⟩)] :
    (G.inducedBall v 2).degree ⟨w, G.sphereSet_subset_closedBallSet v 2 hw⟩ = 1 := by
  obtain ⟨u, ⟨hu1, huw⟩, huniq⟩ := hG.existsUnique_adj_sphereSet_one_of_mem_sphereSet_two hw
  let w' : G.closedBallSet v 2 := ⟨w, G.sphereSet_subset_closedBallSet v 2 hw⟩
  let u' : G.closedBallSet v 2 := ⟨u, by rw [mem_closedBallSet, mem_sphereSet.mp hu1]; norm_num⟩
  have hmem : ∀ z : G.closedBallSet v 2, z ∈ (G.inducedBall v 2).neighborSet w' ↔ z = u' := by
    rintro ⟨z, hz⟩; simp only [mem_neighborSet, inducedBall_adj, Subtype.mk.injEq, w', u']
    refine ⟨fun hwz ↦ ?_, fun hzu ↦ hzu ▸ huw.symm⟩
    have hne0 : G.edist v z ≠ 0 := fun h0 ↦
      (mem_sphereSet_two_iff.mp hw).2.1 ((edist_eq_zero_iff.mp h0) ▸ hwz.symm)
    have hne2 : G.edist v z ≠ 2 :=
      fun h2 ↦ hG.not_adj_of_mem_sphereSet_two hw (mem_sphereSet.mpr h2) hwz
    have hlt2 : G.edist v z < (1 : ℕ∞) + 1 := by
      simpa [one_add_one_eq_two] using lt_of_le_of_ne (mem_closedBallSet.mp hz) hne2
    exact huniq z ⟨mem_sphereSet.mpr (le_antisymm ((ENat.lt_add_one_iff ENat.one_ne_top).mp hlt2)
      (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))), hwz.symm⟩
  rw [← card_neighborSet_eq_degree]
  exact Fintype.card_eq_one_iff.mpr
    ⟨⟨u', (hmem u').mpr rfl⟩, fun ⟨z, hz⟩ ↦ Subtype.ext ((hmem z).mp hz)⟩

/-- In an acyclic graph, every vertex of `G.inducedSphere v 2` has degree `0`. -/
theorem IsAcyclic.degree_inducedSphere_two_eq_zero {G : SimpleGraph V} (hG : G.IsAcyclic) {v : V}
    (w : G.sphereSet v 2) [Fintype ((G.inducedSphere v 2).neighborSet w)] :
    (G.inducedSphere v 2).degree w = 0 := by
  rw [← card_neighborSet_eq_degree]
  have hempty : IsEmpty ((G.inducedSphere v 2).neighborSet w) :=
    ⟨fun ⟨z, hz⟩ ↦ hG.not_adj_of_mem_sphereSet_two w.property z.property hz⟩
  exact Fintype.card_eq_zero

/-- In an acyclic graph, there are no wedges joining `G.sphereSet v 1` and `G.sphereSet v 2`. -/
theorem IsAcyclic.inducedWedgeSet_sphereSet_one_two {G : SimpleGraph V} (hG : G.IsAcyclic)
    (v : V) : G.inducedWedgeSet (G.sphereSet v 1) (G.sphereSet v 2) = ∅ := by
  ext e; refine Sym2.ind (fun a b ↦ ?_) e
  simp only [mem_inducedWedgeSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hed hmem
  have hmain : ∀ {u w : V}, G.edist u w = 2 → u ∈ G.sphereSet v 1 → w ∈ G.sphereSet v 2 →
      False := fun {u w} huw hu1 hw2 ↦ by
    have hvu : G.Adj v u := by simpa [sphereSet_one, mem_neighborSet] using hu1
    obtain ⟨hne_uw, -, x, hux, hxw⟩ := mem_wedgeSet_iff.mp (mem_wedgeSet_mk.mpr huw)
    obtain ⟨hwv, hna_vw, y, hvy, hyw⟩ := mem_sphereSet_two_iff.mp hw2
    have hvx : v ≠ x := fun h ↦ hna_vw (h ▸ hxw)
    let p₁ : G.Path v w := ⟨Walk.cons hvy (Walk.cons hyw Walk.nil), by
      rw [Walk.isPath_def]; simp [hvy.ne, hwv.symm, hyw.ne]⟩
    let p₂ : G.Path v w := ⟨Walk.cons hvu (Walk.cons hux (Walk.cons hxw Walk.nil)), by
      rw [Walk.isPath_def]; simp [hvu.ne, hvx, hwv.symm, hux.ne, hne_uw, hxw.ne]⟩
    have hlen := congrArg (fun p : G.Path v w ↦ p.val.length)
        ((hG.subsingleton_path v w).elim p₁ p₂)
    simp [p₁, p₂] at hlen
  rcases hmem with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hmain hed ha hb
  · exact hmain (by rwa [edist_comm]) hb ha

/-- In an acyclic graph, `s(x, y)` lies in the wedge set induced by `G.sphereSet v 2` iff `x ≠ y`
in `G.sphereSet v 2` share a common parent in `G.sphereSet v 1`. -/
theorem IsAcyclic.mem_inducedWedgeSet_sphereSet_two_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    {v x y : V} :
    s(x, y) ∈ G.inducedWedgeSet (G.sphereSet v 2) (G.sphereSet v 2) ↔
      x ∈ G.sphereSet v 2 ∧ y ∈ G.sphereSet v 2 ∧ x ≠ y ∧
        ∃ u ∈ G.sphereSet v 1, G.Adj u x ∧ G.Adj u y := by
  rw [mem_inducedWedgeSet_self_mk, edist_eq_two_iff]
  refine ⟨fun ⟨⟨hxy, _, w, hw⟩, hx2, hy2⟩ ↦ ?_, fun ⟨hx2, hy2, hxy, u, _, hux, huy⟩ ↦
    ⟨⟨hxy, hG.not_adj_of_mem_sphereSet_two hx2 hy2, u, hux.symm, huy.symm⟩, hx2, hy2⟩⟩
  rw [G.mem_commonNeighbors] at hw; refine ⟨hx2, hy2, hxy, ?_⟩
  obtain ⟨ux, ⟨hux1, huxx⟩, -⟩ := hG.existsUnique_adj_sphereSet_one_of_mem_sphereSet_two hx2
  obtain ⟨uy, ⟨huy1, huyy⟩, -⟩ := hG.existsUnique_adj_sphereSet_one_of_mem_sphereSet_two hy2
  have hvux : G.Adj v ux := by simpa [sphereSet_one, mem_neighborSet] using hux1
  have hvuy : G.Adj v uy := by simpa [sphereSet_one, mem_neighborSet] using huy1
  by_cases huxy : ux = uy
  · subst huxy; exact ⟨ux, hux1, huxx, huyy⟩
  · exfalso
    have hvw : v ≠ w := fun h ↦ (mem_sphereSet_two_iff.mp hx2).2.1 (h ▸ hw.1.symm)
    have hux_ne_w : ux ≠ w := fun h ↦ huxy (hG.subsingleton_commonNeighbors
      (mem_sphereSet_two_iff.mp hy2).1.symm ⟨hvux, h ▸ hw.2⟩ ⟨hvuy, huyy.symm⟩)
    have hux_ne_y : ux ≠ y := fun h ↦ by
      have h12 : (1 : ℕ∞) = 2 := (mem_sphereSet.mp hux1).symm.trans (h ▸ mem_sphereSet.mp hy2)
      norm_num at h12
    let p₁ : G.Path v y := ⟨Walk.cons hvuy (Walk.cons huyy Walk.nil), by
      rw [Walk.isPath_def]; simp [hvuy.ne, (mem_sphereSet_two_iff.mp hy2).1.symm, huyy.ne]⟩
    let p₂ : G.Path v y :=
      ⟨Walk.cons hvux (Walk.cons huxx (Walk.cons hw.1 (Walk.cons hw.2.symm Walk.nil))), by
        rw [Walk.isPath_def]; simp [hvux.ne, (mem_sphereSet_two_iff.mp hx2).1.symm, hvw,
          (mem_sphereSet_two_iff.mp hy2).1.symm, huxx.ne, hux_ne_w, hux_ne_y, hw.1.ne, hxy,
          hw.2.ne.symm]⟩
    have hlen := congrArg (fun p : G.Path v y ↦ p.val.length)
        ((hG.subsingleton_path v y).elim p₁ p₂)
    simp [p₁, p₂] at hlen

section FiniteDegreeIdentities
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `∑ u ∈ N(v), (G.degree u - 1)` equals `(∑ u ∈ N(v), G.degree u) - G.degree v`. -/
theorem sum_degree_sub_one_eq_sum_degree_sub (v : V) :
    (∑ u ∈ G.neighborFinset v, (G.degree u - 1)) =
      (∑ u ∈ G.neighborFinset v, G.degree u) - G.degree v := by
  have hadd : (∑ u ∈ G.neighborFinset v, (G.degree u - 1)) + G.degree v =
      ∑ u ∈ G.neighborFinset v, G.degree u := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hpos : 1 ≤ G.degree u := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_le_card.mpr ⟨v, (mem_neighborFinset G u v).mpr
        ((mem_neighborFinset G v u).mp hu).symm⟩
    omega
  omega

/-- Algebraic identity relating `N = G.degree v`, `M = (∑ u ∈ N(v), G.degree u) - N`, and
`P = ∑ u ∈ N(v), (G.degree u - 1) * (G.degree u - 2)`. -/
theorem sum_degree_sq_sub_eq_sum_falling_two (v : V) :
    (∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) ^ 2) - (G.degree v : ℤ) -
        3 * (((∑ u ∈ G.neighborFinset v, G.degree u) - G.degree v : ℕ) : ℤ) =
      ((∑ u ∈ G.neighborFinset v, (G.degree u - 1) * (G.degree u - 2) : ℕ) : ℤ) := by
  rw [← G.sum_degree_sub_one_eq_sum_degree_sub v, ← card_neighborFinset_eq_degree]
  push_cast; rw [Finset.card_eq_sum_ones, Finset.mul_sum]; push_cast
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpos : 1 ≤ G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (mem_neighborFinset G u v).mpr
      ((mem_neighborFinset G v u).mp hu).symm⟩
  rcases eq_or_lt_of_le hpos with hd1 | hd2
  · rw [← hd1]; norm_num
  · have h2 : 2 ≤ G.degree u := hd2; rw [Int.ofNat_sub hpos, Int.ofNat_sub h2]; ring

variable {G}

/-- In a finite acyclic graph, `G.sphereFinset v 2` decomposes as the disjoint union over
`u ∈ G.neighborFinset v` of `(G.neighborFinset u).erase v`. -/
theorem IsAcyclic.sphereFinset_two_eq_biUnion [DecidableEq V] (hG : G.IsAcyclic) (v : V) :
    G.sphereFinset v 2 = (G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v := by
  ext w
  simp only [mem_sphereFinset_two_iff, Finset.mem_biUnion, mem_neighborFinset, Finset.mem_erase]
  exact ⟨fun ⟨hwv, _, u, hvu, huw⟩ ↦ ⟨u, hvu, hwv, huw⟩, fun ⟨u, hvu, hwv, huw⟩ ↦
    ⟨hwv, fun hvw ↦ hG.not_adj_of_commonNeighbor hvu huw hvw.symm, u, hvu, huw⟩⟩

/-- In a finite acyclic graph, `(G.sphereFinset v 2).card = ∑ u ∈ N(v), (G.degree u - 1)`. -/
theorem IsAcyclic.card_sphereFinset_two_eq_sum_degree_sub_one (hG : G.IsAcyclic) (v : V) :
    (G.sphereFinset v 2).card = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
  classical
  rw [hG.sphereFinset_two_eq_biUnion v, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hv : v ∈ G.neighborFinset u :=
      (mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm
    rw [Finset.card_erase_of_mem hv, card_neighborFinset_eq_degree]
  · intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint ((G.neighborFinset u₁).erase v) ((G.neighborFinset u₂).erase v)
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rw [Finset.mem_erase, mem_neighborFinset] at hw₁ hw₂
    rw [Finset.mem_coe, mem_neighborFinset] at hu₁ hu₂
    exact hne (hG.subsingleton_commonNeighbors hw₁.1.symm ⟨hu₁, hw₁.2.symm⟩ ⟨hu₂, hw₂.2.symm⟩)

/-- In a finite acyclic graph, `(G.sphereFinset v 2).card = (∑ u ∈ N(v), G.degree u) - G.degree v`.
-/
theorem IsAcyclic.card_sphereFinset_two_eq_sum_degree_sub (hG : G.IsAcyclic) (v : V) :
    (G.sphereFinset v 2).card = (∑ u ∈ G.neighborFinset v, G.degree u) - G.degree v := by
  rw [hG.card_sphereFinset_two_eq_sum_degree_sub_one v, G.sum_degree_sub_one_eq_sum_degree_sub v]

end FiniteDegreeIdentities

section FiniteAcyclicWedges
variable [Fintype V] {G : SimpleGraph V}

/-- In a finite acyclic graph, the cross-sphere induced wedge finset between `G.sphereFinset v 1`
and `G.sphereFinset v 2` is empty. -/
theorem IsAcyclic.inducedWedgeFinset_sphereFinset_one_two (hG : G.IsAcyclic) (v : V) :
    G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 2) = ∅ := by
  rw [← Finset.coe_inj, coe_inducedWedgeFinset, coe_sphereFinset, coe_sphereFinset,
    Finset.coe_empty]
  exact hG.inducedWedgeSet_sphereSet_one_two v

theorem IsAcyclic.mem_inducedWedgeFinset_sphereFinset_two_iff (hG : G.IsAcyclic) {v x y : V} :
    s(x, y) ∈ G.inducedWedgeFinset (G.sphereFinset v 2) (G.sphereFinset v 2) ↔
      x ∈ G.sphereFinset v 2 ∧ y ∈ G.sphereFinset v 2 ∧ x ≠ y ∧
        ∃ u ∈ G.sphereFinset v 1, G.Adj u x ∧ G.Adj u y := by
  rw [← Finset.mem_coe, coe_inducedWedgeFinset, coe_sphereFinset,
    hG.mem_inducedWedgeSet_sphereSet_two_iff]; simp

/-- In a finite acyclic graph, twice the cardinality of the induced wedge set on
`G.sphereFinset v 1` equals `G.degree v * (G.degree v - 1)`. -/
theorem IsAcyclic.two_mul_card_inducedWedgeFinset_sphereFinset_one [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (v : V) :
    2 * (G.inducedWedgeFinset (G.sphereFinset v 1) (G.sphereFinset v 1)).card =
      G.degree v * (G.degree v - 1) := by
  have h := G.two_mul_card_inducedWedgeFinset_sphereFinset_one_add_triangleCountAt v
  rw [hG.triangleCountAt_eq_zero v, add_zero] at h; exact h

/-- In a finite acyclic graph, twice the cardinality of the induced wedge finset on
`G.sphereFinset v 2` equals `∑ u ∈ G.neighborFinset v, (G.degree u - 1) * (G.degree u - 2)`. -/
theorem IsAcyclic.two_mul_card_inducedWedgeFinset_sphereFinset_two [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (v : V) :
    2 * (G.inducedWedgeFinset (G.sphereFinset v 2) (G.sphereFinset v 2)).card =
      ∑ u ∈ G.neighborFinset v, (G.degree u - 1) * (G.degree u - 2) := by
  classical
  have hnd : ∀ e ∈ G.inducedWedgeFinset (G.sphereFinset v 2) (G.sphereFinset v 2), ¬ e.IsDiag :=
    fun e he ↦ G.not_isDiag_of_mem_wedgeSet (mem_inducedWedgeFinset.mp he).1
  rw [two_mul_card_eq_card_ordered_pairs _ hnd]
  have hset : (Finset.univ.filter fun p : V × V ↦
        s(p.1, p.2) ∈ G.inducedWedgeFinset (G.sphereFinset v 2) (G.sphereFinset v 2)) =
      (G.neighborFinset v).biUnion fun u ↦ ((G.neighborFinset u).erase v).offDiag := by
    ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      hG.mem_inducedWedgeFinset_sphereFinset_two_iff, Finset.mem_biUnion, Finset.mem_offDiag,
      Finset.mem_erase, mem_neighborFinset, sphereFinset_one]
    exact ⟨fun ⟨hx2, hy2, hxy, u, hvu, hux, huy⟩ ↦
        ⟨u, hvu, ⟨(mem_sphereFinset_two_iff.mp hx2).1, hux⟩,
          ⟨(mem_sphereFinset_two_iff.mp hy2).1, huy⟩, hxy⟩,
      fun ⟨u, hvu, ⟨hxv, hux⟩, ⟨hyv, huy⟩, hxy⟩ ↦
        ⟨mem_sphereFinset_two_iff.mpr ⟨hxv,
            fun hvx ↦ hG.not_adj_of_commonNeighbor hvu hux hvx.symm, u, hvu, hux⟩,
          mem_sphereFinset_two_iff.mpr ⟨hyv,
            fun hvy ↦ hG.not_adj_of_commonNeighbor hvu huy hvy.symm, u, hvu, huy⟩,
          hxy, u, hvu, hux, huy⟩⟩
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hv : v ∈ G.neighborFinset u :=
      (mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm
    rw [Finset.offDiag_card, Finset.card_erase_of_mem hv, card_neighborFinset_eq_degree]
    set d := G.degree u - 1
    have hd : d * d - d = d * (d - 1) := by
      cases d with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ, Nat.add_sub_cancel]
    rw [hd, Nat.sub_sub]
  · intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (((G.neighborFinset u₁).erase v).offDiag)
      (((G.neighborFinset u₂).erase v).offDiag)
    rw [Finset.disjoint_left]; intro ⟨x, y⟩ hp₁ hp₂
    rw [Finset.mem_offDiag, Finset.mem_erase, mem_neighborFinset] at hp₁ hp₂
    rw [Finset.mem_coe, mem_neighborFinset] at hu₁ hu₂
    exact hne (hG.subsingleton_commonNeighbors hp₁.1.1.symm
      ⟨hu₁, hp₁.1.2.symm⟩ ⟨hu₂, hp₂.1.2.symm⟩)

end FiniteAcyclicWedges
end TreeTwoBall

/-! ### Deterministic 2-Ball Degree-4 Tail Bound -/

section DegreeFourBound
variable {V : Type*} [Fintype V]

/-- For threshold `K : ℕ` and vertex `v : V`, the sum of degrees of neighbors `u` of `v` whose
incident edge `(v, u)` has maximum endpoint degree strictly exceeding `K`. -/
def highDegreeNeighborSum (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, if K < max (G.degree v) (G.degree u) then G.degree u else 0

theorem highDegreeNeighborSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) (v : V) :
    G.highDegreeNeighborSum K v =
      ∑ u ∈ G.neighborFinset v, if K < max (G.degree v) (G.degree u) then G.degree u else 0 := rfl

/-- For any finite simple graph `G` and vertex `v`, the radius-`2` closed ball has cardinality at
most `1 + ∑ u ∈ G.neighborFinset v, G.degree u`. -/
theorem card_closedBallFinset_two_le_one_add_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (G.closedBallFinset v 2).card ≤ 1 + ∑ u ∈ G.neighborFinset v, G.degree u := by
  classical
  have hsub :
      G.sphereFinset v 2 ⊆ (G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v :=
    fun w hw ↦ by
      obtain ⟨hwv, -, u, hvu, huw⟩ := mem_sphereFinset_two_iff.mp hw
      exact Finset.mem_biUnion.mpr ⟨u, (mem_neighborFinset G v u).mpr hvu,
        Finset.mem_erase.mpr ⟨hwv, (mem_neighborFinset G u w).mpr huw⟩⟩
  have hs2 : (G.sphereFinset v 2).card ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hv : v ∈ G.neighborFinset u :=
      (mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm
    rw [Finset.card_erase_of_mem hv, card_neighborFinset_eq_degree]
  have hle : G.degree v ≤ ∑ u ∈ G.neighborFinset v, G.degree u := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun u hu ↦ card_neighborFinset_eq_degree (G := G) (v := u) ▸
      Finset.one_le_card.mpr
        ⟨v, (mem_neighborFinset G u v).mpr ((mem_neighborFinset G v u).mp hu).symm⟩
  have hsum := G.sum_degree_sub_one_eq_sum_degree_sub v
  rw [G.card_closedBallFinset_two v]; omega

/-- Threshold split of `1 + ∑ u ∈ G.neighborFinset v, G.degree u` into `1 + K ^ 2` plus
`G.highDegreeNeighborSum K v`. -/
theorem one_add_sum_degree_le_one_add_sq_add_highDegreeNeighborSum (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) (v : V) :
    1 + ∑ u ∈ G.neighborFinset v, G.degree u ≤ 1 + K ^ 2 + G.highDegreeNeighborSum K v := by
  have hsplit : (∑ u ∈ G.neighborFinset v, G.degree u) =
      (∑ u ∈ G.neighborFinset v, if K < max (G.degree v) (G.degree u) then 0 else G.degree u) +
        G.highDegreeNeighborSum K v := by
    rw [highDegreeNeighborSum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  have hlow :
      (∑ u ∈ G.neighborFinset v, if K < max (G.degree v) (G.degree u) then 0 else G.degree u) ≤
        K ^ 2 := by
    by_cases hv : K < G.degree v
    · rw [Finset.sum_eq_zero fun u _ ↦ by
        have hm : K < max (G.degree v) (G.degree u) := lt_of_lt_of_le hv (le_max_left _ _)
        split_ifs; rfl]
      exact Nat.zero_le _
    · push Not at hv
      have h1 : (∑ u ∈ G.neighborFinset v,
          if K < max (G.degree v) (G.degree u) then 0 else G.degree u) ≤
          ∑ _u ∈ G.neighborFinset v, K := Finset.sum_le_sum fun u _ ↦ by
        split_ifs with h
        · exact Nat.zero_le _
        · push Not at h; exact le_trans (le_max_right _ _) h
      rw [Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree] at h1
      exact h1.trans ((Nat.mul_le_mul_right K hv).trans_eq (sq K).symm)
  omega

private lemma mul_sq_add_mul_sq_le_two_mul_cube_trunc (a b K : ℕ) :
    (if K < max a b then a * b ^ 2 + b * a ^ 2 else 0) ≤
      2 * ((if K < a then a ^ 3 else 0) + (if K < b then b ^ 3 else 0)) := by
  have hcube : a * b ^ 2 + b * a ^ 2 ≤ a ^ 3 + b ^ 3 := by
    have hz : ((a * b ^ 2 + b * a ^ 2 : ℕ) : ℤ) ≤ ((a ^ 3 + b ^ 3 : ℕ) : ℤ) := by
      push_cast; nlinarith [sq_nonneg ((a : ℤ) - b)]
    exact_mod_cast hz
  by_cases ha : K < a <;> by_cases hb : K < b
  · have hmax : K < max a b := lt_of_lt_of_le ha (le_max_left _ _)
    simp only [hmax, ha, hb, ↓reduceIte]; omega
  · have hmax : K < max a b := lt_of_lt_of_le ha (le_max_left _ _)
    have hb3 : b ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simp only [hmax, ha, hb, ↓reduceIte, add_zero]; omega
  · have hmax : K < max a b := lt_of_lt_of_le hb (le_max_right _ _)
    have ha3 : a ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left (by omega) 3
    simp only [hmax, ha, hb, ↓reduceIte, zero_add]; omega
  · have hmax : ¬ K < max a b := by omega
    simp [hmax, ha, hb]

/-- Natural-number Cauchy--Schwarz / degree-monotone bound on
`∑ v, (G.highDegreeNeighborSum K v) ^ 2`. -/
theorem sum_sq_highDegreeNeighborSum_le (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    (∑ v : V, (G.highDegreeNeighborSum K v) ^ 2) ≤
      2 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
  have hcs : ∀ v : V, (G.highDegreeNeighborSum K v) ^ 2 ≤ G.degree v * ∑ u ∈ G.neighborFinset v,
        if K < max (G.degree v) (G.degree u) then G.degree u ^ 2 else 0 := fun v ↦ by
    have hsq := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset v)
      (f := fun u ↦ (if K < max (G.degree v) (G.degree u) then (G.degree u : ℤ) else 0))
    rw [card_neighborFinset_eq_degree] at hsq
    have hlhs : ((G.highDegreeNeighborSum K v : ℕ) : ℤ) = ∑ u ∈ G.neighborFinset v,
        if K < max (G.degree v) (G.degree u) then (G.degree u : ℤ) else 0 := by
      rw [highDegreeNeighborSum]; push_cast
      exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    have hrhs : ((∑ u ∈ G.neighborFinset v,
        if K < max (G.degree v) (G.degree u) then G.degree u ^ 2 else 0 : ℕ) : ℤ) =
        ∑ u ∈ G.neighborFinset v,
          (if K < max (G.degree v) (G.degree u) then (G.degree u : ℤ) else 0) ^ 2 := by
      push_cast; exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
    rw [← hlhs, ← hrhs] at hsq; exact_mod_cast hsq
  let f : V → V → ℕ := fun v u ↦ if G.Adj v u then
    (if K < max (G.degree v) (G.degree u) then G.degree v * G.degree u ^ 2 else 0) else 0
  have hstep1 : (∑ v : V, (G.highDegreeNeighborSum K v) ^ 2) ≤ ∑ v : V, ∑ u : V, f v u := by
    refine (Finset.sum_le_sum fun v _ ↦ hcs v).trans (le_of_eq (Finset.sum_congr rfl fun v _ ↦ ?_))
    have hfilt : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
      ext u; simp [mem_neighborFinset]
    rw [Finset.mul_sum, hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (if G.Adj v u then G.degree v *
        (if K < max (G.degree v) (G.degree u) then G.degree u ^ 2 else 0) else 0) = f v u
    dsimp [f]; split_ifs <;> simp
  have hleft : (∑ v : V, ∑ u : V,
        if G.Adj v u then 2 * (if K < G.degree v then G.degree v ^ 3 else 0) else 0) =
      2 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (G.Adj v)).card = G.degree v := by
      rw [← card_neighborFinset_eq_degree]; congr 1; ext u; simp [mem_neighborFinset]
    rw [hcard]; split_ifs <;> ring
  have hright : (∑ v : V, ∑ u : V,
        if G.Adj v u then 2 * (if K < G.degree u then G.degree u ^ 3 else 0) else 0) =
      2 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_).trans hleft
    by_cases hadj : G.Adj v u
    · simp [hadj, hadj.symm]
    · have huv : ¬ G.Adj u v := fun h ↦ hadj h.symm; simp [hadj, huv]
  have hdouble : 2 * (∑ v : V, (G.highDegreeNeighborSum K v) ^ 2) ≤
      4 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
    calc 2 * (∑ v : V, (G.highDegreeNeighborSum K v) ^ 2)
        ≤ (∑ v : V, ∑ u : V, f v u) + (∑ v : V, ∑ u : V, f u v) := by
          rw [two_mul, ← Finset.sum_comm (f := f)]; exact add_le_add hstep1 hstep1
      _ = ∑ v : V, ∑ u : V, (f v u + f u v) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib ..).symm
      _ ≤ ∑ v : V, ∑ u : V,
            ((if G.Adj v u then 2 * (if K < G.degree v then G.degree v ^ 3 else 0) else 0) +
              (if G.Adj v u then 2 * (if K < G.degree u then G.degree u ^ 3 else 0) else 0)) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
          by_cases hadj : G.Adj v u
          · have huv : G.Adj u v := hadj.symm
            have hpt := mul_sq_add_mul_sq_le_two_mul_cube_trunc (G.degree v) (G.degree u) K
            simp only [f, hadj, huv, ↓reduceIte, max_comm (G.degree u) (G.degree v)]
            by_cases hm : K < max (G.degree v) (G.degree u) <;>
              (simp only [hm, ↓reduceIte] at hpt ⊢; omega)
          · have huv : ¬ G.Adj u v := fun h ↦ hadj h.symm; simp [f, hadj, huv]
      _ = 4 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
          simp_rw [Finset.sum_add_distrib]; rw [hleft, hright]; ring
  omega

/-- Real-valued Cauchy--Schwarz / degree-monotone bound on
`∑ v, (G.highDegreeNeighborSum K v : ℝ) ^ 2`. -/
theorem sum_sq_highDegreeNeighborSum_real_le (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    (∑ v : V, (G.highDegreeNeighborSum K v : ℝ) ^ 2) ≤
      2 * ∑ v : V, if K < G.degree v then (G.degree v : ℝ) ^ 4 else 0 := by
  have h : ((∑ v : V, (G.highDegreeNeighborSum K v) ^ 2 : ℕ) : ℝ) ≤
      ((2 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 : ℕ) : ℝ) := by
    exact_mod_cast G.sum_sq_highDegreeNeighborSum_le K
  push_cast at h
  exact h.trans_eq (congrArg (2 * ·) (Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp))

/-- Natural-number tail bound for the squared cardinality of radius-`2` closed balls in terms of
the truncated fourth degree moment. -/
theorem sum_sq_card_closedBallFinset_two_tail_le (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) :
    (∑ v : V, if 2 * (1 + K ^ 2) < (G.closedBallFinset v 2).card then
        (G.closedBallFinset v 2).card ^ 2 else 0) ≤
      8 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 := by
  have hpt : ∀ v : V, (if 2 * (1 + K ^ 2) < (G.closedBallFinset v 2).card then
        (G.closedBallFinset v 2).card ^ 2 else 0) ≤ 4 * (G.highDegreeNeighborSum K v) ^ 2 :=
    fun v ↦ by
      split_ifs with hgt
      · have h1 := G.card_closedBallFinset_two_le_one_add_sum_degree v
        have h2 := G.one_add_sum_degree_le_one_add_sq_add_highDegreeNeighborSum K v
        have hle : (G.closedBallFinset v 2).card ≤ 2 * G.highDegreeNeighborSum K v := by omega
        exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)
      · exact Nat.zero_le _
  refine (Finset.sum_le_sum fun v _ ↦ hpt v).trans ?_; rw [← Finset.mul_sum]
  exact (Nat.mul_le_mul_left 4 (G.sum_sq_highDegreeNeighborSum_le K)).trans_eq (by ring)

/-- Real-valued tail bound for the squared cardinality of radius-`2` closed balls in terms of the
truncated fourth degree moment. -/
theorem sum_sq_card_closedBallFinset_two_tail_real_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : ℕ) :
    (∑ v : V, if 2 * (1 + K ^ 2) < (G.closedBallFinset v 2).card then
        ((G.closedBallFinset v 2).card : ℝ) ^ 2 else 0) ≤
      8 * ∑ v : V, if K < G.degree v then (G.degree v : ℝ) ^ 4 else 0 := by
  have h : ((∑ v : V, if 2 * (1 + K ^ 2) < (G.closedBallFinset v 2).card then
        (G.closedBallFinset v 2).card ^ 2 else 0 : ℕ) : ℝ) ≤
      ((8 * ∑ v : V, if K < G.degree v then G.degree v ^ 4 else 0 : ℕ) : ℝ) := by
    exact_mod_cast G.sum_sq_card_closedBallFinset_two_tail_le K
  push_cast at h
  exact (le_of_eq (Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp)).trans
    (h.trans_eq (congrArg (8 * ·) (Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp)))

end DegreeFourBound

end SimpleGraph
