module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.FinCases

/-!
# Strong Resolving Graphs and Strong Metric Dimension

This module develops mutually maximally distant vertices, strong resolving graphs, strong
resolution, strong metric dimension, the Oellermann–Peters-Fransen vertex-cover characterization,
Gallai's identity and independence numbers under disjoint graph sums, extremal bounds for
pairwise non-disjoint proper subset families, and concrete `[Nontrivial]` witnesses:

1. **Mutually maximally distant vertices and strong resolving graphs**:
   `SimpleGraph.MutuallyMaximallyDistant`, `SimpleGraph.FinitelyMutuallyMaximallyDistant` (its
   finite-distance refinement ruling out pairs in distinct connected components),
   `SimpleGraph.strongResolvingVertex`, and `SimpleGraph.strongResolvingVertexGraph`, with
   symmetry, diametral-pair and diameter-`2` sufficiency, adjacency-distance-`2` obstruction,
   and graph-isomorphism invariance (`SimpleGraph.Iso.strongResolvingVertexGraphCongr`).
2. **Strong resolution and strong metric dimension**: `SimpleGraph.StronglyResolves`,
   `SimpleGraph.FinitelyStronglyResolves` (its finite-distance refinement avoiding vacuous
   resolution by unreachable vertices on disconnected graphs),
   `SimpleGraph.IsStrongResolvingSet`, `SimpleGraph.strongMetricDimENat`, and
   `SimpleGraph.strongMetricDim`, including connected metric-generator implication, finite
   attainment, `ℕ∞` cast equivalence, and graph-isomorphism invariance.
3. **Oellermann–Peters-Fransen theorem (2007)**: on every finite connected graph `G`,
   strong resolving sets of `G` correspond via preimage along `Subtype.val` to vertex covers of
   `G.strongResolvingVertexGraph`
   (`SimpleGraph.Connected.isStrongResolvingSet_iff_isVertexCover`), identifying
   `(G.strongMetricDim : ℕ∞)` with `G.strongResolvingVertexGraph.vertexCoverNum` and
   `G.strongMetricDim` with `G.strongResolvingVertexGraph.vertexCoverNum.toNat`.
4. **Gallai's theorem and disjoint graph sums**:
   `SimpleGraph.vertexCoverNum_add_indepNum_eq_card_enat`,
   `SimpleGraph.vertexCoverNum_toNat_add_indepNum_eq_card`, and
   `SimpleGraph.indepNum_eq_one_add_of_iso_top_sum` (building on `SimpleGraph.indepNum_eq_of_iso`,
   `SimpleGraph.indepNum_sum_eq_add`, and `SimpleGraph.indepNum_top_of_nonempty`).
5. **Pairwise non-disjoint proper subset families**:
   `Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint` (with sharp `1 < Fintype.card α`
   threshold), `Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint_of_empty_notMem`,
   `Finset.card_le_two_pow_sub_one_of_intersecting`, and `Finset.card_filter_mem_ne_univ`.
6. **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on
   `starGraph (0 : Fin 3)`, `⊤ : SimpleGraph (Fin 3)`, and `Finset (Fin n)`.

## Main declarations

* `SimpleGraph.MutuallyMaximallyDistant`, `SimpleGraph.mutuallyMaximallyDistant_def`,
  `SimpleGraph.mutuallyMaximallyDistant_iff`, `SimpleGraph.MutuallyMaximallyDistant.ne`,
  `SimpleGraph.MutuallyMaximallyDistant.symm`,
  `SimpleGraph.MutuallyMaximallyDistant.of_ediam_le_edist`,
  `SimpleGraph.MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two`,
  `SimpleGraph.not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two`,
  `SimpleGraph.Iso.mutuallyMaximallyDistant_iff`,
  `SimpleGraph.FinitelyMutuallyMaximallyDistant`,
  `SimpleGraph.Connected.finitelyMutuallyMaximallyDistant_iff`.
* `SimpleGraph.strongResolvingVertex`, `SimpleGraph.strongResolvingVertex_def`,
  `SimpleGraph.mem_strongResolvingVertex`, `SimpleGraph.Iso.mem_strongResolvingVertex_iff`.
* `SimpleGraph.strongResolvingVertexGraph`, `SimpleGraph.strongResolvingVertexGraph_def`,
  `SimpleGraph.strongResolvingVertexGraph_adj`, `SimpleGraph.Iso.strongResolvingVertexGraphCongr`.
* `SimpleGraph.StronglyResolves`, `SimpleGraph.stronglyResolves_def`,
  `SimpleGraph.stronglyResolves_iff`, `SimpleGraph.StronglyResolves.symm`,
  `SimpleGraph.stronglyResolves_self_left`, `SimpleGraph.stronglyResolves_self_right`,
  `SimpleGraph.Iso.stronglyResolves_iff`, `SimpleGraph.FinitelyStronglyResolves`,
  `SimpleGraph.Connected.finitelyStronglyResolves_iff`.
* `SimpleGraph.IsStrongResolvingSet`, `SimpleGraph.isStrongResolvingSet_def`,
  `SimpleGraph.IsStrongResolvingSet.mono`, `SimpleGraph.isStrongResolvingSet_univ`,
  `SimpleGraph.Connected.isStrongResolvingSet_isMetricGenerator`,
  `SimpleGraph.Iso.isStrongResolvingSet_iff`.
* `SimpleGraph.strongMetricDimENat`, `SimpleGraph.strongMetricDimENat_def`,
  `SimpleGraph.strongMetricDim`, `SimpleGraph.strongMetricDim_def`,
  `SimpleGraph.exists_finset_card_eq_strongMetricDim`,
  `SimpleGraph.strongMetricDim_le_of_isStrongResolvingSet`, `SimpleGraph.strongMetricDim_le_card`,
  `SimpleGraph.coe_strongMetricDim_eq_strongMetricDimENat`,
  `SimpleGraph.strongMetricDimENat_lt_top_iff_exists_finset`,
  `SimpleGraph.Connected.metricDim_le_strongMetricDim`, `SimpleGraph.Iso.strongMetricDim_eq`,
  `SimpleGraph.Iso.strongMetricDimENat_eq`.
* `SimpleGraph.Connected.isStrongResolvingSet_iff_isVertexCover`,
  `SimpleGraph.Connected.coe_strongMetricDim_eq_vertexCoverNum`,
  `SimpleGraph.Connected.strongMetricDim_eq_vertexCoverNum_toNat`.
* `SimpleGraph.vertexCoverNum_add_indepNum_eq_card_enat`,
  `SimpleGraph.vertexCoverNum_toNat_add_indepNum_eq_card`,
  `SimpleGraph.indepNum_eq_one_add_of_iso_top_sum`.
* `Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint`,
  `Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint_of_empty_notMem`,
  `Finset.card_le_two_pow_sub_one_of_intersecting`, `Finset.card_filter_mem_ne_univ`.

## References

* E. Dodongeh, A. Moussavi, R. Nikandish, *Strong resolving graph of the intersection graph in
  commutative rings*, arXiv:2309.13284 (2023) (source licensed under CC BY 4.0).
-/

namespace SimpleGraph

/-! ### 1. Mutually Maximally Distant Vertices and the Strong Resolving Graph -/

section StrongResolvingGraph

variable {V W : Type*}

/-- Two vertices `u` and `v` in `G` are *mutually maximally distant* if `u ≠ v`, every neighbor of
`u` lies at extended distance at most `G.edist u v` from `v`, and every neighbor of `v` lies at
extended distance at most `G.edist u v` from `u`. On disconnected graphs, vertices in distinct
connected components have `G.edist u v = ⊤` and thus satisfy this predicate vacuously; see
`SimpleGraph.FinitelyMutuallyMaximallyDistant` for the finite-distance refinement. -/
@[expose] public def MutuallyMaximallyDistant (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ (∀ w ∈ G.neighborSet u, G.edist v w ≤ G.edist u v) ∧
    (∀ w ∈ G.neighborSet v, G.edist u w ≤ G.edist u v)

/-- Definitional expansion of `SimpleGraph.MutuallyMaximallyDistant`. -/
public theorem mutuallyMaximallyDistant_def (G : SimpleGraph V) (u v : V) :
    G.MutuallyMaximallyDistant u v ↔
      u ≠ v ∧ (∀ w ∈ G.neighborSet u, G.edist v w ≤ G.edist u v) ∧
        (∀ w ∈ G.neighborSet v, G.edist u w ≤ G.edist u v) := Iff.rfl

/-- Adjacency-form characterization of `SimpleGraph.MutuallyMaximallyDistant`. -/
public theorem mutuallyMaximallyDistant_iff (G : SimpleGraph V) (u v : V) :
    G.MutuallyMaximallyDistant u v ↔
      u ≠ v ∧ (∀ w, G.Adj u w → G.edist v w ≤ G.edist u v) ∧
        (∀ w, G.Adj v w → G.edist u w ≤ G.edist u v) := by
  simp [MutuallyMaximallyDistant]

/-- Mutually maximally distant vertices are distinct. -/
public theorem MutuallyMaximallyDistant.ne {G : SimpleGraph V} {u v : V}
    (h : G.MutuallyMaximallyDistant u v) : u ≠ v := h.1

/-- Mutual maximal distance is symmetric. -/
@[symm]
public theorem MutuallyMaximallyDistant.symm {G : SimpleGraph V} {u v : V}
    (h : G.MutuallyMaximallyDistant u v) : G.MutuallyMaximallyDistant v u :=
  ⟨h.1.symm, fun w hw ↦ (h.2.2 w hw).trans_eq edist_comm,
    fun w hw ↦ (h.2.1 w hw).trans_eq edist_comm⟩

/-- No vertex is mutually maximally distant from itself. -/
@[simp]
public theorem mutuallyMaximallyDistant_self (G : SimpleGraph V) (u : V) :
    ¬ G.MutuallyMaximallyDistant u u :=
  fun h ↦ h.ne rfl

/-- Any pair of distinct vertices attaining (or exceeding) the extended diameter of `G` is
mutually maximally distant. -/
public theorem MutuallyMaximallyDistant.of_ediam_le_edist {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hdiam : G.ediam ≤ G.edist u v) : G.MutuallyMaximallyDistant u v :=
  ⟨huv, fun _ _ ↦ edist_le_ediam.trans hdiam, fun _ _ ↦ edist_le_ediam.trans hdiam⟩

/-- Any pair of vertices at extended distance `2` in a graph of extended diameter at most `2` is
mutually maximally distant. -/
public theorem MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two {G : SimpleGraph V}
    {u v : V} (huv : G.edist u v = 2) (hdiam : G.ediam ≤ 2) :
    G.MutuallyMaximallyDistant u v :=
  MutuallyMaximallyDistant.of_ediam_le_edist
    (fun heq ↦ by
      rw [heq, edist_self] at huv
      exact absurd huv (by decide))
    (hdiam.trans_eq huv.symm)

/-- If `u` is adjacent to both `v` and `w` while `G.edist v w = 2`, then `u` and `v` are not
mutually maximally distant. -/
public theorem not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two {G : SimpleGraph V}
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.edist v w = 2) :
    ¬ G.MutuallyMaximallyDistant u v := by
  intro h
  have hle := h.2.1 w huw
  rw [edist_eq_one_iff_adj.mpr huv, hvw] at hle
  exact absurd hle (by decide)

/-- Graph isomorphisms preserve and reflect mutual maximal distance. -/
@[simp]
public theorem Iso.mutuallyMaximallyDistant_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) :
    H.MutuallyMaximallyDistant (f u) (f v) ↔ G.MutuallyMaximallyDistant u v := by
  simp only [SimpleGraph.mutuallyMaximallyDistant_iff, f.injective.ne_iff, f.surjective.forall,
    f.map_rel_iff, f.edist_eq]

/-- Two vertices `u` and `v` in `G` are *finitely mutually maximally distant* if they lie at finite
extended distance (`G.edist u v ≠ ⊤`) and satisfy `G.MutuallyMaximallyDistant u v`. Unlike
`G.MutuallyMaximallyDistant`, this excludes pairs in distinct connected components. -/
@[expose] public def FinitelyMutuallyMaximallyDistant (G : SimpleGraph V) (u v : V) : Prop :=
  G.edist u v ≠ ⊤ ∧ G.MutuallyMaximallyDistant u v

/-- Definitional expansion of `SimpleGraph.FinitelyMutuallyMaximallyDistant`. -/
public theorem finitelyMutuallyMaximallyDistant_def (G : SimpleGraph V) (u v : V) :
    G.FinitelyMutuallyMaximallyDistant u v ↔
      G.edist u v ≠ ⊤ ∧ G.MutuallyMaximallyDistant u v := Iff.rfl

/-- Finitely mutually maximally distant vertices have finite extended distance. -/
public theorem FinitelyMutuallyMaximallyDistant.edist_ne_top {G : SimpleGraph V} {u v : V}
    (h : G.FinitelyMutuallyMaximallyDistant u v) : G.edist u v ≠ ⊤ := h.1

/-- Finitely mutually maximally distant vertices are mutually maximally distant. -/
public theorem FinitelyMutuallyMaximallyDistant.mutuallyMaximallyDistant {G : SimpleGraph V}
    {u v : V} (h : G.FinitelyMutuallyMaximallyDistant u v) :
    G.MutuallyMaximallyDistant u v := h.2

/-- Finitely mutually maximally distant vertices are distinct. -/
public theorem FinitelyMutuallyMaximallyDistant.ne {G : SimpleGraph V} {u v : V}
    (h : G.FinitelyMutuallyMaximallyDistant u v) : u ≠ v := h.2.ne

/-- Finite mutual maximal distance is symmetric. -/
@[symm]
public theorem FinitelyMutuallyMaximallyDistant.symm {G : SimpleGraph V} {u v : V}
    (h : G.FinitelyMutuallyMaximallyDistant u v) :
    G.FinitelyMutuallyMaximallyDistant v u :=
  ⟨by rw [edist_comm]; exact h.1, h.2.symm⟩

/-- No vertex is finitely mutually maximally distant from itself. -/
@[simp]
public theorem finitelyMutuallyMaximallyDistant_self (G : SimpleGraph V) (u : V) :
    ¬ G.FinitelyMutuallyMaximallyDistant u u :=
  fun h ↦ h.ne rfl

/-- Vertices in distinct connected components (`G.edist u v = ⊤`) are not finitely mutually
maximally distant. -/
public theorem not_finitelyMutuallyMaximallyDistant_of_edist_eq_top {G : SimpleGraph V}
    {u v : V} (h : G.edist u v = ⊤) : ¬ G.FinitelyMutuallyMaximallyDistant u v :=
  fun hmmd ↦ hmmd.1 h

/-- On a connected graph, `SimpleGraph.FinitelyMutuallyMaximallyDistant` coincides with
`SimpleGraph.MutuallyMaximallyDistant`. -/
public theorem Connected.finitelyMutuallyMaximallyDistant_iff {G : SimpleGraph V}
    (hconn : G.Connected) (u v : V) :
    G.FinitelyMutuallyMaximallyDistant u v ↔ G.MutuallyMaximallyDistant u v :=
  ⟨fun h ↦ h.2, fun h ↦
    ⟨by rw [← (hconn u v).coe_dist_eq_edist]; exact ENat.natCast_ne_top _, h⟩⟩

/-- Graph isomorphisms preserve and reflect finite mutual maximal distance. -/
@[simp]
public theorem Iso.finitelyMutuallyMaximallyDistant_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u v : V) :
    H.FinitelyMutuallyMaximallyDistant (f u) (f v) ↔
      G.FinitelyMutuallyMaximallyDistant u v := by
  simp only [FinitelyMutuallyMaximallyDistant, f.edist_eq, f.mutuallyMaximallyDistant_iff]

/-- The set of *strong resolving vertices* (boundary vertices) of `G`, consisting of vertices that
have at least one mutually maximally distant partner. -/
@[expose] public def strongResolvingVertex (G : SimpleGraph V) : Set V :=
  {u | ∃ v, G.MutuallyMaximallyDistant u v}

/-- Definitional expansion of `SimpleGraph.strongResolvingVertex`. -/
public theorem strongResolvingVertex_def (G : SimpleGraph V) :
    G.strongResolvingVertex = {u | ∃ v, G.MutuallyMaximallyDistant u v} := rfl

/-- Membership characterization for `SimpleGraph.strongResolvingVertex`. -/
public theorem mem_strongResolvingVertex (G : SimpleGraph V) (u : V) :
    u ∈ G.strongResolvingVertex ↔ ∃ v, G.MutuallyMaximallyDistant u v := Iff.rfl

/-- Graph isomorphisms preserve strong resolving vertices. -/
public theorem Iso.mem_strongResolvingVertex_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u : V) :
    f u ∈ H.strongResolvingVertex ↔ u ∈ G.strongResolvingVertex := by
  simp [mem_strongResolvingVertex, f.surjective.exists]

/-- The *strong resolving graph* `G.strongResolvingVertexGraph` on `G.strongResolvingVertex`,
in which two vertices are adjacent if and only if they are mutually maximally distant in `G`. -/
@[expose] public def strongResolvingVertexGraph (G : SimpleGraph V) :
    SimpleGraph G.strongResolvingVertex where
  Adj u v := G.MutuallyMaximallyDistant u.val v.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Definitional expansion of `SimpleGraph.strongResolvingVertexGraph`. -/
public theorem strongResolvingVertexGraph_def (G : SimpleGraph V) :
    G.strongResolvingVertexGraph =
      { Adj := fun u v ↦ G.MutuallyMaximallyDistant u.val v.val
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.strongResolvingVertexGraph`. -/
@[simp, grind =]
public theorem strongResolvingVertexGraph_adj (G : SimpleGraph V)
    (u v : G.strongResolvingVertex) :
    G.strongResolvingVertexGraph.Adj u v ↔ G.MutuallyMaximallyDistant u.val v.val := Iff.rfl

/-- Graph isomorphism between strong resolving graphs induced by `f : G ≃g H`. -/
@[expose] public def Iso.strongResolvingVertexGraphCongr {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : G.strongResolvingVertexGraph ≃g H.strongResolvingVertexGraph where
  toFun u := ⟨f u.val, (f.mem_strongResolvingVertex_iff u.val).mpr u.property⟩
  invFun v := ⟨f.symm v.val, (f.symm.mem_strongResolvingVertex_iff v.val).mpr v.property⟩
  left_inv u := Subtype.ext (f.symm_apply_apply u.val)
  right_inv v := Subtype.ext (f.apply_symm_apply v.val)
  map_rel_iff' := by simp

/-- Forward evaluation of `SimpleGraph.Iso.strongResolvingVertexGraphCongr`. -/
@[simp]
public theorem Iso.strongResolvingVertexGraphCongr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (u : G.strongResolvingVertex) :
    (f.strongResolvingVertexGraphCongr u : W) = f u.val := rfl

/-- Inverse evaluation of `SimpleGraph.Iso.strongResolvingVertexGraphCongr`. -/
@[simp]
public theorem Iso.strongResolvingVertexGraphCongr_symm_apply {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (v : H.strongResolvingVertex) :
    (f.strongResolvingVertexGraphCongr.symm v : V) = f.symm v.val := rfl

end StrongResolvingGraph

/-! ### 2. Strong Resolution, Strong Resolving Sets, and Strong Metric Dimension -/

section StrongMetricDim

variable {V W : Type*}

/-- A vertex `w` *strongly resolves* vertices `u` and `v` in `G` in extended distance if
`G.edist w u = G.edist w v + G.edist v u` or `G.edist w v = G.edist w u + G.edist v u`.
On connected graphs this means `v` lies on a shortest `w`–`u` walk or `u` lies on a shortest
`w`–`v` walk; on disconnected graphs, a vertex unreachable from `u` and `v` satisfies the
extended-distance equation vacuously via `⊤ = ⊤ + x`. See `SimpleGraph.FinitelyStronglyResolves`
for the finite-distance refinement. -/
@[expose] public def StronglyResolves (G : SimpleGraph V) (w u v : V) : Prop :=
  G.edist w u = G.edist w v + G.edist v u ∨ G.edist w v = G.edist w u + G.edist v u

/-- Definitional expansion of `SimpleGraph.StronglyResolves`. -/
public theorem stronglyResolves_def (G : SimpleGraph V) (w u v : V) :
    G.StronglyResolves w u v ↔
      G.edist w u = G.edist w v + G.edist v u ∨
        G.edist w v = G.edist w u + G.edist v u := Iff.rfl

/-- Symmetric-distance characterization of `SimpleGraph.StronglyResolves`. -/
public theorem stronglyResolves_iff (G : SimpleGraph V) (w u v : V) :
    G.StronglyResolves w u v ↔
      G.edist w u = G.edist w v + G.edist v u ∨
        G.edist w v = G.edist w u + G.edist u v := by
  rw [StronglyResolves]
  conv_rhs => rw [edist_comm (u := u) (v := v)]

/-- Strong resolution is symmetric in the two resolved vertices. -/
@[symm]
public theorem StronglyResolves.symm {G : SimpleGraph V} {w u v : V}
    (h : G.StronglyResolves w u v) : G.StronglyResolves w v u := by
  rw [stronglyResolves_iff] at h ⊢
  exact Or.comm.mp h

/-- Any vertex `u` strongly resolves the pair `(u, v)`. -/
@[simp]
public theorem stronglyResolves_self_left (G : SimpleGraph V) (u v : V) :
    G.StronglyResolves u u v :=
  Or.inr (by simp [edist_comm])

/-- Any vertex `v` strongly resolves the pair `(u, v)`. -/
@[simp]
public theorem stronglyResolves_self_right (G : SimpleGraph V) (u v : V) :
    G.StronglyResolves v u v :=
  Or.inl (by simp)

/-- On a connected graph, `SimpleGraph.StronglyResolves` reduces to `ℕ`-valued `G.dist`. -/
public theorem Connected.stronglyResolves_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (w u v : V) :
    G.StronglyResolves w u v ↔
      G.dist w u = G.dist w v + G.dist v u ∨ G.dist w v = G.dist w u + G.dist u v := by
  rw [stronglyResolves_iff, ← (hconn w u).coe_dist_eq_edist, ← (hconn w v).coe_dist_eq_edist,
    ← (hconn v u).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist, ← Nat.cast_add,
    ← Nat.cast_add, Nat.cast_inj, Nat.cast_inj]

/-- Graph isomorphisms preserve and reflect strong resolution. -/
@[simp]
public theorem Iso.stronglyResolves_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (w u v : V) :
    H.StronglyResolves (f w) (f u) (f v) ↔ G.StronglyResolves w u v := by
  simp [StronglyResolves]

/-- A vertex `w` *finitely strongly resolves* vertices `u` and `v` in `G` if `v` lies on a finite
shortest `w`–`u` walk or `u` lies on a finite shortest `w`–`v` walk. Unlike `G.StronglyResolves`,
an unreachable vertex `w` cannot vacuously resolve pairs in other connected components. -/
@[expose] public def FinitelyStronglyResolves (G : SimpleGraph V) (w u v : V) : Prop :=
  (G.edist w u ≠ ⊤ ∧ G.edist w u = G.edist w v + G.edist v u) ∨
    (G.edist w v ≠ ⊤ ∧ G.edist w v = G.edist w u + G.edist u v)

/-- Definitional expansion of `SimpleGraph.FinitelyStronglyResolves`. -/
public theorem finitelyStronglyResolves_def (G : SimpleGraph V) (w u v : V) :
    G.FinitelyStronglyResolves w u v ↔
      (G.edist w u ≠ ⊤ ∧ G.edist w u = G.edist w v + G.edist v u) ∨
        (G.edist w v ≠ ⊤ ∧ G.edist w v = G.edist w u + G.edist u v) := Iff.rfl

/-- Finite strong resolution is symmetric in the two resolved vertices. -/
@[symm]
public theorem FinitelyStronglyResolves.symm {G : SimpleGraph V} {w u v : V}
    (h : G.FinitelyStronglyResolves w u v) : G.FinitelyStronglyResolves w v u :=
  Or.comm.mp h

/-- Finite strong resolution implies `SimpleGraph.StronglyResolves`. -/
public theorem FinitelyStronglyResolves.stronglyResolves {G : SimpleGraph V} {w u v : V}
    (h : G.FinitelyStronglyResolves w u v) : G.StronglyResolves w u v := by
  rw [stronglyResolves_iff]
  exact h.imp And.right And.right

/-- If `G.edist u v ≠ ⊤`, then `u` finitely strongly resolves `(u, v)`. -/
public theorem finitelyStronglyResolves_self_left {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≠ ⊤) : G.FinitelyStronglyResolves u u v :=
  Or.inr ⟨h, by simp⟩

/-- If `G.edist u v ≠ ⊤`, then `v` finitely strongly resolves `(u, v)`. -/
public theorem finitelyStronglyResolves_self_right {G : SimpleGraph V} {u v : V}
    (h : G.edist u v ≠ ⊤) : G.FinitelyStronglyResolves v u v :=
  Or.inl ⟨by rw [edist_comm]; exact h, by simp⟩

/-- A vertex `w` unreachable from both `u` and `v` (`G.edist w u = ⊤` and `G.edist w v = ⊤`)
does not finitely strongly resolve `(u, v)`. -/
public theorem not_finitelyStronglyResolves_of_edist_eq_top {G : SimpleGraph V} {w u v : V}
    (hu : G.edist w u = ⊤) (hv : G.edist w v = ⊤) : ¬ G.FinitelyStronglyResolves w u v := by
  rintro (⟨hne, _⟩ | ⟨hne, _⟩)
  · exact hne hu
  · exact hne hv

/-- On a connected graph, `SimpleGraph.FinitelyStronglyResolves` coincides with
`SimpleGraph.StronglyResolves`. -/
public theorem Connected.finitelyStronglyResolves_iff {G : SimpleGraph V} (hconn : G.Connected)
    (w u v : V) :
    G.FinitelyStronglyResolves w u v ↔ G.StronglyResolves w u v := by
  rw [FinitelyStronglyResolves, stronglyResolves_iff]
  have hwu : G.edist w u ≠ ⊤ := by
    rw [← (hconn w u).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  have hwv : G.edist w v ≠ ⊤ := by
    rw [← (hconn w v).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  simp [hwu, hwv]

/-- Graph isomorphisms preserve and reflect finite strong resolution. -/
@[simp]
public theorem Iso.finitelyStronglyResolves_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (w u v : V) :
    H.FinitelyStronglyResolves (f w) (f u) (f v) ↔ G.FinitelyStronglyResolves w u v := by
  simp only [FinitelyStronglyResolves, f.edist_eq]

/-- A vertex subset `W : Set V` is a *strong resolving set* of `G` if every pair of distinct
vertices `u ≠ v` is strongly resolved by some `w ∈ W`. -/
@[expose] public def IsStrongResolvingSet (G : SimpleGraph V) (W : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ∃ w ∈ W, G.StronglyResolves w u v

/-- Definitional expansion of `SimpleGraph.IsStrongResolvingSet`. -/
public theorem isStrongResolvingSet_def (G : SimpleGraph V) (W : Set V) :
    G.IsStrongResolvingSet W ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∃ w ∈ W, G.StronglyResolves w u v := Iff.rfl

/-- Any superset of a strong resolving set is a strong resolving set. -/
public theorem IsStrongResolvingSet.mono {G : SimpleGraph V} {W₁ W₂ : Set V} (hW : W₁ ⊆ W₂)
    (h : G.IsStrongResolvingSet W₁) : G.IsStrongResolvingSet W₂ := fun _ _ huv ↦
  let ⟨w, hw, hres⟩ := h huv
  ⟨w, hW hw, hres⟩

/-- The full vertex set `Set.univ` is always a strong resolving set of `G`. -/
public theorem isStrongResolvingSet_univ (G : SimpleGraph V) :
    G.IsStrongResolvingSet (Set.univ : Set V) :=
  fun u _ _ ↦ ⟨u, Set.mem_univ u, G.stronglyResolves_self_left u _⟩

/-- On a connected graph, every strong resolving set is a metric generator. -/
public theorem Connected.isStrongResolvingSet_isMetricGenerator {G : SimpleGraph V}
    (hconn : G.Connected) {W : Set V} (hW : G.IsStrongResolvingSet W) :
    G.IsMetricGenerator W := by
  intro u v huv
  obtain ⟨w, hw, hres⟩ := hW huv
  refine ⟨w, hw, fun heq ↦ ?_⟩
  rw [← (hconn w u).coe_dist_eq_edist, ← (hconn w v).coe_dist_eq_edist, Nat.cast_inj] at heq
  rw [hconn.stronglyResolves_iff_dist] at hres
  have hpos : 0 < G.dist v u := hconn.pos_dist_of_ne huv.symm
  have hcomm : G.dist u v = G.dist v u := dist_comm
  omega

/-- Graph isomorphisms preserve strong resolving sets. -/
@[simp]
public theorem Iso.isStrongResolvingSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {S : Set V} :
    H.IsStrongResolvingSet (f '' S) ↔ G.IsStrongResolvingSet S := by
  refine ⟨fun h u v huv ↦ ?_, fun h u v huv ↦ ?_⟩
  · obtain ⟨w, ⟨x, hx, rfl⟩, hres⟩ := h (f.injective.ne huv)
    exact ⟨x, hx, (f.stronglyResolves_iff x u v).mp hres⟩
  · obtain ⟨x, hx, hres⟩ := h (f.symm.injective.ne huv)
    refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
    rw [← f.apply_symm_apply u, ← f.apply_symm_apply v, f.stronglyResolves_iff]
    exact hres

/-- The extended strong metric dimension `G.strongMetricDimENat : ℕ∞` of `G`. -/
@[expose] public noncomputable def strongMetricDimENat (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (W : Set V) (_ : G.IsStrongResolvingSet W), W.encard

/-- Definitional expansion of `SimpleGraph.strongMetricDimENat`. -/
public theorem strongMetricDimENat_def (G : SimpleGraph V) :
    G.strongMetricDimENat = ⨅ (W : Set V) (_ : G.IsStrongResolvingSet W), W.encard := rfl

/-- The natural-number strong metric dimension `G.strongMetricDim : ℕ` of `G` (taking the `ℕ`
infimum `0` when no finite strong resolving set exists). -/
@[expose] public noncomputable def strongMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ W : Finset V, W.card = k ∧ G.IsStrongResolvingSet (W : Set V)}

/-- Definitional expansion of `SimpleGraph.strongMetricDim`. -/
public theorem strongMetricDim_def (G : SimpleGraph V) :
    G.strongMetricDim =
      sInf {k : ℕ | ∃ W : Finset V, W.card = k ∧ G.IsStrongResolvingSet (W : Set V)} := rfl

/-- Any strong resolving set `W` yields `G.strongMetricDimENat ≤ W.encard`. -/
public theorem strongMetricDimENat_le_of_isStrongResolvingSet {G : SimpleGraph V} {W : Set V}
    (hW : G.IsStrongResolvingSet W) : G.strongMetricDimENat ≤ W.encard :=
  iInf₂_le W hW

/-- Every finite graph admits a finite strong resolving set of cardinality `G.strongMetricDim`. -/
public theorem exists_finset_card_eq_strongMetricDim [Finite V] (G : SimpleGraph V) :
    ∃ W : Finset V, W.card = G.strongMetricDim ∧ G.IsStrongResolvingSet (W : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ W : Finset V, W.card = k ∧ G.IsStrongResolvingSet (W : Set V)})
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simpa using G.isStrongResolvingSet_univ⟩

/-- Any finite strong resolving set `W` yields `G.strongMetricDim ≤ W.card`. -/
public theorem strongMetricDim_le_of_isStrongResolvingSet {G : SimpleGraph V} {W : Finset V}
    (hW : G.IsStrongResolvingSet (W : Set V)) : G.strongMetricDim ≤ W.card :=
  Nat.sInf_le ⟨W, rfl, hW⟩

/-- The strong metric dimension of a finite graph is at most `Fintype.card V`. -/
public theorem strongMetricDim_le_card [Fintype V] (G : SimpleGraph V) :
    G.strongMetricDim ≤ Fintype.card V :=
  (strongMetricDim_le_of_isStrongResolvingSet (W := Finset.univ)
    (by simpa using G.isStrongResolvingSet_univ)).trans_eq Finset.card_univ

private lemma coe_strongMetricDim_eq_strongMetricDimENat_of_exists {G : SimpleGraph V}
    (hex : ∃ W : Finset V, G.IsStrongResolvingSet (W : Set V)) :
    (G.strongMetricDim : ℕ∞) = G.strongMetricDimENat := by
  classical
  obtain ⟨W₀, hW₀⟩ := hex
  have hne : {k : ℕ | ∃ W : Finset V, W.card = k ∧ G.IsStrongResolvingSet (W : Set V)}.Nonempty :=
    ⟨W₀.card, W₀, rfl, hW₀⟩
  obtain ⟨W₁, hW₁_card, hW₁⟩ := Nat.sInf_mem hne
  apply le_antisymm
  · refine le_iInf₂ fun S hS ↦ ?_
    by_cases hfin : S.Finite
    · have hle : G.strongMetricDim ≤ hfin.toFinset.card :=
        strongMetricDim_le_of_isStrongResolvingSet (by simpa using hS)
      calc
        (G.strongMetricDim : ℕ∞) ≤ (hfin.toFinset.card : ℕ∞) := Nat.cast_le.mpr hle
        _ = S.encard := hfin.encard_eq_coe_toFinset_card.symm
    · rw [Set.Infinite.encard_eq hfin]
      exact le_top
  · calc
      G.strongMetricDimENat ≤ (W₁ : Set V).encard :=
        strongMetricDimENat_le_of_isStrongResolvingSet hW₁
      _ = (W₁.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard W₁
      _ = (G.strongMetricDim : ℕ∞) := congrArg Nat.cast hW₁_card

/-- On any finite graph, casting `G.strongMetricDim` to `ℕ∞` equals `G.strongMetricDimENat`. -/
public theorem coe_strongMetricDim_eq_strongMetricDimENat [Finite V] (G : SimpleGraph V) :
    (G.strongMetricDim : ℕ∞) = G.strongMetricDimENat := by
  obtain ⟨W, -, hW⟩ := G.exists_finset_card_eq_strongMetricDim
  exact coe_strongMetricDim_eq_strongMetricDimENat_of_exists ⟨W, hW⟩

/-- `G.strongMetricDimENat < ⊤` if and only if `G` admits a finite strong resolving set. -/
public theorem strongMetricDimENat_lt_top_iff_exists_finset (G : SimpleGraph V) :
    G.strongMetricDimENat < ⊤ ↔ ∃ W : Finset V, G.IsStrongResolvingSet (W : Set V) := by
  classical
  refine ⟨fun hlt ↦ ?_, fun ⟨W, hW⟩ ↦ ?_⟩
  · have : Nonempty {W : Set V // G.IsStrongResolvingSet W} :=
      nonempty_subtype.mpr ⟨Set.univ, G.isStrongResolvingSet_univ⟩
    obtain ⟨W, hW⟩ := @ENat.exists_eq_iInf _ this (·.val.encard)
    have hW_enc : W.val.encard = G.strongMetricDimENat := hW ▸ iInf_subtype
    have hfin : W.val.Finite := Set.encard_lt_top_iff.mp (hW_enc.trans_lt hlt)
    exact ⟨hfin.toFinset, by simpa using W.property⟩
  · exact (strongMetricDimENat_le_of_isStrongResolvingSet hW).trans_lt (by simp)

/-- On any subsingleton vertex type, `G.strongMetricDimENat = 0`. -/
@[simp]
public theorem strongMetricDimENat_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.strongMetricDimENat = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  calc
    G.strongMetricDimENat ≤ (∅ : Set V).encard :=
      strongMetricDimENat_le_of_isStrongResolvingSet fun u v huv ↦
        (huv (Subsingleton.elim u v)).elim
    _ = 0 := Set.encard_empty

/-- On any subsingleton vertex type, `G.strongMetricDim = 0`. -/
@[simp]
public theorem strongMetricDim_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.strongMetricDim = 0 :=
  Nat.eq_zero_of_le_zero <|
    strongMetricDim_le_of_isStrongResolvingSet (W := ∅) fun u v huv ↦
      (huv (Subsingleton.elim u v)).elim

/-- On a finite connected graph, metric dimension is at most strong metric dimension. -/
public theorem Connected.metricDim_le_strongMetricDim [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.metricDim ≤ G.strongMetricDim := by
  obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_strongMetricDim
  exact (metricDim_le_of_isMetricGenerator
    (hconn.isStrongResolvingSet_isMetricGenerator hW)).trans_eq hcard

/-- Graph isomorphisms preserve strong metric dimension. -/
public theorem Iso.strongMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.strongMetricDim = H.strongMetricDim := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f, Finset.card_image_of_injective S f.injective,
      by rw [Finset.coe_image]; exact f.isStrongResolvingSet_iff.mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    exact ⟨T.image f.symm, Finset.card_image_of_injective T f.symm.injective,
      by rw [Finset.coe_image]; exact f.symm.isStrongResolvingSet_iff.mpr hT⟩

/-- Graph isomorphisms preserve extended strong metric dimension. -/
public theorem Iso.strongMetricDimENat_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    G.strongMetricDimENat = H.strongMetricDimENat := by
  apply le_antisymm
  · refine le_iInf₂ fun T hT ↦ ?_
    calc
      G.strongMetricDimENat ≤ (f.symm '' T).encard :=
        strongMetricDimENat_le_of_isStrongResolvingSet (f.symm.isStrongResolvingSet_iff.mpr hT)
      _ = T.encard := f.symm.injective.encard_image T
  · refine le_iInf₂ fun S hS ↦ ?_
    calc
      H.strongMetricDimENat ≤ (f '' S).encard :=
        strongMetricDimENat_le_of_isStrongResolvingSet (f.isStrongResolvingSet_iff.mpr hS)
      _ = S.encard := f.injective.encard_image S

end StrongMetricDim

/-! ### 3. Oellermann–Peters-Fransen Characterization (2007) -/

section OellermannPetersFransen

variable {V : Type*}

private lemma eq_right_of_mutuallyMaximallyDistant_of_dist_eq {G : SimpleGraph V}
    (hconn : G.Connected) {w x y : V} (hmmd : G.MutuallyMaximallyDistant x y)
    (hdist : G.dist w x = G.dist w y + G.dist y x) : w = y := by
  by_contra hwy
  have hpos : 0 < G.dist w y := hconn.pos_dist_of_ne hwy
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist w y
  have hnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (hp ▸ hpos)
  have hadj : G.Adj p.penultimate y := p.adj_penultimate hnil
  have hz_mem : p.penultimate ∈ G.neighborSet y := hadj.symm
  have hdrop : G.dist w p.penultimate ≤ G.dist w y - 1 := by
    simpa [hp] using dist_le p.dropLast
  have htri : G.dist w x ≤ G.dist w p.penultimate + G.dist p.penultimate x := hconn.dist_triangle
  have h1 : G.dist x y = G.dist y x := dist_comm
  have h2 : G.dist x p.penultimate = G.dist p.penultimate x := dist_comm
  have hlt : G.dist x y < G.dist x p.penultimate := by omega
  have hed : G.edist x y < G.edist x p.penultimate := by
    rw [← (hconn x y).coe_dist_eq_edist, ← (hconn x p.penultimate).coe_dist_eq_edist]
    exact Nat.cast_lt.mpr hlt
  exact hed.not_ge (hmmd.2.2 p.penultimate hz_mem)

private lemma eq_or_eq_of_mutuallyMaximallyDistant_of_stronglyResolves {G : SimpleGraph V}
    (hconn : G.Connected) {w x y : V} (hmmd : G.MutuallyMaximallyDistant x y)
    (hres : G.StronglyResolves w x y) : w = x ∨ w = y := by
  rw [hconn.stronglyResolves_iff_dist] at hres
  rcases hres with h | h
  · exact Or.inr (eq_right_of_mutuallyMaximallyDistant_of_dist_eq hconn hmmd h)
  · exact Or.inl (eq_right_of_mutuallyMaximallyDistant_of_dist_eq hconn hmmd.symm h)

private lemma exists_mutuallyMaximallyDistant_geodesic_pair [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} (huv : u ≠ v) :
    ∃ x y : V, G.MutuallyMaximallyDistant x y ∧
      G.dist x y = G.dist x u + G.dist u v + G.dist v y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦
    G.dist p.1 p.2 = G.dist p.1 u + G.dist u v + G.dist v p.2
  have huv_mem : (u, v) ∈ S := by simp [S]
  obtain ⟨⟨x, y⟩, hxy_mem, hmax⟩ :=
    Finset.exists_max_image S (fun p ↦ G.dist p.1 p.2) ⟨(u, v), huv_mem⟩
  have hxy : G.dist x y = G.dist x u + G.dist u v + G.dist v y := (Finset.mem_filter.mp hxy_mem).2
  refine ⟨x, y, ⟨?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hxy⟩
  · have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne huv
    intro heq
    subst heq
    simp at hxy
    omega
  · rw [← (hconn y z).coe_dist_eq_edist, ← (hconn x y).coe_dist_eq_edist, Nat.cast_le]
    by_contra! hlt
    have hzx : G.dist z x = 1 := dist_eq_one_iff_adj.mpr hz.symm
    have hzy_le : G.dist z y ≤ G.dist x y + 1 := by
      have htri : G.dist z y ≤ G.dist z x + G.dist x y := hconn.dist_triangle
      omega
    have hzu_le : G.dist z u ≤ G.dist x u + 1 := by
      have htri : G.dist z u ≤ G.dist z x + G.dist x u := hconn.dist_triangle
      omega
    have hzy_ge : G.dist z y ≤ G.dist z u + G.dist u v + G.dist v y := by
      have h1 : G.dist z y ≤ G.dist z u + G.dist u y := hconn.dist_triangle
      have h2 : G.dist u y ≤ G.dist u v + G.dist v y := hconn.dist_triangle
      omega
    have hyz_comm : G.dist y z = G.dist z y := dist_comm
    have hzy_eq : G.dist z y = G.dist z u + G.dist u v + G.dist v y := by omega
    have hzy_mem : (z, y) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy_eq⟩
    have hle : G.dist z y ≤ G.dist x y := hmax (z, y) hzy_mem
    omega
  · rw [← (hconn x z).coe_dist_eq_edist, ← (hconn x y).coe_dist_eq_edist, Nat.cast_le]
    by_contra! hlt
    have hyz : G.dist y z = 1 := dist_eq_one_iff_adj.mpr hz
    have hxz_le : G.dist x z ≤ G.dist x y + 1 := by
      have htri : G.dist x z ≤ G.dist x y + G.dist y z := hconn.dist_triangle
      omega
    have hvz_le : G.dist v z ≤ G.dist v y + 1 := by
      have htri : G.dist v z ≤ G.dist v y + G.dist y z := hconn.dist_triangle
      omega
    have hxz_ge : G.dist x z ≤ G.dist x u + G.dist u v + G.dist v z := by
      have h1 : G.dist x z ≤ G.dist x u + G.dist u z := hconn.dist_triangle
      have h2 : G.dist u z ≤ G.dist u v + G.dist v z := hconn.dist_triangle
      omega
    have hxz_eq : G.dist x z = G.dist x u + G.dist u v + G.dist v z := by omega
    have hxz_mem : (x, z) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz_eq⟩
    have hle : G.dist x z ≤ G.dist x y := hmax (x, z) hxz_mem
    omega

/-- **Oellermann–Peters-Fransen Characterization (2007)**: on a finite connected graph `G`, a
vertex subset `W : Set V` is a strong resolving set of `G` if and only if `Subtype.val ⁻¹' W` is
a vertex cover of `G.strongResolvingVertexGraph`. -/
public theorem Connected.isStrongResolvingSet_iff_isVertexCover [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (W : Set V) :
    G.IsStrongResolvingSet W ↔
      G.strongResolvingVertexGraph.IsVertexCover (Subtype.val ⁻¹' W) := by
  refine ⟨fun hW u v hadj ↦ ?_, fun hvc u v huv ↦ ?_⟩
  · rw [strongResolvingVertexGraph_adj] at hadj
    obtain ⟨w, hw, hres⟩ := hW hadj.ne
    rcases eq_or_eq_of_mutuallyMaximallyDistant_of_stronglyResolves hconn hadj hres with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  · obtain ⟨x, y, hmmd, hxy⟩ := exists_mutuallyMaximallyDistant_geodesic_pair hconn huv
    have hx_mem : x ∈ G.strongResolvingVertex := ⟨y, hmmd⟩
    have hy_mem : y ∈ G.strongResolvingVertex := ⟨x, hmmd.symm⟩
    have hadj : G.strongResolvingVertexGraph.Adj ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ := hmmd
    rcases hvc hadj with hxW | hyW
    · refine ⟨x, hxW, ?_⟩
      rw [hconn.stronglyResolves_iff_dist]
      have h1 : G.dist x v ≤ G.dist x u + G.dist u v := hconn.dist_triangle
      have h2 : G.dist x y ≤ G.dist x v + G.dist v y := hconn.dist_triangle
      exact Or.inr (by omega)
    · refine ⟨y, hyW, ?_⟩
      rw [hconn.stronglyResolves_iff_dist]
      have h1 : G.dist y u ≤ G.dist y v + G.dist v u := hconn.dist_triangle
      have h2 : G.dist x y ≤ G.dist x u + G.dist u y := hconn.dist_triangle
      have hc1 : G.dist u y = G.dist y u := dist_comm
      have hc2 : G.dist v y = G.dist y v := dist_comm
      have hc3 : G.dist u v = G.dist v u := dist_comm
      exact Or.inl (by omega)

/-- On any finite connected graph `G`, the extended strong metric dimension equals the vertex
cover number of `G.strongResolvingVertexGraph`. -/
public theorem Connected.coe_strongMetricDim_eq_vertexCoverNum [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    (G.strongMetricDim : ℕ∞) = G.strongResolvingVertexGraph.vertexCoverNum := by
  apply le_antisymm
  · refine le_iInf₂ fun C hC ↦ ?_
    have hpre :
        G.strongResolvingVertexGraph.IsVertexCover (Subtype.val ⁻¹' (Subtype.val '' C)) := by
      rwa [Set.preimage_image_eq C Subtype.val_injective]
    have hsr : G.IsStrongResolvingSet (Subtype.val '' C) :=
      (hconn.isStrongResolvingSet_iff_isVertexCover (Subtype.val '' C)).mpr hpre
    have hfin : (Subtype.val '' C).Finite := Set.toFinite _
    have hle : G.strongMetricDim ≤ hfin.toFinset.card :=
      strongMetricDim_le_of_isStrongResolvingSet (by simpa using hsr)
    calc
      (G.strongMetricDim : ℕ∞) ≤ (hfin.toFinset.card : ℕ∞) := Nat.cast_le.mpr hle
      _ = (Subtype.val '' C).encard := hfin.encard_eq_coe_toFinset_card.symm
      _ = C.encard := Subtype.val_injective.encard_image C
  · obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_strongMetricDim
    have hvc : G.strongResolvingVertexGraph.IsVertexCover (Subtype.val ⁻¹' (W : Set V)) :=
      (hconn.isStrongResolvingSet_iff_isVertexCover (W : Set V)).mp hW
    calc
      G.strongResolvingVertexGraph.vertexCoverNum ≤ (Subtype.val ⁻¹' (W : Set V)).encard :=
        hvc.vertexCoverNum_le
      _ = (Subtype.val '' (Subtype.val ⁻¹' (W : Set V))).encard :=
        (Subtype.val_injective.encard_image _).symm
      _ ≤ (W : Set V).encard := Set.encard_mono (Set.image_preimage_subset _ _)
      _ = (G.strongMetricDim : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard, hcard]

/-- On any finite connected graph `G`, the strong metric dimension equals
`G.strongResolvingVertexGraph.vertexCoverNum.toNat`. -/
public theorem Connected.strongMetricDim_eq_vertexCoverNum_toNat [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.strongMetricDim = G.strongResolvingVertexGraph.vertexCoverNum.toNat := by
  simpa using congrArg ENat.toNat hconn.coe_strongMetricDim_eq_vertexCoverNum

end OellermannPetersFransen

/-! ### 4. Gallai's Theorem and Independence Number of Disjoint Graph Sums -/

section GallaiAndIndepSum

variable {U V W : Type*}

/-- **Gallai's Theorem (`ℕ∞` form)**: on any finite graph `G`, the vertex cover number plus the
independence number equals `Fintype.card V`. -/
public theorem vertexCoverNum_add_indepNum_eq_card_enat [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum + G.indepNum = Fintype.card V := by
  classical
  apply le_antisymm
  · obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    have hI_card : I.card = G.indepNum := G.maximumIndepSet_card_eq_indepNum I hI
    have hvc : G.IsVertexCover (I : Set V)ᶜ := isVertexCover_compl.mpr hI.isIndepSet
    have hcoe : ((Finset.univ \ I : Finset V) : Set V) = (I : Set V)ᶜ := by ext x; simp
    have hle : G.vertexCoverNum ≤ ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
      calc
        G.vertexCoverNum ≤ ((I : Set V)ᶜ).encard := hvc.vertexCoverNum_le
        _ = ((Finset.univ \ I : Finset V) : Set V).encard := by rw [hcoe]
        _ = ((Finset.univ \ I).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
        _ = ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
    have hle_card : G.indepNum ≤ Fintype.card V := hI_card ▸ Finset.card_le_univ I
    calc
      G.vertexCoverNum + (G.indepNum : ℕ∞)
          ≤ ((Fintype.card V - G.indepNum : ℕ) : ℕ∞) + (G.indepNum : ℕ∞) := by gcongr
      _ = (((Fintype.card V - G.indepNum) + G.indepNum : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ = Fintype.card V := by rw [Nat.sub_add_cancel hle_card]
  · obtain ⟨C, hC_enc, hC⟩ := G.vertexCoverNum_exists
    have hfin : Cᶜ.Finite := Set.toFinite Cᶜ
    let J : Finset V := hfin.toFinset
    have hJ_coe : (J : Set V) = Cᶜ := hfin.coe_toFinset
    have hJ_ind : G.IsIndepSet (J : Set V) := by
      rw [hJ_coe]
      exact isIndepSet_compl_iff_isVertexCover.mpr hC
    have hJ_le : J.card ≤ G.indepNum := hJ_ind.card_le_indepNum
    have hC_eq : C = ((Finset.univ \ J : Finset V) : Set V) := by
      ext x
      have hx : x ∈ J ↔ x ∈ Cᶜ := by rw [← Finset.mem_coe, hJ_coe]
      simp [hx]
    have hvc_eq : G.vertexCoverNum = ((Fintype.card V - J.card : ℕ) : ℕ∞) := by
      rw [← hC_enc, hC_eq, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ]
    have hJ_card : J.card ≤ Fintype.card V := Finset.card_le_univ J
    calc
      (Fintype.card V : ℕ∞) = (((Fintype.card V - J.card) + J.card : ℕ) : ℕ∞) := by
        rw [Nat.sub_add_cancel hJ_card]
      _ = ((Fintype.card V - J.card : ℕ) : ℕ∞) + (J.card : ℕ∞) := Nat.cast_add _ _
      _ = G.vertexCoverNum + (J.card : ℕ∞) := by rw [hvc_eq]
      _ ≤ G.vertexCoverNum + (G.indepNum : ℕ∞) := by gcongr

/-- **Gallai's Theorem (`ℕ` form)**: on any finite graph `G`, `G.vertexCoverNum.toNat + G.indepNum =
Fintype.card V`. -/
public theorem vertexCoverNum_toNat_add_indepNum_eq_card [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum.toNat + G.indepNum = Fintype.card V := by
  have h := congrArg ENat.toNat G.vertexCoverNum_add_indepNum_eq_card_enat
  rwa [ENat.toNat_add G.vertexCoverNum_ne_top_of_finite (ENat.natCast_ne_top _),
    ENat.toNat_natCast, ENat.toNat_natCast] at h

/-- If `G` is isomorphic to `(⊤ : SimpleGraph V) ⊕g H` with `V` nonempty, then
`G.indepNum = 1 + H.indepNum`. -/
public theorem indepNum_eq_one_add_of_iso_top_sum [Finite V] [Finite W] [Nonempty V]
    {G : SimpleGraph U} (H : SimpleGraph W) (e : G ≃g (⊤ : SimpleGraph V) ⊕g H) :
    G.indepNum = 1 + H.indepNum := by
  rw [indepNum_eq_of_iso e, indepNum_sum_eq_add, indepNum_top_of_nonempty]

end GallaiAndIndepSum

end SimpleGraph

/-! ### 5. Pairwise Non-Disjoint Proper Subset Families -/

namespace Finset

section IntersectingProperSubsets

variable {α : Type*}

/-- Every pairwise non-disjoint family `ℱ` of proper nonempty subsets of a nonempty finite type
`α` has cardinality at most `2 ^ (Fintype.card α - 1) - 1`. -/
public theorem card_le_two_pow_sub_one_of_pairwise_not_disjoint_of_empty_notMem [Fintype α]
    [DecidableEq α] (hα : 0 < Fintype.card α) (ℱ : Finset (Finset α)) (hne : ∅ ∉ ℱ)
    (hproper : ∀ s ∈ ℱ, s ≠ Finset.univ)
    (hinter : (ℱ : Set (Finset α)).Pairwise fun s t ↦ (s ∩ t).Nonempty) :
    ℱ.card ≤ 2 ^ (Fintype.card α - 1) - 1 := by
  let c : Finset α → Finset α := fun s ↦ Finset.univ \ s
  have hc_inj : Function.Injective c := by
    intro s t hst
    have h1 := congrArg (fun u ↦ Finset.univ \ u) hst
    simpa [c, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1
  have hdisj : Disjoint ℱ (ℱ.image c) := by
    rw [Finset.disjoint_left]
    intro t ht htc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htc
    have hst_ne : s ≠ c s := by
      intro heq
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp hα
      have hx : x ∈ s ↔ x ∈ c s := iff_of_eq (congrArg (x ∈ ·) heq)
      by_cases hxs : x ∈ s <;> simp [c, hxs] at hx
    obtain ⟨x, hx⟩ := hinter hs ht hst_ne
    simp [c] at hx
  let ambient : Finset (Finset α) :=
    ((Finset.univ : Finset (Finset α)).erase ∅).erase Finset.univ
  have hsub : ℱ ∪ ℱ.image c ⊆ ambient := by
    intro t ht
    have ht_ne_empty : t ≠ ∅ := by
      rcases Finset.mem_union.mp ht with ht | htc
      · exact fun h ↦ hne (h ▸ ht)
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htc
        intro h
        exact hproper s hs (Finset.eq_univ_of_forall fun x ↦ by
          by_contra hx
          have hx_mem : x ∈ c s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [h] at hx_mem
          exact Finset.notMem_empty x hx_mem)
    have ht_ne_univ : t ≠ Finset.univ := by
      rcases Finset.mem_union.mp ht with ht | htc
      · exact hproper t ht
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp htc
        intro h
        apply hne
        convert hs using 1
        ext x
        simp only [Finset.notMem_empty, false_iff]
        intro hxs
        have hx_mem : x ∈ c s := h.symm ▸ Finset.mem_univ x
        exact (Finset.mem_sdiff.mp hx_mem).2 hxs
    exact Finset.mem_erase.mpr
      ⟨ht_ne_univ, Finset.mem_erase.mpr ⟨ht_ne_empty, Finset.mem_univ t⟩⟩
  have huniv_ne_empty : (Finset.univ : Finset α) ≠ ∅ := by
    intro h
    have hc0 : Fintype.card α = 0 := by rw [← Finset.card_univ, h, Finset.card_empty]
    omega
  have hamb_card : ambient.card = 2 ^ Fintype.card α - 2 := by
    dsimp only [ambient]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huniv_ne_empty, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset]
    omega
  have htwo_mul : 2 * ℱ.card ≤ 2 ^ Fintype.card α - 2 := by
    calc
      2 * ℱ.card = ℱ.card + (ℱ.image c).card := by
        rw [Finset.card_image_of_injective ℱ hc_inj, Nat.two_mul]
      _ = (ℱ ∪ ℱ.image c).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ ambient.card := Finset.card_le_card hsub
      _ = 2 ^ Fintype.card α - 2 := hamb_card
  have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
    have hsplit : Fintype.card α = (Fintype.card α - 1) + 1 := (Nat.sub_add_cancel hα).symm
    conv_lhs => rw [hsplit, pow_succ']
  rw [hpow] at htwo_mul
  omega

/-- Every pairwise non-disjoint family `ℱ` of proper subsets of a finite type `α` with
`1 < Fintype.card α` has cardinality at most `2 ^ (Fintype.card α - 1) - 1`. (Note: the hypothesis
`1 < Fintype.card α` is sharp because at `Fintype.card α = 1` the singleton family `ℱ = {∅}`
satisfies `hproper` and vacuously satisfies `Pairwise`, with `ℱ.card = 1 > 0`.) -/
public theorem card_le_two_pow_sub_one_of_pairwise_not_disjoint [Fintype α] [DecidableEq α]
    (hα : 1 < Fintype.card α) (ℱ : Finset (Finset α)) (hproper : ∀ s ∈ ℱ, s ≠ Finset.univ)
    (hinter : (ℱ : Set (Finset α)).Pairwise fun s t ↦ (s ∩ t).Nonempty) :
    ℱ.card ≤ 2 ^ (Fintype.card α - 1) - 1 := by
  by_cases hne : ∅ ∈ ℱ
  · have hsub : ℱ ⊆ {∅} := by
      intro t ht
      rw [Finset.mem_singleton]
      by_contra ht0
      obtain ⟨x, hx⟩ := hinter hne ht (Ne.symm ht0)
      simp at hx
    have hcard_le : ℱ.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hpow : 2 ≤ 2 ^ (Fintype.card α - 1) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (Fintype.card α - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · exact card_le_two_pow_sub_one_of_pairwise_not_disjoint_of_empty_notMem
      (by omega) ℱ hne hproper hinter

/-- Every `Set.Intersecting` family `ℱ` of proper subsets of a nonempty finite type `α` has
cardinality at most `2 ^ (Fintype.card α - 1) - 1`. -/
public theorem card_le_two_pow_sub_one_of_intersecting [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (ℱ : Finset (Finset α)) (hproper : ∀ s ∈ ℱ, s ≠ Finset.univ)
    (hinter : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.card ≤ 2 ^ (Fintype.card α - 1) - 1 := by
  refine card_le_two_pow_sub_one_of_pairwise_not_disjoint_of_empty_notMem hα ℱ
    (fun h ↦ hinter.bot_notMem h) hproper fun s hs t ht _ ↦ ?_
  obtain ⟨x, hxs, hxt⟩ := hinter.exists_mem_finset hs ht
  exact ⟨x, Finset.mem_inter.mpr ⟨hxs, hxt⟩⟩

/-- For any `a : α`, the number of proper subsets of `α` containing `a` equals
`2 ^ (Fintype.card α - 1) - 1`. -/
public theorem card_filter_mem_ne_univ [Fintype α] [DecidableEq α] (a : α) :
    ((Finset.univ : Finset (Finset α)).filter fun s ↦ a ∈ s ∧ s ≠ Finset.univ).card =
      2 ^ (Fintype.card α - 1) - 1 := by
  let β := {x : α // x ≠ a}
  let f : Finset β → Finset α := fun t ↦ insert a (t.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ h
    have ha₁ : a ∉ t₁.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
    have ha₂ : a ∉ t₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
    have hmap : t₁.map ⟨Subtype.val, Subtype.val_injective⟩ =
        t₂.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      have her := congrArg (fun s ↦ s.erase a) h
      simpa [f, Finset.erase_insert ha₁, Finset.erase_insert ha₂] using her
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hmap
  have hf_eq_univ : ∀ t : Finset β, f t = Finset.univ ↔ t = Finset.univ := by
    intro t
    refine ⟨fun h ↦ Finset.eq_univ_of_forall fun x ↦ ?_,
      fun h ↦ Finset.eq_univ_of_forall fun y ↦ ?_⟩
    · have hx : x.val ∈ f t := h.symm ▸ Finset.mem_univ x.val
      rcases Finset.mem_insert.mp hx with hxa | hxm
      · exact (x.property hxa).elim
      · simpa using hxm
    · by_cases hy : y = a
      · exact hy ▸ Finset.mem_insert_self a _
      · let y' : β := ⟨y, hy⟩
        have hym : y' ∈ t := h.symm ▸ Finset.mem_univ y'
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y', hym, rfl⟩)
  let dom : Finset (Finset β) := (Finset.univ : Finset (Finset β)).erase Finset.univ
  have himg : dom.image f =
      (Finset.univ : Finset (Finset α)).filter fun s ↦ a ∈ s ∧ s ≠ Finset.univ := by
    ext s
    simp only [Finset.mem_image, dom, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht_ne, rfl⟩
      exact ⟨Finset.mem_insert_self a _, fun h ↦ ht_ne ((hf_eq_univ t).mp h)⟩
    · rintro ⟨has, hs_ne⟩
      have hsub_eq : f ((s.erase a).subtype (· ≠ a)) = s := by
        ext y
        by_cases hy : y = a
        · subst hy
          simp [f, has]
        · simp [f, hy]
      refine ⟨(s.erase a).subtype (· ≠ a), fun h ↦ hs_ne ?_, hsub_eq⟩
      rw [← hsub_eq, hf_eq_univ]
      exact h
  have hβ_card : Fintype.card β = Fintype.card α - 1 := by
    have hsub : Fintype.card β = (Finset.univ.erase a).card := by
      convert Fintype.subtype_card (Finset.univ.erase a) fun x ↦
        Finset.mem_erase.trans (and_iff_left (Finset.mem_univ x))
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [← himg, Finset.card_image_of_injective dom hf_inj,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset, hβ_card]

end IntersectingProperSubsets

end Finset

/-! ### 6. Concrete `[Nontrivial]` and Boundary Witnesses -/

section Witnesses

namespace SimpleGraph

private lemma starGraph_fin_three_adj_zero_one : (starGraph (0 : Fin 3)).Adj 0 1 := by decide

private lemma starGraph_fin_three_adj_zero_two : (starGraph (0 : Fin 3)).Adj 0 2 := by decide

private lemma starGraph_fin_three_adj_one_zero : (starGraph (0 : Fin 3)).Adj 1 0 := by decide

private lemma starGraph_fin_three_adj_two_zero : (starGraph (0 : Fin 3)).Adj 2 0 := by decide

private lemma ediam_starGraph_fin_three_le :
    (starGraph (0 : Fin 3)).ediam ≤ 2 := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  fin_cases u <;> fin_cases v
  · simp
  · change (starGraph (0 : Fin 3)).edist 0 1 ≤ 2
    exact (edist_le (Walk.cons starGraph_fin_three_adj_zero_one .nil)).trans (by decide)
  · change (starGraph (0 : Fin 3)).edist 0 2 ≤ 2
    exact (edist_le (Walk.cons starGraph_fin_three_adj_zero_two .nil)).trans (by decide)
  · change (starGraph (0 : Fin 3)).edist 1 0 ≤ 2
    exact (edist_le (Walk.cons starGraph_fin_three_adj_one_zero .nil)).trans (by decide)
  · simp
  · change (starGraph (0 : Fin 3)).edist 1 2 ≤ 2
    exact edist_le
      (Walk.cons starGraph_fin_three_adj_one_zero (Walk.cons starGraph_fin_three_adj_zero_two .nil))
  · change (starGraph (0 : Fin 3)).edist 2 0 ≤ 2
    exact (edist_le (Walk.cons starGraph_fin_three_adj_two_zero .nil)).trans (by decide)
  · change (starGraph (0 : Fin 3)).edist 2 1 ≤ 2
    exact edist_le
      (Walk.cons starGraph_fin_three_adj_two_zero (Walk.cons starGraph_fin_three_adj_zero_one .nil))
  · simp

private lemma edist_starGraph_fin_three_one_two :
    (starGraph (0 : Fin 3)).edist 1 2 = 2 := by
  have h := ((connected_starGraph (0 : Fin 3)) (1 : Fin 3) 2).coe_dist_eq_edist
  have hle : (starGraph (0 : Fin 3)).dist 1 2 ≤ 2 :=
    dist_le (Walk.cons starGraph_fin_three_adj_one_zero
      (Walk.cons starGraph_fin_three_adj_zero_two .nil))
  have hlt : 1 < (starGraph (0 : Fin 3)).dist 1 2 :=
    (connected_starGraph (0 : Fin 3)).one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
  have hdist : (starGraph (0 : Fin 3)).dist 1 2 = 2 := by omega
  rw [← h, hdist]
  rfl

/-- Positive `[Nontrivial]` mutual maximal distance witness on `starGraph (0 : Fin 3)`:
leaves `1` and `2` are mutually maximally distant. -/
public theorem mutuallyMaximallyDistant_starGraph_fin_three :
    Nontrivial (Fin 3) ∧ (starGraph (0 : Fin 3)).MutuallyMaximallyDistant 1 2 :=
  ⟨inferInstance, MutuallyMaximallyDistant.of_edist_eq_two_of_ediam_le_two
    edist_starGraph_fin_three_one_two ediam_starGraph_fin_three_le⟩

/-- Negative `[Nontrivial]` mutual maximal distance witness on `starGraph (0 : Fin 3)`:
center `0` and leaf `1` are not mutually maximally distant. -/
public theorem not_mutuallyMaximallyDistant_starGraph_fin_three :
    Nontrivial (Fin 3) ∧ ¬ (starGraph (0 : Fin 3)).MutuallyMaximallyDistant 0 1 :=
  ⟨inferInstance, not_mutuallyMaximallyDistant_of_adj_of_edist_eq_two
    starGraph_fin_three_adj_zero_one starGraph_fin_three_adj_zero_two
    edist_starGraph_fin_three_one_two⟩

/-- Positive `[Nontrivial]` strong resolving set witness `{1}` on `starGraph (0 : Fin 3)`. -/
public theorem isStrongResolvingSet_starGraph_fin_three_singleton :
    Nontrivial (Fin 3) ∧ (starGraph (0 : Fin 3)).IsStrongResolvingSet ({1} : Set (Fin 3)) := by
  refine ⟨inferInstance, fun u v huv ↦ ⟨1, Set.mem_singleton 1, ?_⟩⟩
  have h12 : (starGraph (0 : Fin 3)).dist 1 2 = 2 := by
    have h := ((connected_starGraph (0 : Fin 3)) (1 : Fin 3) 2).coe_dist_eq_edist
    rw [edist_starGraph_fin_three_one_two] at h
    exact Nat.cast_injective h
  have h10 : (starGraph (0 : Fin 3)).dist 1 0 = 1 :=
    dist_eq_one_iff_adj.mpr starGraph_fin_three_adj_one_zero
  have h02 : (starGraph (0 : Fin 3)).dist 0 2 = 1 :=
    dist_eq_one_iff_adj.mpr starGraph_fin_three_adj_zero_two
  have h20 : (starGraph (0 : Fin 3)).dist 2 0 = 1 :=
    dist_eq_one_iff_adj.mpr starGraph_fin_three_adj_two_zero
  fin_cases u <;> fin_cases v
  · exact (huv rfl).elim
  · exact stronglyResolves_self_right _ 0 1
  · change (starGraph (0 : Fin 3)).StronglyResolves 1 0 2
    rw [(connected_starGraph (0 : Fin 3)).stronglyResolves_iff_dist]
    exact Or.inr (by omega)
  · exact stronglyResolves_self_left _ 1 0
  · exact (huv rfl).elim
  · exact stronglyResolves_self_left _ 1 2
  · change (starGraph (0 : Fin 3)).StronglyResolves 1 2 0
    rw [(connected_starGraph (0 : Fin 3)).stronglyResolves_iff_dist]
    exact Or.inl (by omega)
  · exact stronglyResolves_self_right _ 2 1
  · exact (huv rfl).elim

/-- Negative `[Nontrivial]` strong resolving set witness: the center singleton `{0}` is not a
strong resolving set of `starGraph (0 : Fin 3)`. -/
public theorem not_isStrongResolvingSet_starGraph_fin_three_center :
    Nontrivial (Fin 3) ∧ ¬ (starGraph (0 : Fin 3)).IsStrongResolvingSet ({0} : Set (Fin 3)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨w, hw, hres⟩ := h (u := (1 : Fin 3)) (v := 2) (by decide)
  rw [Set.mem_singleton_iff.mp hw] at hres
  have h01 : (starGraph (0 : Fin 3)).edist 0 1 = 1 :=
    edist_eq_one_iff_adj.mpr starGraph_fin_three_adj_zero_one
  have h02 : (starGraph (0 : Fin 3)).edist 0 2 = 1 :=
    edist_eq_one_iff_adj.mpr starGraph_fin_three_adj_zero_two
  have h21 : (starGraph (0 : Fin 3)).edist 2 1 = 2 := by
    rw [edist_comm]
    exact edist_starGraph_fin_three_one_two
  rw [stronglyResolves_iff, h01, h02, edist_starGraph_fin_three_one_two, h21] at hres
  rcases hres with h1 | h1 <;> exact absurd h1 (by decide)

/-- Exact strong metric dimension of `starGraph (0 : Fin 3)`:
`(starGraph (0 : Fin 3)).strongMetricDim = 1` (strictly smaller than `mixedMetricDim = 2`). -/
public theorem strongMetricDim_starGraph_fin_three :
    (starGraph (0 : Fin 3)).strongMetricDim = 1 := by
  apply le_antisymm
  · have hcoe : (({1} : Finset (Fin 3)) : Set (Fin 3)) = ({1} : Set (Fin 3)) := by simp
    have hsr :
        (starGraph (0 : Fin 3)).IsStrongResolvingSet (({1} : Finset (Fin 3)) : Set (Fin 3)) :=
      hcoe ▸ isStrongResolvingSet_starGraph_fin_three_singleton.2
    simpa using strongMetricDim_le_of_isStrongResolvingSet hsr
  · obtain ⟨W, hcard, hW⟩ := (starGraph (0 : Fin 3)).exists_finset_card_eq_strongMetricDim
    obtain ⟨w, hw, -⟩ := hW (u := (1 : Fin 3)) (v := 2) (by decide)
    exact hcard ▸ Finset.card_pos.mpr ⟨w, hw⟩

/-- Exact strong metric dimension of the triangle `⊤ : SimpleGraph (Fin 3)`, computed via
Oellermann–Peters-Fransen and Gallai's theorem. -/
public theorem strongMetricDim_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).strongMetricDim = 2 := by
  classical
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  rw [hconn.strongMetricDim_eq_vertexCoverNum_toNat]
  have hsrv : ∀ u : Fin 3, u ∈ (⊤ : SimpleGraph (Fin 3)).strongResolvingVertex := by
    intro u
    obtain ⟨v, huv⟩ := exists_ne u
    refine ⟨v, huv.symm, fun w _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [edist_top_of_ne huv.symm, edist_top]
      split_ifs <;> decide
    · rw [edist_top_of_ne huv.symm, edist_top]
      split_ifs <;> decide
  let e : (⊤ : SimpleGraph (Fin 3)).strongResolvingVertexGraph ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := Subtype.val
      invFun := fun u ↦ ⟨u, hsrv u⟩
      left_inv := fun ⟨u, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨u, _⟩ ⟨v, _⟩
        change (⊤ : SimpleGraph (Fin 3)).Adj u v ↔
          (⊤ : SimpleGraph (Fin 3)).strongResolvingVertexGraph.Adj ⟨u, _⟩ ⟨v, _⟩
        rw [strongResolvingVertexGraph_adj, top_adj]
        refine ⟨fun huv ↦ ⟨huv, fun w _ ↦ ?_, fun w _ ↦ ?_⟩, MutuallyMaximallyDistant.ne⟩
        · rw [edist_top_of_ne huv, edist_top]
          split_ifs <;> decide
        · rw [edist_top_of_ne huv, edist_top]
          split_ifs <;> decide }
  have hgallai :=
    (⊤ : SimpleGraph (Fin 3)).strongResolvingVertexGraph.vertexCoverNum_toNat_add_indepNum_eq_card
  have hind : (⊤ : SimpleGraph (Fin 3)).strongResolvingVertexGraph.indepNum = 1 := by
    rw [indepNum_eq_of_iso e, indepNum_top_of_nonempty]
  have hcard : Fintype.card (⊤ : SimpleGraph (Fin 3)).strongResolvingVertex = 3 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  omega

end SimpleGraph

namespace Finset

/-- Attainment witness for `Finset.card_le_two_pow_sub_one_of_pairwise_not_disjoint` on
`Fin (n + 1)`. -/
public theorem exists_pairwise_not_disjoint_card_eq_two_pow_sub_one (n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (n + 1))),
      (∀ s ∈ ℱ, s ≠ Finset.univ) ∧
      ((ℱ : Set (Finset (Fin (n + 1)))).Pairwise fun s t ↦ (s ∩ t).Nonempty) ∧
      ℱ.card = 2 ^ n - 1 := by
  let ℱ : Finset (Finset (Fin (n + 1))) :=
    (Finset.univ : Finset (Finset (Fin (n + 1)))).filter
      fun s ↦ (0 : Fin (n + 1)) ∈ s ∧ s ≠ Finset.univ
  refine ⟨ℱ, fun s hs ↦ (Finset.mem_filter.mp hs).2.2, fun s hs t ht _ ↦ ?_, ?_⟩
  · exact ⟨0, Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp hs).2.1, (Finset.mem_filter.mp ht).2.1⟩⟩
  · have h := card_filter_mem_ne_univ (0 : Fin (n + 1))
    simpa [ℱ, Fintype.card_fin] using h

/-- Boundary sharpness witness at `Fintype.card (Fin 1) = 1`: `ℱ = {∅}` satisfies `hproper` and
vacuously satisfies `Pairwise`, with `ℱ.card = 1 > 0 = 2 ^ (Fintype.card (Fin 1) - 1) - 1`. -/
public theorem exists_pairwise_not_disjoint_fin_one_empty :
    ∃ ℱ : Finset (Finset (Fin 1)),
      (∀ s ∈ ℱ, s ≠ Finset.univ) ∧
      ((ℱ : Set (Finset (Fin 1))).Pairwise fun s t ↦ (s ∩ t).Nonempty) ∧
      ¬ (ℱ.card ≤ 2 ^ (Fintype.card (Fin 1) - 1) - 1) := by
  refine ⟨{∅}, by decide, ?_, by decide⟩
  simp [Set.Pairwise]

end Finset

end Witnesses
