/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Clustering Partition Objectives and Metric-Graph Correspondences

This module develops general partition-based clustering objectives over finite sets, metric and
similarity kernels, simple graphs, and inner-product spaces, proved under standard Lean axioms:

1. **Fixed-cardinality partitions and hereditary refinement** (`kPartitions`,
   `nonempty_kPartitions_iff`, `exists_kPartition_of_le_of_hereditary`): characterization of
   nonemptiness of the set of `k`-partitions of a finite ground type `V` and refinement of any
   partition of size `≤ k ≤ |V|` into a `k`-partition preserving any hereditary block predicate.
2. **Threshold `{0, 1, 2}` graph metrics, conflict utility, and complete-linkage diameter**
   (`graphDist`, `conflictUtility`, `completeLinkageDiam`): verification of metric axioms for the
   `{0, 1, 2}` adjacency distance of a simple graph, equivalence between nonnegativity of the
   unit-distance conflict utility over `k`-partitions and `k`-colorability, and equivalence between
   complete-linkage diameter `≤ 1` and `k`-clique-coverability.
3. **Discrete `k`-median, exemplar similarity, and affinity propagation** (`kMedianCost`,
   `exemplarSim`, `exemplarUtility`, `IsAPFeasible`): equivalence between `{0, 1, 2}`-metric
   `k`-median cost `≤ |V| - k` and `k`-element dominating sets, equality of `k`-exemplar selection
   and `k`-partition exemplar utility under self-similarity maximality `∀ j e, s j e ≤ s j j`, and
   unconditional equality of idempotent affinity-propagation optimization and unconstrained
   partition exemplar utility.
4. **Neighborhood-graph monotonicity and BIRCH clustering-feature centroid identities**
   (`epsGraph`, `densityClusterUtility`, `ClusteringFeature`): monotonicity of `ε`-neighborhood
   graphs and density-connected cluster utilities across scale sets, and exact Huygens/centroid
   decomposition for clustering-feature `(N, LS, SS)` weighted sum-of-squares objectives.

## Main definitions

- `PaperLib.Statistics.Clustering.kPartitions`: `k`-block `Finpartition`s of `Finset.univ`.
- `PaperLib.Statistics.Clustering.graphDist`: `{0, 1, 2}` metric induced by a `SimpleGraph`.
- `PaperLib.Statistics.Clustering.conflictPairs`, `PaperLib.Statistics.Clustering.conflictUtility`:
  intra-cluster unit-distance conflict count and its negated partition utility.
- `PaperLib.Statistics.Clustering.clusterDiam`,
  `PaperLib.Statistics.Clustering.completeLinkageDiam`: cluster diameter and minimax
  complete-linkage objective.
- `PaperLib.Statistics.Clustering.kMedianCost`, `PaperLib.Statistics.Clustering.exemplarSim`,
  `PaperLib.Statistics.Clustering.exemplarUtility`, `PaperLib.Statistics.Clustering.IsAPFeasible`:
  discrete `k`-median cost, exemplar assignment similarity, blockwise exemplar utility, and
  idempotent affinity-propagation feasibility.
- `PaperLib.Statistics.Clustering.epsGraph`, `PaperLib.Statistics.Clustering.densityClusterUtility`:
  `ε`-neighborhood graph and connected fixed-density two-way partition utility.
- `PaperLib.Statistics.Clustering.ClusteringFeature`,
  `PaperLib.Statistics.Clustering.birchWeightedCost`,
  `PaperLib.Statistics.Clustering.birchPartitionCost`: clustering-feature triples and weighted
  sum-of-squares objectives.

## Main results

- `PaperLib.Statistics.Clustering.nonempty_kPartitions_iff`,
  `PaperLib.Statistics.Clustering.exists_kPartition_of_le_of_hereditary`.
- `PaperLib.Statistics.Clustering.graphDist_triangle`,
  `PaperLib.Statistics.Clustering.colorable_iff_exists_kPartition_conflictUtility_nonneg`,
  `PaperLib.Statistics.Clustering.cliqueCoverable_iff_exists_kPartition_completeLinkageDiam_le_one`.
- `PaperLib.Statistics.Clustering.exists_kPartition_kMedianCost_le_iff_exists_isDominatingSet`,
  `PaperLib.Statistics.Clustering.exists_kPartition_le_exemplarUtility_of_self_max`,
  `PaperLib.Statistics.Clustering.apObjective_le_exemplarUtility`,
  `PaperLib.Statistics.Clustering.exists_isAPFeasible_eq_exemplarUtility`.
- `PaperLib.Statistics.Clustering.densityClusterUtility_mono_eps`,
  `PaperLib.Statistics.Clustering.sup_opticsScales_densityClusterUtility_eq`,
  `PaperLib.Statistics.Clustering.birchPartitionCost_le_birchWeightedCost`,
  `PaperLib.Statistics.Clustering.birchWeightedCost_optimalCentroids`.

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, San Francisco, 1979, ISBN 978-0-7167-1045-5.
- J. B. MacQueen, *Some methods for classification and analysis of multivariate observations*,
  in *Proceedings of the Fifth Berkeley Symposium on Mathematical Statistics and Probability*,
  Vol. 1, University of California Press, Berkeley, 1967, pp. 281–297.
- T. Zhang, R. Ramakrishnan, and M. Livny, *BIRCH: An efficient data clustering method for very
  large databases*, in *Proceedings of the 1996 ACM SIGMOD International Conference on Management
  of Data*, ACM, 1996, pp. 103–114, doi:10.1145/233269.233324.
- D. Dueck and B. J. Frey, *Non-metric affinity propagation for unsupervised learning*, in
  *Advances in Neural Information Processing Systems 19 (NIPS 2006)*, MIT Press, 2007,
  pp. 353–360.

## Tags

clustering, finite partition, k-median, k-means, graph coloring, dominating set, affinity
propagation, clustering features
-/

public section

open Finset
open scoped InnerProductSpace

namespace PaperLib.Statistics.Clustering

/-! ### 1. Fixed-Cardinality Finite Partitions and Hereditary Refinement -/

section Partitions

/-- The finite set of `k`-partitions of `V`, represented as `Finpartition`s of `Finset.univ` with
exactly `k` nonempty pairwise disjoint parts covering `V`. -/
@[expose]
def kPartitions (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (Finpartition (univ : Finset V)) :=
  univ.filter fun P ↦ P.parts.card = k

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp]
theorem mem_kPartitions_iff {k : ℕ} {P : Finpartition (univ : Finset V)} :
    P ∈ kPartitions V k ↔ P.parts.card = k := by
  simp [kPartitions]

/-- Sum of block cardinalities in any `Finpartition` of `Finset.univ` equals `Fintype.card V`. -/
theorem sum_card_parts (P : Finpartition (univ : Finset V)) :
    ∑ C ∈ P.parts, C.card = Fintype.card V := by
  have hsup : (P.parts.sup id).card = Fintype.card V := by
    rw [P.sup_parts, card_univ]
  rw [← hsup, sup_eq_biUnion, card_biUnion (fun C hC D hD hCD ↦ P.disjoint hC hD hCD)]
  rfl

/-- Partitioning a sum over `V` across the blocks of `P : Finpartition univ`. -/
theorem sum_parts {R : Type*} [AddCommMonoid R] (P : Finpartition (univ : Finset V))
    (f : V → R) : ∑ i : V, f i = ∑ C ∈ P.parts, ∑ i ∈ C, f i := by
  have h : (univ : Finset V) = P.parts.biUnion id := by
    rw [← sup_eq_biUnion, P.sup_parts]
  calc
    ∑ i ∈ (univ : Finset V), f i = ∑ i ∈ P.parts.biUnion id, f i :=
      congrArg (fun s ↦ ∑ i ∈ s, f i) h
    _ = ∑ C ∈ P.parts, ∑ i ∈ C, f i := by
      rw [sum_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]
      rfl

/-- Every `k`-partition of `V` has `k ≤ Fintype.card V`. -/
theorem le_card_of_mem_kPartitions {k : ℕ} {P : Finpartition (univ : Finset V)}
    (hP : P ∈ kPartitions V k) : k ≤ Fintype.card V := by
  rw [← mem_kPartitions_iff.mp hP, ← sum_card_parts P]
  calc
    P.parts.card = ∑ _C ∈ P.parts, 1 := by simp
    _ ≤ ∑ C ∈ P.parts, C.card :=
      sum_le_sum fun C hC ↦ Nat.succ_le_of_lt (P.nonempty_of_mem_parts hC).card_pos

/-- Splitting one part `D` of size at least `2` into `{x}` and `D.erase x` increases the number of
parts by `1` while preserving any hereditary property on parts. -/
private lemma exists_split_finpartition {Q : Finpartition (univ : Finset V)}
    {PropPart : Finset V → Prop}
    (hhered : ∀ {C D : Finset V}, C ⊆ D → C.Nonempty → PropPart D → PropPart C)
    (hQ : ∀ D ∈ Q.parts, PropPart D)
    (hlt : Q.parts.card < Fintype.card V) :
    ∃ Q' : Finpartition (univ : Finset V),
      Q'.parts.card = Q.parts.card + 1 ∧ ∀ C ∈ Q'.parts, PropPart C := by
  have hsum : ∑ D ∈ Q.parts, D.card = Fintype.card V := sum_card_parts Q
  have hex : ∃ D ∈ Q.parts, 1 < D.card := by
    by_contra! hle
    have h1 : ∑ D ∈ Q.parts, D.card ≤ Q.parts.card := by
      calc
        ∑ D ∈ Q.parts, D.card ≤ ∑ _D ∈ Q.parts, 1 := sum_le_sum hle
        _ = Q.parts.card := by simp
    omega
  rcases hex with ⟨D, hD, hDcard⟩
  rcases Finset.one_lt_card.mp hDcard with ⟨x, hx, y, hy, hxy⟩
  let A : Finset V := {x}
  let B : Finset V := D.erase x
  have hAne : A.Nonempty := singleton_nonempty x
  have hBne : B.Nonempty := ⟨y, mem_erase.mpr ⟨hxy.symm, hy⟩⟩
  have hAB_disj : Disjoint A B := by simp [A, B]
  have hAB_union : A ∪ B = D := insert_erase hx
  let parts' : Finset (Finset V) := insert A (insert B (Q.parts.erase D))
  have hAnin : A ∉ insert B (Q.parts.erase D) := by
    rw [mem_insert, mem_erase]
    rintro (hAB | ⟨hAD, hAQ⟩)
    · exact hAB_disj.ne hAne.ne_empty hAB
    · have hdisj := Q.disjoint hAQ hD hAD
      exact Finset.disjoint_left.mp hdisj (mem_singleton_self x) hx
  have hBnin : B ∉ Q.parts.erase D := by
    rw [mem_erase]
    rintro ⟨hBD, hBQ⟩
    have hdisj := Q.disjoint hBQ hD hBD
    exact Finset.disjoint_left.mp hdisj (mem_erase.mpr ⟨hxy.symm, hy⟩) hy
  have hpw : (parts' : Set (Finset V)).PairwiseDisjoint id := by
    intro U hU W hW hUW
    simp only [parts', coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, mem_coe] at hU hW
    rcases hU with rfl | rfl | ⟨hUQ, hUD⟩ <;> rcases hW with rfl | rfl | ⟨hWQ, hWD⟩
    · exact (hUW rfl).elim
    · exact hAB_disj
    · exact (Q.disjoint hD hWQ (Ne.symm hWD)).mono_left (singleton_subset_iff.mpr hx)
    · exact hAB_disj.symm
    · exact (hUW rfl).elim
    · exact (Q.disjoint hD hWQ (Ne.symm hWD)).mono_left (erase_subset x D)
    · exact (Q.disjoint hUQ hD hUD).mono_right (singleton_subset_iff.mpr hx)
    · exact (Q.disjoint hUQ hD hUD).mono_right (erase_subset x D)
    · exact Q.disjoint hUQ hWQ hUW
  have hsup : parts'.sup id = (univ : Finset V) := by
    ext z
    simp only [parts', sup_insert, id_eq, mem_union, sup_eq_biUnion, mem_biUnion, mem_erase,
      mem_univ, iff_true]
    have hz : z ∈ Q.parts.sup id := by rw [Q.sup_parts]; exact mem_univ z
    rw [sup_eq_biUnion, mem_biUnion] at hz
    rcases hz with ⟨C, hC, hzC⟩
    by_cases hCD : C = D
    · subst hCD
      have hzAB : z ∈ A ∪ B := by rwa [hAB_union]
      rcases mem_union.mp hzAB with hzA | hzB
      · exact Or.inl hzA
      · exact Or.inr (Or.inl hzB)
    · exact Or.inr (Or.inr ⟨C, ⟨hCD, hC⟩, hzC⟩)
  have hbot : (⊥ : Finset V) ∉ parts' := by
    simp only [parts', bot_eq_empty, mem_insert, mem_erase, not_or]
    exact ⟨hAne.ne_empty.symm, hBne.ne_empty.symm, fun ⟨_, h⟩ ↦ Q.bot_notMem h⟩
  refine ⟨⟨parts', hpw.supIndep, hsup, hbot⟩, ?_, ?_⟩
  · simp only [parts', card_insert_of_notMem hAnin, card_insert_of_notMem hBnin]
    have hcard_erase := card_erase_add_one hD
    omega
  · intro C hC
    simp only [parts', mem_insert, mem_erase] at hC
    rcases hC with rfl | rfl | ⟨_, hCQ⟩
    · exact hhered (singleton_subset_iff.mpr hx) hAne (hQ D hD)
    · exact hhered (erase_subset x D) hBne (hQ D hD)
    · exact hQ C hCQ

/-- Any partition `Q` of `V` into at most `k ≤ Fintype.card V` blocks satisfying a hereditary
property `PropPart` can be refined into a `k`-partition whose blocks all satisfy `PropPart`. -/
theorem exists_kPartition_of_le_of_hereditary {Q : Finpartition (univ : Finset V)} {k : ℕ}
    {PropPart : Finset V → Prop}
    (hhered : ∀ {C D : Finset V}, C ⊆ D → C.Nonempty → PropPart D → PropPart C)
    (hQ : ∀ D ∈ Q.parts, PropPart D)
    (hle : Q.parts.card ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ P ∈ kPartitions V k, ∀ C ∈ P.parts, PropPart C := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    exact ⟨Q, mem_kPartitions_iff.mpr (Nat.add_zero _), hQ⟩
  | succ d ih =>
    obtain ⟨P₀, hP₀_mem, hP₀_prop⟩ := ih (Nat.le_add_right _ _) (by omega)
    have hcard₀ : P₀.parts.card = Q.parts.card + d := mem_kPartitions_iff.mp hP₀_mem
    obtain ⟨P₁, hP₁_card, hP₁_prop⟩ :=
      exists_split_finpartition hhered hP₀_prop (by omega : P₀.parts.card < Fintype.card V)
    refine ⟨P₁, mem_kPartitions_iff.mpr ?_, hP₁_prop⟩
    omega

/-- The set `kPartitions V k` is nonempty if and only if `(k = 0 ∧ Fintype.card V = 0)` or
`1 ≤ k ∧ k ≤ Fintype.card V`. -/
theorem nonempty_kPartitions_iff {k : ℕ} :
    (kPartitions V k).Nonempty ↔
      (k = 0 ∧ Fintype.card V = 0) ∨ (1 ≤ k ∧ k ≤ Fintype.card V) := by
  constructor
  · rintro ⟨P, hP⟩
    have hle : k ≤ Fintype.card V := le_card_of_mem_kPartitions hP
    have hk : P.parts.card = k := mem_kPartitions_iff.mp hP
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · left
      refine ⟨rfl, ?_⟩
      have hemp : P.parts = ∅ := card_eq_zero.mp hk
      have huniv : (univ : Finset V) = ∅ := by
        rw [← P.sup_parts, hemp, sup_empty, bot_eq_empty]
      simpa [← card_univ] using congrArg Finset.card huniv
    · exact Or.inr ⟨hkpos, hle⟩
  · rintro (⟨rfl, hcard0⟩ | ⟨hk1, hkle⟩)
    · have huniv : (univ : Finset V) = ⊥ := card_eq_zero.mp (by simpa using hcard0)
      let P : Finpartition (univ : Finset V) := (Finpartition.empty (Finset V)).copy huniv.symm
      exact ⟨P, mem_kPartitions_iff.mpr (by simp [P])⟩
    · have hne : (univ : Finset V) ≠ ⊥ := by
        rw [bot_eq_empty, ne_empty_iff_nonempty, univ_nonempty_iff, ← Fintype.card_pos_iff]
        omega
      let Q : Finpartition (univ : Finset V) := Finpartition.indiscrete hne
      have hQcard : Q.parts.card = 1 := by simp [Q]
      obtain ⟨P, hP, -⟩ :=
        exists_kPartition_of_le_of_hereditary (Q := Q) (PropPart := fun _ ↦ True)
          (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial) (by omega) hkle
      exact ⟨P, hP⟩

end Partitions

/-! ### 2. Threshold `{0, 1, 2}` Graph Metric, Conflict Utility, and Complete Linkage -/

section GraphMetric

variable {V R : Type*}

/-- The `{0, 1, 2}` distance function induced by a simple graph `G`: `0` on the diagonal, `1` on
adjacent pairs, and `2` on distinct non-adjacent pairs. -/
@[expose]
def graphDist [DecidableEq V] [Ring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : R :=
  if u = v then 0 else if G.Adj u v then 1 else 2

section BasicProps

variable [DecidableEq V] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
  (G : SimpleGraph V) [DecidableRel G.Adj]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Conditional expression of `graphDist` in terms of equality and adjacency. -/
theorem graphDist_eq_ite (u v : V) :
    graphDist (R := R) G u v = if u = v then 0 else if G.Adj u v then 1 else 2 := rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Adjacent vertices have `graphDist` equal to `1`. -/
theorem graphDist_of_adj {u v : V} (h : G.Adj u v) :
    graphDist (R := R) G u v = 1 := by
  simp [graphDist, h.ne, h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Distinct non-adjacent vertices have `graphDist` equal to `2`. -/
theorem graphDist_of_not_adj {u v : V} (hne : u ≠ v) (h : ¬G.Adj u v) :
    graphDist (R := R) G u v = 2 := by
  simp [graphDist, hne, h]

omit [LinearOrder R] [IsStrictOrderedRing R] in
@[simp]
theorem graphDist_self (u : V) : graphDist (R := R) G u u = 0 := by
  simp [graphDist]

theorem graphDist_nonneg (u v : V) : 0 ≤ graphDist (R := R) G u v := by
  unfold graphDist
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_two

theorem graphDist_eq_zero_iff (u v : V) : graphDist (R := R) G u v = 0 ↔ u = v := by
  unfold graphDist
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (one_ne_zero h).elim, fun h ↦ (h1 h).elim⟩
  · exact ⟨fun h ↦ (two_ne_zero h).elim, fun h ↦ (h1 h).elim⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem graphDist_symm (u v : V) : graphDist (R := R) G u v = graphDist (R := R) G v u := by
  unfold graphDist
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, G.adj_comm]

theorem one_le_graphDist_of_ne {u v : V} (h : u ≠ v) : 1 ≤ graphDist (R := R) G u v := by
  unfold graphDist
  split_ifs with h1 h2
  · exact (h h1).elim
  · exact le_rfl
  · exact one_le_two

theorem graphDist_le_two (u v : V) : graphDist (R := R) G u v ≤ 2 := by
  unfold graphDist
  split_ifs
  · exact zero_le_two
  · exact one_le_two
  · exact le_rfl

/-- The `{0, 1, 2}` distance function of any simple graph satisfies the triangle inequality. -/
theorem graphDist_triangle (u v w : V) :
    graphDist (R := R) G u w ≤ graphDist (R := R) G u v + graphDist (R := R) G v w := by
  by_cases huw : u = w
  · subst huw
    rw [graphDist_self]
    exact add_nonneg (graphDist_nonneg G u v) (graphDist_nonneg G v u)
  by_cases huv : u = v
  · subst huv
    rw [graphDist_self, zero_add]
  by_cases hvw : v = w
  · subst hvw
    rw [graphDist_self, add_zero]
  calc
    graphDist (R := R) G u w ≤ 2 := graphDist_le_two G u w
    _ = (1 : R) + 1 := by norm_num
    _ ≤ graphDist (R := R) G u v + graphDist (R := R) G v w :=
      add_le_add (one_le_graphDist_of_ne G huv) (one_le_graphDist_of_ne G hvw)

theorem graphDist_eq_one_iff {u v : V} :
    graphDist (R := R) G u v = 1 ↔ G.Adj u v := by
  unfold graphDist
  split_ifs with h1 h2
  · subst h1
    exact ⟨fun h ↦ (zero_ne_one h).elim, fun h ↦ (G.loopless.irrefl u h).elim⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ (h2 h).elim⟩
    have : (1 : R) < 2 := one_lt_two
    exact (ne_of_gt this h).elim

theorem graphDist_le_one_iff {u v : V} :
    graphDist (R := R) G u v ≤ 1 ↔ u = v ∨ G.Adj u v := by
  unfold graphDist
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ zero_le_one⟩
  · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ le_rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)⟩
    exact (not_le_of_gt (one_lt_two : (1 : R) < 2) h).elim

end BasicProps

section ConflictAndLinkage

/-- Number of unordered pairs `{u, v} ⊆ C` at unit distance `d u v = 1`. -/
@[expose]
def conflictPairs [DecidableEq V] [One R] [DecidableEq R] (d : V → V → R) (C : Finset V) : ℕ :=
  ((C.powersetCard 2).filter fun e ↦
    ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ d u v = 1).card

/-- Fixed conflict utility `U_conf(Π; d) = - ∑_{C ∈ Π} conflictPairs d C`. -/
@[expose]
def conflictUtility [Fintype V] [DecidableEq V] [One R] [DecidableEq R]
    (P : Finpartition (univ : Finset V)) (d : V → V → R) : ℤ :=
  - ((∑ C ∈ P.parts, conflictPairs d C : ℕ) : ℤ)

/-- Explicit `powersetCard 2` filter-cardinality expression for `conflictPairs`. -/
theorem conflictPairs_eq_card_filter [DecidableEq V] [One R] [DecidableEq R]
    (d : V → V → R) (C : Finset V) :
    conflictPairs d C =
      ((C.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ d u v = 1).card := rfl

/-- Explicit block-sum expression for `conflictUtility`. -/
theorem conflictUtility_eq_neg_sum [Fintype V] [DecidableEq V] [One R] [DecidableEq R]
    (P : Finpartition (univ : Finset V)) (d : V → V → R) :
    conflictUtility P d = - ((∑ C ∈ P.parts, conflictPairs d C : ℕ) : ℤ) := rfl

theorem conflictUtility_le_zero [Fintype V] [DecidableEq V] [One R] [DecidableEq R]
    (P : Finpartition (univ : Finset V)) (d : V → V → R) :
    conflictUtility P d ≤ 0 := by
  unfold conflictUtility
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

theorem conflictPairs_eq_zero_iff [DecidableEq V] [One R] [DecidableEq R]
    (d : V → V → R) (C : Finset V) :
    conflictPairs d C = 0 ↔ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d u v ≠ 1 := by
  simp only [conflictPairs, card_eq_zero, filter_eq_empty_iff, mem_powersetCard]
  constructor
  · intro h u hu v hv huv hd
    have he : ({u, v} : Finset V) ⊆ C ∧ ({u, v} : Finset V).card = 2 :=
      ⟨insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩, card_pair huv⟩
    exact h he ⟨u, mem_insert_self u {v}, v, mem_insert_of_mem (mem_singleton_self v), huv, hd⟩
  · rintro h e ⟨heC, _⟩ ⟨u, hue, v, hve, huv, hd⟩
    exact h u (heC hue) v (heC hve) huv hd

/-- Cluster--color correspondence: for `k ≤ Fintype.card V`, a simple graph `G` is `k`-colorable
if and only if there exists a `k`-partition `P` of `V` with `0 ≤ conflictUtility P (graphDist G)`.
-/
theorem colorable_iff_exists_kPartition_conflictUtility_nonneg
    [Fintype V] [DecidableEq V] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ Fintype.card V) :
    G.Colorable k ↔
      ∃ P ∈ kPartitions V k, 0 ≤ conflictUtility P (graphDist (R := R) G) := by
  constructor
  · intro hcol
    rw [SimpleGraph.colorable_iff_exists_bdd_nat_coloring] at hcol
    rcases hcol with ⟨c, hc⟩
    let Q : Finpartition (univ : Finset V) :=
      Finpartition.ofErase ((Finset.range k).image fun a ↦ univ.filter fun v ↦ c v = a)
        (by
          apply Set.PairwiseDisjoint.supIndep
          intro A hA B hB hAB
          simp only [coe_image, Set.mem_image, mem_coe] at hA hB
          rcases hA with ⟨a, _, rfl⟩
          rcases hB with ⟨b, _, rfl⟩
          refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hAB ?_
          simp only [id_eq, mem_filter, mem_univ, true_and] at hv1 hv2
          rw [← hv1, hv2])
        (by
          ext v
          simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_range,
            mem_filter, mem_univ, true_and, iff_true]
          exact ⟨c v, hc v, rfl⟩)
    have hQcard : Q.parts.card ≤ k := by
      calc
        Q.parts.card ≤ ((Finset.range k).image fun a ↦ univ.filter fun v ↦ c v = a).card :=
          card_erase_le
        _ ≤ (Finset.range k).card := card_image_le
        _ = k := card_range k
    have hQindep : ∀ D ∈ Q.parts, ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v := by
      intro D hD u hu v hv hadj
      simp only [Q, Finpartition.ofErase_parts, mem_erase, mem_image, mem_range] at hD
      rcases hD with ⟨_, a, _, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hu hv
      exact c.valid hadj (hu.trans hv.symm)
    obtain ⟨P, hPk, hPprop⟩ :=
      exists_kPartition_of_le_of_hereditary (Q := Q)
        (PropPart := fun D ↦ ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v)
        (fun hCD _ hD u hu v hv ↦ hD u (hCD hu) v (hCD hv))
        hQindep hQcard hk
    refine ⟨P, hPk, ?_⟩
    have hzero : ∑ C ∈ P.parts, conflictPairs (graphDist (R := R) G) C = 0 := by
      refine sum_eq_zero fun C hC ↦ (conflictPairs_eq_zero_iff _ _).mpr ?_
      intro u hu v hv _ hd
      exact hPprop C hC u hu v hv ((graphDist_eq_one_iff G).mp hd)
    simp [conflictUtility, hzero]
  · rintro ⟨P, hPk, hnonneg⟩
    have hzero : ∑ C ∈ P.parts, conflictPairs (graphDist (R := R) G) C = 0 := by
      unfold conflictUtility at hnonneg
      omega
    have hno_adj : ∀ C ∈ P.parts, ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v := by
      intro C hC u hu v hv hadj
      have hC0 : conflictPairs (graphDist (R := R) G) C = 0 :=
        (sum_eq_zero_iff.mp hzero) C hC
      exact (conflictPairs_eq_zero_iff _ _).mp hC0 u hu v hv hadj.ne
        ((graphDist_eq_one_iff G).mpr hadj)
    let e := P.parts.equivFin
    have hcard : P.parts.card = k := mem_kPartitions_iff.mp hPk
    have hex : ∀ v : V, ∃ C : P.parts, v ∈ C.val := by
      intro v
      have hv : v ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ v
      rw [sup_eq_biUnion, mem_biUnion] at hv
      rcases hv with ⟨C, hC, hvC⟩
      exact ⟨⟨C, hC⟩, hvC⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun v ↦ Fin.cast hcard (e (Classical.choose (hex v)))) ?_⟩
    intro u v hadj heq
    let Cu := Classical.choose (hex u)
    let Cv := Classical.choose (hex v)
    have hCeq : Cu = Cv := e.injective (Fin.cast_injective hcard heq)
    have huC : u ∈ Cu.val := Classical.choose_spec (hex u)
    have hvC : v ∈ Cu.val := by
      rw [hCeq]
      exact Classical.choose_spec (hex v)
    exact hno_adj Cu.val Cu.property u huC v hvC hadj

/-- Metric diameter of a nonempty cluster `C`: `max_{i, j ∈ C} d i j`. -/
@[expose]
def clusterDiam [LinearOrder R] (d : V → V → R) (C : Finset V) (hC : C.Nonempty) : R :=
  (C ×ˢ C).sup' (hC.product hC) fun p ↦ d p.1 p.2

theorem le_clusterDiam [LinearOrder R] (d : V → V → R) {C : Finset V} (hC : C.Nonempty) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) : d u v ≤ clusterDiam d C hC := by
  change (fun p : V × V ↦ d p.1 p.2) (u, v) ≤ clusterDiam d C hC
  exact le_sup' (fun p : V × V ↦ d p.1 p.2) (mem_product.mpr ⟨hu, hv⟩)

theorem clusterDiam_le_iff [LinearOrder R] (d : V → V → R) {C : Finset V} (hC : C.Nonempty)
    {B : R} :
    clusterDiam d C hC ≤ B ↔ ∀ u ∈ C, ∀ v ∈ C, d u v ≤ B := by
  unfold clusterDiam
  rw [sup'_le_iff]
  simp only [mem_product, Prod.forall]
  exact ⟨fun h u hu v hv ↦ h u v ⟨hu, hv⟩, fun h u v ⟨hu, hv⟩ ↦ h u hu v hv⟩

/-- Complete-linkage (minimax-diameter) objective `max_{C ∈ Π} diam(C)` on a nonempty partition. -/
@[expose]
def completeLinkageDiam [Fintype V] [DecidableEq V] [LinearOrder R] (d : V → V → R)
    (P : Finpartition (univ : Finset V)) (hP : P.parts.Nonempty) : R :=
  P.parts.attach.sup' hP.attach fun C ↦ clusterDiam d C.val (P.nonempty_of_mem_parts C.property)

theorem completeLinkageDiam_le_iff [Fintype V] [DecidableEq V] [LinearOrder R] (d : V → V → R)
    (P : Finpartition (univ : Finset V)) (hP : P.parts.Nonempty) {B : R} :
    completeLinkageDiam d P hP ≤ B ↔
      ∀ C : P.parts, clusterDiam d C.val (P.nonempty_of_mem_parts C.property) ≤ B := by
  unfold completeLinkageDiam
  rw [sup'_le_iff]
  exact ⟨fun h C ↦ h C (mem_attach _ C), fun h C _ ↦ h C⟩

/-- Clique-cover correspondence for complete-linkage clustering: for `1 ≤ k ≤ Fintype.card V`,
`Gᶜ` is `k`-colorable (equivalently `V` is covered by `≤ k` cliques of `G`) if and only if there
exists a `k`-partition `P` with complete-linkage diameter at most `1` under `graphDist G`. -/
theorem cliqueCoverable_iff_exists_kPartition_completeLinkageDiam_le_one
    [Fintype V] [DecidableEq V] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) :
    Gᶜ.Colorable k ↔
      ∃ P ∈ kPartitions V k, ∃ hP : P.parts.Nonempty,
        completeLinkageDiam (graphDist (R := R) G) P hP ≤ 1 := by
  rw [colorable_iff_exists_kPartition_conflictUtility_nonneg (R := R) Gᶜ hkle]
  refine exists_congr fun P ↦ and_congr_right fun hPk ↦ ?_
  have hPne : P.parts.Nonempty := card_pos.mp (by rw [mem_kPartitions_iff.mp hPk]; omega)
  constructor
  · intro hutil
    have hzero : ∑ C ∈ P.parts, conflictPairs (graphDist (R := R) Gᶜ) C = 0 := by
      unfold conflictUtility at hutil
      omega
    refine ⟨hPne, (completeLinkageDiam_le_iff _ P hPne).mpr fun C ↦ ?_⟩
    rw [clusterDiam_le_iff]
    intro u hu v hv
    rw [graphDist_le_one_iff]
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hC0 : conflictPairs (graphDist (R := R) Gᶜ) C.val = 0 :=
        (sum_eq_zero_iff.mp hzero) C.val C.property
      have hne1 := (conflictPairs_eq_zero_iff _ _).mp hC0 u hu v hv huv
      by_contra hnotadj
      exact hne1 ((graphDist_eq_one_iff Gᶜ).mpr ⟨huv, hnotadj⟩)
  · rintro ⟨_, hdiam⟩
    have hzero : ∑ C ∈ P.parts, conflictPairs (graphDist (R := R) Gᶜ) C = 0 := by
      refine sum_eq_zero fun C hC ↦ (conflictPairs_eq_zero_iff _ _).mpr ?_
      intro u hu v hv huv hd
      have hadjc : Gᶜ.Adj u v := (graphDist_eq_one_iff Gᶜ).mp hd
      have hle1 : graphDist (R := R) G u v ≤ 1 := by
        have hC_diam := (completeLinkageDiam_le_iff _ P hPne).mp hdiam ⟨C, hC⟩
        exact (clusterDiam_le_iff _ (P.nonempty_of_mem_parts hC)).mp hC_diam u hu v hv
      rcases (graphDist_le_one_iff G).mp hle1 with rfl | hadj
      · exact huv rfl
      · exact hadjc.2 hadj
    simp [conflictUtility, hzero]

end ConflictAndLinkage

end GraphMetric

/-! ### 3. Discrete `k`-Median, Exemplar Similarity, and Affinity Propagation -/

section Exemplars

variable {V R : Type*}

/-- Self-consistency (idempotence) predicate for affinity propagation assignments:
`∀ i j, a i = j → a j = j` (equivalently `∀ i, a (a i) = a i`). -/
@[expose]
def IsAPFeasible (a : V → V) : Prop :=
  ∀ i : V, a (a i) = a i

theorem isAPFeasible_iff {a : V → V} :
    IsAPFeasible a ↔ ∀ i j : V, a i = j → a j = j :=
  ⟨fun h i _ hij ↦ hij ▸ h i, fun h i ↦ h i (a i) rfl⟩

section FiniteExemplars

variable [Fintype V] [DecidableEq V]

/-- Discrete partition `k`-median cost `∑_{C ∈ Π} min_{c ∈ C} ∑_{i ∈ C} d(i, c)`. -/
@[expose]
def kMedianCost [AddCommMonoid R] [LinearOrder R] (d : V → V → R)
    (P : Finpartition (univ : Finset V)) : R :=
  ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property) fun c ↦ ∑ i ∈ C.val, d i c

/-- Total exemplar-assignment similarity `∑_{i ∈ V} s(i, a(i))` for an exemplar set `E` and map
`a : V → E`. -/
@[expose]
def exemplarSim [AddCommMonoid R] (s : V → V → R) {E : Finset V} (a : V → E) : R :=
  ∑ i : V, s i (a i).val

/-- Blockwise exemplar utility `∑_{C ∈ Π} max_{e ∈ C} ∑_{i ∈ C} s(i, e)`. -/
@[expose]
def exemplarUtility [AddCommMonoid R] [LinearOrder R] (s : V → V → R)
    (P : Finpartition (univ : Finset V)) : R :=
  ∑ C ∈ P.parts.attach, C.val.sup' (P.nonempty_of_mem_parts C.property) fun e ↦ ∑ i ∈ C.val, s i e

/-- Explicit block-sum expression for `kMedianCost`. -/
theorem kMedianCost_eq_sum_attach [AddCommMonoid R] [LinearOrder R] (d : V → V → R)
    (P : Finpartition (univ : Finset V)) :
    kMedianCost d P =
      ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property) fun c ↦ ∑ i ∈ C.val,
        d i c := rfl

/-- Nonnegativity of `kMedianCost` for nonnegative pairwise distances. -/
theorem kMedianCost_nonneg [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {d : V → V → R} (hd : ∀ u v, 0 ≤ d u v) (P : Finpartition (univ : Finset V)) :
    0 ≤ kMedianCost d P := by
  unfold kMedianCost
  refine sum_nonneg fun C _ ↦ ?_
  rw [le_inf'_iff]
  exact fun c _ ↦ sum_nonneg fun i _ ↦ hd i c

omit [DecidableEq V] in
/-- Explicit sum expression for `exemplarSim`. -/
theorem exemplarSim_eq_sum [AddCommMonoid R] (s : V → V → R) {E : Finset V} (a : V → E) :
    exemplarSim s a = ∑ i : V, s i (a i).val := rfl

/-- Explicit block-sum expression for `exemplarUtility`. -/
theorem exemplarUtility_eq_sum_attach [AddCommMonoid R] [LinearOrder R] (s : V → V → R)
    (P : Finpartition (univ : Finset V)) :
    exemplarUtility s P =
      ∑ C ∈ P.parts.attach, C.val.sup' (P.nonempty_of_mem_parts C.property) fun e ↦ ∑ i ∈ C.val,
        s i e := rfl

/-- Under negated distance `s(i, j) = - d(i, j)`, blockwise exemplar utility equals
`- kMedianCost d P`. -/
theorem exemplarUtility_neg_eq_neg_kMedianCost
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (d : V → V → R) (P : Finpartition (univ : Finset V)) :
    exemplarUtility (fun i j ↦ -d i j) P = -kMedianCost d P := by
  unfold exemplarUtility kMedianCost
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun C _ ↦ ?_
  have hne := P.nonempty_of_mem_parts C.property
  apply le_antisymm
  · rw [sup'_le_iff]
    intro c hc
    simp only [sum_neg_distrib, neg_le_neg_iff]
    exact inf'_le (fun m ↦ ∑ i ∈ C.val, d i m) hc
  · rw [neg_le, le_inf'_iff]
    intro c hc
    rw [neg_le, ← sum_neg_distrib]
    exact le_sup' (fun e ↦ ∑ i ∈ C.val, -d i e) hc

private lemma sum_card_sub_one_parts {k : ℕ} {P : Finpartition (univ : Finset V)}
    (hPcard : P.parts.card = k) :
    ∑ C ∈ P.parts.attach, (C.val.card - 1 : ℕ) = Fintype.card V - k := by
  have h1 : ∑ C ∈ P.parts.attach, C.val.card = Fintype.card V := by
    rw [sum_attach P.parts (fun C : Finset V ↦ C.card)]
    exact sum_card_parts P
  have hcard1 : P.parts.attach.card = ∑ _C ∈ P.parts.attach, 1 := by simp
  have h2 : ∑ C ∈ P.parts.attach, (C.val.card - 1 : ℕ) + P.parts.attach.card =
      ∑ C ∈ P.parts.attach, C.val.card := by
    rw [hcard1, ← sum_add_distrib]
    refine sum_congr rfl fun C _ ↦ ?_
    have hpos := (P.nonempty_of_mem_parts C.property).card_pos
    omega
  rw [card_attach, hPcard, h1] at h2
  omega

/-- Dominating-set characterization of `{0, 1, 2}`-metric `k`-median: for `1 ≤ k ≤ Fintype.card V`,
there exists a `k`-partition `P` with `kMedianCost (graphDist G) P ≤ Fintype.card V - k` if and
only if `G` admits a dominating set of cardinality `k`. -/
theorem exists_kPartition_kMedianCost_le_iff_exists_isDominatingSet (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk1 : 1 ≤ k) (hkle : k ≤ Fintype.card V) :
    (∃ P ∈ kPartitions V k,
        kMedianCost (graphDist (R := ℚ) G) P ≤ ((Fintype.card V - k : ℕ) : ℚ)) ↔
      ∃ D : Finset V, D.card = k ∧ G.IsDominatingSet (D : Set V) := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨P, hPk, hcost⟩
    have hPcard : P.parts.card = k := mem_kPartitions_iff.mp hPk
    have hcenter : ∀ C : P.parts, ∃ c ∈ C.val,
        C.val.inf' (P.nonempty_of_mem_parts C.property) (fun m ↦ ∑ i ∈ C.val, graphDist (R :=
          ℚ) G i m) =
          ∑ i ∈ C.val, graphDist (R := ℚ) G i c :=
      fun C ↦ exists_mem_eq_inf' (P.nonempty_of_mem_parts C.property) _
    choose center hcenter_mem hcenter_eq using hcenter
    have hcenter_inj : Function.Injective center := by
      intro C₁ C₂ h
      by_contra hne
      have hdisj := P.disjoint C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne)
      exact Finset.disjoint_left.mp hdisj (hcenter_mem C₁) (h ▸ hcenter_mem C₂)
    let D : Finset V := P.parts.attach.image center
    have hDcard : D.card = k := by
      rw [card_image_of_injective _ hcenter_inj, card_attach, hPcard]
    have hsum_parts := sum_card_sub_one_parts hPcard
    have hlower : ∀ C : P.parts,
        ((C.val.card - 1 : ℕ) : ℚ) ≤ ∑ i ∈ C.val, graphDist (R := ℚ) G i (center C) := by
      intro C
      rw [← sum_erase_add _ _ (hcenter_mem C), graphDist_self, add_zero]
      calc
        ((C.val.card - 1 : ℕ) : ℚ) = ∑ _i ∈ C.val.erase (center C), (1 : ℚ) := by
          simp [card_erase_of_mem (hcenter_mem C)]
        _ ≤ ∑ i ∈ C.val.erase (center C), graphDist (R := ℚ) G i (center C) :=
          sum_le_sum fun i hi ↦ one_le_graphDist_of_ne G (mem_erase.mp hi).1
    have hall_eq : ∀ C : P.parts,
        ∑ i ∈ C.val, graphDist (R := ℚ) G i (center C) = ((C.val.card - 1 : ℕ) : ℚ) := by
      intro C
      have hsum_le : ∑ B ∈ P.parts.attach, ∑ i ∈ B.val, graphDist (R := ℚ) G i (center B) ≤
          ∑ B ∈ P.parts.attach, ((B.val.card - 1 : ℕ) : ℚ) := by
        calc
          ∑ B ∈ P.parts.attach, ∑ i ∈ B.val, graphDist (R := ℚ) G i (center B) =
              kMedianCost (graphDist (R := ℚ) G) P := by
            unfold kMedianCost
            exact sum_congr rfl fun B _ ↦ (hcenter_eq B).symm
          _ ≤ ((Fintype.card V - k : ℕ) : ℚ) := hcost
          _ = ∑ B ∈ P.parts.attach, ((B.val.card - 1 : ℕ) : ℚ) := by
            exact_mod_cast hsum_parts.symm
      have hsum_eq : ∑ B ∈ P.parts.attach, ((B.val.card - 1 : ℕ) : ℚ) =
          ∑ B ∈ P.parts.attach, ∑ i ∈ B.val, graphDist (R := ℚ) G i (center B) :=
        le_antisymm (sum_le_sum fun B _ ↦ hlower B) hsum_le
      exact ((sum_eq_sum_iff_of_le (fun B _ ↦ hlower B)).mp hsum_eq C (mem_attach _ C)).symm
    refine ⟨D, hDcard, SimpleGraph.isDominatingSet_iff.mpr fun v ↦ ?_⟩
    have hv : v ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ v
    rw [sup_eq_biUnion, mem_biUnion] at hv
    rcases hv with ⟨C, hC, hvC⟩
    let Cp : P.parts := ⟨C, hC⟩
    by_cases hvc : v = center Cp
    · left
      rw [hvc]
      exact mem_coe.mpr (mem_image_of_mem center (mem_attach _ Cp))
    · right
      refine ⟨center Cp, mem_coe.mpr (mem_image_of_mem center (mem_attach _ Cp)), ?_⟩
      have hsumC := hall_eq Cp
      rw [← sum_erase_add _ _ (hcenter_mem Cp), graphDist_self, add_zero] at hsumC
      have hcC : center Cp ∈ C := hcenter_mem Cp
      have h1sum : ∑ _i ∈ C.erase (center Cp), (1 : ℚ) = ((C.card - 1 : ℕ) : ℚ) := by
        simp [card_erase_of_mem hcC]
      have hi_eq := (sum_eq_sum_iff_of_le (s := C.erase (center Cp))
        (f := fun _ ↦ (1 : ℚ)) (g := fun i ↦ graphDist (R := ℚ) G i (center Cp))
        (fun i hi ↦ one_le_graphDist_of_ne G (mem_erase.mp hi).1)).mp (h1sum.trans hsumC.symm)
        v (mem_erase.mpr ⟨hvc, hvC⟩)
      exact (graphDist_eq_one_iff G).mp hi_eq.symm
  · rintro ⟨D, hDcard, hdom⟩
    have hassign : ∀ v : V, ∃ d ∈ D, v = d ∨ G.Adj v d := by
      intro v
      rcases SimpleGraph.isDominatingSet_iff.mp hdom v with hvD | ⟨d, hdD, hadj⟩
      · exact ⟨v, hvD, Or.inl rfl⟩
      · exact ⟨d, hdD, Or.inr hadj⟩
    let α : V → V := fun v ↦ if v ∈ D then v else Classical.choose (hassign v)
    have hαD : ∀ v : V, α v ∈ D := by
      intro v
      unfold α
      split_ifs with hv
      · exact hv
      · exact (Classical.choose_spec (hassign v)).1
    have hα_self : ∀ d ∈ D, α d = d := fun d hd ↦ by simp [α, hd]
    have hα_dist : ∀ v : V, α v ≠ v → graphDist (R := ℚ) G v (α v) = 1 := by
      intro v hne
      have hvnot : v ∉ D := fun hv ↦ hne (by simp [α, hv])
      have hspec := (Classical.choose_spec (hassign v)).2
      have hαeq : α v = Classical.choose (hassign v) := by simp [α, hvnot]
      rw [hαeq] at hne ⊢
      rcases hspec with h1 | hadj
      · exact (hne h1.symm).elim
      · exact (graphDist_eq_one_iff G).mpr hadj
    let clusterOf : V → Finset V := fun d ↦ univ.filter fun v ↦ α v = d
    let parts : Finset (Finset V) := D.image clusterOf
    have hcluster_inj : Set.InjOn clusterOf (D : Set V) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      have hd₁_mem : d₁ ∈ clusterOf d₂ := by
        rw [← hEq]
        simp [clusterOf, hα_self d₁ hd₁]
      simpa [clusterOf, hα_self d₁ hd₁] using hd₁_mem
    have hpw : (parts : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hAB
      simp only [parts, coe_image, Set.mem_image, mem_coe] at hA hB
      rcases hA with ⟨d₁, _, rfl⟩
      rcases hB with ⟨d₂, _, rfl⟩
      refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hAB ?_
      simp only [id_eq, clusterOf, mem_filter, mem_univ, true_and] at hv1 hv2
      rw [← hv1, hv2]
    have hsup : parts.sup id = (univ : Finset V) := by
      ext v
      simp only [parts, sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion,
        clusterOf, mem_filter, mem_univ, true_and, iff_true]
      exact ⟨α v, hαD v, rfl⟩
    have hbot : (⊥ : Finset V) ∉ parts := by
      simp only [parts, bot_eq_empty, mem_image]
      rintro ⟨d, hd, hEmpty⟩
      have : d ∈ clusterOf d := by simp [clusterOf, hα_self d hd]
      rw [hEmpty] at this
      exact notMem_empty d this
    let P : Finpartition (univ : Finset V) := ⟨parts, hpw.supIndep, hsup, hbot⟩
    have hPcard : P.parts.card = k := by
      dsimp [P, parts]
      rw [card_image_of_injOn hcluster_inj, hDcard]
    refine ⟨P, mem_kPartitions_iff.mpr hPcard, ?_⟩
    have hsum_parts := sum_card_sub_one_parts hPcard
    calc
      kMedianCost (graphDist (R := ℚ) G) P ≤
          ∑ C ∈ P.parts.attach, ((C.val.card - 1 : ℕ) : ℚ) := by
        unfold kMedianCost
        refine sum_le_sum fun C _ ↦ ?_
        obtain ⟨d, hd, hCd⟩ := mem_image.mp C.property
        have hdC : d ∈ C.val := by rw [← hCd]; simp [clusterOf, hα_self d hd]
        refine (inf'_le (fun c ↦ ∑ i ∈ C.val, graphDist (R := ℚ) G i c) hdC).trans ?_
        rw [← sum_erase_add _ _ hdC, graphDist_self, add_zero]
        have h1 : ∀ i ∈ C.val.erase d, graphDist (R := ℚ) G i d = 1 := by
          intro i hi
          obtain ⟨hid, hiC⟩ := mem_erase.mp hi
          rw [← hCd] at hiC
          have hαi : α i = d := (mem_filter.mp hiC).2
          rw [← hαi]
          exact hα_dist i fun hEq ↦ hid (hαi.symm.trans hEq).symm
        rw [sum_congr rfl h1]
        simp [card_erase_of_mem hdC]
      _ = ((Fintype.card V - k : ℕ) : ℚ) := by
        exact_mod_cast hsum_parts

/-- Every `k`-partition `P` induces a `k`-element exemplar set `E` and an assignment `a : V → E`
attaining `exemplarSim s a = exemplarUtility s P`. -/
theorem exists_exemplar_eq_exemplarUtility [AddCommMonoid R] [LinearOrder R] (s : V → V → R)
    {k : ℕ} {P : Finpartition (univ : Finset V)} (hPk : P ∈ kPartitions V k) :
    ∃ (E : Finset V), E.card = k ∧ ∃ a : V → E, exemplarSim s a = exemplarUtility s P := by
  have hPcard : P.parts.card = k := mem_kPartitions_iff.mp hPk
  have hex : ∀ C : P.parts, ∃ e ∈ C.val,
      C.val.sup' (P.nonempty_of_mem_parts C.property) (fun m ↦ ∑ i ∈ C.val, s i m) =
        ∑ i ∈ C.val, s i e :=
    fun C ↦ exists_mem_eq_sup' (P.nonempty_of_mem_parts C.property) _
  choose ex hex_mem hex_eq using hex
  have hex_inj : Function.Injective ex := by
    intro C₁ C₂ h
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint C₁.property C₂.property (Subtype.coe_ne_coe.mpr hne))
      (hex_mem C₁) (h ▸ hex_mem C₂)
  let E : Finset V := P.parts.attach.image ex
  have hEcard : E.card = k := by
    rw [card_image_of_injective _ hex_inj, card_attach, hPcard]
  have hvpart : ∀ v : V, ∃ C : P.parts, v ∈ C.val := by
    intro v
    have hv : v ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ v
    rw [sup_eq_biUnion, mem_biUnion] at hv
    rcases hv with ⟨C, hC, hvC⟩
    exact ⟨⟨C, hC⟩, hvC⟩
  let partOf : V → P.parts := fun v ↦ Classical.choose (hvpart v)
  have hpartOf_eq : ∀ (C : P.parts) {v : V}, v ∈ C.val → partOf v = C := by
    intro C v hv
    by_contra hne
    exact Finset.disjoint_left.mp
      (P.disjoint (partOf v).property C.property (Subtype.coe_ne_coe.mpr hne))
      (Classical.choose_spec (hvpart v)) hv
  let a : V → E := fun v ↦ ⟨ex (partOf v), mem_image_of_mem ex (mem_attach _ (partOf v))⟩
  refine ⟨E, hEcard, a, ?_⟩
  unfold exemplarSim exemplarUtility
  rw [sum_parts P, ← sum_attach P.parts (fun C ↦ ∑ i ∈ C, s i (a i).val)]
  refine sum_congr rfl fun C _ ↦ ?_
  rw [hex_eq C]
  refine sum_congr rfl fun i hi ↦ ?_
  simp [a, hpartOf_eq C hi]

/-- Under self-similarity maximality `∀ j e, s j e ≤ s j j`, every `k`-exemplar assignment
`(E, a)` with `E.card = k` is dominated by a `k`-partition `P` with
`exemplarSim s a ≤ exemplarUtility s P`. -/
theorem exists_kPartition_le_exemplarUtility_of_self_max
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]
    {s : V → V → R} (hself : ∀ j e : V, s j e ≤ s j j) {k : ℕ} {E : Finset V}
    (hE : E.card = k) (a : V → E) :
    ∃ P ∈ kPartitions V k, exemplarSim s a ≤ exemplarUtility s P := by
  let a' : V → E := fun i ↦ if hi : i ∈ E then ⟨i, hi⟩ else a i
  have hle_a' : exemplarSim s a ≤ exemplarSim s a' := by
    unfold exemplarSim
    refine sum_le_sum fun i _ ↦ ?_
    dsimp [a']
    split_ifs with hi
    · exact hself i (a i).val
    · exact le_rfl
  let clusterOf : V → Finset V := fun e ↦ univ.filter fun i ↦ (a' i).val = e
  let parts : Finset (Finset V) := E.image clusterOf
  have ha'_self : ∀ e ∈ E, (a' e).val = e := fun e he ↦ by simp [a', he]
  have hinj : Set.InjOn clusterOf (E : Set V) := by
    intro e₁ he₁ e₂ he₂ hEq
    have h1 : e₁ ∈ clusterOf e₂ := by
      rw [← hEq]
      simp [clusterOf, ha'_self e₁ he₁]
    simpa [clusterOf, ha'_self e₁ he₁] using h1
  have hpw : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [parts, coe_image, Set.mem_image, mem_coe] at hA hB
    rcases hA with ⟨e₁, _, rfl⟩
    rcases hB with ⟨e₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hAB ?_
    simp only [id_eq, clusterOf, mem_filter, mem_univ, true_and] at hi1 hi2
    rw [← hi1, hi2]
  have hsup : parts.sup id = (univ : Finset V) := by
    ext i
    simp only [parts, sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion,
      clusterOf, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨(a' i).val, (a' i).property, rfl⟩
  have hbot : (⊥ : Finset V) ∉ parts := by
    simp only [parts, bot_eq_empty, mem_image]
    rintro ⟨e, he, hEmpty⟩
    have : e ∈ clusterOf e := by simp [clusterOf, ha'_self e he]
    rw [hEmpty] at this
    exact notMem_empty e this
  let P : Finpartition (univ : Finset V) := ⟨parts, hpw.supIndep, hsup, hbot⟩
  have hPcard : P.parts.card = k := by
    dsimp [P, parts]
    rw [card_image_of_injOn hinj, hE]
  refine ⟨P, mem_kPartitions_iff.mpr hPcard, hle_a'.trans ?_⟩
  unfold exemplarSim exemplarUtility
  rw [sum_parts P, ← sum_attach P.parts (fun C ↦ ∑ i ∈ C, s i (a' i).val)]
  refine sum_le_sum fun C _ ↦ ?_
  obtain ⟨e, he, hCe⟩ := mem_image.mp C.property
  have heC : e ∈ C.val := by rw [← hCe]; simp [clusterOf, ha'_self e he]
  have hsum_eq : ∑ i ∈ C.val, s i (a' i).val = ∑ i ∈ C.val, s i e := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← hCe] at hi
    rw [(mem_filter.mp hi).2]
  rw [hsum_eq]
  exact le_sup' (fun m ↦ ∑ i ∈ C.val, s i m) heC

/-- The partition `Π(a)` of `V` induced by an AP-feasible assignment `a : V → V`. -/
def apPartition (a : V → V) (ha : IsAPFeasible a) : Finpartition (univ : Finset V) where
  parts := (univ.filter fun j ↦ a j = j).image fun j ↦ univ.filter fun i ↦ a i = j
  supIndep := by
    apply Set.PairwiseDisjoint.supIndep
    intro A hA B hB hAB
    simp only [coe_image, Set.mem_image, mem_coe] at hA hB
    rcases hA with ⟨j₁, _, rfl⟩
    rcases hB with ⟨j₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun i hi1 hi2 ↦ hAB ?_
    simp only [id_eq, mem_filter, mem_univ, true_and] at hi1 hi2
    rw [← hi1, hi2]
  sup_parts := by
    ext i
    simp only [sup_image, id_eq, Function.comp_def, sup_eq_biUnion, mem_biUnion, mem_filter,
      mem_univ, true_and, iff_true]
    exact ⟨a i, ha i, rfl⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_image, mem_filter, mem_univ, true_and]
    rintro ⟨j, hj, hEmpty⟩
    have : j ∈ univ.filter (fun i ↦ a i = j) := by simp [hj]
    rw [hEmpty] at this
    exact notMem_empty j this

/-- Every AP-feasible assignment `a` satisfies
`∑ i, s(i, a(i)) ≤ exemplarUtility s (apPartition a ha)`. -/
theorem apObjective_le_exemplarUtility
    [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R] (s : V → V → R)
    {a : V → V} (ha : IsAPFeasible a) :
    ∑ i : V, s i (a i) ≤ exemplarUtility s (apPartition a ha) := by
  let P := apPartition a ha
  unfold exemplarUtility
  rw [sum_parts P, ← sum_attach P.parts (fun C ↦ ∑ i ∈ C, s i (a i))]
  refine sum_le_sum fun C _ ↦ ?_
  obtain ⟨j, hj, hCj⟩ := mem_image.mp C.property
  have hj_fix : a j = j := (mem_filter.mp hj).2
  have hjC : j ∈ C.val := by rw [← hCj]; simp [hj_fix]
  have hsum_eq : ∑ i ∈ C.val, s i (a i) = ∑ i ∈ C.val, s i j := by
    refine sum_congr rfl fun i hi ↦ ?_
    rw [← hCj] at hi
    rw [(mem_filter.mp hi).2]
  rw [hsum_eq]
  exact le_sup' (fun e ↦ ∑ i ∈ C.val, s i e) hjC

/-- Conversely, for every partition `P` of `V`, there exists an AP-feasible assignment `a : V → V`
attaining `∑ i, s(i, a(i)) = exemplarUtility s P`. -/
theorem exists_isAPFeasible_eq_exemplarUtility [AddCommMonoid R] [LinearOrder R] (s : V → V → R)
    (P : Finpartition (univ : Finset V)) :
    ∃ a : V → V, IsAPFeasible a ∧ ∑ i : V, s i (a i) = exemplarUtility s P := by
  have hex : ∀ C : P.parts, ∃ e ∈ C.val,
      C.val.sup' (P.nonempty_of_mem_parts C.property) (fun m ↦ ∑ i ∈ C.val, s i m) =
        ∑ i ∈ C.val, s i e :=
    fun C ↦ exists_mem_eq_sup' (P.nonempty_of_mem_parts C.property) _
  choose ex hex_mem hex_eq using hex
  have hvpart : ∀ v : V, ∃ C : P.parts, v ∈ C.val := by
    intro v
    have hv : v ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ v
    rw [sup_eq_biUnion, mem_biUnion] at hv
    rcases hv with ⟨C, hC, hvC⟩
    exact ⟨⟨C, hC⟩, hvC⟩
  let partOf : V → P.parts := fun v ↦ Classical.choose (hvpart v)
  have hpartOf_eq : ∀ (C : P.parts) {v : V}, v ∈ C.val → partOf v = C := by
    intro C v hv
    by_contra hne
    exact Finset.disjoint_left.mp
      (P.disjoint (partOf v).property C.property (Subtype.coe_ne_coe.mpr hne))
      (Classical.choose_spec (hvpart v)) hv
  let a : V → V := fun v ↦ ex (partOf v)
  refine ⟨a, fun i ↦ ?_, ?_⟩
  · dsimp [a]
    rw [hpartOf_eq (partOf i) (hex_mem (partOf i))]
  · unfold exemplarUtility
    rw [sum_parts P, ← sum_attach P.parts (fun C ↦ ∑ i ∈ C, s i (a i))]
    refine sum_congr rfl fun C _ ↦ ?_
    rw [hex_eq C]
    refine sum_congr rfl fun i hi ↦ ?_
    simp [a, hpartOf_eq C hi]

end FiniteExemplars

end Exemplars

/-! ### 4. `ε`-Neighborhood Graphs, Scale Monotonicity, and BIRCH Clustering Features -/

section NeighborhoodAndBIRCH

variable {V R : Type*}

/-- The `ε`-neighborhood simple graph of a distance function `d` via `SimpleGraph.fromRel`:
distinct points `u ≠ v` are adjacent when `d u v ≤ ε` (or `d v u ≤ ε`, which coincides with
`d u v ≤ ε` whenever `d` is symmetric). -/
@[expose]
def epsGraph [LE R] (d : V → V → R) (ε : R) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v ↦ d u v ≤ ε

/-- Adjacency characterization of `epsGraph d ε` for arbitrary (possibly asymmetric) `d`. -/
theorem epsGraph_adj_iff [LE R] (d : V → V → R) (ε : R) (u v : V) :
    (epsGraph d ε).Adj u v ↔ u ≠ v ∧ (d u v ≤ ε ∨ d v u ≤ ε) :=
  SimpleGraph.fromRel_adj _ _ _

theorem epsGraph_adj_of_symm [LE R] {d : V → V → R} (hd : ∀ u v, d u v = d v u) (ε : R)
    (u v : V) : (epsGraph d ε).Adj u v ↔ u ≠ v ∧ d u v ≤ ε := by
  simp only [epsGraph, SimpleGraph.fromRel_adj]
  rw [hd v u, or_self]

/-- Monotonicity of `ε`-neighborhood graphs with respect to the scale `ε`. -/
theorem epsGraph_mono [Preorder R] {d : V → V → R} {ε₁ ε₂ : R} (hε : ε₁ ≤ ε₂) :
    epsGraph d ε₁ ≤ epsGraph d ε₂ := by
  intro u v h
  simp only [epsGraph, SimpleGraph.fromRel_adj] at h ⊢
  exact ⟨h.1, h.2.imp (fun h1 ↦ h1.trans hε) (fun h2 ↦ h2.trans hε)⟩

/-- At `ε = 1`, the `ε`-neighborhood graph of `graphDist G` coincides with `G`. -/
@[simp]
theorem epsGraph_graphDist_one [DecidableEq V] [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    epsGraph (graphDist (R := R) G) (1 : R) = G := by
  ext u v
  rw [epsGraph_adj_of_symm (graphDist_symm G), graphDist_le_one_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun hadj ↦ ⟨hadj.ne, Or.inr hadj⟩⟩

section DensityUtility

/-- Number of edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCount (G : SimpleGraph V) (S : Finset V) : ℕ := by
  classical
  exact ((S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, G.Adj u v).card

/-- Over a decidable adjacency relation, `inducedEdgeCount` agrees with the computable
`powersetCard 2` filter cardinality. -/
theorem inducedEdgeCount_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    inducedEdgeCount G S =
      ((S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, G.Adj u v).card := by
  unfold inducedEdgeCount
  congr 1
  ext e
  simp only [mem_filter]

/-- Over a linearly ordered vertex type, `inducedEdgeCount G C` equals the cardinality of ordered
adjacent pairs `(u, v) ∈ C ×ˢ C` with `u < v`. -/
theorem inducedEdgeCount_eq_card_lt [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) :
    inducedEdgeCount G C = ((C ×ˢ C).filter fun q ↦ q.1 < q.2 ∧ G.Adj q.1 q.2).card := by
  rw [inducedEdgeCount_eq_card_filter]
  refine Finset.card_bij (fun e he ↦ ?_) ?_ ?_ ?_
  · have hne : e.Nonempty := card_pos.mp (by
      have := (mem_powersetCard.mp (mem_filter.mp he).1).2; omega)
    exact (e.min' hne, e.max' hne)
  · intro e he
    rcases mem_filter.mp he with ⟨he2, u, hue, v, hve, hadj⟩
    rcases mem_powersetCard.mp he2 with ⟨heC, hecard⟩
    have hne : e.Nonempty := ⟨u, hue⟩
    set a := e.min' hne
    set b := e.max' hne
    have hab_lt : a < b := by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact (min'_le e u hue).trans_lt (hlt.trans_le (le_max' e v hve))
      · exact (hadj.ne rfl).elim
      · exact (min'_le e v hve).trans_lt (hgt.trans_le (le_max' e u hue))
    have he_eq : e = {a, b} :=
      (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨min'_mem e hne, singleton_subset_iff.mpr (max'_mem e hne)⟩)
        (by rw [hecard, card_pair hab_lt.ne])).symm
    rw [he_eq] at hue hve
    simp only [mem_insert, mem_singleton] at hue hve
    have hadj_ab : G.Adj a b := by
      rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
      · exact (hadj.ne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hadj.ne rfl).elim
    exact mem_filter.mpr ⟨mem_product.mpr ⟨heC (min'_mem e hne), heC (max'_mem e hne)⟩,
      hab_lt, hadj_ab⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have hne₁ : e₁.Nonempty := card_pos.mp (by
      have := (mem_powersetCard.mp (mem_filter.mp he₁).1).2; omega)
    have hne₂ : e₂.Nonempty := card_pos.mp (by
      have := (mem_powersetCard.mp (mem_filter.mp he₂).1).2; omega)
    have hc₁ := (mem_powersetCard.mp (mem_filter.mp he₁).1).2
    have hc₂ := (mem_powersetCard.mp (mem_filter.mp he₂).1).2
    obtain ⟨u₁, hu₁, v₁, hv₁, hadj₁⟩ := (mem_filter.mp he₁).2
    have hlt₁ : e₁.min' hne₁ < e₁.max' hne₁ := by
      rcases lt_trichotomy u₁ v₁ with hlt | rfl | hgt
      · exact (min'_le e₁ u₁ hu₁).trans_lt (hlt.trans_le (le_max' e₁ v₁ hv₁))
      · exact (hadj₁.ne rfl).elim
      · exact (min'_le e₁ v₁ hv₁).trans_lt (hgt.trans_le (le_max' e₁ u₁ hu₁))
    have h1 : e₁ = {e₁.min' hne₁, e₁.max' hne₁} :=
      (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨min'_mem e₁ hne₁, singleton_subset_iff.mpr (max'_mem e₁ hne₁)⟩)
        (by rw [hc₁, card_pair hlt₁.ne])).symm
    have hmin_eq : e₁.min' hne₁ = e₂.min' hne₂ := (Prod.mk.inj hEq).1
    have hmax_eq : e₁.max' hne₁ = e₂.max' hne₂ := (Prod.mk.inj hEq).2
    have hlt₂ : e₂.min' hne₂ < e₂.max' hne₂ := hmin_eq ▸ hmax_eq ▸ hlt₁
    have h2 : e₂ = {e₂.min' hne₂, e₂.max' hne₂} :=
      (eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨min'_mem e₂ hne₂, singleton_subset_iff.mpr (max'_mem e₂ hne₂)⟩)
        (by rw [hc₂, card_pair hlt₂.ne])).symm
    rw [h1, h2, hmin_eq, hmax_eq]
  · rintro ⟨a, b⟩ hq
    rcases mem_filter.mp hq with ⟨habC, hab_lt, hadj⟩
    rcases mem_product.mp habC with ⟨haC, hbC⟩
    refine ⟨{a, b}, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨haC, singleton_subset_iff.mpr hbC⟩,
        card_pair hab_lt.ne⟩, a, mem_insert_self a {b},
        b, mem_insert_of_mem (mem_singleton_self b), hadj⟩, ?_⟩
    have hne : ({a, b} : Finset V).Nonempty := insert_nonempty a {b}
    have hmin : ({a, b} : Finset V).min' hne = a :=
      le_antisymm (min'_le _ a (mem_insert_self a {b}))
        (le_min' _ _ _ fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hzb
          · exact le_rfl
          · rw [mem_singleton.mp hzb]; exact hab_lt.le)
    have hmax : ({a, b} : Finset V).max' hne = b :=
      le_antisymm (max'_le _ _ _ fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hzb
          · exact hab_lt.le
          · rw [mem_singleton.mp hzb])
        (le_max' _ b (mem_insert_of_mem (mem_singleton_self b)))
    exact Prod.ext hmin hmax

theorem inducedEdgeCount_mono {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂)
    (S : Finset V) : inducedEdgeCount G₁ S ≤ inducedEdgeCount G₂ S := by
  classical
  unfold inducedEdgeCount
  apply card_le_card
  intro e he
  simp only [mem_filter] at he ⊢
  rcases he with ⟨he2, u, hue, v, hve, hadj⟩
  exact ⟨he2, u, hue, v, hve, hG hadj⟩

/-- Average-degree density `2 |E(S)| / |S|` of a finite vertex subset `S` in `G`. -/
@[expose]
noncomputable def avgDegreeDensity (G : SimpleGraph V) (S : Finset V) : ℚ :=
  (2 * inducedEdgeCount G S : ℚ) / S.card

/-- Explicit quotient expression for `avgDegreeDensity`. -/
theorem avgDegreeDensity_eq_div (G : SimpleGraph V) (S : Finset V) :
    avgDegreeDensity G S = (2 * inducedEdgeCount G S : ℚ) / S.card := rfl

/-- Density-connected cluster utility `U_dens` over partitions `P`: equals `(s : ℚ)` if some block
`C ∈ P.parts` has cardinality `s`, connected induced subgraph in `G`, and average-degree density at
least `δ`, and `- (Fintype.card V)^2` otherwise. -/
noncomputable def densityClusterUtility [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : ℕ) (δ : ℚ) (P : Finpartition (univ : Finset V)) : ℚ := by
  classical
  exact if ∃ C ∈ P.parts, C.card = s ∧ (G.induce (C : Set V)).Connected ∧ δ ≤ avgDegreeDensity G C
    then (s : ℚ)
    else -((Fintype.card V : ℚ) ^ 2)

/-- Positive-branch evaluation of `densityClusterUtility` when `P` contains a qualifying cluster. -/
theorem densityClusterUtility_of_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : ℕ) (δ : ℚ) (P : Finpartition (univ : Finset V))
    (h : ∃ C ∈ P.parts, C.card = s ∧ (G.induce (C : Set V)).Connected ∧ δ ≤ avgDegreeDensity G C) :
    densityClusterUtility G s δ P = (s : ℚ) := by
  unfold densityClusterUtility
  simp [h]

/-- Negative-branch evaluation of `densityClusterUtility` when no block of `P` qualifies. -/
theorem densityClusterUtility_of_not_exists [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (s : ℕ) (δ : ℚ) (P : Finpartition (univ : Finset V))
    (h : ¬∃ C ∈ P.parts, C.card = s ∧ (G.induce (C : Set V)).Connected ∧ δ ≤ avgDegreeDensity G C) :
    densityClusterUtility G s δ P = -((Fintype.card V : ℚ) ^ 2) := by
  unfold densityClusterUtility
  simp [h]

/-- Monotonicity of `densityClusterUtility` under graph inclusion `G₁ ≤ G₂`. -/
theorem densityClusterUtility_mono_graph [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (hG : G₁ ≤ G₂) (s : ℕ) (δ : ℚ) (P : Finpartition (univ : Finset V)) :
    densityClusterUtility G₁ s δ P ≤ densityClusterUtility G₂ s δ P := by
  classical
  unfold densityClusterUtility
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    rcases h1 with ⟨C, hCP, hCs, hconn1, hdens1⟩
    refine h2 ⟨C, hCP, hCs, ?_, ?_⟩
    · have hle_ind : G₁.induce (C : Set V) ≤ G₂.induce (C : Set V) := fun _ _ h ↦ hG h
      exact hconn1.mono hle_ind
    · refine hdens1.trans ?_
      unfold avgDegreeDensity
      gcongr
      exact_mod_cast inducedEdgeCount_mono hG C
  · have hnn : (0 : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := sq_nonneg _
    have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
    linarith
  · exact le_rfl

/-- Monotonicity of `densityClusterUtility` on `epsGraph` with respect to scale `ε₁ ≤ ε₂`. -/
theorem densityClusterUtility_mono_eps [Fintype V] [DecidableEq V] [Preorder R]
    (d : V → V → R) {ε₁ ε₂ : R} (hε : ε₁ ≤ ε₂) (s : ℕ) (δ : ℚ)
    (P : Finpartition (univ : Finset V)) :
    densityClusterUtility (epsGraph d ε₁) s δ P ≤
      densityClusterUtility (epsGraph d ε₂) s δ P :=
  densityClusterUtility_mono_graph (epsGraph_mono hε) s δ P

/-- For any finite scale set `E` containing `ε_max` with `∀ ε ∈ E, ε ≤ ε_max`, maximizing
`densityClusterUtility` over `ε ∈ E` equals evaluating `densityClusterUtility` at `ε_max`. -/
theorem sup_opticsScales_densityClusterUtility_eq [Fintype V] [DecidableEq V] [LinearOrder R]
    (d : V → V → R) {E : Finset R} {ε_max : R} (hmem : ε_max ∈ E) (hle : ∀ ε ∈ E, ε ≤ ε_max)
    (s : ℕ) (δ : ℚ) (P : Finpartition (univ : Finset V)) :
    E.sup' (show E.Nonempty from ⟨ε_max, hmem⟩)
      (fun ε ↦ densityClusterUtility (epsGraph d ε) s δ P) =
      densityClusterUtility (epsGraph d ε_max) s δ P := by
  have hE : E.Nonempty := ⟨ε_max, hmem⟩
  change E.sup' hE (fun ε ↦ densityClusterUtility (epsGraph d ε) s δ P) = _
  apply le_antisymm
  · rw [sup'_le_iff]
    intro ε hεE
    exact densityClusterUtility_mono_eps d (hle ε hεE) s δ P
  · exact le_sup' (fun ε ↦ densityClusterUtility (epsGraph d ε) s δ P) hmem

end DensityUtility

/-- A BIRCH clustering-feature (CF) triple `(N, LS, SS)` on a real inner-product space `E`,
recording point count `count`, linear sum `linearSum`, and squared-norm sum `squaredSum`. -/
@[ext]
structure ClusteringFeature (E : Type*) where
  /-- Number of points aggregated into the microcluster. -/
  count : ℕ
  /-- Sum of the point vectors in the microcluster. -/
  linearSum : E
  /-- Sum of squared Euclidean norms of the points in the microcluster. -/
  squaredSum : ℝ

section BIRCHHilbert

variable {M E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Aggregated point count `N(C) = ∑_{r ∈ C} N_r` of a macrocluster `C`. -/
@[expose]
def cfTotalCount (cf : M → ClusteringFeature E) (C : Finset M) : ℕ :=
  ∑ r ∈ C, (cf r).count

/-- Aggregated linear sum `LS(C) = ∑_{r ∈ C} LS_r` of a macrocluster `C`. -/
@[expose]
def cfTotalLinearSum (cf : M → ClusteringFeature E) (C : Finset M) : E :=
  ∑ r ∈ C, (cf r).linearSum

/-- Aggregated squared sum `SS(C) = ∑_{r ∈ C} SS_r` of a macrocluster `C`. -/
@[expose]
def cfTotalSquaredSum (cf : M → ClusteringFeature E) (C : Finset M) : ℝ :=
  ∑ r ∈ C, (cf r).squaredSum

/-- Optimal centroid `μ*(C) = (N(C))⁻¹ • LS(C)` of macrocluster `C`. -/
@[expose]
noncomputable def cfOptimalCentroid (cf : M → ClusteringFeature E) (C : Finset M) : E :=
  ((cfTotalCount cf C : ℝ))⁻¹ • cfTotalLinearSum cf C

/-- Exact CF identity for a microcluster representing points `pts`:
`∑ i ∈ pts, ‖x i - μ‖² = SS - 2 ⟪LS, μ⟫ + N ‖μ‖²`. -/
theorem sum_norm_sub_sq_eq_cf {ι : Type*} (pts : Finset ι) (x : ι → E) (μ : E) :
    ∑ i ∈ pts, ‖x i - μ‖ ^ 2 =
      (∑ i ∈ pts, ‖x i‖ ^ 2) - 2 * ⟪∑ i ∈ pts, x i, μ⟫_ℝ + (pts.card : ℝ) * ‖μ‖ ^ 2 := by
  have hterm : ∀ i ∈ pts, ‖x i - μ‖ ^ 2 = ‖x i‖ ^ 2 - 2 * ⟪x i, μ⟫_ℝ + ‖μ‖ ^ 2 :=
    fun i _ ↦ norm_sub_sq_real (x i) μ
  rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_inner, ← mul_sum, sum_const,
    nsmul_eq_mul]

section FiniteBIRCH

variable [Fintype M] [DecidableEq M]

/-- BIRCH weighted sum-of-squares objective evaluated via CF triples at centers `μ : P.parts → E`.
-/
@[expose]
def birchWeightedCost (cf : M → ClusteringFeature E) (P : Finpartition (univ : Finset M))
    (μ : P.parts → E) : ℝ :=
  ∑ C ∈ P.parts.attach,
    (cfTotalSquaredSum cf C.val - 2 * ⟪cfTotalLinearSum cf C.val, μ C⟫_ℝ +
      (cfTotalCount cf C.val : ℝ) * ‖μ C‖ ^ 2)

/-- Optimal-center BIRCH partition cost `∑_{C ∈ Π} (SS(C) - ‖LS(C)‖² / N(C))`. -/
@[expose]
noncomputable def birchPartitionCost (cf : M → ClusteringFeature E)
    (P : Finpartition (univ : Finset M)) : ℝ :=
  ∑ C ∈ P.parts.attach,
    (cfTotalSquaredSum cf C.val - ‖cfTotalLinearSum cf C.val‖ ^ 2 / (cfTotalCount cf C.val : ℝ))

/-- Huygens/centroid decomposition for BIRCH clustering features: when every microcluster has
positive point count `0 < (cf r).count`, for any centers `μ : P.parts → E`,
`birchWeightedCost cf P μ = birchPartitionCost cf P + ∑ C, N(C) ‖μ C - μ*(C)‖²`. -/
theorem birchWeightedCost_eq_partitionCost_add (cf : M → ClusteringFeature E)
    (hpos : ∀ r : M, 0 < (cf r).count) (P : Finpartition (univ : Finset M))
    (μ : P.parts → E) :
    birchWeightedCost cf P μ =
      birchPartitionCost cf P +
        ∑ C ∈ P.parts.attach,
          (cfTotalCount cf C.val : ℝ) * ‖μ C - cfOptimalCentroid cf C.val‖ ^ 2 := by
  unfold birchWeightedCost birchPartitionCost cfOptimalCentroid
  rw [← sum_add_distrib]
  refine sum_congr rfl fun C _ ↦ ?_
  have hCne := P.nonempty_of_mem_parts C.property
  have hNpos_nat : 0 < cfTotalCount cf C.val :=
    sum_pos (fun r _ ↦ hpos r) hCne
  have hNpos : (0 : ℝ) < cfTotalCount cf C.val := Nat.cast_pos.mpr hNpos_nat
  have hNne : (cfTotalCount cf C.val : ℝ) ≠ 0 := hNpos.ne'
  set N : ℝ := (cfTotalCount cf C.val : ℝ)
  set LS : E := cfTotalLinearSum cf C.val
  have hnorm : ‖μ C - N⁻¹ • LS‖ ^ 2 =
      ‖μ C‖ ^ 2 - 2 * (N⁻¹ * ⟪LS, μ C⟫_ℝ) + N⁻¹ ^ 2 * ‖LS‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm (μ C) LS, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hNpos), mul_pow]
  rw [hnorm]
  field_simp [hNne]
  ring

/-- Lower bound: `birchPartitionCost cf P ≤ birchWeightedCost cf P μ` for all centers `μ`. -/
theorem birchPartitionCost_le_birchWeightedCost (cf : M → ClusteringFeature E)
    (hpos : ∀ r : M, 0 < (cf r).count) (P : Finpartition (univ : Finset M))
    (μ : P.parts → E) :
    birchPartitionCost cf P ≤ birchWeightedCost cf P μ := by
  rw [birchWeightedCost_eq_partitionCost_add cf hpos P μ]
  refine le_add_of_nonneg_right (sum_nonneg fun C _ ↦ ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Attainment at optimal centroids: `birchWeightedCost` evaluated at `cfOptimalCentroid` equals
`birchPartitionCost`. -/
theorem birchWeightedCost_optimalCentroids (cf : M → ClusteringFeature E)
    (hpos : ∀ r : M, 0 < (cf r).count) (P : Finpartition (univ : Finset M)) :
    birchWeightedCost cf P (fun C ↦ cfOptimalCentroid cf C.val) = birchPartitionCost cf P := by
  rw [birchWeightedCost_eq_partitionCost_add cf hpos P]
  simp

/-- Singleton microclusters `(1, x_r, ‖x_r‖²)` reduce BIRCH partition cost to the standard
Euclidean `k`-means within-cluster sum-of-squares objective. -/
theorem birchPartitionCost_singleton_eq_kmeans (x : M → E)
    (P : Finpartition (univ : Finset M)) :
    birchPartitionCost (fun r ↦ ⟨1, x r, ‖x r‖ ^ 2⟩) P =
      ∑ C ∈ P.parts.attach, ∑ r ∈ C.val, ‖x r - ((C.val.card : ℝ)⁻¹ • ∑ j ∈ C.val, x j)‖ ^ 2 := by
  have hpos : ∀ r : M, 0 < (⟨1, x r, ‖x r‖ ^ 2⟩ : ClusteringFeature E).count :=
    fun _ ↦ Nat.one_pos
  rw [← birchWeightedCost_optimalCentroids _ hpos P]
  unfold birchWeightedCost cfOptimalCentroid cfTotalCount cfTotalLinearSum cfTotalSquaredSum
  refine sum_congr rfl fun C _ ↦ ?_
  simp only [sum_const, smul_eq_mul, mul_one]
  exact (sum_norm_sub_sq_eq_cf C.val x ((C.val.card : ℝ)⁻¹ • ∑ j ∈ C.val, x j)).symm

end FiniteBIRCH

end BIRCHHilbert

/-! ### 5. Sanity and Non-Vacuity Examples -/

private theorem triangle_k3_not_two_colorable_conflict :
    ¬ ∃ P ∈ kPartitions (Fin 3) 2,
      0 ≤ conflictUtility P (graphDist (R := ℚ) (⊤ : SimpleGraph (Fin 3))) := by
  rw [← colorable_iff_exists_kPartition_conflictUtility_nonneg (R := ℚ) (⊤ : SimpleGraph (Fin 3))
    (by decide)]
  intro hcol
  have hlt := SimpleGraph.Colorable.chromaticNumber_le hcol
  rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin] at hlt
  norm_num at hlt

end NeighborhoodAndBIRCH

end PaperLib.Statistics.Clustering
