module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Forest

import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Caterpillars, Complete Caterpillars, Double Stars, and End-Stem Peeling

Reusable Layer-3 theory of leaves, non-leaf (internal) vertices, support vertices, caterpillar
spines, complete caterpillars, double stars, Frucht--Harary corona bridges, and end-stem peeling
decompositions on canonical Mathlib `SimpleGraph` carriers, reusing `SimpleGraph.IsCaterpillar` /
`SimpleGraph.IsCaterpillarForest` (`PaperLib.Combinatorics.GrundyDomination.Forest`) and
`SimpleGraph.corona` (`PaperLib.Combinatorics.FailedZeroForcing.Products`).

## Main declarations

- **Leaves & support vertices**: `IsLeaf`, `leafSet`, `leafFinset`, `IsNonLeaf`, `leafNeighbors`,
  `IsSupportVertex`, degree/cardinality laws, `Iso` invariance, disjoint leaf-partition sums,
  `Connected.isIndepSet_leafSet`, and nontrivial witnesses.
- **Spine characterization**: `Preconnected.induce_compl_leafSet`,
  `IsTree.isTree_induce_compl_leafSet`,
  `isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet`.
- **Complete caterpillars**: `IsCompleteCaterpillar`, positive witnesses (`pathGraph 2`,
  `pathGraph 4`, `starGraph`, `(pathGraph m).corona ⊥`), negative witnesses (`pathGraph 1`,
  `pathGraph 5`, `subdividedClaw`).
- **Double stars**: `doubleStar`, `instDecidableRelDoubleStarAdj`, `doubleStarCommIso`, degree and
  leaf counts, `isTree_doubleStar`, `isCaterpillar_doubleStar`, `isCompleteCaterpillar_doubleStar`.
- **Corona bridges**: `coronaBotIsoCoronaComplTop`, `coronaBotUnitIsoCoronaTopFinOne`,
  `pathGraphOneCoronaBotIsoStarGraph`, `pathGraphOneCoronaBotFinOneIso`,
  `pathGraphTwoCoronaBotFinOneIso`, `pathGraphTwoCoronaBotIsoDoubleStar`, `IsAcyclic.corona_bot`,
  `IsTree.corona_bot`, `isTree_pathGraph_corona_bot`, `isLeaf_pathGraph_corona_bot_iff`,
  `isLeaf_pathGraph_corona_bot_iff_of_card`, `ncard_leafNeighbors_pathGraph_corona_bot_inl`,
  `ncard_leafSet_pathGraph_corona_bot`, `isCompleteCaterpillar_pathGraph_corona_bot`.
- **End-stem peeling**: `IsEndStemPair`, star/double-star base-case characterizations,
  `IsTree.exists_isEndStemPair`, and peeling preservation on
  `G.induce (insert v (G.leafNeighbors v))ᶜ` when `3 ≤ {w | G.IsNonLeaf w}.ncard`.

## References

* A. Cabrera Martinez, A. Estrada-Moreno, J. A. Rodriguez-Velazquez, *From Italian domination in
  lexicographic product graphs to w-domination in graphs*, arXiv:2011.05371 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Leaves, Non-Leaves, Leaf Neighbors, and Support Vertices -/

section LeavesAndSupport

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` is a **leaf** (pendant vertex) of `G` if it has a unique neighbor in `G`. -/
def IsLeaf (G : SimpleGraph V) (v : V) : Prop := ∃! w, G.Adj v w

lemma isLeaf_def (G : SimpleGraph V) (v : V) : G.IsLeaf v = (∃! w, G.Adj v w) := rfl

@[simp, grind =] lemma isLeaf_iff {v : V} : G.IsLeaf v ↔ ∃! w, G.Adj v w := Iff.rfl

/-- Any two neighbors of a leaf are equal. -/
lemma IsLeaf.eq_of_adj {v u w : V} (hv : G.IsLeaf v) (hu : G.Adj v u) (hw : G.Adj v w) : u = w :=
  let ⟨_, _, huniq⟩ := hv; (huniq u hu).trans (huniq w hw).symm

/-- The open neighborhood of a leaf is subsingleton. -/
lemma IsLeaf.subsingleton_neighborSet {v : V} (hv : G.IsLeaf v) :
    (G.neighborSet v).Subsingleton := fun _ hu _ hw ↦ hv.eq_of_adj hu hw

/-- Every leaf has at least one neighbor. -/
lemma IsLeaf.nonempty_neighborSet {v : V} (hv : G.IsLeaf v) : (G.neighborSet v).Nonempty :=
  let ⟨w, hw, _⟩ := hv; ⟨w, hw⟩

/-- A vertex is a leaf iff its open neighborhood is a singleton. -/
lemma isLeaf_iff_exists_neighborSet_eq_singleton {v : V} :
    G.IsLeaf v ↔ ∃ w, G.neighborSet v = {w} :=
  ⟨fun ⟨w, hw, hu⟩ ↦ ⟨w, Set.ext fun u ↦ ⟨fun h ↦ hu u h, fun h ↦ h ▸ hw⟩⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, show w ∈ G.neighborSet v by rw [hw]; rfl,
      fun u hu ↦ by have hu' : u ∈ G.neighborSet v := hu; rw [hw] at hu'; exact hu'⟩⟩

/-- A vertex is a leaf iff `(G.neighborSet v).ncard = 1` (infinite sets have `ncard = 0`). -/
theorem isLeaf_iff_ncard_neighborSet_eq_one {v : V} : G.IsLeaf v ↔ (G.neighborSet v).ncard = 1 := by
  rw [isLeaf_iff_exists_neighborSet_eq_singleton, Set.ncard_eq_one]

/-- On a locally finite vertex, `G.IsLeaf v` holds iff `G.degree v = 1`. -/
theorem isLeaf_iff_degree_eq_one {v : V} [Fintype (G.neighborSet v)] :
    G.IsLeaf v ↔ G.degree v = 1 := degree_eq_one_iff_existsUnique_adj.symm

/-- Graph isomorphisms preserve leaves. -/
theorem Iso.isLeaf_iff (e : G ≃g H) (v : V) : G.IsLeaf v ↔ H.IsLeaf (e v) := by
  refine ⟨fun ⟨w, hw, huniq⟩ ↦ ⟨e w, e.map_adj_iff.mpr hw, fun u hu ↦ ?_⟩,
    fun ⟨w, hw, huniq⟩ ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), fun u hu ↦ ?_⟩⟩
  · have : e.symm u = w := huniq (e.symm u) (e.map_adj_iff.mp (by simpa using hu)); simp [← this]
  · have : e u = w := huniq (e u) (e.map_adj_iff.mpr hu); simp [← this]

private lemma isBridge_of_adj_isLeaf {u v : V} (huv : G.Adj u v) (hv : G.IsLeaf v) :
    G.IsBridge s(u, v) :=
  isBridge_iff.mpr <| not_reachable_of_neighborSet_right_eq_empty (G.ne_of_adj huv) <| by
    ext w
    simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hvw; have : w = u := hv.eq_of_adj hvw huv.symm; subst this; exact Sym2.eq_swap

/-- The set of all leaf (degree-one) vertices of `G`. -/
def leafSet (G : SimpleGraph V) : Set V := {v | G.IsLeaf v}

lemma leafSet_def (G : SimpleGraph V) : G.leafSet = {v | G.IsLeaf v} := rfl

@[simp, grind =] lemma mem_leafSet_iff {v : V} : v ∈ G.leafSet ↔ G.IsLeaf v := Iff.rfl

/-- Graph isomorphisms map `leafSet` onto `leafSet`. -/
theorem Iso.image_leafSet (e : G ≃g H) : e '' G.leafSet = H.leafSet := Set.ext fun w ↦
  ⟨by rintro ⟨v, hv, rfl⟩; exact (e.isLeaf_iff v).mp hv, fun hw ↦
    ⟨e.symm w, (e.isLeaf_iff (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩⟩

/-- On a finite vertex type, the `Finset` of all leaves of `G` (requiring no `[DecidableRel]`). -/
noncomputable def leafFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact G.leafSet.toFinset

@[simp] lemma coe_leafFinset [Fintype V] (G : SimpleGraph V) :
    (G.leafFinset : Set V) = G.leafSet := by classical simp [leafFinset]

@[simp, grind =] lemma mem_leafFinset [Fintype V] {v : V} : v ∈ G.leafFinset ↔ G.IsLeaf v := by
  classical simp [leafFinset]

/-- The cardinality of `G.leafFinset` equals `G.leafSet.ncard`. -/
theorem card_leafFinset_eq_ncard_leafSet [Fintype V] (G : SimpleGraph V) :
    G.leafFinset.card = G.leafSet.ncard := by
  classical simp [leafFinset, Set.ncard_eq_toFinset_card']

/-- A vertex `v` is a **non-leaf** (internal) vertex if it has at least two distinct neighbors. -/
def IsNonLeaf (G : SimpleGraph V) (v : V) : Prop := (G.neighborSet v).Nontrivial

lemma isNonLeaf_def (G : SimpleGraph V) (v : V) :
    G.IsNonLeaf v = (G.neighborSet v).Nontrivial := rfl

@[simp, grind =] lemma isNonLeaf_iff {v : V} : G.IsNonLeaf v ↔ (G.neighborSet v).Nontrivial :=
  Iff.rfl

/-- A non-leaf vertex is never a leaf. -/
lemma IsNonLeaf.not_isLeaf {v : V} (hv : G.IsNonLeaf v) : ¬ G.IsLeaf v :=
  fun hl ↦ hv.not_subsingleton hl.subsingleton_neighborSet

/-- In a connected graph on a nontrivial vertex type, `IsNonLeaf v ↔ ¬ IsLeaf v`. -/
theorem isNonLeaf_iff_not_isLeaf [Nontrivial V] (hG : G.Connected) {v : V} :
    G.IsNonLeaf v ↔ ¬ G.IsLeaf v := by
  refine ⟨IsNonLeaf.not_isLeaf, fun hnl ↦ ?_⟩
  obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hG.preconnected v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    by_contra hnt; rw [isNonLeaf_iff, Set.not_nontrivial_iff] at hnt
    exact hnl ⟨w, hvw, fun x hx ↦ hnt hx hvw⟩

/-- On a locally finite vertex, `G.IsNonLeaf v` holds iff `2 ≤ G.degree v`. -/
theorem isNonLeaf_iff_two_le_degree {v : V} [Fintype (G.neighborSet v)] :
    G.IsNonLeaf v ↔ 2 ≤ G.degree v := by
  rw [isNonLeaf_iff, ← Set.nontrivial_coe_sort, ← Fintype.one_lt_card_iff_nontrivial,
    card_neighborSet_eq_degree]; omega

/-- Any finite graph admitting a non-leaf vertex has at least `3` vertices. -/
theorem three_le_card_of_isNonLeaf [Finite V] {v : V} (hv : G.IsNonLeaf v) : 3 ≤ Nat.card V := by
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  have hsub : ({v, a, b} : Set V).ncard ≤ (Set.univ : Set V).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _)
  rw [Set.ncard_univ, Set.ncard_insert_of_notMem (by simp [G.ne_of_adj ha, G.ne_of_adj hb]),
    Set.ncard_pair hab] at hsub
  exact hsub

/-- Graph isomorphisms preserve non-leaf vertices. -/
theorem Iso.isNonLeaf_iff (e : G ≃g H) (v : V) : G.IsNonLeaf v ↔ H.IsNonLeaf (e v) :=
  ⟨fun ⟨a, ha, b, hb, hab⟩ ↦
      ⟨e a, e.map_adj_iff.mpr ha, e b, e.map_adj_iff.mpr hb, e.injective.ne hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦
      ⟨e.symm a, by simpa using e.symm.map_adj_iff.mpr ha,
        e.symm b, by simpa using e.symm.map_adj_iff.mpr hb, e.symm.injective.ne hab⟩⟩

/-- In a connected finite graph with at least `3` vertices, no two leaves are adjacent. -/
theorem Connected.not_adj_of_isLeaf_of_isLeaf [Finite V] (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) {u v : V} (hu : G.IsLeaf u) (hv : G.IsLeaf v) : ¬ G.Adj u v := by
  intro huv
  have hall : ∀ w : V, w ∈ ({u, v} : Set V) := fun w ↦ by
    obtain ⟨p⟩ := hG.preconnected u w
    suffices ∀ {x y : V} (q : G.Walk x y), x ∈ ({u, v} : Set V) → y ∈ ({u, v} : Set V) from
      this p (Or.inl rfl)
    intro x y q
    induction q with
    | nil => exact id
    | @cons _ _ _ hab _ ih =>
      exact fun ha ↦ ih <| ha.elim (fun h ↦ Or.inr (hu.eq_of_adj (h ▸ hab) huv))
        fun h ↦ Or.inl (hv.eq_of_adj (h ▸ hab) huv.symm)
  have hle : (Set.univ : Set V).ncard ≤ ({u, v} : Set V).ncard :=
    Set.ncard_le_ncard fun w _ ↦ hall w
  rw [Set.ncard_univ] at hle
  have h2 : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
  omega

/-- In a connected finite graph with at least `3` vertices, the set of leaves is independent. -/
theorem Connected.isIndepSet_leafSet [Finite V] (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.IsIndepSet G.leafSet :=
  fun _ hu _ hv _ hadj ↦ hG.not_adj_of_isLeaf_of_isLeaf hcard hu hv hadj

/-- In a connected finite graph with `3 ≤ Nat.card V`, every neighbor of a leaf is a non-leaf. -/
theorem Connected.isNonLeaf_of_adj_isLeaf [Finite V] (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) {v w : V} (hvw : G.Adj v w) (hw : G.IsLeaf w) : G.IsNonLeaf v := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isNonLeaf_iff_not_isLeaf hG]
  exact fun hv ↦ hG.not_adj_of_isLeaf_of_isLeaf hcard hv hw hvw

/-- In a connected finite graph with at least `3` vertices, at least one vertex is a non-leaf. -/
theorem Connected.exists_isNonLeaf [Finite V] (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ v : V, G.IsNonLeaf v := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ huw _ =>
    exact (Classical.em (G.IsLeaf w)).elim (fun hw ↦ ⟨u, hG.isNonLeaf_of_adj_isLeaf hcard huw hw⟩)
      fun hw ↦ ⟨w, (isNonLeaf_iff_not_isLeaf hG).mpr hw⟩

/-- The set of leaf neighbors of `v` in `G`. -/
def leafNeighbors (G : SimpleGraph V) (v : V) : Set V := {w | G.Adj v w ∧ G.IsLeaf w}

lemma leafNeighbors_def (G : SimpleGraph V) (v : V) :
    G.leafNeighbors v = {w | G.Adj v w ∧ G.IsLeaf w} := rfl

@[simp, grind =] lemma mem_leafNeighbors_iff {v w : V} :
    w ∈ G.leafNeighbors v ↔ G.Adj v w ∧ G.IsLeaf w := Iff.rfl

/-- Graph isomorphisms map `leafNeighbors v` onto `leafNeighbors (e v)`. -/
theorem Iso.image_leafNeighbors (e : G ≃g H) (v : V) :
    e '' G.leafNeighbors v = H.leafNeighbors (e v) := Set.ext fun w ↦
  ⟨by rintro ⟨u, ⟨hvu, hu⟩, rfl⟩; exact ⟨e.map_adj_iff.mpr hvu, (e.isLeaf_iff u).mp hu⟩,
    fun ⟨hvw, hw⟩ ↦ ⟨e.symm w, ⟨by simpa using e.symm.map_adj_iff.mpr hvw,
      (e.isLeaf_iff (e.symm w)).mpr (by simpa using hw)⟩, e.apply_symm_apply w⟩⟩

/-- Distinct vertices have disjoint sets of leaf neighbors (a leaf has a unique neighbor). -/
theorem disjoint_leafNeighbors_of_ne {u v : V} (huv : u ≠ v) :
    Disjoint (G.leafNeighbors u) (G.leafNeighbors v) :=
  Set.disjoint_left.mpr fun _ ⟨huw, hw⟩ ⟨hvw, _⟩ ↦ huv (hw.eq_of_adj huw.symm hvw.symm)

/-- The family `G.leafNeighbors` is pairwise disjoint over all vertices. -/
theorem pairwiseDisjoint_leafNeighbors (G : SimpleGraph V) :
    Set.PairwiseDisjoint (Set.univ : Set V) G.leafNeighbors :=
  fun _ _ _ _ huv ↦ disjoint_leafNeighbors_of_ne huv

/-- Every leaf belongs to `G.leafNeighbors u` for its unique neighbor `u`. -/
theorem leafSet_eq_iUnion_leafNeighbors (G : SimpleGraph V) :
    G.leafSet = ⋃ u : V, G.leafNeighbors u := by
  ext w; simp only [mem_leafSet_iff, Set.mem_iUnion, mem_leafNeighbors_iff]
  exact ⟨fun hw ↦ let ⟨u, hu, _⟩ := hw; ⟨u, hu.symm, hw⟩, fun ⟨_, _, hw⟩ ↦ hw⟩

/-- For connected finite `G` with `3 ≤ Nat.card V`, `leafSet` partitions over non-leaves. -/
theorem leafSet_eq_biUnion_leafNeighbors [Finite V] (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    G.leafSet = ⋃ u ∈ {u : V | G.IsNonLeaf u}, G.leafNeighbors u := by
  ext w; simp only [mem_leafSet_iff, Set.mem_iUnion, Set.mem_ofPred_eq, mem_leafNeighbors_iff]
  refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hw⟩ ↦ hw⟩
  obtain ⟨u, hwu, huniq⟩ := hw
  exact ⟨u, hG.isNonLeaf_of_adj_isLeaf hcard hwu.symm ⟨u, hwu, huniq⟩, hwu.symm, ⟨u, hwu, huniq⟩⟩

/-- On a finite graph, `G.leafSet.ncard` sums `(G.leafNeighbors u).ncard` over all vertices. -/
theorem ncard_leafSet_eq_sum_leafNeighbors [Fintype V] (G : SimpleGraph V) :
    G.leafSet.ncard = ∑ u : V, (G.leafNeighbors u).ncard := by
  classical
  have hcoe : (Finset.univ.biUnion fun u : V ↦ (G.leafNeighbors u).toFinset) = G.leafFinset := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, Set.mem_toFinset, mem_leafNeighbors_iff,
      true_and, mem_leafFinset]
    exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ let ⟨u, hu, _⟩ := hw; ⟨u, hu.symm, hw⟩⟩
  rw [← card_leafFinset_eq_ncard_leafSet, ← hcoe, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ ↦ (Set.ncard_eq_toFinset_card' _).symm
  · exact fun _ _ _ _ huv ↦ Set.disjoint_toFinset.mpr (disjoint_leafNeighbors_of_ne huv)

/-- For connected finite `G` with `3 ≤ Nat.card V`, `leafSet.ncard` sums over non-leaves. -/
theorem ncard_leafSet_eq_sum_leafNeighbors_nonLeaf [Finite V] (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) : G.leafSet.ncard =
      ∑ u ∈ (Set.toFinite {u : V | G.IsNonLeaf u}).toFinset, (G.leafNeighbors u).ncard := by
  have : Fintype V := Fintype.ofFinite V
  rw [ncard_leafSet_eq_sum_leafNeighbors]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_).symm
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
  have hempty : G.leafNeighbors u = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w ⟨huw, hw⟩ ↦
    hu (hG.isNonLeaf_of_adj_isLeaf hcard huw hw)
  simp [hempty]

/-- A vertex `v` is a **support vertex** (stem) of `G` if it is adjacent to at least one leaf. -/
def IsSupportVertex (G : SimpleGraph V) (v : V) : Prop := (G.leafNeighbors v).Nonempty

lemma isSupportVertex_def (G : SimpleGraph V) (v : V) :
    G.IsSupportVertex v = (G.leafNeighbors v).Nonempty := rfl

@[simp, grind =] lemma isSupportVertex_iff {v : V} :
    G.IsSupportVertex v ↔ ∃ w, G.Adj v w ∧ G.IsLeaf w := Iff.rfl

/-- Graph isomorphisms preserve support vertices. -/
theorem Iso.isSupportVertex_iff (e : G ≃g H) (v : V) :
    G.IsSupportVertex v ↔ H.IsSupportVertex (e v) := by
  rw [isSupportVertex_def, isSupportVertex_def, ← e.image_leafNeighbors v, Set.image_nonempty]

/-- In a connected finite graph with at least `3` vertices, every support vertex is a non-leaf. -/
theorem IsSupportVertex.isNonLeaf_of_three_le_card [Finite V] (hG : G.Connected)
    (hcard : 3 ≤ Nat.card V) {v : V} (hv : G.IsSupportVertex v) : G.IsNonLeaf v :=
  let ⟨_, hvw, hw⟩ := hv; hG.isNonLeaf_of_adj_isLeaf hcard hvw hw

/-- Positive witness for `IsLeaf` on `Fin 3`. -/
theorem exists_isLeaf_nontrivial : ∃ v : Fin 3, (pathGraph 3).IsLeaf v :=
  ⟨0, ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩

/-- Negative witness for `IsLeaf` on `Fin 3`. -/
theorem exists_not_isLeaf_nontrivial : ∃ v : Fin 3, ¬ (pathGraph 3).IsLeaf v :=
  ⟨1, fun h ↦ absurd (h.eq_of_adj (by decide : (pathGraph 3).Adj 1 0)
    (by decide : (pathGraph 3).Adj 1 2)) (by decide)⟩

/-- Positive witness for `IsNonLeaf` on `Fin 3`. -/
theorem exists_isNonLeaf_nontrivial : ∃ v : Fin 3, (pathGraph 3).IsNonLeaf v :=
  ⟨1, 0, by decide, 2, by decide, by decide⟩

/-- Negative witness for `IsNonLeaf` on `Fin 3`. -/
theorem exists_not_isNonLeaf_nontrivial : ∃ v : Fin 3, ¬ (pathGraph 3).IsNonLeaf v :=
  ⟨0, fun h ↦ h.not_isLeaf ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩

/-- Positive witness for `IsSupportVertex` on `Fin 3`. -/
theorem exists_isSupportVertex_nontrivial : ∃ v : Fin 3, (pathGraph 3).IsSupportVertex v :=
  ⟨1, 0, by decide, ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩⟩

/-- Negative witness for `IsSupportVertex` on `Fin 3`. -/
theorem exists_not_isSupportVertex_nontrivial : ∃ v : Fin 3, ¬ (pathGraph 3).IsSupportVertex v :=
  ⟨0, fun ⟨w, h0w, hlw⟩ ↦ by
    fin_cases w
    · exact absurd h0w (by decide)
    · exact absurd (hlw.eq_of_adj (by decide : (pathGraph 3).Adj 1 0)
        (by decide : (pathGraph 3).Adj 1 2)) (by decide)
    · exact absurd h0w (by decide)⟩

end LeavesAndSupport

/-! ### 2. Spine Characterization of Caterpillars -/

section Spine

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting all leaves from a preconnected graph leaves a preconnected induced subgraph. -/
theorem Preconnected.induce_compl_leafSet (hG : G.Preconnected) :
    (G.induce G.leafSetᶜ).Preconnected :=
  hG.induce_of_degree_eq_one fun _ hv ↦ (Set.notMem_compl_iff.mp hv).subsingleton_neighborSet

/-- Deleting all leaves from a finite tree with at least `3` vertices leaves a tree (its spine). -/
theorem IsTree.isTree_induce_compl_leafSet [Finite V] (hG : G.IsTree) (hcard : 3 ≤ Nat.card V) :
    (G.induce G.leafSetᶜ).IsTree := by
  obtain ⟨v, hv⟩ := hG.connected.exists_isNonLeaf hcard
  have : Nonempty (G.leafSetᶜ : Set V) := ⟨⟨v, hv.not_isLeaf⟩⟩
  exact ⟨⟨hG.connected.preconnected.induce_compl_leafSet⟩, hG.isAcyclic.induce _⟩

/-- **Spine characterization of finite caterpillars**: a finite simple graph `G` is a caterpillar
if and only if it is a tree whose non-leaf induced subgraph `G.induce G.leafSetᶜ` is isomorphic
to `pathGraph G.leafSetᶜ.ncard` (handling `K_1` via `pathGraph 1` and `K_2` via `pathGraph 0`). -/
theorem isCaterpillar_iff_isTree_and_nonempty_iso_pathGraph_compl_leafSet [Finite V]
    (G : SimpleGraph V) : G.IsCaterpillar ↔
      G.IsTree ∧ Nonempty (G.induce G.leafSetᶜ ≃g pathGraph G.leafSetᶜ.ncard) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun hcat ↦ ⟨hcat.isTree, ?_⟩, fun ⟨htree, ⟨f⟩⟩ ↦ ?_⟩
  · by_cases h3 : 3 ≤ Nat.card V
    · have htree' := hcat.isTree.isTree_induce_compl_leafSet h3
      have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have hdeg : ∀ v : (G.leafSetᶜ : Set V), (G.induce G.leafSetᶜ).degree v ≤ 2 := fun v ↦ by
        by_contra hgt; push Not at hgt
        obtain ⟨u₁, u₂, u₃, hu₁, hu₂, hu₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp
          (by simpa [card_neighborFinset_eq_degree] using hgt :
            2 < ((G.induce G.leafSetᶜ).neighborFinset v).card)
        rw [mem_neighborFinset] at hu₁ hu₂ hu₃
        have h := ((isCaterpillarForest_iff G).mp hcat.isCaterpillarForest).2 v.val u₁.val u₂.val
            u₃.val
          hu₁ hu₂ hu₃ ((isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr u₁.property)
          ((isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr u₂.property)
          ((isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr u₃.property)
        exact h.elim (h12 ∘ Subtype.ext) fun h' ↦ h'.elim (h13 ∘ Subtype.ext) (h23 ∘ Subtype.ext)
      obtain ⟨e⟩ := htree'.nonempty_iso_pathGraph_of_degree_le_two hdeg
      exact ⟨(by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] :
        Fintype.card (G.leafSetᶜ : Set V) = G.leafSetᶜ.ncard) ▸ e⟩
    · have hpos : 0 < Nat.card V :=
        Nat.card_pos_iff.mpr ⟨hcat.isTree.connected.nonempty, inferInstance⟩
      rcases (by omega : Nat.card V = 1 ∨ Nat.card V = 2) with h1 | h2
      · have hss : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp (by omega)
        have hempty : G.leafSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v ⟨w, hw, _⟩ ↦
          G.ne_of_adj hw (Subsingleton.elim v w)
        rw [show G.leafSetᶜ.ncard = 1 by rw [hempty, Set.compl_empty, Set.ncard_univ, h1]]
        exact ⟨⟨{ toFun := fun _ ↦ 0, right_inv := fun _ ↦ Subsingleton.elim _ _,
                  invFun := fun _ ↦ ⟨hcat.isTree.connected.nonempty.some, by simp [hempty]⟩,
                  left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) },
          fun {a b} ↦ by rw [(Subtype.ext (Subsingleton.elim a.val b.val) : a = b)]; simp⟩⟩
      · have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        have hc : G.leafSetᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          have := three_le_card_of_isNonLeaf ((isNonLeaf_iff_not_isLeaf hcat.isTree.connected).mpr
            hv); omega
        rw [show G.leafSetᶜ.ncard = 0 by rw [hc, Set.ncard_empty]]
        have : IsEmpty (G.leafSetᶜ : Set V) := Set.isEmpty_coe_sort.mpr hc
        exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun {a} ↦ IsEmpty.elim' inferInstance a⟩⟩
  · rw [isCaterpillar_iff, isCaterpillarForest_iff]
    refine ⟨htree, htree.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    by_contra hne; push Not at hne; obtain ⟨h12, h13, h23⟩ := hne
    let v' : (G.leafSetᶜ : Set V) := ⟨v, IsNonLeaf.not_isLeaf ⟨u₁, h1, u₂, h2, h12⟩⟩
    let p₁ : (G.leafSetᶜ : Set V) := ⟨u₁, IsNonLeaf.not_isLeaf hn1⟩
    let p₂ : (G.leafSetᶜ : Set V) := ⟨u₂, IsNonLeaf.not_isLeaf hn2⟩
    let p₃ : (G.leafSetᶜ : Set V) := ⟨u₃, IsNonLeaf.not_isLeaf hn3⟩
    have := (f.adj_iff_of_pathGraph v' p₁).mp h1; have := (f.adj_iff_of_pathGraph v' p₂).mp h2
    have := (f.adj_iff_of_pathGraph v' p₃).mp h3
    have ne_f : ∀ {a b : (G.leafSetᶜ : Set V)}, a.val ≠ b.val → (f a : ℕ) ≠ (f b : ℕ) :=
      fun hab heq ↦ hab (congrArg Subtype.val (f.injective (Fin.ext heq)))
    have := ne_f (a := p₁) (b := p₂) h12; have := ne_f (a := p₁) (b := p₃) h13
    have := ne_f (a := p₂) (b := p₃) h23; omega

end Spine

/-! ### 3. Complete Caterpillars -/

section CompleteCaterpillar

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a **complete caterpillar** if it is a caterpillar with at least one
support vertex in which every non-leaf vertex is a support vertex. -/
def IsCompleteCaterpillar (G : SimpleGraph V) : Prop :=
  G.IsCaterpillar ∧ (∃ v, G.IsSupportVertex v) ∧ ∀ v, G.IsNonLeaf v → G.IsSupportVertex v

lemma isCompleteCaterpillar_def (G : SimpleGraph V) : G.IsCompleteCaterpillar =
    (G.IsCaterpillar ∧ (∃ v, G.IsSupportVertex v) ∧ ∀ v, G.IsNonLeaf v → G.IsSupportVertex v) := rfl

@[simp, grind =] lemma isCompleteCaterpillar_iff : G.IsCompleteCaterpillar ↔
    G.IsCaterpillar ∧ (∃ v, G.IsSupportVertex v) ∧ ∀ v, G.IsNonLeaf v → G.IsSupportVertex v :=
  Iff.rfl

lemma IsCompleteCaterpillar.isCaterpillar (h : G.IsCompleteCaterpillar) : G.IsCaterpillar := h.1

lemma IsCompleteCaterpillar.exists_isSupportVertex (h : G.IsCompleteCaterpillar) :
    ∃ v, G.IsSupportVertex v := h.2.1

lemma IsCompleteCaterpillar.isSupportVertex_of_isNonLeaf (h : G.IsCompleteCaterpillar) {v : V}
    (hv : G.IsNonLeaf v) : G.IsSupportVertex v := h.2.2 v hv

/-- Graph isomorphisms preserve the complete caterpillar property. -/
theorem Iso.isCompleteCaterpillar_iff (e : G ≃g H) :
    G.IsCompleteCaterpillar ↔ H.IsCompleteCaterpillar := by
  refine and_congr e.isCaterpillar_iff (and_congr ?_ ?_)
  · exact ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (e.isSupportVertex_iff v).mp hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨e.symm w, (e.isSupportVertex_iff (e.symm w)).mpr (by simpa using hw)⟩⟩
  · refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
    · simpa using (e.isSupportVertex_iff (e.symm w)).mp
        (h (e.symm w) ((e.isNonLeaf_iff (e.symm w)).mpr (by simpa using hw)))
    · exact (e.isSupportVertex_iff v).mpr (h (e v) ((e.isNonLeaf_iff v).mp hv))

/-- In a finite complete caterpillar with at least `3` vertices, leaves form an independent set. -/
theorem IsCompleteCaterpillar.isIndepSet_leafSet [Finite V] (hG : G.IsCompleteCaterpillar)
    (hcard : 3 ≤ Nat.card V) : G.IsIndepSet G.leafSet :=
  hG.isCaterpillar.isTree.connected.isIndepSet_leafSet hcard

/-- Every star graph on a nontrivial vertex type is a complete caterpillar. -/
theorem isCompleteCaterpillar_starGraph [Nontrivial V] (r : V) :
    (starGraph r).IsCompleteCaterpillar := by
  have hleaf : ∀ w : V, w ≠ r → (starGraph r).IsLeaf w := fun w hw ↦
    ⟨r, starGraph_center_adj' hw.symm, fun u hu ↦ (starGraph_adj.mp hu).2.resolve_left hw⟩
  obtain ⟨w, hw⟩ := exists_ne r
  refine ⟨isCaterpillar_starGraph r, ⟨r, w, starGraph_center_adj hw.symm, hleaf w hw⟩,
    fun v hv ↦ ?_⟩
  by_cases hvr : v = r
  · subst hvr; exact ⟨w, starGraph_center_adj hw.symm, hleaf w hw⟩
  · exact absurd (hleaf v hvr) hv.not_isLeaf

/-- The path graph `P_2` (`K_2`) is a complete caterpillar. -/
theorem isCompleteCaterpillar_pathGraph_two : (pathGraph 2).IsCompleteCaterpillar := by
  have hleaf1 : (pathGraph 2).IsLeaf 1 :=
    ⟨0, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  refine ⟨isCaterpillar_pathGraph (by decide), ⟨0, 1, by decide, hleaf1⟩,
    fun v ⟨a, ha, b, hb, hab⟩ ↦ ?_⟩
  exfalso; fin_cases v <;> fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]

/-- The path graph `P_4` is a complete caterpillar. -/
theorem isCompleteCaterpillar_pathGraph_four : (pathGraph 4).IsCompleteCaterpillar := by
  have hl0 : (pathGraph 4).IsLeaf 0 :=
    ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  have hl3 : (pathGraph 4).IsLeaf 3 :=
    ⟨2, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  refine ⟨isCaterpillar_pathGraph (by decide), ⟨1, 0, by decide, hl0⟩, fun v hv ↦ ?_⟩
  fin_cases v
  · exact absurd hl0 hv.not_isLeaf
  · exact ⟨0, by decide, hl0⟩
  · exact ⟨3, by decide, hl3⟩
  · exact absurd hl3 hv.not_isLeaf

/-- The single-vertex graph `P_1` (`K_1`) is not a complete caterpillar. -/
theorem not_isCompleteCaterpillar_pathGraph_one : ¬ (pathGraph 1).IsCompleteCaterpillar :=
  fun ⟨_, ⟨v, w, hvw, _⟩, _⟩ ↦ (pathGraph 1).ne_of_adj hvw (Subsingleton.elim v w)

/-- The path graph `P_5` is not a complete caterpillar (`2` has no leaf neighbor). -/
theorem not_isCompleteCaterpillar_pathGraph_five : ¬ (pathGraph 5).IsCompleteCaterpillar := by
  intro h
  obtain ⟨w, h2w, hlw⟩ := h.isSupportVertex_of_isNonLeaf
    (⟨1, by decide, 3, by decide, by decide⟩ : (pathGraph 5).IsNonLeaf 2)
  fin_cases w
  · exact absurd h2w (by decide)
  · exact absurd (hlw.eq_of_adj (by decide : (pathGraph 5).Adj 1 0)
      (by decide : (pathGraph 5).Adj 1 2)) (by decide)
  · exact absurd h2w (by decide)
  · exact absurd (hlw.eq_of_adj (by decide : (pathGraph 5).Adj 3 2)
      (by decide : (pathGraph 5).Adj 3 4)) (by decide)
  · exact absurd h2w (by decide)

/-- The subdivided claw is not a complete caterpillar. -/
theorem not_isCompleteCaterpillar_subdividedClaw : ¬ subdividedClaw.IsCompleteCaterpillar :=
  fun h ↦ not_isCaterpillar_subdividedClaw h.isCaterpillar

end CompleteCaterpillar

/-! ### 4. Double Stars -/

section DoubleStar

/-- The **double star** `doubleStar m n` on `Option (Fin m) ⊕ Option (Fin n)`: adjacent centers
`Sum.inl none` and `Sum.inr none`, with `m` pendant leaves `Sum.inl (some i)` attached to
`Sum.inl none` and `n` pendant leaves `Sum.inr (some j)` attached to `Sum.inr none`. -/
def doubleStar (m n : ℕ) : SimpleGraph (Option (Fin m) ⊕ Option (Fin n)) where
  Adj
    | .inl a, .inl b => (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none)
    | .inr a, .inr b => (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none)
    | .inl a, .inr b | .inr a, .inl b => a = none ∧ b = none
  symm.symm
    | .inl _, .inl _ | .inr _, .inr _ =>
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩
    | .inl _, .inr _ | .inr _, .inl _ => fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  loopless.irrefl
    | .inl _ | .inr _ => fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ h2 h1) fun ⟨h1, h2⟩ ↦ h1 h2

lemma doubleStar_def (m n : ℕ) :
    (doubleStar m n).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none)
      | .inr a, .inr b => (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none)
      | .inl a, .inr b | .inr a, .inl b => a = none ∧ b = none := rfl

@[simp, grind =] lemma doubleStar_adj_inl_inl {m n : ℕ} {a b : Option (Fin m)} :
    (doubleStar m n).Adj (.inl a) (.inl b) ↔ (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none) :=
  Iff.rfl

@[simp, grind =] lemma doubleStar_adj_inr_inr {m n : ℕ} {a b : Option (Fin n)} :
    (doubleStar m n).Adj (.inr a) (.inr b) ↔ (a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none) :=
  Iff.rfl

@[simp, grind =] lemma doubleStar_adj_inl_inr {m n : ℕ} {a : Option (Fin m)} {b : Option (Fin n)} :
    (doubleStar m n).Adj (.inl a) (.inr b) ↔ a = none ∧ b = none := Iff.rfl

@[simp, grind =] lemma doubleStar_adj_inr_inl {m n : ℕ} {a : Option (Fin n)} {b : Option (Fin m)} :
    (doubleStar m n).Adj (.inr a) (.inl b) ↔ a = none ∧ b = none := Iff.rfl

/-- Adjacency in `doubleStar m n` is decidable. -/
instance instDecidableRelDoubleStarAdj (m n : ℕ) : DecidableRel (doubleStar m n).Adj
  | .inl a, .inl b => inferInstanceAs <| Decidable ((a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none))
  | .inr a, .inr b => inferInstanceAs <| Decidable ((a = none ∧ b ≠ none) ∨ (a ≠ none ∧ b = none))
  | .inl a, .inr b => inferInstanceAs <| Decidable (a = none ∧ b = none)
  | .inr a, .inl b => inferInstanceAs <| Decidable (a = none ∧ b = none)

/-- Symmetry isomorphism swapping the two halves of `doubleStar m n`. -/
def doubleStarCommIso (m n : ℕ) : doubleStar m n ≃g doubleStar n m where
  toEquiv := Equiv.sumComm (Option (Fin m)) (Option (Fin n))
  map_rel_iff' {x y} := by rcases x with a | a <;> rcases y with b | b <;> simp [and_comm]

@[simp] lemma doubleStarCommIso_apply_inl (m n : ℕ) (a : Option (Fin m)) :
    doubleStarCommIso m n (.inl a) = .inr a := rfl

@[simp] lemma doubleStarCommIso_apply_inr (m n : ℕ) (b : Option (Fin n)) :
    doubleStarCommIso m n (.inr b) = .inl b := rfl

@[simp] lemma doubleStarCommIso_symm (m n : ℕ) :
    (doubleStarCommIso m n).symm = doubleStarCommIso n m := by ext (a | b) <;> rfl

/-- Every left pendant vertex `.inl (some i)` in `doubleStar m n` is a leaf. -/
theorem isLeaf_doubleStar_inl_some (m n : ℕ) (i : Fin m) :
    (doubleStar m n).IsLeaf (.inl (some i)) :=
  ⟨.inl none, by simp, fun w hw ↦ by rcases w with a | b <;> simp_all⟩

/-- Every right pendant vertex `.inr (some j)` in `doubleStar m n` is a leaf. -/
theorem isLeaf_doubleStar_inr_some (m n : ℕ) (j : Fin n) :
    (doubleStar m n).IsLeaf (.inr (some j)) :=
  ((doubleStarCommIso m n).isLeaf_iff (.inr (some j))).mpr (isLeaf_doubleStar_inl_some n m j)

/-- The left pendant vertex `.inl (some i)` has degree `1` in `doubleStar m n`. -/
theorem degree_doubleStar_inl_some (m n : ℕ) (i : Fin m) :
    (doubleStar m n).degree (.inl (some i)) = 1 :=
  isLeaf_iff_degree_eq_one.mp (isLeaf_doubleStar_inl_some m n i)

/-- The right pendant vertex `.inr (some j)` has degree `1` in `doubleStar m n`. -/
theorem degree_doubleStar_inr_some (m n : ℕ) (j : Fin n) :
    (doubleStar m n).degree (.inr (some j)) = 1 :=
  isLeaf_iff_degree_eq_one.mp (isLeaf_doubleStar_inr_some m n j)

/-- The left center `.inl none` has degree `m + 1` in `doubleStar m n`. -/
theorem degree_doubleStar_inl_none (m n : ℕ) : (doubleStar m n).degree (.inl none) = m + 1 := by
  have hset : (doubleStar m n).neighborSet (.inl none) =
      insert (.inr none) ((fun i : Fin m ↦ Sum.inl (some i)) '' Set.univ) := by
    ext (a | b) <;> [cases a; cases b] <;> simp [mem_neighborSet]
  rw [← ncard_neighborSet, hset, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ (fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The right center `.inr none` has degree `n + 1` in `doubleStar m n`. -/
theorem degree_doubleStar_inr_none (m n : ℕ) : (doubleStar m n).degree (.inr none) = n + 1 := by
  simpa using ((doubleStarCommIso m n).degree_eq (.inr none)).symm.trans
    (degree_doubleStar_inl_none n m)

/-- For `1 ≤ m` and `1 ≤ n`, the leaves of `doubleStar m n` are the non-center vertices. -/
theorem leafSet_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubleStar m n).leafSet = ({.inl none, .inr none} : Set _)ᶜ := by
  ext ((_ | i) | (_ | j))
  · simp only [mem_leafSet_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, not_true_eq_false, iff_false]
    rw [isLeaf_iff_degree_eq_one, degree_doubleStar_inl_none]; omega
  · exact iff_of_true (isLeaf_doubleStar_inl_some m n i) (by simp)
  · simp only [mem_leafSet_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      or_true, not_true_eq_false, iff_false]
    rw [isLeaf_iff_degree_eq_one, degree_doubleStar_inr_none]; omega
  · exact iff_of_true (isLeaf_doubleStar_inr_some m n j) (by simp)

/-- For `1 ≤ m` and `1 ≤ n`, `doubleStar m n` has `m + n` leaves. -/
theorem ncard_leafSet_doubleStar {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (doubleStar m n).leafSet.ncard = m + n := by
  rw [leafSet_doubleStar hm hn, Set.ncard_compl,
    Set.ncard_pair (by simp : (Sum.inl none : Option (Fin m) ⊕ Option (Fin n)) ≠ .inr none),
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Every double star `doubleStar m n` is a tree. -/
theorem isTree_doubleStar (m n : ℕ) : (doubleStar m n).IsTree := by
  have hconn : (doubleStar m n).Connected := by
    have hr : ∀ x : Option (Fin m) ⊕ Option (Fin n), (doubleStar m n).Reachable x (.inl none)
      | .inl none => .refl _ | .inl (some _) | .inr none => Adj.reachable (by simp)
      | .inr (some j) =>
        (Adj.reachable (by simp : (doubleStar m n).Adj (.inr (some j)) (.inr none))).trans
          (Adj.reachable (by simp))
    exact ⟨fun x y ↦ (hr x).trans (hr y).symm⟩
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
  have hbridge_mid : (doubleStar m n).IsBridge s(.inl none, .inr none) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    have hside : ∀ {x y : Option (Fin m) ⊕ Option (Fin n)},
        ((doubleStar m n).deleteEdges {s(.inl none, .inr none)}).Walk x y →
        x.isLeft = y.isLeft := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b _ hstep _ ih =>
        obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
        rcases a with a | a <;> rcases b with b | b
        · exact ih
        · obtain ⟨rfl, rfl⟩ : a = none ∧ b = none := hadj; exact absurd rfl hne
        · obtain ⟨rfl, rfl⟩ : a = none ∧ b = none := hadj; exact absurd Sym2.eq_swap hne
        · exact ih
    exact absurd (hside p) (by simp)
  rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;> first
    | (simp at huv; done)
    | exact hbridge_mid | (rw [Sym2.eq_swap]; exact hbridge_mid)
    | exact isBridge_of_adj_isLeaf huv (isLeaf_doubleStar_inl_some m n _)
    | (rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm (isLeaf_doubleStar_inl_some m n _))
    | exact isBridge_of_adj_isLeaf huv (isLeaf_doubleStar_inr_some m n _)
    | (rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf huv.symm (isLeaf_doubleStar_inr_some m n _))

/-- Every double star `doubleStar m n` is a caterpillar. -/
theorem isCaterpillar_doubleStar (m n : ℕ) : (doubleStar m n).IsCaterpillar := by
  have htree := isTree_doubleStar m n
  rw [isCaterpillar_iff, isCaterpillarForest_iff]
  refine ⟨htree, htree.isAcyclic, fun _ u₁ u₂ u₃ _ _ _ hn1 hn2 hn3 ↦ ?_⟩
  have hctr : ∀ {x : Option (Fin m) ⊕ Option (Fin n)},
      ((doubleStar m n).neighborSet x).Nontrivial → x = .inl none ∨ x = .inr none
    | .inl none, _ => Or.inl rfl | .inr none, _ => Or.inr rfl
    | .inl (some i), hx => absurd (isLeaf_doubleStar_inl_some m n i) (IsNonLeaf.not_isLeaf hx)
    | .inr (some j), hx => absurd (isLeaf_doubleStar_inr_some m n j) (IsNonLeaf.not_isLeaf hx)
  rcases hctr hn1 with rfl | rfl <;> rcases hctr hn2 with rfl | rfl <;>
    rcases hctr hn3 with rfl | rfl <;> simp

/-- Every double star `doubleStar m n` (for all `m, n : ℕ`) is a complete caterpillar. -/
theorem isCompleteCaterpillar_doubleStar (m n : ℕ) : (doubleStar m n).IsCompleteCaterpillar := by
  have hsup_l : ∀ (hm : 1 ≤ m), (doubleStar m n).IsSupportVertex (.inl none) := fun hm ↦
    ⟨.inl (some ⟨0, hm⟩), by simp, isLeaf_doubleStar_inl_some m n ⟨0, hm⟩⟩
  have hsup_r : ∀ (hn : 1 ≤ n), (doubleStar m n).IsSupportVertex (.inr none) := fun hn ↦
    ⟨.inr (some ⟨0, hn⟩), by simp, isLeaf_doubleStar_inr_some m n ⟨0, hn⟩⟩
  refine ⟨isCaterpillar_doubleStar m n, ?_, fun v hv ↦ ?_⟩
  · by_cases hm : 1 ≤ m
    · exact ⟨.inl none, hsup_l hm⟩
    · obtain rfl : m = 0 := by omega
      exact ⟨.inr none, .inl none, by simp, ⟨.inr none, by simp, fun w hw ↦ by
        rcases w with (_ | i) | (_ | j) <;> [simp at hw; exact i.elim0; rfl; simp at hw]⟩⟩
  · rcases v with (_ | i) | (_ | j)
    · rw [isNonLeaf_iff_two_le_degree, degree_doubleStar_inl_none] at hv; exact hsup_l (by omega)
    · exact absurd (isLeaf_doubleStar_inl_some m n i) hv.not_isLeaf
    · rw [isNonLeaf_iff_two_le_degree, degree_doubleStar_inr_none] at hv; exact hsup_r (by omega)
    · exact absurd (isLeaf_doubleStar_inr_some m n j) hv.not_isLeaf

end DoubleStar

/-! ### 5. Corona Bridges -/

section CoronaBridges

variable {V W : Type*}

/-- The corona `G.corona ⊥` is isomorphic to `G.corona ⊤ᶜ` (since `⊤ᶜ = ⊥`). -/
def coronaBotIsoCoronaComplTop (G : SimpleGraph V) (W : Type*) :
    G.corona (⊥ : SimpleGraph W) ≃g G.corona (⊤ : SimpleGraph W)ᶜ where
  toEquiv := Equiv.refl _
  map_rel_iff' {x y} := by rcases x with u | ⟨u, w⟩ <;> rcases y with v | ⟨v, z⟩ <;> simp

@[simp] lemma coronaBotIsoCoronaComplTop_apply (G : SimpleGraph V) (W : Type*) (x : V ⊕ (V × W)) :
    coronaBotIsoCoronaComplTop G W x = x := rfl

@[simp] lemma coronaBotIsoCoronaComplTop_symm_apply (G : SimpleGraph V) (W : Type*)
    (x : V ⊕ (V × W)) : (coronaBotIsoCoronaComplTop G W).symm x = x := rfl

/-- The unit-leaf corona `G.corona (⊥ : SimpleGraph Unit)` is isomorphic to
`G.corona (⊤ : SimpleGraph (Fin 1))`. -/
def coronaBotUnitIsoCoronaTopFinOne (G : SimpleGraph V) :
    G.corona (⊥ : SimpleGraph Unit) ≃g G.corona (⊤ : SimpleGraph (Fin 1)) :=
  Iso.coronaCongr Iso.refl
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl,
      right_inv := fun i ↦ Subsingleton.elim 0 i,
      map_rel_iff' := fun {a b} ↦ by rw [Subsingleton.elim a b]; simp }

@[simp] lemma coronaBotUnitIsoCoronaTopFinOne_apply_inl (G : SimpleGraph V) (u : V) :
    coronaBotUnitIsoCoronaTopFinOne G (.inl u) = .inl u := rfl

@[simp] lemma coronaBotUnitIsoCoronaTopFinOne_apply_inr (G : SimpleGraph V) (u : V) (w : Unit) :
    coronaBotUnitIsoCoronaTopFinOne G (.inr (u, w)) = .inr (u, 0) := rfl

/-- `(pathGraph 1).corona (⊥ : SimpleGraph (Fin n))` is isomorphic to `starGraph none`. -/
def pathGraphOneCoronaBotIsoStarGraph (n : ℕ) :
    (pathGraph 1).corona (⊥ : SimpleGraph (Fin n)) ≃g starGraph (none : Option (Fin n)) where
  toFun | .inl _ => none | .inr (_, i) => some i
  invFun | none => .inl 0 | some i => .inr (0, i)
  left_inv | .inl u => by rw [Subsingleton.elim u 0] | .inr (u, _) => by rw [Subsingleton.elim u 0]
  right_inv | none | some _ => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      simp [Subsingleton.elim u 0, Subsingleton.elim v 0]

@[simp] lemma pathGraphOneCoronaBotIsoStarGraph_apply_inl (n : ℕ) (u : Fin 1) :
    pathGraphOneCoronaBotIsoStarGraph n (.inl u) = none := rfl

@[simp] lemma pathGraphOneCoronaBotIsoStarGraph_apply_inr (n : ℕ) (u : Fin 1) (i : Fin n) :
    pathGraphOneCoronaBotIsoStarGraph n (.inr (u, i)) = some i := rfl

/-- `(pathGraph 1).corona (⊥ : SimpleGraph (Fin 1))` is isomorphic to `pathGraph 2`. -/
def pathGraphOneCoronaBotFinOneIso :
    (pathGraph 1).corona (⊥ : SimpleGraph (Fin 1)) ≃g pathGraph 2 where
  toFun | .inl _ => 0 | .inr _ => 1
  invFun | 0 => .inl 0 | 1 => .inr (0, 0)
  left_inv
    | .inl u => by rw [Subsingleton.elim u 0]
    | .inr (u, i) => by rw [Subsingleton.elim u 0, Subsingleton.elim i 0]
  right_inv | 0 | 1 => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]

@[simp] lemma pathGraphOneCoronaBotFinOneIso_apply_inl (u : Fin 1) :
    pathGraphOneCoronaBotFinOneIso (.inl u) = 0 := rfl

@[simp] lemma pathGraphOneCoronaBotFinOneIso_apply_inr (p : Fin 1 × Fin 1) :
    pathGraphOneCoronaBotFinOneIso (.inr p) = 1 := rfl

/-- `(pathGraph 2).corona (⊥ : SimpleGraph (Fin 1))` is isomorphic to `pathGraph 4`. -/
def pathGraphTwoCoronaBotFinOneIso :
    (pathGraph 2).corona (⊥ : SimpleGraph (Fin 1)) ≃g pathGraph 4 where
  toFun | .inl 0 => 1 | .inl 1 => 2 | .inr (0, _) => 0 | .inr (1, _) => 3
  invFun | 0 => .inr (0, 0) | 1 => .inl 0 | 2 => .inl 1 | 3 => .inr (1, 0)
  left_inv
    | .inl 0 | .inl 1 => rfl
    | .inr (0, i) | .inr (1, i) => by rw [Subsingleton.elim i 0]
  right_inv | 0 | 1 | 2 | 3 => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]

/-- `(pathGraph 2).corona (⊥ : SimpleGraph (Fin n))` is isomorphic to `doubleStar n n`. -/
def pathGraphTwoCoronaBotIsoDoubleStar (n : ℕ) :
    (pathGraph 2).corona (⊥ : SimpleGraph (Fin n)) ≃g doubleStar n n where
  toFun
    | .inl 0 => .inl none | .inl 1 => .inr none
    | .inr (0, i) => .inl (some i) | .inr (1, j) => .inr (some j)
  invFun
    | .inl none => .inl 0 | .inr none => .inl 1
    | .inl (some i) => .inr (0, i) | .inr (some j) => .inr (1, j)
  left_inv | .inl 0 | .inl 1 | .inr (0, _) | .inr (1, _) => rfl
  right_inv | .inl none | .inr none | .inl (some _) | .inr (some _) => rfl
  map_rel_iff' {x y} := by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩ <;>
      fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]

/-- Every fiber vertex `Sum.inr p` is a leaf in `G.corona (⊥ : SimpleGraph W)`. -/
theorem isLeaf_corona_bot_inr (G : SimpleGraph V) (p : V × W) :
    (G.corona (⊥ : SimpleGraph W)).IsLeaf (.inr p) :=
  ⟨.inl p.1, rfl, fun y hy ↦ by rcases y with v | ⟨v, z⟩ <;> simp_all⟩

/-- The corona `G.corona (⊥ : SimpleGraph W)` of any acyclic graph `G` is acyclic. -/
theorem IsAcyclic.corona_bot {G : SimpleGraph V} (hG : G.IsAcyclic) (W : Type*) :
    (G.corona (⊥ : SimpleGraph W)).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (u | ⟨u, w⟩) (v | ⟨v, z⟩) hxy
  · have hbr : G.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hG hxy
    refine isBridge_iff.mpr fun ⟨p⟩ ↦ (isBridge_iff.mp hbr) ?_
    have hproj : ∀ {a b : V ⊕ (V × W)},
        ((G.corona (⊥ : SimpleGraph W)).deleteEdges {s(Sum.inl u, Sum.inl v)}).Walk a b →
        (G.deleteEdges {s(u, v)}).Reachable (Sum.elim id Prod.fst a) (Sum.elim id Prod.fst b) :=
      fun q ↦ by
        induction q with
        | nil => exact .refl _
        | @cons p₁ p₂ _ hstep _ ih =>
          obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hstep
          rcases p₁ with a₁ | ⟨a₁, w₁⟩ <;> rcases p₂ with a₂ | ⟨a₂, w₂⟩
          · have hne' : s(a₁, a₂) ∉ ({s(u, v)} : Set (Sym2 V)) := fun heq ↦ hne <| by
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            exact (Adj.reachable (deleteEdges_adj.mpr ⟨corona_adj_inl_inl.mp hadj, hne'⟩)).trans ih
          · obtain rfl : a₁ = a₂ := hadj; exact ih
          · obtain rfl : a₁ = a₂ := hadj; exact ih
          · exact False.elim hadj.2
    exact hproj p
  · exact isBridge_of_adj_isLeaf hxy (isLeaf_corona_bot_inr G (v, z))
  · rw [Sym2.eq_swap]; exact isBridge_of_adj_isLeaf hxy.symm (isLeaf_corona_bot_inr G (u, w))
  · exact False.elim hxy.2

/-- The corona `G.corona (⊥ : SimpleGraph W)` of any tree `G` is a tree. -/
theorem IsTree.corona_bot {G : SimpleGraph V} (hG : G.IsTree) (W : Type*) :
    (G.corona (⊥ : SimpleGraph W)).IsTree :=
  ⟨hG.connected.corona (⊥ : SimpleGraph W), hG.isAcyclic.corona_bot W⟩

/-- For `m ≠ 0`, `(pathGraph m).corona (⊥ : SimpleGraph W)` is a tree. -/
theorem isTree_pathGraph_corona_bot {m : ℕ} (hm : m ≠ 0) (W : Type*) :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).IsTree :=
  (isTree_pathGraph.mpr hm).corona_bot W

/-- Base vertices of `(pathGraph m).corona ⊥` are non-leaves when `2 ≤ m ∨ Nontrivial W`. -/
theorem isNonLeaf_pathGraph_corona_bot_inl [Nonempty W] {m : ℕ} (hm : 2 ≤ m ∨ Nontrivial W)
    (i : Fin m) : ((pathGraph m).corona (⊥ : SimpleGraph W)).IsNonLeaf (.inl i) := by
  rcases hm with hm2 | ⟨w₁, w₂, hw⟩
  · obtain ⟨w⟩ := ‹Nonempty W›
    have ⟨j, hij⟩ : ∃ j : Fin m, (pathGraph m).Adj i j :=
      if hi : i.val = 0 then ⟨⟨1, by omega⟩, by simp [pathGraph_adj, hi]⟩
      else ⟨⟨i.val - 1, by omega⟩, by simp [pathGraph_adj]; omega⟩
    exact ⟨.inl j, hij, .inr (i, w), rfl, Sum.inl_ne_inr⟩
  · exact ⟨.inr (i, w₁), rfl, .inr (i, w₂), rfl, fun h ↦ hw (Prod.mk.inj (Sum.inr.inj h)).2⟩

/-- Leaves of `(pathGraph m).corona ⊥` are the fiber vertices when `2 ≤ m ∨ Nontrivial W`. -/
theorem isLeaf_pathGraph_corona_bot_iff [Nonempty W] {m : ℕ} (hm : 2 ≤ m ∨ Nontrivial W)
    (x : Fin m ⊕ (Fin m × W)) :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).IsLeaf x ↔ ∃ p, x = Sum.inr p := by
  rcases x with i | p
  · exact iff_of_false (isNonLeaf_pathGraph_corona_bot_inl hm i).not_isLeaf (by simp)
  · exact iff_of_true (isLeaf_corona_bot_inr _ p) ⟨p, rfl⟩

/-- Cardinality-guarded `isLeaf_pathGraph_corona_bot_iff` for `2 ≤ m ∨ 2 ≤ Nat.card W`. -/
theorem isLeaf_pathGraph_corona_bot_iff_of_card [Nonempty W] {m : ℕ}
    (hm : 2 ≤ m ∨ 2 ≤ Nat.card W) (x : Fin m ⊕ (Fin m × W)) :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).IsLeaf x ↔ ∃ p, x = Sum.inr p :=
  isLeaf_pathGraph_corona_bot_iff (hm.imp id fun h2 ↦
    have : Finite W := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card W)).2
    Finite.one_lt_card_iff_nontrivial.mp (by omega)) x

/-- The leaf neighbors of `Sum.inl i` in `(pathGraph m).corona ⊥` are its fiber vertices. -/
theorem leafNeighbors_pathGraph_corona_bot_inl [Nonempty W] {m : ℕ} (i : Fin m) :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).leafNeighbors (.inl i) =
      Set.range (fun w : W ↦ Sum.inr (i, w)) := by
  ext (j | ⟨j, w⟩)
  · simp only [mem_leafNeighbors_iff, corona_adj_inl_inl, Set.mem_range, reduceCtorEq,
      exists_false, iff_false, not_and]
    intro hij; have hm2 : 2 ≤ m := by rw [pathGraph_adj] at hij; omega
    exact (isNonLeaf_pathGraph_corona_bot_inl (W := W) (Or.inl hm2) j).not_isLeaf
  · refine ⟨fun ⟨h, _⟩ ↦ ⟨w, by obtain rfl : i = j := h; rfl⟩, fun ⟨w', hw'⟩ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hw')
    exact ⟨rfl, isLeaf_corona_bot_inr _ _⟩

/-- Every base vertex `Sum.inl i` of `(pathGraph m).corona ⊥` has `Nat.card W` leaf neighbors. -/
theorem ncard_leafNeighbors_pathGraph_corona_bot_inl [Nonempty W] {m : ℕ} (i : Fin m) :
    (((pathGraph m).corona (⊥ : SimpleGraph W)).leafNeighbors (.inl i)).ncard = Nat.card W := by
  rw [leafNeighbors_pathGraph_corona_bot_inl, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2), Set.ncard_univ]

/-- `(pathGraph m).corona ⊥` has `m * Nat.card W` leaves when `2 ≤ m ∨ 2 ≤ Nat.card W`. -/
theorem ncard_leafSet_pathGraph_corona_bot [Nonempty W] {m : ℕ}
    (hm : 2 ≤ m ∨ 2 ≤ Nat.card W) :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).leafSet.ncard = m * Nat.card W := by
  have hset : ((pathGraph m).corona (⊥ : SimpleGraph W)).leafSet = Set.range Sum.inr := by
    ext x; rw [mem_leafSet_iff, isLeaf_pathGraph_corona_bot_iff_of_card hm]; simp [eq_comm]
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `1 ≤ m` and `[Nonempty W]`, `(pathGraph m).corona ⊥` is a complete caterpillar. -/
theorem isCompleteCaterpillar_pathGraph_corona_bot {m : ℕ} (hm : 1 ≤ m) [Nonempty W] :
    ((pathGraph m).corona (⊥ : SimpleGraph W)).IsCompleteCaterpillar := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have htree := isTree_pathGraph_corona_bot (by omega : m ≠ 0) W
  have hcat : ((pathGraph m).corona (⊥ : SimpleGraph W)).IsCaterpillar := by
    rw [isCaterpillar_iff, isCaterpillarForest_iff]
    refine ⟨htree, htree.isAcyclic, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
    have hinr : ∀ {p}, ¬ ((pathGraph m).corona (⊥ : SimpleGraph W)).IsNonLeaf (.inr p) :=
      fun h ↦ h.not_isLeaf (isLeaf_corona_bot_inr _ _)
    rcases u₁ with i₁ | p₁; swap; · exact absurd hn1 hinr
    rcases u₂ with i₂ | p₂; swap; · exact absurd hn2 hinr
    rcases u₃ with i₃ | p₃; swap; · exact absurd hn3 hinr
    rcases v with i | p
    · rw [corona_adj_inl_inl, pathGraph_adj] at h1 h2 h3
      by_cases h12 : i₁ = i₂; · exact Or.inl (congrArg Sum.inl h12)
      by_cases h13 : i₁ = i₃; · exact Or.inr (Or.inl (congrArg Sum.inl h13))
      exact Or.inr (Or.inr (congrArg Sum.inl (Fin.ext (by omega))))
    · exact Or.inl (congrArg Sum.inl ((h1 : p.1 = i₁).symm.trans (h2 : p.1 = i₂)))
  refine ⟨hcat, ⟨.inl ⟨0, hm⟩, .inr (⟨0, hm⟩, w₀), rfl, isLeaf_corona_bot_inr _ _⟩, fun v hv ↦ ?_⟩
  rcases v with i | p
  · exact ⟨.inr (i, w₀), rfl, isLeaf_corona_bot_inr _ _⟩
  · exact absurd (isLeaf_corona_bot_inr _ p) hv.not_isLeaf

end CoronaBridges

/-! ### 6. End-Stem Peeling and Base-Case Characterizations -/

section EndStemPeeling

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An **end-stem pair** `(v, u)` in `G` consists of adjacent non-leaf vertices `v` and `u` such
that `u` is the unique non-leaf neighbor of `v`. -/
def IsEndStemPair (G : SimpleGraph V) (v u : V) : Prop :=
  G.Adj v u ∧ G.IsNonLeaf v ∧ G.IsNonLeaf u ∧ ∀ w, G.Adj v w → G.IsNonLeaf w → w = u

lemma isEndStemPair_def (G : SimpleGraph V) (v u : V) : G.IsEndStemPair v u =
    (G.Adj v u ∧ G.IsNonLeaf v ∧ G.IsNonLeaf u ∧ ∀ w, G.Adj v w → G.IsNonLeaf w → w = u) := rfl

@[simp, grind =] lemma isEndStemPair_iff {v u : V} : G.IsEndStemPair v u ↔
    G.Adj v u ∧ G.IsNonLeaf v ∧ G.IsNonLeaf u ∧ ∀ w, G.Adj v w → G.IsNonLeaf w → w = u := Iff.rfl

/-- Graph isomorphisms preserve end-stem pairs. -/
theorem Iso.isEndStemPair_iff (e : G ≃g H) (v u : V) :
    G.IsEndStemPair v u ↔ H.IsEndStemPair (e v) (e u) := by
  refine and_congr e.map_adj_iff.symm (and_congr (e.isNonLeaf_iff v)
    (and_congr (e.isNonLeaf_iff u) ⟨fun h w hw hwn ↦ ?_, fun h w hw hwn ↦ ?_⟩))
  · have := h (e.symm w) (e.map_adj_iff.mp (by simpa using hw))
      ((e.isNonLeaf_iff (e.symm w)).mpr (by simpa using hwn))
    simp [← this]
  · exact e.injective (h (e w) (e.map_adj_iff.mpr hw) ((e.isNonLeaf_iff w).mp hwn))

/-- Positive witness for `IsEndStemPair`: `(1, 2)` in `pathGraph 4`. -/
theorem exists_isEndStemPair_nontrivial : ∃ v u : Fin 4, (pathGraph 4).IsEndStemPair v u :=
  ⟨1, 2, by decide, ⟨0, by decide, 2, by decide, by decide⟩,
    ⟨1, by decide, 3, by decide, by decide⟩, fun w h1w hwn ↦ by
      fin_cases w
      · exact absurd ⟨1, by decide, fun x hx ↦ by fin_cases x <;> simp_all [pathGraph_adj]⟩
          hwn.not_isLeaf
      · exact absurd h1w (by decide)
      · rfl
      · exact absurd h1w (by decide)⟩

/-- Negative witness for `IsEndStemPair`: `(0, 1)` in `pathGraph 4` (`0` is a leaf). -/
theorem exists_not_isEndStemPair_nontrivial : ∃ v u : Fin 4, ¬ (pathGraph 4).IsEndStemPair v u :=
  ⟨0, 1, fun h ↦ absurd ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
    h.2.1.not_isLeaf⟩

/-- Base-case characterization (single non-leaf): a finite tree with exactly one non-leaf vertex `c`
is `starGraph c`, has `G.leafSet = G.leafNeighbors c`, and is isomorphic to
`starGraph (none : Option (Fin (G.leafNeighbors c).ncard))`. -/
theorem IsTree.eq_starGraph_of_ncard_isNonLeaf_eq_one [Finite V] (hG : G.IsTree)
    (h1 : {u : V | G.IsNonLeaf u}.ncard = 1) :
    ∃ c : V, G.IsNonLeaf c ∧ G = starGraph c ∧ G.leafSet = G.leafNeighbors c ∧
      Nonempty (G ≃g starGraph (none : Option (Fin (G.leafNeighbors c).ncard))) := by
  classical
  obtain ⟨c, hset⟩ := Set.ncard_eq_one.mp h1
  have hc : G.IsNonLeaf c := (show c ∈ ({u : V | G.IsNonLeaf u} : Set V) from hset ▸ rfl)
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hc
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hleaf_of_ne : ∀ w : V, w ≠ c → G.IsLeaf w := fun w hw ↦ by
    by_contra hnl
    have hm : w ∈ ({u : V | G.IsNonLeaf u} : Set V) :=
      (isNonLeaf_iff_not_isLeaf hG.connected).mpr hnl
    rw [hset] at hm; exact hw hm
  have huniq_c : ∀ {w : V}, G.IsLeaf w → G.Adj w c := fun {w} hw ↦ by
    obtain ⟨u, hwu, huniq⟩ := hw
    have hu : u ∈ ({u : V | G.IsNonLeaf u} : Set V) :=
      hG.connected.isNonLeaf_of_adj_isLeaf h3 hwu.symm ⟨u, hwu, huniq⟩
    rw [hset] at hu; exact hu ▸ hwu
  have heq : G = starGraph c := by
    ext x y; rw [starGraph_adj]
    refine ⟨fun hxy ↦ ⟨G.ne_of_adj hxy, ?_⟩, fun ⟨hne, hxy⟩ ↦ ?_⟩
    · by_contra hnor; push Not at hnor
      exact hG.connected.not_adj_of_isLeaf_of_isLeaf h3
        (hleaf_of_ne x hnor.1) (hleaf_of_ne y hnor.2) hxy
    · exact hxy.elim (fun h ↦ h ▸ (huniq_c (hleaf_of_ne y (h ▸ hne).symm)).symm)
        fun h ↦ h ▸ huniq_c (hleaf_of_ne x (h ▸ hne))
  have hleaves : G.leafSet = G.leafNeighbors c :=
    Set.ext fun w ↦ ⟨fun hw ↦ ⟨(huniq_c hw).symm, hw⟩, fun ⟨_, hw⟩ ↦ hw⟩
  let e₀ : (G.leafNeighbors c : Set V) ≃ Fin (G.leafNeighbors c).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  have hmem : ∀ x : V, x ≠ c → x ∈ G.leafNeighbors c := fun x hx ↦
    ⟨(huniq_c (hleaf_of_ne x hx)).symm, hleaf_of_ne x hx⟩
  let e : Option (Fin (G.leafNeighbors c).ncard) ≃ V :=
    { toFun | none => c | some i => (e₀.symm i).val
      invFun := fun x ↦ if h : x = c then none else some (e₀ ⟨x, hmem x h⟩)
      left_inv := fun
        | none => by simp
        | some i => by
          have hne : (e₀.symm i).val ≠ c :=
              fun h ↦ hc.not_isLeaf (h ▸ (e₀.symm i).property.2); simp [hne]
      right_inv := fun x ↦ by by_cases h : x = c <;> simp [h] }
  have hadj_eq : ∀ x y : V, G.Adj x y ↔ (starGraph c).Adj x y := fun x y ↦ by rw [heq]
  have hiso : starGraph (none : Option (Fin (G.leafNeighbors c).ncard)) ≃g G :=
    ⟨e, fun {a b} ↦ by
      rw [hadj_eq, starGraph_adj, starGraph_adj]
      rcases a with _ | i <;> rcases b with _ | j <;>
        simp [e, fun k : Fin _ ↦ (G.ne_of_adj (e₀.symm k).property.1).symm,
          fun k : Fin _ ↦ G.ne_of_adj (e₀.symm k).property.1]⟩
  exact ⟨c, hc, heq, hleaves, ⟨hiso.symm⟩⟩

/-- Base-case characterization (two non-leaves): a finite tree with exactly two non-leaf vertices
`u₁, u₂` is isomorphic to `doubleStar (G.leafNeighbors u₁).ncard (G.leafNeighbors u₂).ncard`
and its leaf set is the disjoint union of `G.leafNeighbors u₁` and `G.leafNeighbors u₂`. -/
theorem IsTree.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two [Finite V] (hG : G.IsTree)
    (h2 : {u : V | G.IsNonLeaf u}.ncard = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.IsNonLeaf u₁ ∧ G.IsNonLeaf u₂ ∧
      (G.leafNeighbors u₁).ncard + (G.leafNeighbors u₂).ncard = G.leafSet.ncard ∧
      Nonempty (G ≃g doubleStar (G.leafNeighbors u₁).ncard (G.leafNeighbors u₂).ncard) := by
  classical
  obtain ⟨u₁, u₂, hne, hset⟩ := Set.ncard_eq_two.mp h2
  have hu₁ : G.IsNonLeaf u₁ := (show u₁ ∈ ({u : V | G.IsNonLeaf u} : Set V) from hset ▸ Or.inl rfl)
  have hu₂ : G.IsNonLeaf u₂ := (show u₂ ∈ ({u : V | G.IsNonLeaf u} : Set V) from hset ▸ Or.inr rfl)
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hu₁
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : G.leafSetᶜ = {u₁, u₂} := by
    rw [← hset]; exact Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hG.connected).symm
  have hadj12 : G.Adj u₁ u₂ := by
    obtain ⟨p⟩ := (hG.isTree_induce_compl_leafSet h3).connected.preconnected
      ⟨u₁, hu₁.not_isLeaf⟩ ⟨u₂, hu₂.not_isLeaf⟩
    cases p with
    | nil => exact absurd rfl hne
    | @cons _ w _ hadj _ =>
      exact ((hcompl ▸ w.property : w.val ∈ ({u₁, u₂} : Set V)).resolve_left
          (G.ne_of_adj hadj).symm) ▸ hadj
  have hpart : G.leafSet = G.leafNeighbors u₁ ∪ G.leafNeighbors u₂ := by
    ext w; simp only [mem_leafSet_iff, Set.mem_union, mem_leafNeighbors_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (fun x ↦ x.2) fun x ↦ x.2⟩
    obtain ⟨u, hwu, huniq⟩ := hw; have hw' : G.IsLeaf w := ⟨u, hwu, huniq⟩
    have hu : u ∈ ({u₁, u₂} : Set V) := hset ▸ hG.connected.isNonLeaf_of_adj_isLeaf h3 hwu.symm hw'
    exact hu.elim (fun h ↦ Or.inl ⟨h ▸ hwu.symm, hw'⟩) fun h ↦ Or.inr ⟨h ▸ hwu.symm, hw'⟩
  have hdisj := disjoint_leafNeighbors_of_ne (G := G) hne
  have hsum : (G.leafNeighbors u₁).ncard + (G.leafNeighbors u₂).ncard = G.leafSet.ncard := by
    rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  let e₁ : (G.leafNeighbors u₁ : Set V) ≃ Fin (G.leafNeighbors u₁).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₂ : (G.leafNeighbors u₂ : Set V) ≃ Fin (G.leafNeighbors u₂).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  have hmem_case : ∀ x : V, x ≠ u₁ → x ≠ u₂ →
      x ∈ G.leafNeighbors u₁ ∨ x ∈ G.leafNeighbors u₂ := fun x hx1 hx2 ↦ by
    have hx : x ∈ G.leafSet := by
      by_contra hnl; exact (hcompl ▸ hnl : x ∈ ({u₁, u₂} : Set V)).elim hx1 hx2
    simpa [hpart] using hx
  have hleaf_ne : ∀ {x : V}, G.IsLeaf x → x ≠ u₁ ∧ x ≠ u₂ := fun hx ↦
    ⟨fun h ↦ hu₁.not_isLeaf (h ▸ hx), fun h ↦ hu₂.not_isLeaf (h ▸ hx)⟩
  let f : Option (Fin (G.leafNeighbors u₁).ncard) ⊕ Option (Fin (G.leafNeighbors u₂).ncard) ≃ V :=
    { toFun
        | .inl none => u₁ | .inl (some i) => (e₁.symm i).val
        | .inr none => u₂ | .inr (some j) => (e₂.symm j).val
      invFun := fun x ↦
        if h1 : x = u₁ then .inl none else if h2 : x = u₂ then .inr none
        else if h3 : x ∈ G.leafNeighbors u₁ then .inl (some (e₁ ⟨x, h3⟩))
        else .inr (some (e₂ ⟨x, (hmem_case x h1 h2).resolve_left h3⟩))
      left_inv := fun
        | .inl none => by simp | .inr none => by simp [hne.symm]
        | .inl (some i) => by
          obtain ⟨h1', h2'⟩ :=
              hleaf_ne (e₁.symm i).property.2; simp [h1', h2', (e₁.symm i).property]
        | .inr (some j) => by
          obtain ⟨h1', h2'⟩ := hleaf_ne (e₂.symm j).property.2
          simp [h1', h2', Set.disjoint_right.mp hdisj (e₂.symm j).property]
      right_inv := fun x ↦ by
        by_cases h1 : x = u₁; · simp [h1]
        by_cases h2 : x = u₂; · subst h2; simp [hne.symm]
        by_cases h3 : x ∈ G.leafNeighbors u₁ <;> simp [h1, h2, h3] }
  have h12 : ∀ i, ¬ G.Adj u₂ (e₁.symm i).val := fun i hadj ↦
    hne ((e₁.symm i).property.2.eq_of_adj (e₁.symm i).property.1.symm hadj.symm)
  have h21 : ∀ j, ¬ G.Adj u₁ (e₂.symm j).val := fun j hadj ↦
    hne ((e₂.symm j).property.2.eq_of_adj hadj.symm (e₂.symm j).property.1.symm)
  have hno := fun {x y} hx hy ↦ hG.connected.not_adj_of_isLeaf_of_isLeaf h3 (u := x) (v := y) hx hy
  let l₁ := fun i ↦ (e₁.symm i).property.2; let l₂ := fun j ↦ (e₂.symm j).property.2
  have hiso : doubleStar (G.leafNeighbors u₁).ncard (G.leafNeighbors u₂).ncard ≃g G :=
    ⟨f, fun {a b} ↦ match a, b with
      | .inl none, .inl none | .inr none, .inr none => iff_of_false G.irrefl (by simp)
      | .inl none, .inl (some i') => iff_of_true (e₁.symm i').property.1 (by simp)
      | .inl none, .inr none => iff_of_true hadj12 (by simp)
      | .inl none, .inr (some j') => iff_of_false (h21 j') (by simp)
      | .inl (some i), .inl none => iff_of_true (e₁.symm i).property.1.symm (by simp)
      | .inl (some i), .inl (some i') => iff_of_false (hno (l₁ i) (l₁ i')) (by simp)
      | .inl (some i), .inr none => iff_of_false (fun h ↦ h12 i h.symm) (by simp)
      | .inl (some i), .inr (some j') => iff_of_false (hno (l₁ i) (l₂ j')) (by simp)
      | .inr none, .inl none => iff_of_true hadj12.symm (by simp)
      | .inr none, .inl (some i') => iff_of_false (h12 i') (by simp)
      | .inr none, .inr (some j') => iff_of_true (e₂.symm j').property.1 (by simp)
      | .inr (some j), .inl none => iff_of_false (fun h ↦ h21 j h.symm) (by simp)
      | .inr (some j), .inl (some i') => iff_of_false (hno (l₂ j) (l₁ i')) (by simp)
      | .inr (some j), .inr none => iff_of_true (e₂.symm j).property.1.symm (by simp)
      | .inr (some j), .inr (some j') => iff_of_false (hno (l₂ j) (l₂ j')) (by simp)⟩
  exact ⟨u₁, u₂, hne, hu₁, hu₂, hsum, ⟨hiso.symm⟩⟩

/-- Complete-caterpillar specialization: both double-star centers have `1 ≤ ncard` leaves. -/
theorem IsCompleteCaterpillar.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two [Finite V]
    (hG : G.IsCompleteCaterpillar) (h2 : {u : V | G.IsNonLeaf u}.ncard = 2) :
    ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ G.IsNonLeaf u₁ ∧ G.IsNonLeaf u₂ ∧
      1 ≤ (G.leafNeighbors u₁).ncard ∧ 1 ≤ (G.leafNeighbors u₂).ncard ∧
      (G.leafNeighbors u₁).ncard + (G.leafNeighbors u₂).ncard = G.leafSet.ncard ∧
      Nonempty (G ≃g doubleStar (G.leafNeighbors u₁).ncard (G.leafNeighbors u₂).ncard) := by
  obtain ⟨u₁, u₂, hne, hu₁, hu₂, hsum, hiso⟩ :=
    hG.isCaterpillar.isTree.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two h2
  exact ⟨u₁, u₂, hne, hu₁, hu₂,
    (Set.ncard_pos (Set.toFinite _)).mpr (hG.isSupportVertex_of_isNonLeaf hu₁),
    (Set.ncard_pos (Set.toFinite _)).mpr (hG.isSupportVertex_of_isNonLeaf hu₂), hsum, hiso⟩

/-- Every finite tree with at least two non-leaf vertices admits an end-stem pair `(v, u)`. -/
theorem IsTree.exists_isEndStemPair [Finite V] (hG : G.IsTree)
    (h2 : 2 ≤ {u : V | G.IsNonLeaf u}.ncard) : ∃ v u : V, G.IsEndStemPair v u := by
  classical
  obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {u | G.IsNonLeaf u}.ncard)
  have h3 : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hw₀
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : G.leafSetᶜ = {u : V | G.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hG.connected).symm
  have : Fintype (G.leafSetᶜ : Set V) := Fintype.ofFinite _
  have : Nontrivial (G.leafSetᶜ : Set V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_coe_set_eq, hcompl]; omega)
  obtain ⟨v, hdeg⟩ := (hG.isTree_induce_compl_leafSet h3).exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hvu, huniq⟩ := isLeaf_iff_degree_eq_one.mpr hdeg
  exact ⟨v.val, u.val, hvu, (isNonLeaf_iff_not_isLeaf hG.connected).mpr v.property,
    (isNonLeaf_iff_not_isLeaf hG.connected).mpr u.property, fun w hvw hwn ↦
      congrArg Subtype.val (huniq ⟨w, hwn.not_isLeaf⟩ hvw)⟩

private lemma walk_internal_two_neighbors [Finite V] {a b w : V} {p : G.Walk a b} (hp : p.IsPath)
    (hw : w ∈ p.support) (hwa : w ≠ a) (hwb : w ≠ b) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj w x ∧ G.Adj w y := by
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  have hi0 : 0 < i := Nat.pos_of_ne_zero fun h ↦ hwa (hi.symm.trans (by simp [h]))
  have hilt : i < p.length := lt_of_le_of_ne hile fun h ↦ hwb (hi.symm.trans (by simp [h]))
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hnc : (p.toSubgraph.neighborSet w).ncard = 2 :=
    hi ▸ hp.ncard_neighborSet_toSubgraph_internal_eq_two (by omega) (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (p.toSubgraph.neighborSet w).ncard by omega)
  exact ⟨x, y, hxy, p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts w hx),
    p.mem_verts_toSubgraph.mp (p.toSubgraph.neighborSet_subset_verts w hy),
    p.toSubgraph.neighborSet_subset w hx, p.toSubgraph.neighborSet_subset w hy⟩

private lemma endStem_peel_core [Finite V] {v u : V} (hG : G.IsCompleteCaterpillar)
    (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard) (hpair : G.IsEndStemPair v u) :
    let R : Set V := (insert v (G.leafNeighbors v))ᶜ
    u ∈ R ∧ (G.induce R).Connected ∧
      (∀ x : R, (G.induce R).IsNonLeaf x ↔ G.IsNonLeaf x.val) ∧ 3 ≤ Nat.card (R : Set V) := by
  intro R
  have htree := hG.isCaterpillar.isTree
  have h3V : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hpair.2.1
  have hntV : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hnlV := fun {x : V} ↦ (isNonLeaf_iff_not_isLeaf htree.connected (v := x)).mpr
  have hv_ne_u : v ≠ u := G.ne_of_adj hpair.1
  have huR : u ∈ R := fun h ↦ h.elim hv_ne_u.symm fun hu_l ↦ hpair.2.2.1.not_isLeaf hu_l.2
  have hconnR : (G.induce R).Connected := by
    have : Nonempty (R : Set V) := ⟨⟨u, huR⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨p, hp⟩ := htree.connected.exists_isPath a.val b.val
    have hno_leaf : ∀ ℓ ∈ G.leafNeighbors v, ℓ ∉ p.support := fun ℓ hℓ hmem ↦
      hp.notMem_support_of_subsingleton_neighborSet (fun h ↦ a.property (Or.inr (h ▸ hℓ)))
        (fun h ↦ b.property (Or.inr (h ▸ hℓ))) hℓ.2.subsingleton_neighborSet hmem
    have hno_v : v ∉ p.support := fun hvmem ↦ by
      obtain ⟨x, y, hxy, hxs, hys, hvx, hvy⟩ := walk_internal_two_neighbors hp hvmem
        (fun h ↦ a.property (Or.inl h.symm)) (fun h ↦ b.property (Or.inl h.symm))
      exact hxy <| (hpair.2.2.2 x hvx (hnlV fun hl ↦ hno_leaf x ⟨hvx, hl⟩ hxs)).trans
        (hpair.2.2.2 y hvy (hnlV fun hl ↦ hno_leaf y ⟨hvy, hl⟩ hys)).symm
    exact ⟨(p.induce R fun w hw hnot ↦
      hnot.elim (fun h ↦ hno_v (h ▸ hw)) fun h ↦ hno_leaf w h hw).copy
      (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hu_nl : (G.induce R).IsNonLeaf ⟨u, huR⟩ := by
    obtain ⟨ℓ, huℓ, hℓ⟩ := hG.isSupportVertex_of_isNonLeaf hpair.2.2.1
    have hℓR : ℓ ∈ R := fun h ↦ h.elim (fun heq ↦ hpair.2.1.not_isLeaf (heq ▸ hℓ))
      fun hlv ↦ Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne hv_ne_u.symm) ⟨huℓ, hℓ⟩ hlv
    have ⟨z, hz, hzv, hzu⟩ : ∃ z : V, G.IsNonLeaf z ∧ z ≠ v ∧ z ≠ u := by
      by_contra hall; push Not at hall
      have hle := Set.ncard_le_ncard (show {w : V | G.IsNonLeaf w} ⊆ {v, u} from fun w hw ↦
        (Classical.em (w = v)).elim Or.inl fun h1 ↦ Or.inr (hall w hw h1)) (Set.toFinite _)
      have h2 : ({v, u} : Set V).ncard ≤ 2 := (Set.ncard_insert_le v {u}).trans (by simp)
      omega
    obtain ⟨q, hq⟩ := (htree.isTree_induce_compl_leafSet h3V).connected.exists_isPath
      ⟨u, hpair.2.2.1.not_isLeaf⟩ ⟨z, hz.not_isLeaf⟩
    cases q with
    | nil => exact absurd rfl hzu
    | @cons _ w' _ huw' q' =>
      have hw'_nl : G.IsNonLeaf w'.val := hnlV w'.property
      have hw'_ne_v : w'.val ≠ v := fun heq ↦ by
        obtain ⟨x, y, hxy, _, _, hvx, hvy⟩ := walk_internal_two_neighbors hq
          (List.mem_cons_of_mem _ (Walk.start_mem_support q'))
          (fun h ↦ hv_ne_u (heq.symm.trans (congrArg Subtype.val h)))
          (fun h ↦ hzv (heq.symm.trans (congrArg Subtype.val h)).symm)
        exact hxy <| Subtype.ext <| (hpair.2.2.2 x.val (heq ▸ hvx) (hnlV x.property)).trans
          (hpair.2.2.2 y.val (heq ▸ hvy) (hnlV y.property)).symm
      exact ⟨⟨ℓ, hℓR⟩, huℓ, ⟨w'.val, fun h ↦ h.elim hw'_ne_v fun hl ↦ hw'_nl.not_isLeaf hl.2⟩,
        huw', fun heq ↦ hw'_nl.not_isLeaf (congrArg Subtype.val heq ▸ hℓ)⟩
  have hnl_iff : ∀ x : R, (G.induce R).IsNonLeaf x ↔ G.IsNonLeaf x.val := fun x ↦ by
    refine ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a.val, ha, b.val, hb, fun h ↦ hab
        (Subtype.ext h)⟩, fun hx ↦ ?_⟩
    by_cases hxu : x.val = u
    · exact (Subtype.ext hxu : x = ⟨u, huR⟩) ▸ hu_nl
    · obtain ⟨a, ha, b, hb, hab⟩ := hx; have hx_nl : G.IsNonLeaf x.val := ⟨a, ha, b, hb, hab⟩
      have hmemR : ∀ {y : V}, G.Adj x.val y → y ∈ R := fun {y} hxy hy ↦
        hy.elim (fun hyv ↦ hxu (hpair.2.2.2 x.val (hyv ▸ hxy.symm) hx_nl))
          fun hlv ↦ x.property (Or.inl (hlv.2.eq_of_adj hxy.symm hlv.1.symm))
      exact ⟨⟨a, hmemR ha⟩, ha, ⟨b, hmemR hb⟩, hb, fun h ↦ hab (congrArg Subtype.val h)⟩
  exact ⟨huR, hconnR, hnl_iff, three_le_card_of_isNonLeaf hu_nl⟩

/-- Peeling an end-stem vertex and its leaves leaves a subgraph with at least `3` vertices. -/
theorem IsCompleteCaterpillar.three_le_card_induce_compl_endStem [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) : 3 ≤ Nat.card ((insert v (G.leafNeighbors v))ᶜ : Set V) :=
  (endStem_peel_core hG hcard hpair).2.2.2

/-- Peeling an end-stem vertex and its leaves preserves `IsNonLeaf` on all remaining vertices. -/
theorem IsCompleteCaterpillar.isNonLeaf_induce_compl_endStem_iff [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) (x : ((insert v (G.leafNeighbors v))ᶜ : Set V)) :
    (G.induce (insert v (G.leafNeighbors v))ᶜ).IsNonLeaf x ↔ G.IsNonLeaf x.val :=
  (endStem_peel_core hG hcard hpair).2.2.1 x

/-- Peeling an end-stem vertex and its leaves preserves `IsLeaf` on all remaining vertices. -/
theorem IsCompleteCaterpillar.isLeaf_induce_compl_endStem_iff [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) (x : ((insert v (G.leafNeighbors v))ᶜ : Set V)) :
    (G.induce (insert v (G.leafNeighbors v))ᶜ).IsLeaf x ↔ G.IsLeaf x.val := by
  obtain ⟨_, hconnR, hnl_iff, h3R⟩ := endStem_peel_core hG hcard hpair
  have h3V : 3 ≤ Nat.card V := three_le_card_of_isNonLeaf hpair.2.1
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial ((insert v (G.leafNeighbors v))ᶜ : Set V) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← not_iff_not, ← isNonLeaf_iff_not_isLeaf hconnR,
    ← isNonLeaf_iff_not_isLeaf hG.isCaterpillar.isTree.connected]
  exact hnl_iff x

/-- Peeling an end-stem preserves the leaf-neighbor count of every remaining vertex. -/
theorem IsCompleteCaterpillar.ncard_leafNeighbors_induce_compl_endStem [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) (x : ((insert v (G.leafNeighbors v))ᶜ : Set V)) :
    ((G.induce (insert v (G.leafNeighbors v))ᶜ).leafNeighbors x).ncard =
      (G.leafNeighbors x.val).ncard := by
  have hl := hG.isLeaf_induce_compl_endStem_iff hcard hpair
  have himg : Subtype.val '' ((G.induce (insert v (G.leafNeighbors v))ᶜ).leafNeighbors x) =
      G.leafNeighbors x.val := Set.ext fun w ↦
    ⟨by rintro ⟨y, ⟨hxy, hly⟩, rfl⟩; exact ⟨hxy, (hl y).mp hly⟩, fun ⟨hxw, hlw⟩ ↦ by
      have hwR : w ∈ (insert v (G.leafNeighbors v))ᶜ := fun h ↦
        h.elim (fun heq ↦ hpair.2.1.not_isLeaf (heq ▸ hlw)) fun hlv ↦ Set.disjoint_left.mp
          (disjoint_leafNeighbors_of_ne (fun hxv ↦ x.property (Or.inl hxv))) ⟨hxw, hlw⟩ hlv
      exact ⟨⟨w, hwR⟩, ⟨hxw, (hl ⟨w, hwR⟩).mpr hlw⟩, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Peeling an end-stem and its leaves yields another complete caterpillar. -/
theorem IsCompleteCaterpillar.isCompleteCaterpillar_induce_compl_endStem [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) :
    (G.induce (insert v (G.leafNeighbors v))ᶜ).IsCompleteCaterpillar := by
  obtain ⟨huR, hconnR, hnl_iff, _⟩ := endStem_peel_core hG hcard hpair
  have hsup : ∀ x : ((insert v (G.leafNeighbors v))ᶜ : Set V), G.IsNonLeaf x.val →
      (G.induce (insert v (G.leafNeighbors v))ᶜ).IsSupportVertex x := fun x hx ↦ by
    rw [isSupportVertex_def, ← Set.ncard_pos (Set.toFinite _),
      hG.ncard_leafNeighbors_induce_compl_endStem hcard hpair x, Set.ncard_pos (Set.toFinite _)]
    exact hG.isSupportVertex_of_isNonLeaf hx
  refine ⟨⟨⟨hconnR, hG.isCaterpillar.isAcyclic.induce _⟩,
      hG.isCaterpillar.isCaterpillarForest.induce _⟩,
    ⟨⟨u, huR⟩, hsup ⟨u, huR⟩ hpair.2.2.1⟩, fun x hx ↦ hsup x ((hnl_iff x).mp hx)⟩

/-- Peeling an end-stem vertex and its leaves decreases the non-leaf count by `1`. -/
theorem IsCompleteCaterpillar.ncard_isNonLeaf_induce_compl_endStem [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) :
    {x : ((insert v (G.leafNeighbors v))ᶜ : Set V) |
        (G.induce (insert v (G.leafNeighbors v))ᶜ).IsNonLeaf x}.ncard + 1 =
      {w : V | G.IsNonLeaf w}.ncard := by
  have hnl := hG.isNonLeaf_induce_compl_endStem_iff hcard hpair
  have himg : Subtype.val '' {x : ((insert v (G.leafNeighbors v))ᶜ : Set V) |
      (G.induce (insert v (G.leafNeighbors v))ᶜ).IsNonLeaf x} =
      {w : V | G.IsNonLeaf w} \ {v} := Set.ext fun w ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨(hnl x).mp hx, fun h ↦ x.property (Or.inl h)⟩, fun ⟨hw, hwv⟩ ↦
      ⟨⟨w, fun h ↦ h.elim hwv fun hlv ↦ hw.not_isLeaf hlv.2⟩, (hnl _).mpr hw, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_sdiff_singleton_add_one hpair.2.1 (Set.toFinite _)]

/-- Peeling an end-stem `v` decreases the leaf count by `(G.leafNeighbors v).ncard`. -/
theorem IsCompleteCaterpillar.ncard_leafSet_induce_compl_endStem [Finite V] {v u : V}
    (hG : G.IsCompleteCaterpillar) (hcard : 3 ≤ {w : V | G.IsNonLeaf w}.ncard)
    (hpair : G.IsEndStemPair v u) :
    (G.induce (insert v (G.leafNeighbors v))ᶜ).leafSet.ncard + (G.leafNeighbors v).ncard =
      G.leafSet.ncard := by
  have hl := hG.isLeaf_induce_compl_endStem_iff hcard hpair
  have himg : Subtype.val '' (G.induce (insert v (G.leafNeighbors v))ᶜ).leafSet =
      G.leafSet \ G.leafNeighbors v := Set.ext fun w ↦
    ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨(hl x).mp hx, fun h ↦ x.property (Or.inr h)⟩, fun ⟨hw, hwn⟩ ↦
      ⟨⟨w, fun h ↦ h.elim (fun heq ↦ hpair.2.1.not_isLeaf (heq ▸ hw)) hwn⟩, (hl _).mpr hw, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    Set.ncard_sdiff_add_ncard_of_subset (show G.leafNeighbors v ⊆ G.leafSet from fun _ h ↦ h.2)
      (Set.toFinite _)]

end EndStemPeeling

end SimpleGraph
