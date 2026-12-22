module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Partition

/-!
# Common Neighborhoods, $\delta$-Sets, and Generalized $r$-Partite Graphs

This module provides reusable graph-theoretic infrastructure for common neighborhoods of
vertex sets and sequences, induced neighbor sets, $\delta$-sets in finite simple graphs,
generalized $r$-partite partitions, and the generalized chromatic / multipartite number
$\varphi(G)$ on canonical Mathlib `SimpleGraph` carriers.

## Main definitions

- `PaperLib.SimpleGraph.commonNeighborsOf`: common neighborhood of a vertex subset `S ⊆ V`.
- `PaperLib.SimpleGraph.commonNeighborsFinset`: finset common neighborhood on finite decidable
  graphs.
- `PaperLib.SimpleGraph.prefixCommonNeighbors`: common neighborhood of the `k`-element prefix of a
  vertex tuple `v : Fin r → V`.
- `PaperLib.SimpleGraph.prefixCommonNeighborsFinset`: finset version of `prefixCommonNeighbors`.
- `PaperLib.SimpleGraph.inducedNeighborSet`: neighborhood of `v` restricted to a subset `S ⊆ V`.
- `PaperLib.SimpleGraph.IsDeltaSet`: predicate that `S ⊆ V` is a $\delta$-set in a finite simple
  graph `G`.
- `PaperLib.SimpleGraph.IsGeneralizedPartition`: partition of `Set.univ` into pairwise disjoint
  $\delta$-sets.
- `PaperLib.SimpleGraph.IsGeneralizedRPartite`: existence of a generalized partition indexed by
  `Fin r`.
- `PaperLib.SimpleGraph.genPartiteNum`: generalized chromatic / multipartite number $\varphi(G)$.

## Main results

- `PaperLib.SimpleGraph.ncard_inducedNeighborSet_eq_ncard_neighborSet_induce`,
  `PaperLib.SimpleGraph.ncard_inducedNeighborSet_eq_degree_induce`.
- `PaperLib.SimpleGraph.isDeltaSet_def`, `PaperLib.SimpleGraph.isDeltaSet_iff`,
  `PaperLib.SimpleGraph.isDeltaSet_iff_ncard_add`, `PaperLib.SimpleGraph.isDeltaSet_univ_iff`,
  `PaperLib.SimpleGraph.IsDeltaSet.subset`, `PaperLib.SimpleGraph.IsDeltaSet.of_induce`,
  `PaperLib.SimpleGraph.IsDeltaSet.sum_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.IsDeltaSet.sum_degree_le`,
  `PaperLib.SimpleGraph.IsIndepSet.isDeltaSet`,
  `PaperLib.SimpleGraph.isDeltaSet_compl_of_forall_ncard_neighborSet_le`,
  `PaperLib.SimpleGraph.isDeltaSet_coe_finset_iff`,
  `PaperLib.SimpleGraph.isDeltaSet_compl_of_maxDegree_le_ncard`,
  `PaperLib.SimpleGraph.isDeltaSet_univ_sdiff_of_maxDegree_le_card`.
- `PaperLib.SimpleGraph.isDeltaSet_bot`, `PaperLib.SimpleGraph.isDeltaSet_top_iff`,
  `PaperLib.SimpleGraph.not_isDeltaSet_univ_top`,
  `PaperLib.SimpleGraph.isDeltaSet_univ_bot_fin_three`,
  `PaperLib.SimpleGraph.not_isDeltaSet_univ_top_fin_three`.
- `PaperLib.SimpleGraph.exists_isIndepSet_partition_iff_colorable`,
  `PaperLib.SimpleGraph.Colorable.isGeneralizedRPartite`,
  `PaperLib.SimpleGraph.Partitionable.isGeneralizedRPartite`,
  `PaperLib.SimpleGraph.genPartiteNum_le_iff`,
  `PaperLib.SimpleGraph.genPartiteNum_bot`, `PaperLib.SimpleGraph.isGeneralizedRPartite_one_iff`,
  `PaperLib.SimpleGraph.genPartiteNum_eq_one_iff`, `PaperLib.SimpleGraph.genPartiteNum_top`.

## References

- B. Bollobás, *Modern Graph Theory*, Springer, 1998, DOI 10.1007/978-1-4612-0619-4.
- P. Erdős, *On an extremal problem in graph theory*, Colloq. Math. (1964),
  DOI 10.4064/cm-13-2-251-254.
- P. Erdős and A. Hajnal, *On decomposition of graphs*, Acta Math. Acad. Sci. Hungar. (1967),
  DOI 10.1007/bf02280296.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CommonNeighbors

variable {V W : Type*}

/-! ### Common neighborhoods of vertex sets and prefixes -/

/-- The common neighborhood of a vertex subset `S ⊆ V` in `G`, consisting of all vertices adjacent
to every vertex in `S`. -/
@[expose]
def commonNeighborsOf (G : SimpleGraph V) (S : Set V) : Set V :=
  {u : V | ∀ v ∈ S, G.Adj v u}

/-- Definitional expansion of `PaperLib.SimpleGraph.commonNeighborsOf`. -/
lemma commonNeighborsOf_def (G : SimpleGraph V) (S : Set V) :
    commonNeighborsOf G S = {u : V | ∀ v ∈ S, G.Adj v u} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.commonNeighborsOf`. -/
@[simp, grind =]
theorem mem_commonNeighborsOf {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ commonNeighborsOf G S ↔ ∀ v ∈ S, G.Adj v u :=
  Iff.rfl

/-- The common neighborhood of the empty vertex set is `Set.univ`. -/
@[simp]
theorem commonNeighborsOf_empty (G : SimpleGraph V) :
    commonNeighborsOf G ∅ = Set.univ := by
  ext u
  simp

/-- The common neighborhood of a singleton `{v}` equals `G.neighborSet v`. -/
@[simp]
theorem commonNeighborsOf_singleton (G : SimpleGraph V) (v : V) :
    commonNeighborsOf G {v} = G.neighborSet v := by
  ext u
  simp

/-- Common neighborhood of `insert v S` as the intersection of `G.neighborSet v` and
`commonNeighborsOf G S`. -/
theorem commonNeighborsOf_insert (G : SimpleGraph V) (v : V) (S : Set V) :
    commonNeighborsOf G (insert v S) = G.neighborSet v ∩ commonNeighborsOf G S := by
  ext u
  simp

/-- Common neighborhood distributes over binary unions as intersection. -/
theorem commonNeighborsOf_union (G : SimpleGraph V) (S T : Set V) :
    commonNeighborsOf G (S ∪ T) = commonNeighborsOf G S ∩ commonNeighborsOf G T := by
  ext u
  simp only [mem_commonNeighborsOf, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
    fun ⟨hS, hT⟩ v hv ↦ hv.elim (hS v) (hT v)⟩

/-- Common neighborhood is antitonic with respect to set inclusion. -/
@[gcongr]
theorem commonNeighborsOf_anti {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) :
    commonNeighborsOf G T ⊆ commonNeighborsOf G S :=
  fun _ hu v hv ↦ hu v (h hv)

/-- Graph isomorphisms intertwine `commonNeighborsOf` with direct image. -/
theorem Iso.commonNeighborsOf_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    commonNeighborsOf H (e '' S) = e '' commonNeighborsOf G S := by
  ext w
  simp only [mem_commonNeighborsOf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun hw ↦ ⟨e.symm w, fun v hv ↦ ?_, e.apply_symm_apply w⟩, ?_⟩
  · exact e.map_adj_iff.mp (by simpa only [e.apply_symm_apply] using hw v hv)
  · rintro ⟨u, hu, rfl⟩ v hv
    exact e.map_adj_iff.mpr (hu v hv)

/-- The `Finset` of common neighbors of a finite vertex subset `S` in a finite decidable graph. -/
@[expose]
def commonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter (fun u ↦ ∀ v ∈ S, G.Adj v u)

/-- Definitional expansion of `PaperLib.SimpleGraph.commonNeighborsFinset`. -/
lemma commonNeighborsFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    commonNeighborsFinset G S = Finset.univ.filter (fun u ↦ ∀ v ∈ S, G.Adj v u) := rfl

/-- Coercing `commonNeighborsFinset G S` to `Set V` recovers `commonNeighborsOf G (S : Set V)`. -/
@[simp, norm_cast]
theorem coe_commonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (commonNeighborsFinset G S : Set V) = commonNeighborsOf G (S : Set V) := by
  ext u
  simp [commonNeighborsFinset]

/-- Membership characterization for `PaperLib.SimpleGraph.commonNeighborsFinset`. -/
@[simp]
theorem mem_commonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {u : V} :
    u ∈ commonNeighborsFinset G S ↔ ∀ v ∈ S, G.Adj v u := by
  simp [commonNeighborsFinset]

/-- The common neighborhood of the `k`-element prefix of a vertex tuple `v : Fin r → V`. -/
@[expose]
def prefixCommonNeighbors (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (k : ℕ) : Set V :=
  {u : V | ∀ j : Fin r, j.val < k → G.Adj (v j) u}

/-- Definitional expansion of `PaperLib.SimpleGraph.prefixCommonNeighbors`. -/
lemma prefixCommonNeighbors_def (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) (k : ℕ) :
    prefixCommonNeighbors G v k = {u : V | ∀ j : Fin r, j.val < k → G.Adj (v j) u} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.prefixCommonNeighbors`. -/
@[simp, grind =]
theorem mem_prefixCommonNeighbors {G : SimpleGraph V} {r : ℕ} {v : Fin r → V} {k : ℕ} {u : V} :
    u ∈ prefixCommonNeighbors G v k ↔ ∀ j : Fin r, j.val < k → G.Adj (v j) u :=
  Iff.rfl

/-- The `0`-prefix common neighborhood is `Set.univ`. -/
@[simp]
theorem prefixCommonNeighbors_zero (G : SimpleGraph V) {r : ℕ} (v : Fin r → V) :
    prefixCommonNeighbors G v 0 = Set.univ := by
  ext u
  simp

/-- Extending a prefix by one vertex (`k < r`) intersects `prefixCommonNeighbors G v k` with the
neighborhood of `v ⟨k, hk⟩`. -/
theorem prefixCommonNeighbors_succ (G : SimpleGraph V) {r : ℕ} (v : Fin r → V)
    {k : ℕ} (hk : k < r) :
    prefixCommonNeighbors G v (k + 1) =
      prefixCommonNeighbors G v k ∩ G.neighborSet (v ⟨k, hk⟩) := by
  ext u
  simp only [mem_prefixCommonNeighbors, Set.mem_inter_iff, mem_neighborSet]
  refine ⟨fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ j hj ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
  · exact h1 j hj'
  · exact (Fin.ext hj' : j = ⟨k, hk⟩) ▸ h2

/-- Expresses `prefixCommonNeighbors` as an indexed intersection of neighbor sets. -/
theorem prefixCommonNeighbors_eq_inter_neighborSet (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) (k : ℕ) :
    prefixCommonNeighbors G v k = ⋂ (j : Fin r) (_ : j.val < k), G.neighborSet (v j) := by
  ext u
  simp

/-- `prefixCommonNeighbors G v` is antitonic in the prefix length `k`. -/
@[gcongr]
theorem prefixCommonNeighbors_anti {G : SimpleGraph V} {r : ℕ} (v : Fin r → V)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixCommonNeighbors G v k₂ ⊆ prefixCommonNeighbors G v k₁ :=
  fun _ hu j hj ↦ hu j (lt_of_lt_of_le hj h)

/-- Expresses `prefixCommonNeighbors` via `commonNeighborsOf` of the prefix image. -/
theorem prefixCommonNeighbors_eq_commonNeighborsOf_image (G : SimpleGraph V) {r : ℕ}
    (v : Fin r → V) (k : ℕ) :
    prefixCommonNeighbors G v k = commonNeighborsOf G (v '' {j : Fin r | j.val < k}) := by
  ext u
  simp

/-- Once the prefix length `k` reaches or exceeds `r`, `prefixCommonNeighbors G v k` equals the
common neighborhood of the full range `Set.range v`. -/
theorem prefixCommonNeighbors_of_le (G : SimpleGraph V) {r : ℕ} (v : Fin r → V)
    {k : ℕ} (hk : r ≤ k) :
    prefixCommonNeighbors G v k = commonNeighborsOf G (Set.range v) := by
  ext u
  simp only [mem_prefixCommonNeighbors, mem_commonNeighborsOf, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨fun h j ↦ h j (lt_of_lt_of_le j.isLt hk), fun h j _ ↦ h j⟩

/-- Graph isomorphisms intertwine `prefixCommonNeighbors` with composition and direct image. -/
theorem Iso.prefixCommonNeighbors_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} (v : Fin r → V) (k : ℕ) :
    prefixCommonNeighbors H (e ∘ v) k = e '' prefixCommonNeighbors G v k := by
  rw [prefixCommonNeighbors_eq_commonNeighborsOf_image,
    prefixCommonNeighbors_eq_commonNeighborsOf_image, Set.image_comp,
    Iso.commonNeighborsOf_image e]

/-- Decidability of membership in `prefixCommonNeighbors G v k` under decidable adjacency. -/
instance decidableMemPrefixCommonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (v : Fin r → V) (k : ℕ) :
    DecidablePred (· ∈ prefixCommonNeighbors G v k) :=
  fun u ↦ inferInstanceAs (Decidable (∀ j : Fin r, j.val < k → G.Adj (v j) u))

/-- The `Finset` of common neighbors of the `k`-element prefix of `v : Fin r → V`. -/
@[expose]
def prefixCommonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (v : Fin r → V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun u ↦ ∀ j : Fin r, j.val < k → G.Adj (v j) u)

/-- Definitional expansion of `PaperLib.SimpleGraph.prefixCommonNeighborsFinset`. -/
lemma prefixCommonNeighborsFinset_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (v : Fin r → V) (k : ℕ) :
    prefixCommonNeighborsFinset G v k =
      Finset.univ.filter (fun u ↦ ∀ j : Fin r, j.val < k → G.Adj (v j) u) := rfl

/-- Coercing `prefixCommonNeighborsFinset G v k` to `Set V` recovers
`prefixCommonNeighbors G v k`. -/
@[simp, norm_cast]
theorem coe_prefixCommonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (v : Fin r → V) (k : ℕ) :
    (prefixCommonNeighborsFinset G v k : Set V) = prefixCommonNeighbors G v k := by
  ext u
  simp [prefixCommonNeighborsFinset]

/-- Membership characterization for `PaperLib.SimpleGraph.prefixCommonNeighborsFinset`. -/
@[simp]
theorem mem_prefixCommonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} {v : Fin r → V} {k : ℕ} {u : V} :
    u ∈ prefixCommonNeighborsFinset G v k ↔ ∀ j : Fin r, j.val < k → G.Adj (v j) u := by
  simp [prefixCommonNeighborsFinset]

/-- The neighborhood of `v` restricted to a vertex subset `S ⊆ V`. -/
@[expose]
def inducedNeighborSet (G : SimpleGraph V) (S : Set V) (v : V) : Set V :=
  G.neighborSet v ∩ S

/-- Definitional expansion of `PaperLib.SimpleGraph.inducedNeighborSet`. -/
lemma inducedNeighborSet_def (G : SimpleGraph V) (S : Set V) (v : V) :
    inducedNeighborSet G S v = G.neighborSet v ∩ S := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.inducedNeighborSet`. -/
@[simp, grind =]
theorem mem_inducedNeighborSet {G : SimpleGraph V} {S : Set V} {v u : V} :
    u ∈ inducedNeighborSet G S v ↔ G.Adj v u ∧ u ∈ S :=
  Iff.rfl

/-- The neighbor set induced on `∅` is `∅`. -/
@[simp]
theorem inducedNeighborSet_empty (G : SimpleGraph V) (v : V) :
    inducedNeighborSet G ∅ v = ∅ := by
  simp [inducedNeighborSet_def]

/-- The neighbor set induced on `Set.univ` is `G.neighborSet v`. -/
@[simp]
theorem inducedNeighborSet_univ (G : SimpleGraph V) (v : V) :
    inducedNeighborSet G Set.univ v = G.neighborSet v := by
  simp [inducedNeighborSet_def]

/-- `inducedNeighborSet` is monotone in the restricting subset `S`. -/
@[gcongr]
theorem inducedNeighborSet_mono {G : SimpleGraph V} {S T : Set V} (h : S ⊆ T) (v : V) :
    inducedNeighborSet G S v ⊆ inducedNeighborSet G T v :=
  Set.inter_subset_inter_right _ h

/-- `inducedNeighborSet G S v` is contained in `G.neighborSet v`. -/
theorem inducedNeighborSet_subset_neighborSet (G : SimpleGraph V) (S : Set V) (v : V) :
    inducedNeighborSet G S v ⊆ G.neighborSet v :=
  Set.inter_subset_left

/-- `inducedNeighborSet G S v` is contained in `S`. -/
theorem inducedNeighborSet_subset_right (G : SimpleGraph V) (S : Set V) (v : V) :
    inducedNeighborSet G S v ⊆ S :=
  Set.inter_subset_right

/-- Cardinality of the induced neighbor set is at most the total neighbor count on finite vertex
types. -/
theorem ncard_inducedNeighborSet_le_ncard_neighborSet [Finite V] (G : SimpleGraph V)
    (S : Set V) (v : V) :
    (inducedNeighborSet G S v).ncard ≤ (G.neighborSet v).ncard :=
  Set.ncard_le_ncard (inducedNeighborSet_subset_neighborSet G S v)

/-- Cardinality of the induced neighbor set is at most `S.ncard` on finite vertex types. -/
theorem ncard_inducedNeighborSet_le_ncard [Finite V] (G : SimpleGraph V) (S : Set V) (v : V) :
    (inducedNeighborSet G S v).ncard ≤ S.ncard :=
  Set.ncard_le_ncard (inducedNeighborSet_subset_right G S v)

/-- Splitting the neighbors of `v` along `S` and `Sᶜ` sums to `(G.neighborSet v).ncard`. -/
theorem ncard_inducedNeighborSet_add_ncard_sdiff_eq [Finite V] (G : SimpleGraph V)
    (S : Set V) (v : V) :
    (inducedNeighborSet G S v).ncard + (G.neighborSet v \ S).ncard = (G.neighborSet v).ncard :=
  Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet v) S

/-- The cardinality of `inducedNeighborSet G S v` equals that of the neighbor set of `v` in the
induced graph `G.induce S`. -/
theorem ncard_inducedNeighborSet_eq_ncard_neighborSet_induce (G : SimpleGraph V)
    (S : Set V) (v : S) :
    (inducedNeighborSet G S v).ncard = ((G.induce S).neighborSet v).ncard := by
  have himg : inducedNeighborSet G S v = Subtype.val '' ((G.induce S).neighborSet v) := by
    rw [inducedNeighborSet_def, neighborSet_induce, Set.image_preimage_eq_inter_range,
      Subtype.range_coe]
  rw [himg, Set.ncard_image_of_injective _ Subtype.coe_injective]

/-- The cardinality of `inducedNeighborSet G S v` equals `(G.induce S).degree v`. -/
theorem ncard_inducedNeighborSet_eq_degree_induce (G : SimpleGraph V) (S : Set V) (v : S)
    [Fintype ((G.induce S).neighborSet v)] :
    (inducedNeighborSet G S v).ncard = (G.induce S).degree v := by
  rw [ncard_inducedNeighborSet_eq_ncard_neighborSet_induce, ncard_neighborSet]

/-- Graph isomorphisms intertwine `inducedNeighborSet` with direct image. -/
theorem Iso.inducedNeighborSet_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (v : V) :
    inducedNeighborSet H (e '' S) (e v) = e '' inducedNeighborSet G S v := by
  rw [inducedNeighborSet_def, inducedNeighborSet_def, ← e.image_neighborSet,
    Set.image_inter e.injective]

end CommonNeighbors

section DeltaSet

/-! ### $\delta$-sets in finite simple graphs -/

section DefAndCore

/-- On a finite vertex type `V`, a vertex subset `S ⊆ V` is a $\delta$-set in `G` if every
vertex `v ∈ S` has at most `Fintype.card V - S.ncard` (equivalently `Nat.card V - S.ncard`)
neighbors in `G`. -/
@[expose]
def IsDeltaSet {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V
  ∀ v ∈ S, (G.neighborSet v).ncard ≤ Fintype.card V - S.ncard

variable {V : Type*} [Finite V]

/-- Definitional expansion of `PaperLib.SimpleGraph.IsDeltaSet`. -/
lemma isDeltaSet_def (G : SimpleGraph V) (S : Set V) :
    IsDeltaSet G S = (∀ v ∈ S, (G.neighborSet v).ncard ≤ Nat.card V - S.ncard) := by
  simp only [IsDeltaSet, @Nat.card_eq_fintype_card V (Fintype.ofFinite V)]

/-- Logical characterization of `PaperLib.SimpleGraph.IsDeltaSet`. -/
@[grind =]
theorem isDeltaSet_iff {G : SimpleGraph V} {S : Set V} :
    IsDeltaSet G S ↔ ∀ v ∈ S, (G.neighborSet v).ncard ≤ Nat.card V - S.ncard := by
  simp only [IsDeltaSet, @Nat.card_eq_fintype_card V (Fintype.ofFinite V)]

/-- Each vertex `v ∈ S` of a $\delta$-set `S` has degree at most `Nat.card V - S.ncard`. -/
theorem IsDeltaSet.ncard_neighborSet_le {G : SimpleGraph V} {S : Set V}
    (hS : IsDeltaSet G S) {v : V} (hv : v ∈ S) :
    (G.neighborSet v).ncard ≤ Nat.card V - S.ncard :=
  isDeltaSet_iff.mp hS v hv

/-- A $\delta$-set `S` containing `v` has cardinality at most
`Nat.card V - (G.neighborSet v).ncard`. -/
theorem IsDeltaSet.ncard_le_card_sub_ncard_neighborSet {G : SimpleGraph V} {S : Set V}
    (hS : IsDeltaSet G S) {v : V} (hv : v ∈ S) :
    S.ncard ≤ Nat.card V - (G.neighborSet v).ncard := by
  have hle := hS.ncard_neighborSet_le hv
  have hcard : S.ncard ≤ Nat.card V := Set.ncard_le_card S
  omega

/-- Additive reformulation of `PaperLib.SimpleGraph.IsDeltaSet`:
`(G.neighborSet v).ncard + S.ncard ≤ Nat.card V` for every `v ∈ S`. -/
theorem isDeltaSet_iff_ncard_add {G : SimpleGraph V} {S : Set V} :
    IsDeltaSet G S ↔ ∀ v ∈ S, (G.neighborSet v).ncard + S.ncard ≤ Nat.card V := by
  rw [isDeltaSet_iff]
  exact forall₂_congr fun _ _ ↦ Nat.le_sub_iff_add_le (Set.ncard_le_card S)

/-- The empty vertex set is a $\delta$-set in every finite graph. -/
@[simp]
theorem isDeltaSet_empty (G : SimpleGraph V) : IsDeltaSet G ∅ :=
  isDeltaSet_iff.mpr fun _ h ↦ h.elim

/-- Every subset of a subsingleton finite vertex type is a $\delta$-set. -/
theorem IsDeltaSet.of_subsingleton [Subsingleton V] (G : SimpleGraph V) (S : Set V) :
    IsDeltaSet G S := by
  rw [isDeltaSet_iff]
  intro v _
  simp

/-- Every singleton `{v}` is a $\delta$-set in any finite simple graph. -/
theorem isDeltaSet_singleton (G : SimpleGraph V) (v : V) : IsDeltaSet G {v} := by
  rw [isDeltaSet_iff]
  rintro w rfl
  have hsub : G.neighborSet w ⊆ ({w}ᶜ : Set V) := fun _ hadj ↦ hadj.ne'
  have hle : (G.neighborSet w).ncard ≤ ({w}ᶜ : Set V).ncard := Set.ncard_le_ncard hsub
  simpa using hle

/-- The whole vertex set `Set.univ` is a $\delta$-set in `G` if and only if `G = ⊥`. -/
theorem isDeltaSet_univ_iff {G : SimpleGraph V} :
    IsDeltaSet G Set.univ ↔ G = ⊥ := by
  rw [isDeltaSet_iff]
  refine ⟨fun h ↦ eq_bot_iff_forall_not_adj.mpr fun v w hadj ↦ ?_, fun h ↦ ?_⟩
  · have hv := h v (Set.mem_univ v)
    simp only [Set.ncard_univ, Nat.sub_self, Nat.le_zero] at hv
    rw [Set.ncard_eq_zero] at hv
    have hw : w ∈ G.neighborSet v := hadj
    rw [hv] at hw
    exact hw
  · subst h
    intro v _
    simp

/-- Passing to a subgraph preserves $\delta$-sets. -/
theorem IsDeltaSet.anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {S : Set V}
    (hS : IsDeltaSet G₂ S) : IsDeltaSet G₁ S :=
  isDeltaSet_iff.mpr fun v hv ↦
    (Set.ncard_le_ncard (neighborSet_mono hle v)).trans (hS.ncard_neighborSet_le hv)

/-- Every subset of a $\delta$-set in `G` is a $\delta$-set in `G`. -/
theorem IsDeltaSet.subset {G : SimpleGraph V} {S S' : Set V}
    (hS : IsDeltaSet G S) (hsub : S' ⊆ S) : IsDeltaSet G S' :=
  isDeltaSet_iff.mpr fun v hv ↦
    (hS.ncard_neighborSet_le (hsub hv)).trans (Nat.sub_le_sub_left (Set.ncard_le_ncard hsub) _)

/-- If `S ⊆ W` is a $\delta$-set in `G.induce W`, then `S` is a $\delta$-set in `G`. -/
theorem IsDeltaSet.of_induce {G : SimpleGraph V} {W S : Set V} (hSW : S ⊆ W)
    (h : IsDeltaSet (G.induce W) (Subtype.val ⁻¹' S)) : IsDeltaSet G S := by
  rw [isDeltaSet_iff]
  intro v hv
  have hS : ((Subtype.val : W → V) ⁻¹' S).ncard = S.ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.coe_injective,
      Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hSW]
  have hsplit : ((G.induce W).neighborSet ⟨v, hSW hv⟩).ncard +
      (W \ G.neighborSet v).ncard = Nat.card W := by
    rw [← ncard_inducedNeighborSet_eq_ncard_neighborSet_induce G W ⟨v, hSW hv⟩,
      inducedNeighborSet_def, Set.inter_comm, Set.ncard_inter_add_ncard_sdiff_eq_ncard,
      Nat.card_coe_set_eq]
  have hsub : (W \ G.neighborSet v).ncard ≤ (G.neighborSet v)ᶜ.ncard :=
    Set.ncard_le_ncard fun _ hx ↦ hx.2
  have hcompl := Set.ncard_compl (G.neighborSet v)
  have hdelta := h.ncard_le_card_sub_ncard_neighborSet (v := ⟨v, hSW hv⟩) hv
  have hneigh : (G.neighborSet v).ncard ≤ Nat.card V := Set.ncard_le_card (G.neighborSet v)
  omega

/-- Every neighbor of a vertex `v` in an independent set `S` lies in `Sᶜ`. -/
theorem IsIndepSet.neighborSet_subset_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) {v : V} (hv : v ∈ S) :
    G.neighborSet v ⊆ Sᶜ :=
  fun _ hadj hu ↦ hS hv hu (G.ne_of_adj hadj) hadj

/-- Every independent set in a finite graph is a $\delta$-set. -/
theorem IsIndepSet.isDeltaSet {G : SimpleGraph V} {S : Set V} (hS : G.IsIndepSet S) :
    IsDeltaSet G S := by
  rw [isDeltaSet_iff]
  intro v hv
  have hle : (G.neighborSet v).ncard ≤ Sᶜ.ncard :=
    Set.ncard_le_ncard (IsIndepSet.neighborSet_subset_compl hS hv)
  rw [Set.ncard_compl S] at hle
  exact hle

/-- If every vertex in `Sᶜ` has at most `S.ncard` neighbors, then `Sᶜ` is a $\delta$-set. -/
theorem isDeltaSet_compl_of_forall_ncard_neighborSet_le {G : SimpleGraph V} {S : Set V}
    (h : ∀ v ∈ Sᶜ, (G.neighborSet v).ncard ≤ S.ncard) :
    IsDeltaSet G Sᶜ := by
  rw [isDeltaSet_iff]
  intro v hv
  have hcompl : Nat.card V - Sᶜ.ncard = S.ncard := by
    simpa only [compl_compl] using (Set.ncard_compl Sᶜ).symm
  rw [hcompl]
  exact h v hv

/-- Every subset of `V` is a $\delta$-set in the edgeless graph `⊥`. -/
theorem isDeltaSet_bot (S : Set V) : IsDeltaSet (⊥ : SimpleGraph V) S :=
  isDeltaSet_iff.mpr fun _ _ ↦ by simp

/-- On a nontrivial finite vertex type `V`, `Set.univ` is not a $\delta$-set in the complete
graph `⊤`. -/
theorem not_isDeltaSet_univ_top [Nontrivial V] :
    ¬ IsDeltaSet (⊤ : SimpleGraph V) Set.univ := by
  rw [isDeltaSet_univ_iff]
  intro h
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := (top_adj u v).mpr huv
  rw [h] at hadj
  exact hadj

/-- A subset `S ⊆ V` is a $\delta$-set in the complete graph `⊤` if and only if `S.ncard ≤ 1`. -/
theorem isDeltaSet_top_iff {S : Set V} :
    IsDeltaSet (⊤ : SimpleGraph V) S ↔ S.ncard ≤ 1 := by
  rw [isDeltaSet_iff]
  refine ⟨fun h ↦ ?_, fun h v _ ↦ ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · have hpos : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨⟨v⟩, inferInstance⟩
      have hdelta := h v hv
      have hcard : S.ncard ≤ Nat.card V := Set.ncard_le_card S
      rw [neighborSet_top, Set.ncard_compl {v}, Set.ncard_singleton] at hdelta
      omega
  · simpa [neighborSet_top] using Nat.sub_le_sub_left h (Nat.card V)

/-- Neighbor-set sum over a $\delta$-set `S` is at most `S.ncard * (Nat.card V - S.ncard)`. -/
theorem IsDeltaSet.sum_ncard_neighborSet_le {G : SimpleGraph V} {S : Set V} [Fintype S]
    (hS : IsDeltaSet G S) :
    (∑ v : S, (G.neighborSet v.val).ncard) ≤ S.ncard * (Nat.card V - S.ncard) :=
  (Finset.sum_le_sum fun v _ ↦ hS.ncard_neighborSet_le v.property).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]

end DefAndCore

section IsoAndFinset

variable {V W : Type*}

/-- Graph isomorphisms preserve and reflect $\delta$-sets under direct image. -/
theorem Iso.isDeltaSet_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsDeltaSet H (e '' S) ↔ IsDeltaSet G S := by
  simp only [PaperLib.SimpleGraph.isDeltaSet_iff]
  have hcard : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  have hS : (e '' S).ncard = S.ncard := Set.ncard_image_of_injective S e.injective
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · have hw := h (e v) ⟨v, hv, rfl⟩
    rw [← e.image_neighborSet, Set.ncard_image_of_injective _ e.injective, hcard, hS] at hw
    exact hw
  · rcases hw with ⟨v, hv, rfl⟩
    rw [← e.image_neighborSet, Set.ncard_image_of_injective _ e.injective, hcard, hS]
    exact h v hv

/-- Degree characterization of $\delta$-sets for a `Finset` on a `Fintype` vertex set with
decidable adjacency. -/
theorem isDeltaSet_coe_finset_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} :
    IsDeltaSet G (S : Set V) ↔ ∀ v ∈ S, G.degree v ≤ Fintype.card V - S.card := by
  simp only [isDeltaSet_iff, Finset.mem_coe, ncard_neighborSet,
    Nat.card_eq_fintype_card, Set.ncard_coe_finset]

/-- Every vertex `v ∈ S` in a $\delta$-set `S` has degree at most `Fintype.card V - S.ncard`. -/
theorem IsDeltaSet.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} (hS : IsDeltaSet G S) {v : V} (hv : v ∈ S) :
    G.degree v ≤ Fintype.card V - S.ncard := by
  simpa only [ncard_neighborSet, Nat.card_eq_fintype_card] using hS.ncard_neighborSet_le hv

/-- The degree sum over a $\delta$-set `S` is at most `S.card * (Fintype.card V - S.card)`. -/
theorem IsDeltaSet.sum_degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : IsDeltaSet G (S : Set V)) :
    (∑ v ∈ S, G.degree v) ≤ S.card * (Fintype.card V - S.card) :=
  (Finset.sum_le_sum fun v hv ↦ isDeltaSet_coe_finset_iff.mp hS v hv).trans_eq <| by simp

/-- If `G.maxDegree ≤ S.ncard`, then `Sᶜ` is a $\delta$-set in `G`. -/
theorem isDeltaSet_compl_of_maxDegree_le_ncard [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} (hS : G.maxDegree ≤ S.ncard) :
    IsDeltaSet G Sᶜ :=
  isDeltaSet_compl_of_forall_ncard_neighborSet_le fun v _ ↦ by
    rw [ncard_neighborSet]
    exact (G.degree_le_maxDegree v).trans hS

/-- If `G.maxDegree ≤ S.card` for a `Finset V`, then `Finset.univ \ S` is a $\delta$-set in
`G`. -/
theorem isDeltaSet_univ_sdiff_of_maxDegree_le_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hS : G.maxDegree ≤ S.card) :
    IsDeltaSet G ((Finset.univ \ S : Finset V) : Set V) := by
  have hcoe : ((Finset.univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
    simp [Set.compl_eq_univ_sdiff]
  rw [hcoe]
  exact isDeltaSet_compl_of_maxDegree_le_ncard (by simpa using hS)

/-- Concrete positive witness: `Set.univ` is a $\delta$-set in `⊥ : SimpleGraph (Fin 3)`. -/
theorem isDeltaSet_univ_bot_fin_three :
    IsDeltaSet (⊥ : SimpleGraph (Fin 3)) Set.univ :=
  isDeltaSet_bot _

/-- Concrete negative witness: `Set.univ` is not a $\delta$-set in `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isDeltaSet_univ_top_fin_three :
    ¬ IsDeltaSet (⊤ : SimpleGraph (Fin 3)) Set.univ :=
  not_isDeltaSet_univ_top

end IsoAndFinset

end DeltaSet

section GeneralizedMultipartite

open Function

/-! ### Generalized $r$-partite graphs and generalized chromatic number $\varphi(G)$ -/

section IndepBridge

variable {V : Type*}

/-- A graph is `r`-colorable if and only if its vertex set admits a partition into `r`
(possibly empty) pairwise disjoint independent sets. -/
theorem exists_isIndepSet_partition_iff_colorable (G : SimpleGraph V) (r : ℕ) :
    (∃ P : Fin r → Set V, (∀ i, G.IsIndepSet (P i)) ∧ Pairwise (Disjoint on P) ∧
      (⋃ i, P i) = Set.univ) ↔ G.Colorable r := by
  classical
  refine ⟨fun ⟨P, hI, _, hunion⟩ ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · have hmem : ∀ v : V, ∃ i : Fin r, v ∈ P i := fun v ↦
      Set.mem_iUnion.mp (hunion ▸ Set.mem_univ v)
    refine ⟨Coloring.mk (fun v ↦ (hmem v).choose) fun {u v} hadj heq ↦ ?_⟩
    have hu : u ∈ P (hmem u).choose := (hmem u).choose_spec
    have hv : v ∈ P (hmem u).choose := heq ▸ (hmem v).choose_spec
    exact hI _ hu hv (G.ne_of_adj hadj) hadj
  · refine ⟨fun i ↦ C.colorClass i, fun i ↦ C.isIndepSet_colorClass i, fun i j hij ↦ ?_, ?_⟩
    · rw [Function.onFun, Set.disjoint_left]
      intro v hvi hvj
      exact hij (hvi.symm.trans hvj)
    · ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨C v, C.mem_colorClass v⟩

end IndepBridge

section Defs

/-- A family `P : ι → Set V` is a generalized partition of `G` if every part `P i` is a
$\delta$-set in `G`, the parts are pairwise disjoint, and their union is `Set.univ`. -/
@[expose]
def IsGeneralizedPartition {V : Type*} [Finite V] (G : SimpleGraph V) {ι : Type*}
    (P : ι → Set V) : Prop :=
  (∀ i, IsDeltaSet G (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ

/-- A finite simple graph `G` is generalized `r`-partite if its vertex set admits a generalized
partition indexed by `Fin r`. -/
@[expose]
def IsGeneralizedRPartite {V : Type*} [Finite V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ P : Fin r → Set V, IsGeneralizedPartition G P

/-- The generalized chromatic (or generalized multipartite) number $\varphi(G)$, defined as the
minimum integer `r : ℕ` such that `G` is generalized `r`-partite. -/
noncomputable def genPartiteNum {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {r : ℕ | IsGeneralizedRPartite G r}

end Defs

section Core

variable {V : Type*} [Finite V]

/-- Definitional expansion of `PaperLib.SimpleGraph.IsGeneralizedPartition`. -/
lemma isGeneralizedPartition_def (G : SimpleGraph V) {ι : Type*} (P : ι → Set V) :
    IsGeneralizedPartition G P =
      ((∀ i, IsDeltaSet G (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsGeneralizedPartition`. -/
@[grind =]
theorem isGeneralizedPartition_iff {G : SimpleGraph V} {ι : Type*} {P : ι → Set V} :
    IsGeneralizedPartition G P ↔
      (∀ i, IsDeltaSet G (P i)) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ :=
  Iff.rfl

/-- Every part of a generalized partition is a $\delta$-set in `G`. -/
theorem IsGeneralizedPartition.isDeltaSet {G : SimpleGraph V} {ι : Type*} {P : ι → Set V}
    (h : IsGeneralizedPartition G P) (i : ι) : IsDeltaSet G (P i) :=
  h.1 i

/-- The parts of a generalized partition are pairwise disjoint. -/
theorem IsGeneralizedPartition.pairwise_disjoint {G : SimpleGraph V} {ι : Type*} {P : ι → Set V}
    (h : IsGeneralizedPartition G P) : Pairwise (Disjoint on P) :=
  h.2.1

/-- The parts of a generalized partition cover `Set.univ`. -/
theorem IsGeneralizedPartition.iUnion_eq {G : SimpleGraph V} {ι : Type*} {P : ι → Set V}
    (h : IsGeneralizedPartition G P) : (⋃ i, P i) = Set.univ :=
  h.2.2

/-- The cardinalities of the parts of a finite generalized partition sum to `Nat.card V`. -/
theorem IsGeneralizedPartition.sum_ncard_eq {G : SimpleGraph V} {ι : Type*} [Fintype ι]
    {P : ι → Set V} (h : IsGeneralizedPartition G P) :
    ∑ i : ι, (P i).ncard = Nat.card V := by
  classical
  have hsum : ∀ s : Finset ι, (⋃ i ∈ s, P i).ncard = ∑ i ∈ s, (P i).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has, Set.ncard_union_eq, ih]
      refine Set.disjoint_iUnion₂_right.mpr fun b hbs ↦ h.pairwise_disjoint ?_
      rintro rfl
      exact has hbs
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), P i) = Set.univ := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using h.iUnion_eq
  rw [← hsum Finset.univ, huniv, Set.ncard_univ]

/-- Passing to a subgraph preserves generalized partitions. -/
theorem IsGeneralizedPartition.anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    {ι : Type*} {P : ι → Set V} (hP : IsGeneralizedPartition G₂ P) :
    IsGeneralizedPartition G₁ P :=
  ⟨fun i ↦ (hP.isDeltaSet i).anti_graph hle, hP.pairwise_disjoint, hP.iUnion_eq⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.IsGeneralizedRPartite`. -/
lemma isGeneralizedRPartite_def (G : SimpleGraph V) (r : ℕ) :
    IsGeneralizedRPartite G r = (∃ P : Fin r → Set V, IsGeneralizedPartition G P) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsGeneralizedRPartite`. -/
@[grind =]
theorem isGeneralizedRPartite_iff {G : SimpleGraph V} {r : ℕ} :
    IsGeneralizedRPartite G r ↔ ∃ P : Fin r → Set V, IsGeneralizedPartition G P :=
  Iff.rfl

/-- Generalized `r`-partiteness is monotone in `r`. -/
theorem IsGeneralizedRPartite.mono {G : SimpleGraph V} {r s : ℕ} (hrs : r ≤ s)
    (h : IsGeneralizedRPartite G r) : IsGeneralizedRPartite G s := by
  obtain ⟨P, hP⟩ := h
  let Q : Fin s → Set V := fun i ↦ if hi : i.val < r then P ⟨i.val, hi⟩ else ∅
  refine ⟨Q, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · dsimp [Q]
    split_ifs with hi
    · exact hP.isDeltaSet ⟨i.val, hi⟩
    · exact isDeltaSet_empty G
  · dsimp [Function.onFun, Q]
    split_ifs with hi hj
    · exact hP.pairwise_disjoint (fun heq ↦ hij (Fin.ext (Fin.mk.inj heq)))
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ ?_
    have hv : v ∈ ⋃ i : Fin r, P i := hP.iUnion_eq ▸ Set.mem_univ v
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    refine Set.mem_iUnion.mpr ⟨⟨i.val, lt_of_lt_of_le i.isLt hrs⟩, ?_⟩
    simpa [Q, i.isLt] using hi

/-- `G` is generalized `0`-partite if and only if the vertex type `V` is empty. -/
theorem isGeneralizedRPartite_zero_iff {G : SimpleGraph V} :
    IsGeneralizedRPartite G 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_, ?_⟩⟩
  · have hv : v ∈ ⋃ i : Fin 0, P i := hP.iUnion_eq ▸ Set.mem_univ v
    obtain ⟨i, -⟩ := Set.mem_iUnion.mp hv
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · exact Set.eq_univ_iff_forall.mpr isEmptyElim

/-- Every finite graph `G` is generalized `(Nat.card V)`-partite via singleton parts. -/
theorem isGeneralizedRPartite_natCard (G : SimpleGraph V) :
    IsGeneralizedRPartite G (Nat.card V) := by
  let _ := Fintype.ofFinite V
  let e : V ≃ Fin (Nat.card V) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  refine ⟨fun i ↦ {e.symm i}, fun i ↦ isDeltaSet_singleton G (e.symm i), fun i j hij ↦ ?_, ?_⟩
  · exact Set.disjoint_singleton.mpr (e.symm.injective.ne hij)
  · refine Set.eq_univ_iff_forall.mpr fun v ↦ Set.mem_iUnion.mpr ⟨e v, ?_⟩
    simp

/-- The set of `r : ℕ` for which `G` is generalized `r`-partite is nonempty. -/
theorem nonempty_isGeneralizedRPartite (G : SimpleGraph V) :
    {r : ℕ | IsGeneralizedRPartite G r}.Nonempty :=
  ⟨Nat.card V, isGeneralizedRPartite_natCard G⟩

/-- Passing to a subgraph preserves generalized `r`-partiteness. -/
theorem IsGeneralizedRPartite.anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {r : ℕ}
    (h : IsGeneralizedRPartite G₂ r) : IsGeneralizedRPartite G₁ r :=
  let ⟨P, hP⟩ := h
  ⟨P, hP.anti_graph hle⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.genPartiteNum`. -/
lemma genPartiteNum_def (G : SimpleGraph V) :
    genPartiteNum G = sInf {r : ℕ | IsGeneralizedRPartite G r} := by
  unfold genPartiteNum
  rfl

/-- Every finite graph `G` is generalized `genPartiteNum G`-partite. -/
theorem isGeneralizedRPartite_genPartiteNum (G : SimpleGraph V) :
    IsGeneralizedRPartite G (genPartiteNum G) :=
  Nat.sInf_mem (nonempty_isGeneralizedRPartite G)

/-- If `G` is generalized `r`-partite, then `genPartiteNum G ≤ r`. -/
theorem genPartiteNum_le_of_isGeneralizedRPartite {G : SimpleGraph V} {r : ℕ}
    (h : IsGeneralizedRPartite G r) : genPartiteNum G ≤ r :=
  Nat.sInf_le h

/-- `genPartiteNum G ≤ r` if and only if `G` is generalized `r`-partite. -/
@[simp]
theorem genPartiteNum_le_iff {G : SimpleGraph V} {r : ℕ} :
    genPartiteNum G ≤ r ↔ IsGeneralizedRPartite G r :=
  ⟨fun h ↦ (isGeneralizedRPartite_genPartiteNum G).mono h,
    genPartiteNum_le_of_isGeneralizedRPartite⟩

/-- Lower-bound characterization of `PaperLib.SimpleGraph.genPartiteNum`. -/
theorem le_genPartiteNum_iff {G : SimpleGraph V} {r : ℕ} :
    r ≤ genPartiteNum G ↔ ∀ k, IsGeneralizedRPartite G k → r ≤ k :=
  ⟨fun h _ hk ↦ h.trans (genPartiteNum_le_of_isGeneralizedRPartite hk),
    fun h ↦ h (genPartiteNum G) (isGeneralizedRPartite_genPartiteNum G)⟩

/-- `genPartiteNum G = 0` if and only if `V` is empty. -/
@[simp]
theorem genPartiteNum_eq_zero_iff {G : SimpleGraph V} :
    genPartiteNum G = 0 ↔ IsEmpty V := by
  rw [← Nat.le_zero, genPartiteNum_le_iff, isGeneralizedRPartite_zero_iff]

/-- On a nonempty finite vertex type, `0 < genPartiteNum G`. -/
theorem genPartiteNum_pos [Nonempty V] (G : SimpleGraph V) : 0 < genPartiteNum G :=
  Nat.pos_of_ne_zero (mt genPartiteNum_eq_zero_iff.mp (not_isEmpty_iff.mpr ‹_›))

/-- On an empty vertex type, `genPartiteNum G = 0`. -/
theorem genPartiteNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : genPartiteNum G = 0 :=
  genPartiteNum_eq_zero_iff.mpr ‹_›

/-- `genPartiteNum G` is at most `Nat.card V`. -/
theorem genPartiteNum_le_natCard (G : SimpleGraph V) : genPartiteNum G ≤ Nat.card V :=
  genPartiteNum_le_of_isGeneralizedRPartite (isGeneralizedRPartite_natCard G)

/-- `genPartiteNum` is monotone with respect to graph inclusion `G₁ ≤ G₂`. -/
theorem genPartiteNum_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    genPartiteNum G₁ ≤ genPartiteNum G₂ :=
  genPartiteNum_le_of_isGeneralizedRPartite
    ((isGeneralizedRPartite_genPartiteNum G₂).anti_graph hle)

/-- Every `r`-colorable finite graph is generalized `r`-partite. -/
theorem Colorable.isGeneralizedRPartite {G : SimpleGraph V} {r : ℕ} (h : G.Colorable r) :
    IsGeneralizedRPartite G r := by
  obtain ⟨P, hI, hdisj, hunion⟩ := (exists_isIndepSet_partition_iff_colorable G r).mpr h
  exact ⟨P, fun i ↦ IsIndepSet.isDeltaSet (hI i), hdisj, hunion⟩

/-- Every `r`-partitionable finite graph is generalized `r`-partite. -/
theorem Partitionable.isGeneralizedRPartite {G : SimpleGraph V} {r : ℕ} (h : G.Partitionable r) :
    IsGeneralizedRPartite G r :=
  Colorable.isGeneralizedRPartite (partitionable_iff_colorable.mp h)

/-- Every `r`-colorable finite graph satisfies `genPartiteNum G ≤ r`. -/
theorem Colorable.genPartiteNum_le {G : SimpleGraph V} {r : ℕ} (h : G.Colorable r) :
    genPartiteNum G ≤ r :=
  genPartiteNum_le_of_isGeneralizedRPartite (Colorable.isGeneralizedRPartite h)

/-- Every `r`-partitionable finite graph satisfies `genPartiteNum G ≤ r`. -/
theorem Partitionable.genPartiteNum_le {G : SimpleGraph V} {r : ℕ} (h : G.Partitionable r) :
    genPartiteNum G ≤ r :=
  genPartiteNum_le_of_isGeneralizedRPartite (Partitionable.isGeneralizedRPartite h)

/-- The edgeless graph `⊥` on any finite vertex type is generalized `1`-partite. -/
theorem isGeneralizedRPartite_bot : IsGeneralizedRPartite (⊥ : SimpleGraph V) 1 :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ isDeltaSet_bot _, Subsingleton.pairwise, Set.iUnion_const Set.univ⟩

/-- The generalized chromatic number of `⊥` on any nonempty finite vertex type is `1`. -/
@[simp]
theorem genPartiteNum_bot [Nonempty V] : genPartiteNum (⊥ : SimpleGraph V) = 1 :=
  le_antisymm (genPartiteNum_le_of_isGeneralizedRPartite isGeneralizedRPartite_bot)
    (genPartiteNum_pos ⊥)

/-- `G` is generalized `1`-partite if and only if `G = ⊥`. -/
theorem isGeneralizedRPartite_one_iff {G : SimpleGraph V} :
    IsGeneralizedRPartite G 1 ↔ G = ⊥ := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun h ↦ h ▸ isGeneralizedRPartite_bot⟩
  rw [← isDeltaSet_univ_iff]
  have huniv : P 0 = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
    simpa using (hP.iUnion_eq ▸ Set.mem_univ v : v ∈ ⋃ i : Fin 1, P i)
  exact huniv ▸ hP.isDeltaSet 0

/-- On a nonempty finite vertex type, `genPartiteNum G = 1` if and only if `G = ⊥`. -/
theorem genPartiteNum_eq_one_iff [Nonempty V] {G : SimpleGraph V} :
    genPartiteNum G = 1 ↔ G = ⊥ := by
  have hpos : 0 < genPartiteNum G := genPartiteNum_pos G
  rw [← isGeneralizedRPartite_one_iff, ← genPartiteNum_le_iff]
  omega

/-- The complete graph `⊤` on a finite vertex type `V` is generalized `r`-partite if and only if
`Nat.card V ≤ r`. -/
theorem isGeneralizedRPartite_top_iff {r : ℕ} :
    IsGeneralizedRPartite (⊤ : SimpleGraph V) r ↔ Nat.card V ≤ r := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun h ↦ (isGeneralizedRPartite_natCard ⊤).mono h⟩
  have hle : ∀ i : Fin r, (P i).ncard ≤ 1 := by
    intro i
    rcases (P i).eq_empty_or_nonempty with hpi | ⟨v, hv⟩
    · simp [hpi]
    · have hdelta := (hP.isDeltaSet i).ncard_neighborSet_le hv
      have hpos : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨⟨v⟩, inferInstance⟩
      have hneigh : ((⊤ : SimpleGraph V).neighborSet v).ncard = Nat.card V - 1 := by
        simp [neighborSet_top]
      rw [hneigh] at hdelta
      have hPcard : (P i).ncard ≤ Nat.card V := Set.ncard_le_card (P i)
      omega
  calc
    Nat.card V = ∑ i : Fin r, (P i).ncard := hP.sum_ncard_eq.symm
    _ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = r := by simp

/-- The generalized chromatic number of the complete graph `⊤` on `V` equals `Nat.card V`. -/
@[simp]
theorem genPartiteNum_top : genPartiteNum (⊤ : SimpleGraph V) = Nat.card V :=
  le_antisymm (genPartiteNum_le_natCard ⊤)
    (isGeneralizedRPartite_top_iff.mp (isGeneralizedRPartite_genPartiteNum (⊤ : SimpleGraph V)))

/-- For `r < Nat.card V`, the complete graph `⊤` is not generalized `r`-partite. -/
theorem not_isGeneralizedRPartite_top_of_lt {r : ℕ} (hr : r < Nat.card V) :
    ¬ IsGeneralizedRPartite (⊤ : SimpleGraph V) r := by
  rw [isGeneralizedRPartite_top_iff]
  omega

end Core

section Iso

variable {V W : Type*} [Finite V] [Finite W]

/-- Graph isomorphisms preserve and reflect generalized partitions under direct image. -/
theorem Iso.isGeneralizedPartition_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ι : Type*} (P : ι → Set V) :
    IsGeneralizedPartition H (fun i ↦ e '' P i) ↔ IsGeneralizedPartition G P := by
  simp only [PaperLib.SimpleGraph.isGeneralizedPartition_iff]
  refine and_congr (forall_congr' fun i ↦ Iso.isDeltaSet_iff e (P i)) (and_congr ?_ ?_)
  · refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
    · exact (Set.disjoint_image_iff e.injective).mp (h hij)
    · exact (Set.disjoint_image_iff e.injective).mpr (h hij)
  · rw [← Set.image_iUnion, ← Function.Surjective.range_eq e.surjective, ← Set.image_univ]
    exact (Set.image_injective.mpr e.injective).eq_iff

/-- Graph isomorphisms preserve and reflect generalized `r`-partiteness. -/
theorem Iso.isGeneralizedRPartite_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    IsGeneralizedRPartite H r ↔ IsGeneralizedRPartite G r := by
  refine ⟨fun ⟨Q, hQ⟩ ↦ ⟨fun i ↦ e.symm '' Q i, ?_⟩,
    fun ⟨P, hP⟩ ↦ ⟨fun i ↦ e '' P i, (Iso.isGeneralizedPartition_iff e P).mpr hP⟩⟩
  exact (Iso.isGeneralizedPartition_iff e.symm Q).mpr hQ

/-- Graph isomorphisms preserve the generalized chromatic number `genPartiteNum`. -/
theorem Iso.genPartiteNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    genPartiteNum G = genPartiteNum H := by
  apply le_antisymm
  · rw [genPartiteNum_le_iff, ← Iso.isGeneralizedRPartite_iff e]
    exact isGeneralizedRPartite_genPartiteNum H
  · rw [genPartiteNum_le_iff, Iso.isGeneralizedRPartite_iff e]
    exact isGeneralizedRPartite_genPartiteNum G

end Iso

end GeneralizedMultipartite

end PaperLib.SimpleGraph
