module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism.Basic
public import TauCeti.Combinatorics.Graph.Isomorphism.Subgraph
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Graph.Union

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Simple

/-!
# Multigraph Matching Enumeration and the Hosoya Index

This module develops matching enumeration and the topological Hosoya index `Z(G)` directly on
Mathlib's multigraph carrier `Graph α β`, where self-loops and parallel edges retain distinct
edge identities (`Graph.IsMatching`).

## Main declarations

* `Graph.matchingSet`, `Graph.edgeMatchingSet`, `Graph.satMatchingSet`: the sets of all
  matchings, `k`-edge matchings, and `v`-saturating matchings of `G : Graph α β`.
* `Graph.hosoyaIndex`, `Graph.edgeMatchingCount`, `Graph.satHosoyaIndex`: the Hosoya index
  `Z(G)`, the `k`-matching count `p(G, k)`, and the vertex-saturated matching count
  `Z_{\mathrm{sat}}(G, v)` defined via `Set.ncard`.
* `Graph.one_le_hosoyaIndex`, `Graph.hosoyaIndex_eq_sum_edgeMatchingCount`,
  `Graph.hosoyaIndex_noEdge`, `Graph.hosoyaIndex_bot`, `Graph.hosoyaIndex_bouquet`,
  `Graph.hosoyaIndex_banana`, `Graph.hosoyaIndex_mono`, `Graph.Iso.hosoyaIndex_eq`,
  `Graph.Iso.edgeMatchingCount_eq`, `Graph.Iso.satHosoyaIndex_eq`: positivity, size-graded
  expansion, elementary graph evaluations, subgraph monotonicity, and isomorphism invariance.
* `Graph.ofSimpleGraph_edgeMatchingCount`, `Graph.ofSimpleGraph_hosoyaIndex`: identification
  with `SimpleGraph.edgeMatchingCount` and `SimpleGraph.hosoyaIndex` on finite simple graphs.
* `Graph.hosoyaIndex_deleteEdges_singleton`,
  `Graph.hosoyaIndex_deleteEdges_singleton_of_loopless`,
  `Graph.hosoyaIndex_deleteEdges_singleton_of_isLoopAt`,
  `Graph.hosoyaIndex_deleteEdges_linkBundle`: deletion recurrences for single non-loop edges,
  self-loops, and parallel link bundles `G.linkEdgeSet u v`.
* `Graph.hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex`,
  `Graph.satHosoyaIndex_eq_sum_incidenceSet`,
  `Graph.hosoyaIndex_eq_deleteVerts_add_sum_neighbors`: vertex-saturation splitting and
  multiplicity-weighted neighbor summation.

## References

* Takao Komatsu, *Asymmetric Circular Graph with Hosoya Index and Negative Continued Fractions*,
  arXiv:2105.08277 (2021) (source licensed under CC0 1.0).
-/

public section

open Set
open scoped Graph Finset

universe u v

namespace Graph

/-! ### 1. Multigraph Matching Sets and Hosoya Counts -/

section Defs

variable {α : Type u} {β : Type v}

/-- The set of all matchings of a multigraph `G`, viewed as subsets of actual edges `E(G)`. -/
def matchingSet (G : Graph α β) : Set (Set E(G)) :=
  {M | G.IsMatching M}

/-- Unfolding characterization of `Graph.matchingSet`. -/
theorem matchingSet_def (G : Graph α β) : G.matchingSet = {M | G.IsMatching M} := (rfl)

/-- Membership in `G.matchingSet` is equivalent to `G.IsMatching M`. -/
@[simp, grind =]
theorem mem_matchingSet_iff (G : Graph α β) (M : Set E(G)) :
    M ∈ G.matchingSet ↔ G.IsMatching M := Iff.rfl

/-- The empty edge subset belongs to `G.matchingSet`. -/
theorem empty_mem_matchingSet (G : Graph α β) : (∅ : Set E(G)) ∈ G.matchingSet :=
  G.isMatching_empty

/-- When `E(G)` is finite, `G.matchingSet` is finite. -/
theorem finite_matchingSet (G : Graph α β) [Finite E(G)] : G.matchingSet.Finite :=
  Set.toFinite G.matchingSet

/-- The set of all `k`-edge matchings of a multigraph `G`. -/
def edgeMatchingSet (G : Graph α β) (k : ℕ) : Set (Set E(G)) :=
  {M | G.IsMatching M ∧ M.ncard = k}

/-- Unfolding characterization of `Graph.edgeMatchingSet`. -/
theorem edgeMatchingSet_def (G : Graph α β) (k : ℕ) :
    G.edgeMatchingSet k = {M | G.IsMatching M ∧ M.ncard = k} := (rfl)

/-- Membership in `G.edgeMatchingSet k` is equivalent to `G.IsMatching M ∧ M.ncard = k`. -/
@[simp, grind =]
theorem mem_edgeMatchingSet_iff (G : Graph α β) (k : ℕ) (M : Set E(G)) :
    M ∈ G.edgeMatchingSet k ↔ G.IsMatching M ∧ M.ncard = k := Iff.rfl

/-- Every `k`-edge matching belongs to `G.matchingSet`. -/
theorem edgeMatchingSet_subset_matchingSet (G : Graph α β) (k : ℕ) :
    G.edgeMatchingSet k ⊆ G.matchingSet :=
  fun _ h ↦ h.1

/-- When `E(G)` is finite, `G.edgeMatchingSet k` is finite. -/
theorem finite_edgeMatchingSet (G : Graph α β) [Finite E(G)] (k : ℕ) :
    (G.edgeMatchingSet k).Finite :=
  G.finite_matchingSet.subset (G.edgeMatchingSet_subset_matchingSet k)

/-- The set of all matchings of `G` saturating the vertex `v`. -/
def satMatchingSet (G : Graph α β) (v : α) : Set (Set E(G)) :=
  {M | G.IsMatching M ∧ ∃ e ∈ M, G.Inc e.val v}

/-- Unfolding characterization of `Graph.satMatchingSet`. -/
theorem satMatchingSet_def (G : Graph α β) (v : α) :
    G.satMatchingSet v = {M | G.IsMatching M ∧ ∃ e ∈ M, G.Inc e.val v} := (rfl)

/-- Membership in `G.satMatchingSet v` is equivalent to
`G.IsMatching M ∧ ∃ e ∈ M, G.Inc e.val v`. -/
@[simp, grind =]
theorem mem_satMatchingSet_iff (G : Graph α β) (v : α) (M : Set E(G)) :
    M ∈ G.satMatchingSet v ↔ G.IsMatching M ∧ ∃ e ∈ M, G.Inc e.val v := Iff.rfl

/-- Every `v`-saturating matching belongs to `G.matchingSet`. -/
theorem satMatchingSet_subset_matchingSet (G : Graph α β) (v : α) :
    G.satMatchingSet v ⊆ G.matchingSet :=
  fun _ h ↦ h.1

/-- When `E(G)` is finite, `G.satMatchingSet v` is finite. -/
theorem finite_satMatchingSet (G : Graph α β) [Finite E(G)] (v : α) :
    (G.satMatchingSet v).Finite :=
  G.finite_matchingSet.subset (G.satMatchingSet_subset_matchingSet v)

/-- The **Hosoya index** `Z(G)` of a multigraph `G`, counting all matchings via `Set.ncard`. -/
noncomputable def hosoyaIndex (G : Graph α β) : ℕ :=
  G.matchingSet.ncard

/-- Unfolding characterization of `Graph.hosoyaIndex`. -/
theorem hosoyaIndex_def (G : Graph α β) : G.hosoyaIndex = G.matchingSet.ncard := (rfl)

/-- The **`k`-matching count** `p(G, k)` of a multigraph `G`, counting `k`-edge matchings via
`Set.ncard`. -/
noncomputable def edgeMatchingCount (G : Graph α β) (k : ℕ) : ℕ :=
  (G.edgeMatchingSet k).ncard

/-- Unfolding characterization of `Graph.edgeMatchingCount`. -/
theorem edgeMatchingCount_def (G : Graph α β) (k : ℕ) :
    G.edgeMatchingCount k = (G.edgeMatchingSet k).ncard := (rfl)

/-- The **vertex-saturated matching count** `Z_{\mathrm{sat}}(G, v)` of a multigraph `G` at `v`,
counting matchings containing an edge incident to `v`. -/
noncomputable def satHosoyaIndex (G : Graph α β) (v : α) : ℕ :=
  (G.satMatchingSet v).ncard

/-- Unfolding characterization of `Graph.satHosoyaIndex`. -/
theorem satHosoyaIndex_def (G : Graph α β) (v : α) :
    G.satHosoyaIndex v = (G.satMatchingSet v).ncard := (rfl)

end Defs

/-! ### 2. Basic Properties, Elementary Evaluations, Monotonicity, and Isomorphism -/

section BasicProps

variable {α : Type u} {β : Type v}

/-- Every finite-edge multigraph has at least one matching (namely `∅`), so `1 ≤ Z(G)`. -/
theorem one_le_hosoyaIndex (G : Graph α β) [Finite E(G)] : 1 ≤ G.hosoyaIndex :=
  (Set.ncard_pos G.finite_matchingSet).mpr ⟨∅, G.empty_mem_matchingSet⟩

/-- Positivity of `Graph.hosoyaIndex` on finite-edge multigraphs. -/
theorem hosoyaIndex_pos (G : Graph α β) [Finite E(G)] : 0 < G.hosoyaIndex :=
  G.one_le_hosoyaIndex

/-- The unique `0`-edge matching of a finite-edge multigraph is `∅`, so `p(G, 0) = 1`. -/
@[simp]
theorem edgeMatchingCount_zero (G : Graph α β) [Finite E(G)] : G.edgeMatchingCount 0 = 1 := by
  have heq : G.edgeMatchingSet 0 = {∅} := by
    ext M
    simp only [mem_edgeMatchingSet_iff, mem_singleton_iff]
    refine ⟨fun ⟨_, h⟩ ↦ (Set.ncard_eq_zero (Set.toFinite M)).mp h, fun h ↦ ?_⟩
    subst h
    exact ⟨G.isMatching_empty, Set.ncard_empty _⟩
  rw [edgeMatchingCount_def, heq, Set.ncard_singleton]

/-- No matching of a finite-edge multigraph can contain more than `E(G).ncard` edges. -/
theorem edgeMatchingCount_eq_zero_of_ncard_lt (G : Graph α β) [Finite E(G)] {k : ℕ}
    (hk : E(G).ncard < k) : G.edgeMatchingCount k = 0 := by
  have hempty : G.edgeMatchingSet k = ∅ := by
    ext M
    simp only [mem_edgeMatchingSet_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hcard
    have hle : M.ncard ≤ E(G).ncard :=
      (Set.ncard_le_ncard (Set.subset_univ M)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_coe_set_eq])
    omega
  rw [edgeMatchingCount_def, hempty, Set.ncard_empty]

/-- Size-graded expansion of the Hosoya index: `Z(G) = ∑_{k = 0}^{|E(G)|} p(G, k)`. -/
theorem hosoyaIndex_eq_sum_edgeMatchingCount (G : Graph α β) [Finite E(G)] :
    G.hosoyaIndex = ∑ k ∈ Finset.range (E(G).ncard + 1), G.edgeMatchingCount k := by
  classical
  have hfin : G.matchingSet.Finite := G.finite_matchingSet
  rw [hosoyaIndex_def, ← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := fun M : Set E(G) ↦ M.ncard)
      (t := Finset.range (E(G).ncard + 1)) fun M _ ↦ by
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        exact (Set.ncard_le_ncard (Set.subset_univ M)).trans_eq
          (by rw [Set.ncard_univ, Nat.card_coe_set_eq])]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [edgeMatchingCount_def, ← Set.Finite.coe_toFinset (G.finite_edgeMatchingSet k),
    Set.ncard_coe_finset]
  congr 1
  ext M
  simp

/-- A vertex outside `V(G)` has no incident edges, so its saturated matching count is `0`. -/
@[simp]
theorem satHosoyaIndex_eq_zero_of_notMem_vertexSet (G : Graph α β) {v : α} (hv : v ∉ V(G)) :
    G.satHosoyaIndex v = 0 := by
  have hempty : G.satMatchingSet v = ∅ := by
    ext M
    simp only [mem_satMatchingSet_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ e _ hinc
    exact hv hinc.vertex_mem
  rw [satHosoyaIndex_def, hempty, Set.ncard_empty]

/-- An edgeless multigraph has Hosoya index `1`. -/
@[simp]
theorem hosoyaIndex_noEdge (X : Set α) (β : Type v) : (Graph.noEdge X β).hosoyaIndex = 1 := by
  have heq : (Graph.noEdge X β).matchingSet = {∅} := by
    ext M
    simp only [mem_matchingSet_iff, mem_singleton_iff]
    refine ⟨fun _ ↦ Set.eq_empty_of_forall_notMem fun e _ ↦ ?_, fun h ↦ h ▸ isMatching_empty _⟩
    have he := e.property
    simp at he
  rw [hosoyaIndex_def, heq, Set.ncard_singleton]

/-- The empty multigraph `⊥` has Hosoya index `1`. -/
@[simp]
theorem hosoyaIndex_bot : (⊥ : Graph α β).hosoyaIndex = 1 :=
  hosoyaIndex_noEdge ∅ β

/-- Every loop bouquet has Hosoya index `1` regardless of the loop set. -/
theorem hosoyaIndex_bouquet (v : α) (F : Set β) : (Graph.bouquet v F).hosoyaIndex = 1 := by
  have heq : (Graph.bouquet v F).matchingSet = {∅} := by
    ext M
    simp only [mem_matchingSet_iff, mem_singleton_iff]
    refine ⟨fun hM ↦ Set.eq_empty_of_forall_notMem fun e heM ↦ ?_, fun h ↦ h ▸ isMatching_empty _⟩
    have hloop : (Graph.bouquet v F).IsLoopAt e.val v := by
      have heF : e.val ∈ F := e.property
      simp [heF]
    exact hM.not_isLoopAt heM v hloop
  rw [hosoyaIndex_def, heq, Set.ncard_singleton]

/-- A loop bouquet has zero vertex-saturated matchings at every vertex. -/
@[simp]
theorem satHosoyaIndex_bouquet (v : α) (F : Set β) (w : α) :
    (Graph.bouquet v F).satHosoyaIndex w = 0 := by
  have hempty : (Graph.bouquet v F).satMatchingSet w = ∅ := by
    ext M
    simp only [mem_satMatchingSet_iff, mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hM e heM _
    have hloop : (Graph.bouquet v F).IsLoopAt e.val v := by
      have heF : e.val ∈ F := e.property
      simp [heF]
    exact hM.not_isLoopAt heM v hloop
  rw [satHosoyaIndex_def, hempty, Set.ncard_empty]

private lemma banana_matchingSet_eq {u v : α} (huv : u ≠ v) (F : Set β) :
    (Graph.banana u v F).matchingSet =
      insert ∅ ((fun e : E(Graph.banana u v F) ↦ ({e} : Set E(Graph.banana u v F))) '' univ) := by
  ext M
  simp only [mem_matchingSet_iff, mem_insert_iff, mem_image, mem_univ, true_and]
  constructor
  · intro hM
    rcases Set.eq_empty_or_nonempty M with rfl | ⟨e, heM⟩
    · exact Or.inl rfl
    · have hsub : M ⊆ {e} := by
        intro f hfM
        rw [mem_singleton_iff]
        by_contra hfe
        have heu : (Graph.banana u v F).Inc e.val u := by
          have heF : e.val ∈ F := e.property
          simp [heF]
        have hfu : (Graph.banana u v F).Inc f.val u := by
          have hfF : f.val ∈ F := f.property
          simp [hfF]
        exact (isMatching_def.mp hM).2 e heM f hfM (Ne.symm hfe) u ⟨heu, hfu⟩
      exact Or.inr ⟨e, Set.Subset.antisymm (Set.singleton_subset_iff.mpr heM) hsub⟩
  · rintro (rfl | ⟨e, rfl⟩)
    · exact isMatching_empty _
    · rw [isMatching_def]
      refine ⟨fun f _ x hloop ↦ huv (banana_isLoopAt.mp hloop).2.2, fun f hf g hg hfg _ _ ↦ ?_⟩
      rw [mem_singleton_iff] at hf hg
      exact absurd (hf.trans hg.symm) hfg

private lemma banana_satMatchingSet_eq {u v : α} (huv : u ≠ v) (F : Set β) :
    (Graph.banana u v F).satMatchingSet u =
      (fun e : E(Graph.banana u v F) ↦ ({e} : Set E(Graph.banana u v F))) '' Set.univ := by
  ext M
  rw [mem_satMatchingSet_iff, ← mem_matchingSet_iff, banana_matchingSet_eq huv F]
  simp only [mem_insert_iff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨rfl | ⟨e, rfl⟩, ⟨f, hf, _⟩⟩
    · exact absurd hf (Set.notMem_empty f)
    · exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    refine ⟨Or.inr ⟨e, rfl⟩, ⟨e, Set.mem_singleton e, ?_⟩⟩
    have heF : e.val ∈ F := e.property
    simp [heF]

/-- A finite banana graph between distinct vertices `u ≠ v` with edge set `F` has Hosoya index
`1 + F.ncard`. -/
@[simp]
theorem hosoyaIndex_banana {u v : α} (huv : u ≠ v) (F : Set β) [Finite F] :
    (Graph.banana u v F).hosoyaIndex = 1 + F.ncard := by
  have hinj : Function.Injective
      (fun e : E(Graph.banana u v F) ↦ ({e} : Set E(Graph.banana u v F))) :=
    fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
  have hnot : (∅ : Set E(Graph.banana u v F)) ∉
      (fun e : E(Graph.banana u v F) ↦ ({e} : Set E(Graph.banana u v F))) '' Set.univ := by
    rintro ⟨e, -, he⟩
    exact (Set.singleton_nonempty e).ne_empty he
  have hfinE : Finite E(Graph.banana u v F) := by
    rw [edgeSet_banana]
    infer_instance
  rw [hosoyaIndex_def, banana_matchingSet_eq huv F,
    Set.ncard_insert_of_notMem hnot ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_coe_set_eq, edgeSet_banana,
    add_comm]

/-- A finite banana graph between distinct vertices `u ≠ v` has `F.ncard` matchings saturating
`u`. -/
theorem satHosoyaIndex_banana_left {u v : α} (huv : u ≠ v) (F : Set β) [Finite F] :
    (Graph.banana u v F).satHosoyaIndex u = F.ncard := by
  have hinj : Function.Injective
      (fun e : E(Graph.banana u v F) ↦ ({e} : Set E(Graph.banana u v F))) :=
    fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
  have hfinE : Finite E(Graph.banana u v F) := by
    rw [edgeSet_banana]
    infer_instance
  rw [satHosoyaIndex_def, banana_satMatchingSet_eq huv F,
    Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_coe_set_eq, edgeSet_banana]

/-- A finite banana graph between distinct vertices `u ≠ v` has `F.ncard` matchings saturating
`v`. -/
theorem satHosoyaIndex_banana_right {u v : α} (huv : u ≠ v) (F : Set β) [Finite F] :
    (Graph.banana u v F).satHosoyaIndex v = F.ncard := by
  rw [banana_comm]
  exact satHosoyaIndex_banana_left huv.symm F

/-- Subgraph monotonicity of the Hosoya index: `H ≤ G` implies `Z(H) ≤ Z(G)` when `E(G)` is
finite. -/
theorem hosoyaIndex_mono {G H : Graph α β} [Finite E(G)] (hHG : H ≤ G) :
    H.hosoyaIndex ≤ G.hosoyaIndex := by
  let incl : Set E(H) → Set E(G) := fun M ↦ Set.inclusion hHG.edgeSet_mono '' M
  have hinj : Function.Injective incl :=
    (Set.inclusion_injective hHG.edgeSet_mono).image_injective
  have hmap : incl '' H.matchingSet ⊆ G.matchingSet := by
    rintro _ ⟨M, hM, rfl⟩
    exact hM.image_inclusion hHG
  rw [hosoyaIndex_def, hosoyaIndex_def, ← Set.ncard_image_of_injective H.matchingSet hinj]
  exact Set.ncard_le_ncard hmap G.finite_matchingSet

/-- Subgraph monotonicity of `k`-matching counts: `H ≤ G` implies `p(H, k) ≤ p(G, k)` when `E(G)`
is finite. -/
theorem edgeMatchingCount_mono {G H : Graph α β} [Finite E(G)] (hHG : H ≤ G) (k : ℕ) :
    H.edgeMatchingCount k ≤ G.edgeMatchingCount k := by
  let incl : Set E(H) → Set E(G) := fun M ↦ Set.inclusion hHG.edgeSet_mono '' M
  have hinj : Function.Injective incl :=
    (Set.inclusion_injective hHG.edgeSet_mono).image_injective
  have hmap : incl '' H.edgeMatchingSet k ⊆ G.edgeMatchingSet k := by
    rintro _ ⟨M, ⟨hM, hcard⟩, rfl⟩
    exact ⟨hM.image_inclusion hHG, by
      rw [Set.ncard_image_of_injective _ (Set.inclusion_injective hHG.edgeSet_mono), hcard]⟩
  rw [edgeMatchingCount_def, edgeMatchingCount_def,
    ← Set.ncard_image_of_injective (H.edgeMatchingSet k) hinj]
  exact Set.ncard_le_ncard hmap (G.finite_edgeMatchingSet k)

/-- Subgraph monotonicity of vertex-saturated matching counts: `H ≤ G` implies
`Z_{\mathrm{sat}}(H, v) ≤ Z_{\mathrm{sat}}(G, v)` when `E(G)` is finite. -/
theorem satHosoyaIndex_mono {G H : Graph α β} [Finite E(G)] (hHG : H ≤ G) (v : α) :
    H.satHosoyaIndex v ≤ G.satHosoyaIndex v := by
  let incl : Set E(H) → Set E(G) := fun M ↦ Set.inclusion hHG.edgeSet_mono '' M
  have hinj : Function.Injective incl :=
    (Set.inclusion_injective hHG.edgeSet_mono).image_injective
  have hmap : incl '' H.satMatchingSet v ⊆ G.satMatchingSet v := by
    rintro _ ⟨M, ⟨hM, e, heM, hev⟩, rfl⟩
    exact ⟨hM.image_inclusion hHG, ⟨Set.inclusion hHG.edgeSet_mono e, ⟨e, heM, rfl⟩,
      hev.mono hHG⟩⟩
  rw [satHosoyaIndex_def, satHosoyaIndex_def,
    ← Set.ncard_image_of_injective (H.satMatchingSet v) hinj]
  exact Set.ncard_le_ncard hmap (G.finite_satMatchingSet v)

namespace Iso

variable {α' : Type*} {β' : Type*} {G : Graph α β} {H : Graph α' β'}

private theorem isMatching_image_edgeEquiv_iff (φ : G.Iso H) (M : Set E(G)) :
    H.IsMatching (φ.edgeEquiv '' M) ↔ G.IsMatching M := by
  rw [isMatching_def, isMatching_def]
  constructor
  · intro hM
    refine ⟨fun e heM x hloop ↦ ?_, fun e heM f hfM hef x ⟨hex, hfx⟩ ↦ ?_⟩
    · exact hM.1 (φ.edgeEquiv e) ⟨e, heM, rfl⟩ (φ.vertexEquiv ⟨x, hloop.vertex_mem⟩).val
        (φ.map_isLink hloop)
    · have hx : x ∈ V(G) := hex.vertex_mem
      have hex' : H.Inc (φ.edgeEquiv e) (φ.vertexEquiv ⟨x, hx⟩) :=
        (φ.map_inc_iff e ⟨x, hx⟩).2 hex
      have hfx' : H.Inc (φ.edgeEquiv f) (φ.vertexEquiv ⟨x, hx⟩) :=
        (φ.map_inc_iff f ⟨x, hx⟩).2 hfx
      exact hM.2 (φ.edgeEquiv e) ⟨e, heM, rfl⟩ (φ.edgeEquiv f) ⟨f, hfM, rfl⟩
        (fun h ↦ hef (φ.edgeEquiv.injective h)) (φ.vertexEquiv ⟨x, hx⟩).val ⟨hex', hfx'⟩
  · intro hM
    refine ⟨fun e' he' y hloop ↦ ?_, fun e' he' f' hf' hef' y ⟨hey, hfy⟩ ↦ ?_⟩
    · obtain ⟨e, heM, rfl⟩ := he'
      have hy : y ∈ V(H) := hloop.vertex_mem
      have hloop' : G.IsLoopAt e.val (φ.symm.vertexEquiv ⟨y, hy⟩).val := by
        simpa using φ.symm.map_isLink hloop
      exact hM.1 e heM _ hloop'
    · obtain ⟨e, heM, rfl⟩ := he'
      obtain ⟨f, hfM, rfl⟩ := hf'
      have hy : y ∈ V(H) := hey.vertex_mem
      have hey' : G.Inc e (φ.vertexEquiv.symm ⟨y, hy⟩) := by
        simpa using (φ.symm.map_inc_iff (φ.edgeEquiv e) ⟨y, hy⟩).2 hey
      have hfy' : G.Inc f (φ.vertexEquiv.symm ⟨y, hy⟩) := by
        simpa using (φ.symm.map_inc_iff (φ.edgeEquiv f) ⟨y, hy⟩).2 hfy
      exact hM.2 e heM f hfM (fun h ↦ hef' (congrArg φ.edgeEquiv h)) _ ⟨hey', hfy'⟩

/-- Multigraph isomorphism invariance of `Graph.hosoyaIndex`. -/
theorem hosoyaIndex_eq (φ : G.Iso H) : G.hosoyaIndex = H.hosoyaIndex := by
  let push : Set E(G) → Set E(H) := fun M ↦ φ.edgeEquiv '' M
  have hinj : Function.Injective push := φ.edgeEquiv.injective.image_injective
  have heq : push '' G.matchingSet = H.matchingSet := by
    ext N
    rw [mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact (φ.isMatching_image_edgeEquiv_iff M).2 hM
    · intro hN
      refine ⟨φ.edgeEquiv.symm '' N, ?_, by ext e; simp [push]⟩
      rw [mem_matchingSet_iff, ← φ.isMatching_image_edgeEquiv_iff]
      have himg : φ.edgeEquiv '' (φ.edgeEquiv.symm '' N) = N := by ext e; simp
      simpa [himg] using hN
  rw [hosoyaIndex_def, hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]

/-- Multigraph isomorphism invariance of `Graph.edgeMatchingCount`. -/
theorem edgeMatchingCount_eq (φ : G.Iso H) (k : ℕ) :
    G.edgeMatchingCount k = H.edgeMatchingCount k := by
  let push : Set E(G) → Set E(H) := fun M ↦ φ.edgeEquiv '' M
  have hinj : Function.Injective push := φ.edgeEquiv.injective.image_injective
  have heq : push '' G.edgeMatchingSet k = H.edgeMatchingSet k := by
    ext N
    rw [mem_image]
    constructor
    · rintro ⟨M, ⟨hM, hcard⟩, rfl⟩
      exact ⟨(φ.isMatching_image_edgeEquiv_iff M).2 hM, by
        simpa [push, Set.ncard_image_of_injective _ φ.edgeEquiv.injective] using hcard⟩
    · intro hN
      let M : Set E(G) := φ.edgeEquiv.symm '' N
      have himg : push M = N := by ext e; simp [push, M]
      refine ⟨M, ⟨?_, ?_⟩, himg⟩
      · rw [← φ.isMatching_image_edgeEquiv_iff]
        have : φ.edgeEquiv '' M = N := himg
        simpa [this] using hN.1
      · have hcard := hN.2
        rw [← himg] at hcard
        simpa [push, Set.ncard_image_of_injective _ φ.edgeEquiv.injective] using hcard
  rw [edgeMatchingCount_def, edgeMatchingCount_def, ← heq, Set.ncard_image_of_injective _ hinj]

/-- Multigraph isomorphism invariance of `Graph.satHosoyaIndex`. -/
theorem satHosoyaIndex_eq (φ : G.Iso H) (v : V(G)) :
    G.satHosoyaIndex v.val = H.satHosoyaIndex (φ.vertexEquiv v).val := by
  let push : Set E(G) → Set E(H) := fun M ↦ φ.edgeEquiv '' M
  have hinj : Function.Injective push := φ.edgeEquiv.injective.image_injective
  have hmem_iff (M : Set E(G)) :
      (push M ∈ H.satMatchingSet (φ.vertexEquiv v).val) ↔ (M ∈ G.satMatchingSet v.val) := by
    simp only [mem_satMatchingSet_iff, push, φ.isMatching_image_edgeEquiv_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨_, ⟨e, heM, rfl⟩, hinc⟩
      exact ⟨e, heM, (φ.map_inc_iff e v).1 hinc⟩
    · rintro ⟨e, heM, hinc⟩
      exact ⟨φ.edgeEquiv e, ⟨e, heM, rfl⟩, (φ.map_inc_iff e v).2 hinc⟩
  have heq : push '' G.satMatchingSet v.val = H.satMatchingSet (φ.vertexEquiv v).val := by
    ext N
    rw [mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      exact (hmem_iff M).2 hM
    · intro hN
      let M : Set E(G) := φ.edgeEquiv.symm '' N
      have himg : push M = N := by ext e; simp [push, M]
      refine ⟨M, (hmem_iff M).1 (himg.symm ▸ hN), himg⟩
  rw [satHosoyaIndex_def, satHosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]

end Iso

end BasicProps

/-! ### 3. Compatibility with Simple-Graph Matchings -/

section SimpleGraphBridge

variable {α : Type u}

private theorem isMatching_ofSimpleGraph_iff (H : SimpleGraph α)
    (M : Set E(Graph.ofSimpleGraph H)) :
    (Graph.ofSimpleGraph H).IsMatching M ↔ H.IsMatchingSet (Subtype.val '' M) := by
  rw [isMatching_def, SimpleGraph.isMatchingSet_iff]
  refine ⟨fun ⟨_, hdisj⟩ ↦ ⟨?_, ?_⟩, fun ⟨_, hdisj⟩ ↦ ⟨?_, ?_⟩⟩
  · rintro _ ⟨e, _, rfl⟩
    exact e.property
  · rintro _ ⟨e, heM, rfl⟩ _ ⟨f, hfM, rfl⟩ hef
    rw [Set.disjoint_left]
    intro x hxe hxf
    exact hdisj e heM f hfM (fun h ↦ hef (congrArg Subtype.val h)) x
      ⟨(inc_ofSimpleGraph H).mpr ⟨e.property, hxe⟩, (inc_ofSimpleGraph H).mpr ⟨f.property, hxf⟩⟩
  · intro e _ x hloop
    exact (Graph.ofSimpleGraph H).not_isLoopAt e.val x hloop
  · intro e heM f hfM hef x ⟨hex, hfx⟩
    have hxe : x ∈ e.val := ((inc_ofSimpleGraph H).mp hex).2
    have hxf : x ∈ f.val := ((inc_ofSimpleGraph H).mp hfx).2
    exact Set.disjoint_left.mp (hdisj ⟨e, heM, rfl⟩ ⟨f, hfM, rfl⟩ (Subtype.coe_ne_coe.mpr hef))
      hxe hxf

/-- For a finite simple graph `H`, the `k`-matching count of `Graph.ofSimpleGraph H` agrees with
`SimpleGraph.edgeMatchingCount H k`. -/
theorem ofSimpleGraph_edgeMatchingCount [Fintype α] (H : SimpleGraph α) (k : ℕ) :
    (Graph.ofSimpleGraph H).edgeMatchingCount k = H.edgeMatchingCount k := by
  classical
  have hfinE : Finite E(Graph.ofSimpleGraph H) := by
    rw [edgeSet_ofSimpleGraph]
    infer_instance
  rw [edgeMatchingCount_def, H.edgeMatchingCount_eq_card_edgeMatchings,
    ← Set.ncard_coe_finset (H.edgeMatchings k)]
  refine Set.ncard_congr
    (fun M (_ : M ∈ (Graph.ofSimpleGraph H).edgeMatchingSet k) ↦
      (Set.toFinite (Subtype.val '' M)).toFinset)
    (fun M hM ↦ ?_)
    (fun M₁ M₂ _ _ h ↦ ?_)
    (fun S hS ↦ ?_)
  · rw [Finset.mem_coe, SimpleGraph.mem_edgeMatchings_iff,
      SimpleGraph.isEdgeMatching_iff_isMatchingSet, Set.Finite.coe_toFinset,
      ← isMatching_ofSimpleGraph_iff,
      ← Set.ncard_coe_finset (Set.toFinite (Subtype.val '' M)).toFinset,
      Set.Finite.coe_toFinset, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hM
  · have hcoe : (Subtype.val '' M₁ : Set (Sym2 α)) = Subtype.val '' M₂ := by
      rw [← (Set.toFinite (Subtype.val '' M₁)).coe_toFinset,
        ← (Set.toFinite (Subtype.val '' M₂)).coe_toFinset, h]
    exact Subtype.val_injective.image_injective hcoe
  · rw [Finset.mem_coe, SimpleGraph.mem_edgeMatchings_iff,
      SimpleGraph.isEdgeMatching_iff_isMatchingSet] at hS
    let M : Set E(Graph.ofSimpleGraph H) := {e | e.val ∈ S}
    have himg : Subtype.val '' M = (S : Set (Sym2 α)) := by
      ext e
      simp only [M, mem_image, mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hf, fun he ↦ ⟨⟨e, hS.1.1 he⟩, he, rfl⟩⟩
    refine ⟨M, ?_, Finset.coe_injective ?_⟩
    · rw [mem_edgeMatchingSet_iff, isMatching_ofSimpleGraph_iff, himg]
      refine ⟨hS.1, ?_⟩
      rw [← Set.ncard_image_of_injective M Subtype.val_injective, himg, Set.ncard_coe_finset, hS.2]
    · rw [Set.Finite.coe_toFinset, himg]

/-- For a finite simple graph `H`, the multigraph Hosoya index `(Graph.ofSimpleGraph H).hosoyaIndex`
equals `H.hosoyaIndex`. -/
theorem ofSimpleGraph_hosoyaIndex [Fintype α] (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).hosoyaIndex = H.hosoyaIndex := by
  classical
  have hfinE : Finite E(Graph.ofSimpleGraph H) := by
    rw [edgeSet_ofSimpleGraph]
    infer_instance
  rw [hosoyaIndex_def, SimpleGraph.hosoyaIndex_def, ← Set.ncard_coe_finset H.matchingFinsets]
  refine Set.ncard_congr
    (fun M (_ : M ∈ (Graph.ofSimpleGraph H).matchingSet) ↦
      (Set.toFinite (Subtype.val '' M)).toFinset)
    (fun M hM ↦ ?_)
    (fun M₁ M₂ _ _ h ↦ ?_)
    (fun S hS ↦ ?_)
  · rw [Finset.mem_coe, SimpleGraph.mem_matchingFinsets, Set.Finite.coe_toFinset,
      ← isMatching_ofSimpleGraph_iff]
    exact hM
  · have hcoe : (Subtype.val '' M₁ : Set (Sym2 α)) = Subtype.val '' M₂ := by
      rw [← (Set.toFinite (Subtype.val '' M₁)).coe_toFinset,
        ← (Set.toFinite (Subtype.val '' M₂)).coe_toFinset, h]
    exact Subtype.val_injective.image_injective hcoe
  · rw [Finset.mem_coe, SimpleGraph.mem_matchingFinsets] at hS
    let M : Set E(Graph.ofSimpleGraph H) := {e | e.val ∈ S}
    have himg : Subtype.val '' M = (S : Set (Sym2 α)) := by
      ext e
      simp only [M, mem_image, mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ hf, fun he ↦ ⟨⟨e, hS.1 he⟩, he, rfl⟩⟩
    refine ⟨M, ?_, Finset.coe_injective ?_⟩
    · rw [mem_matchingSet_iff, isMatching_ofSimpleGraph_iff, himg]
      exact hS
    · rw [Set.Finite.coe_toFinset, himg]

end SimpleGraphBridge

/-! ### 4. Single-Edge and Parallel Link-Bundle Deletion -/

section EdgeDeletion

variable {α : Type u} {β : Type v}

private theorem isMatching_insert_of_isLink {G : Graph α β} {e : β} {u v : α}
    (he : G.IsLink e u v) (huv : u ≠ v) {M : Set E(G)} (heM : ⟨e, he.edge_mem⟩ ∉ M) :
    G.IsMatching (insert ⟨e, he.edge_mem⟩ M) ↔
      ∃ N : Set E(G.deleteVerts {u, v}),
        (G.deleteVerts {u, v}).IsMatching N ∧
          M = Set.inclusion deleteVerts_le.edgeSet_mono '' N := by
  constructor
  · intro hM
    let incl : E(G.deleteVerts {u, v}) → E(G) := Set.inclusion deleteVerts_le.edgeSet_mono
    let N : Set E(G.deleteVerts {u, v}) := incl ⁻¹' M
    have hsub : M ⊆ range incl := by
      intro f hfM
      have hfe : f ≠ ⟨e, he.edge_mem⟩ := fun h ↦ heM (h ▸ hfM)
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet f.property
      have hxu : x ≠ u := fun h ↦ (isMatching_def.mp hM).2 ⟨e, he.edge_mem⟩ (mem_insert _ _) f
        (mem_insert_of_mem _ hfM) hfe.symm u ⟨he.inc_left, h ▸ hxy.inc_left⟩
      have hxv : x ≠ v := fun h ↦ (isMatching_def.mp hM).2 ⟨e, he.edge_mem⟩ (mem_insert _ _) f
        (mem_insert_of_mem _ hfM) hfe.symm v ⟨he.inc_right, h ▸ hxy.inc_left⟩
      have hyu : y ≠ u := fun h ↦ (isMatching_def.mp hM).2 ⟨e, he.edge_mem⟩ (mem_insert _ _) f
        (mem_insert_of_mem _ hfM) hfe.symm u ⟨he.inc_left, h ▸ hxy.inc_right⟩
      have hyv : y ≠ v := fun h ↦ (isMatching_def.mp hM).2 ⟨e, he.edge_mem⟩ (mem_insert _ _) f
        (mem_insert_of_mem _ hfM) hfe.symm v ⟨he.inc_right, h ▸ hxy.inc_right⟩
      have hfdel : f.val ∈ E(G.deleteVerts {u, v}) := by
        rw [edgeSet_deleteVerts]
        exact ⟨x, y, hxy, by simp [hxu, hxv], by simp [hyu, hyv]⟩
      exact ⟨⟨f.val, hfdel⟩, rfl⟩
    refine ⟨N, ?_, (Set.image_preimage_eq_of_subset hsub).symm⟩
    rw [isMatching_def]
    refine ⟨fun f hfN x hloop ↦ ?_, fun f hfN g hgN hfg x ⟨hfx, hgx⟩ ↦ ?_⟩
    · exact hM.not_isLoopAt (mem_insert_of_mem _ hfN) x (hloop.mono deleteVerts_le)
    · exact (isMatching_def.mp hM).2 ⟨f.val, deleteVerts_le.edgeSet_mono f.property⟩
        (mem_insert_of_mem _ hfN) ⟨g.val, deleteVerts_le.edgeSet_mono g.property⟩
        (mem_insert_of_mem _ hgN)
        (fun h ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(G) → β) h))) x
        ⟨hfx.mono deleteVerts_le, hgx.mono deleteVerts_le⟩
  · rintro ⟨N, hN, rfl⟩
    have hM' : G.IsMatching (Set.inclusion deleteVerts_le.edgeSet_mono '' N) :=
      hN.image_inclusion deleteVerts_le
    rw [isMatching_def]
    refine ⟨fun f hf x hloop ↦ ?_, fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ ?_⟩
    · rcases mem_insert_iff.mp hf with rfl | hfN
      · rcases he.eq_and_eq_or_eq_and_eq hloop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
      · exact hM'.not_isLoopAt hfN x hloop
    · rcases mem_insert_iff.mp hf with rfl | hfN
      · rcases mem_insert_iff.mp hg with rfl | ⟨g', _, rfl⟩
        · exact hfg rfl
        · have hg'E : g'.val ∈ E(G.deleteVerts {u, v}) := g'.property
          simp only [edgeSet_deleteVerts, mem_ofPred_eq] at hg'E
          obtain ⟨y, z, hyz, hy, hz⟩ := hg'E
          rcases hgx.eq_or_eq_of_isLink hyz with rfl | rfl
          · rcases hfx.eq_or_eq_of_isLink he with rfl | rfl <;> simp at hy
          · rcases hfx.eq_or_eq_of_isLink he with rfl | rfl <;> simp at hz
      · rcases mem_insert_iff.mp hg with rfl | hgN
        · obtain ⟨f', _, rfl⟩ := hfN
          have hf'E : f'.val ∈ E(G.deleteVerts {u, v}) := f'.property
          simp only [edgeSet_deleteVerts, mem_ofPred_eq] at hf'E
          obtain ⟨y, z, hyz, hy, hz⟩ := hf'E
          rcases hfx.eq_or_eq_of_isLink hyz with rfl | rfl
          · rcases hgx.eq_or_eq_of_isLink he with rfl | rfl <;> simp at hy
          · rcases hgx.eq_or_eq_of_isLink he with rfl | rfl <;> simp at hz
        · exact (isMatching_def.mp hM').2 f hfN g hgN hfg x ⟨hfx, hgx⟩

private theorem image_inclusion_deleteEdges_isMatching_iff {G : Graph α β} (F : Set β)
    (M : Set E(G.deleteEdges F)) :
    G.IsMatching (Set.inclusion deleteEdges_le.edgeSet_mono '' M) ↔
      (G.deleteEdges F).IsMatching M := by
  refine ⟨fun hM ↦ ?_, fun hM ↦ hM.image_inclusion deleteEdges_le⟩
  rw [isMatching_def]
  refine ⟨fun f hf x hloop ↦ ?_, fun f hf g hg hfg x ⟨hfx, hgx⟩ ↦ ?_⟩
  · exact hM.not_isLoopAt ⟨f, hf, rfl⟩ x (hloop.mono deleteEdges_le)
  · exact (isMatching_def.mp hM).2 ⟨f.val, deleteEdges_le.edgeSet_mono f.property⟩ ⟨f, hf, rfl⟩
      ⟨g.val, deleteEdges_le.edgeSet_mono g.property⟩ ⟨g, hg, rfl⟩
      (fun h ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(G) → β) h))) x
      ⟨hfx.mono deleteEdges_le, hgx.mono deleteEdges_le⟩

/-- Deleting a single non-loop edge `e` linking `u ≠ v` splits the Hosoya index as
`Z(G) = Z(G - e) + Z(G - {u, v})`. -/
theorem hosoyaIndex_deleteEdges_singleton {G : Graph α β} [Finite E(G)] {e : β} {u v : α}
    (he : G.IsLink e u v) (huv : u ≠ v) :
    G.hosoyaIndex = (G.deleteEdges {e}).hosoyaIndex + (G.deleteVerts {u, v}).hosoyaIndex := by
  let e₀ : E(G) := ⟨e, he.edge_mem⟩
  let S₀ : Set (Set E(G)) := {M ∈ G.matchingSet | e₀ ∉ M}
  let S₁ : Set (Set E(G)) := {M ∈ G.matchingSet | e₀ ∈ M}
  have hunion : S₀ ∪ S₁ = G.matchingSet := by
    ext M
    simp only [S₀, S₁, mem_union, mem_ofPred_eq]
    tauto
  have hdisj : Disjoint S₀ S₁ := by
    rw [Set.disjoint_left]
    intro M h₀ h₁
    exact h₀.2 h₁.2
  have hS₀ : S₀.ncard = (G.deleteEdges {e}).hosoyaIndex := by
    let incl : Set E(G.deleteEdges {e}) → Set E(G) :=
      fun N ↦ Set.inclusion deleteEdges_le.edgeSet_mono '' N
    have hinj : Function.Injective incl :=
      (Set.inclusion_injective deleteEdges_le.edgeSet_mono).image_injective
    have heq : incl '' (G.deleteEdges {e}).matchingSet = S₀ := by
      ext M
      rw [mem_image]
      constructor
      · rintro ⟨N, hN, rfl⟩
        refine ⟨hN.image_inclusion deleteEdges_le, ?_⟩
        rintro ⟨f, _, hfe⟩
        have hf : f.val ∈ E(G.deleteEdges {e}) := f.property
        simp only [edgeSet_deleteEdges, mem_sdiff, mem_singleton_iff] at hf
        exact hf.2 (congrArg (Subtype.val : E(G) → β) hfe)
      · rintro ⟨hM, he₀M⟩
        let N : Set E(G.deleteEdges {e}) := Set.inclusion deleteEdges_le.edgeSet_mono ⁻¹' M
        have hsub : M ⊆
            range (Set.inclusion (deleteEdges_le (G := G) (F := {e})).edgeSet_mono) := by
          intro f hfM
          have hfne : f.val ≠ e := fun h ↦ he₀M (Subtype.ext (show f.val = e₀.val from h) ▸ hfM)
          exact ⟨⟨f.val, ⟨f.property, hfne⟩⟩, rfl⟩
        have hN : incl N = M := Set.image_preimage_eq_of_subset hsub
        refine ⟨N, ?_, hN⟩
        rw [mem_matchingSet_iff, ← image_inclusion_deleteEdges_isMatching_iff {e} N]
        simpa [incl, hN] using hM
    rw [hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]
  have hS₁ : S₁.ncard = (G.deleteVerts {u, v}).hosoyaIndex := by
    let lift : Set E(G.deleteVerts {u, v}) → Set E(G) :=
      fun N ↦ insert e₀ (Set.inclusion deleteVerts_le.edgeSet_mono '' N)
    have hnot (N : Set E(G.deleteVerts {u, v})) :
        e₀ ∉ Set.inclusion deleteVerts_le.edgeSet_mono '' N := by
      rintro ⟨f, _, hfe⟩
      have hf : f.val ∈ E(G.deleteVerts {u, v}) := f.property
      simp only [edgeSet_deleteVerts, mem_ofPred_eq] at hf
      obtain ⟨x, y, hxy, hx, _⟩ := hf
      have hfe' : f.val = e := congrArg (Subtype.val : E(G) → β) hfe
      rw [hfe'] at hxy
      rcases hxy.eq_and_eq_or_eq_and_eq he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hx
    have hinj : Function.Injective lift := by
      intro N₁ N₂ h
      have himg : Set.inclusion deleteVerts_le.edgeSet_mono '' N₁ =
          Set.inclusion deleteVerts_le.edgeSet_mono '' N₂ := by
        have h1 := congrArg (fun S : Set E(G) ↦ S \ {e₀}) h
        simpa [lift, Set.insert_sdiff_self_of_notMem (hnot N₁),
          Set.insert_sdiff_self_of_notMem (hnot N₂)] using h1
      exact (Set.inclusion_injective deleteVerts_le.edgeSet_mono).image_injective himg
    have heq : lift '' (G.deleteVerts {u, v}).matchingSet = S₁ := by
      ext M
      rw [mem_image]
      constructor
      · rintro ⟨N, hN, rfl⟩
        refine ⟨?_, Set.mem_insert e₀ _⟩
        rw [mem_matchingSet_iff, isMatching_insert_of_isLink he huv (hnot N)]
        exact ⟨N, hN, rfl⟩
      · rintro ⟨hM, he₀M⟩
        have hM' : G.IsMatching (insert e₀ (M \ {e₀})) := by
          simpa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he₀M] using hM
        obtain ⟨N, hN, hMdiff⟩ :=
          (isMatching_insert_of_isLink he huv
            (Set.notMem_sdiff_of_mem (Set.mem_singleton e₀))).1 hM'
        refine ⟨N, hN, ?_⟩
        simp only [lift, ← hMdiff, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he₀M]
    rw [hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]
  rw [hosoyaIndex_def, ← hunion,
    Set.ncard_union_eq hdisj (G.finite_matchingSet.subset (fun _ h ↦ h.1))
      (G.finite_matchingSet.subset (fun _ h ↦ h.1)), hS₀, hS₁]

/-- In a loopless multigraph, every edge `e` linking `u` and `v` satisfies
`Z(G) = Z(G - e) + Z(G - {u, v})`. -/
theorem hosoyaIndex_deleteEdges_singleton_of_loopless {G : Graph α β} [G.Loopless] [Finite E(G)]
    {e : β} {u v : α} (he : G.IsLink e u v) :
    G.hosoyaIndex = (G.deleteEdges {e}).hosoyaIndex + (G.deleteVerts {u, v}).hosoyaIndex :=
  hosoyaIndex_deleteEdges_singleton he he.ne

/-- Deleting a self-loop preserves the Hosoya index without changing any matching. -/
theorem hosoyaIndex_deleteEdges_singleton_of_isLoopAt {G : Graph α β} {e : β} {v : α}
    (he : G.IsLoopAt e v) : G.hosoyaIndex = (G.deleteEdges {e}).hosoyaIndex := by
  let incl : Set E(G.deleteEdges {e}) → Set E(G) :=
    fun N ↦ Set.inclusion deleteEdges_le.edgeSet_mono '' N
  have hinj : Function.Injective incl :=
    (Set.inclusion_injective deleteEdges_le.edgeSet_mono).image_injective
  have heq : incl '' (G.deleteEdges {e}).matchingSet = G.matchingSet := by
    ext M
    rw [mem_image]
    constructor
    · rintro ⟨N, hN, rfl⟩
      exact hN.image_inclusion deleteEdges_le
    · intro hM
      let N : Set E(G.deleteEdges {e}) := Set.inclusion deleteEdges_le.edgeSet_mono ⁻¹' M
      have hsub : M ⊆ range (Set.inclusion (deleteEdges_le (G := G) (F := {e})).edgeSet_mono) := by
        intro f hfM
        have hfne : f.val ≠ e := fun h ↦ hM.not_isLoopAt hfM v (h ▸ he)
        exact ⟨⟨f.val, ⟨f.property, hfne⟩⟩, rfl⟩
      have hN : incl N = M := Set.image_preimage_eq_of_subset hsub
      refine ⟨N, ?_, hN⟩
      rw [mem_matchingSet_iff, ← image_inclusion_deleteEdges_isMatching_iff {e} N]
      simpa [incl, hN] using hM
  rw [hosoyaIndex_def, hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]

/-- **Parallel link-bundle deletion**: for distinct vertices `u ≠ v` in a finite-edge multigraph
`G`, deleting the entire parallel link bundle `G.linkEdgeSet u v` satisfies
`Z(G) = Z(G - E_G(u, v)) + μ_G(u, v) · Z(G - {u, v})`. -/
theorem hosoyaIndex_deleteEdges_linkBundle {G : Graph α β} [Finite E(G)] {u v : α} (huv : u ≠ v) :
    G.hosoyaIndex =
      (G.deleteEdges (G.linkEdgeSet u v)).hosoyaIndex +
        G.edgeMultiplicity u v * (G.deleteVerts {u, v}).hosoyaIndex := by
  suffices h : ∀ (n : ℕ) (G : Graph α β) [Finite E(G)],
      G.edgeMultiplicity u v = n →
      G.hosoyaIndex =
        (G.deleteEdges (G.linkEdgeSet u v)).hosoyaIndex +
          n * (G.deleteVerts {u, v}).hosoyaIndex from
    h (G.edgeMultiplicity u v) G rfl
  intro n
  induction n with
  | zero =>
    intro G hfinE hmult
    have hfinB : (G.linkEdgeSet u v).Finite :=
      G.finite_linkEdgeSet (Set.finite_coe_iff.mp hfinE) u v
    rw [edgeMultiplicity_def] at hmult
    have hempty : G.linkEdgeSet u v = ∅ := (Set.ncard_eq_zero hfinB).mp hmult
    simp [hempty]
  | succ n ih =>
    intro G hfinE hmult
    have hfinB : (G.linkEdgeSet u v).Finite :=
      G.finite_linkEdgeSet (Set.finite_coe_iff.mp hfinE) u v
    have hpos : 0 < (G.linkEdgeSet u v).ncard := by
      rw [← edgeMultiplicity_def, hmult]
      exact Nat.succ_pos n
    obtain ⟨e, heB⟩ := (Set.ncard_pos hfinB).mp hpos
    have he : G.IsLink e u v := (mem_linkEdgeSet_iff G u v e).mp heB
    let G' : Graph α β := G.deleteEdges {e}
    have hfinE' : Finite E(G') := by
      rw [edgeSet_deleteEdges]
      exact (Set.finite_coe_iff.mp hfinE).sdiff.to_subtype
    have hmult' : G'.edgeMultiplicity u v = n := by
      rw [edgeMultiplicity_deleteEdges, Set.ncard_sdiff_singleton_of_mem heB,
        ← edgeMultiplicity_def, hmult, Nat.add_sub_cancel]
    have hdel_bundle : G'.deleteEdges (G'.linkEdgeSet u v) = G.deleteEdges (G.linkEdgeSet u v) := by
      rw [deleteEdges_deleteEdges, linkEdgeSet_deleteEdges,
        Set.union_sdiff_self, Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr heB)]
    have hdel_verts : G'.deleteVerts {u, v} = G.deleteVerts {u, v} := by
      apply Graph.ext
      · simp [G']
      · intro f x y
        simp only [G', deleteVerts_isLink, deleteEdges_isLink, mem_singleton_iff, mem_insert_iff,
          not_or]
        refine ⟨fun ⟨⟨hf, _⟩, hx, hy⟩ ↦ ⟨hf, hx, hy⟩, fun ⟨hf, hx, hy⟩ ↦ ⟨⟨hf, fun hfe ↦ ?_⟩,
          hx, hy⟩⟩
        rw [hfe] at hf
        rcases hf.eq_and_eq_or_eq_and_eq he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hx
    rw [hosoyaIndex_deleteEdges_singleton he huv, ih G' hmult', hdel_bundle, hdel_verts]
    ring

end EdgeDeletion

/-! ### 5. Vertex-Saturation Splitting and Multiplicity-Weighted Neighbor Summation -/

section VertexDeletion

variable {α : Type u} {β : Type v}

/-- **Vertex-saturation split**: for any multigraph `G` with finite edge set and any vertex `v`,
`Z(G) = Z(G - {v}) + Z_{\mathrm{sat}}(G, v)`. -/
theorem hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex (G : Graph α β) [Finite E(G)] (v : α) :
    G.hosoyaIndex = (G.deleteVerts {v}).hosoyaIndex + G.satHosoyaIndex v := by
  let S_unsat : Set (Set E(G)) := {M ∈ G.matchingSet | ∀ e ∈ M, ¬ G.Inc e.val v}
  have hunion : S_unsat ∪ G.satMatchingSet v = G.matchingSet := by
    ext M
    simp only [S_unsat, mem_union, mem_ofPred_eq, mem_satMatchingSet_iff, mem_matchingSet_iff]
    by_cases hM : G.IsMatching M
    · simp only [hM, true_and]
      by_cases hex : ∃ e ∈ M, G.Inc e.val v
      · simp [hex]
      · simp only [hex, or_false, iff_true]
        intro e heM hinc
        exact hex ⟨e, heM, hinc⟩
    · simp [hM]
  have hdisj : Disjoint S_unsat (G.satMatchingSet v) := by
    rw [Set.disjoint_left]
    rintro M h₁ ⟨_, e, heM, hev⟩
    exact h₁.2 e heM hev
  have hunsat : S_unsat.ncard = (G.deleteVerts {v}).hosoyaIndex := by
    let incl : Set E(G.deleteVerts {v}) → Set E(G) :=
      fun N ↦ Set.inclusion deleteVerts_le.edgeSet_mono '' N
    have hinj : Function.Injective incl :=
      (Set.inclusion_injective deleteVerts_le.edgeSet_mono).image_injective
    have heq : incl '' (G.deleteVerts {v}).matchingSet = S_unsat := by
      ext M
      rw [mem_image]
      constructor
      · rintro ⟨N, hN, rfl⟩
        refine ⟨hN.image_inclusion deleteVerts_le, ?_⟩
        rintro _ ⟨f, _, rfl⟩ hvinc
        have hfE : f.val ∈ E(G.deleteVerts {v}) := f.property
        simp only [edgeSet_deleteVerts, mem_ofPred_eq] at hfE
        obtain ⟨x, y, hxy, hx, hy⟩ := hfE
        rcases hvinc.eq_or_eq_of_isLink hxy with rfl | rfl
        · exact hx rfl
        · exact hy rfl
      · rintro ⟨hM, hno⟩
        let N : Set E(G.deleteVerts {v}) := Set.inclusion deleteVerts_le.edgeSet_mono ⁻¹' M
        have hsub : M ⊆
            range (Set.inclusion (deleteVerts_le (G := G) (X := {v})).edgeSet_mono) := by
          intro f hfM
          obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet f.property
          have hxv : x ≠ v := fun h ↦ hno f hfM (h ▸ hxy.inc_left)
          have hyv : y ≠ v := fun h ↦ hno f hfM (h ▸ hxy.inc_right)
          have hfdel : f.val ∈ E(G.deleteVerts {v}) := by
            rw [edgeSet_deleteVerts]
            exact ⟨x, y, hxy, by simp [hxv], by simp [hyv]⟩
          exact ⟨⟨f.val, hfdel⟩, rfl⟩
        have hN : incl N = M := Set.image_preimage_eq_of_subset hsub
        refine ⟨N, ?_, hN⟩
        rw [mem_matchingSet_iff, isMatching_def]
        refine ⟨fun f hfN x hloop ↦ ?_, fun f hfN g hgN hfg x ⟨hfx, hgx⟩ ↦ ?_⟩
        · have hfM : Set.inclusion deleteVerts_le.edgeSet_mono f ∈ M := hN ▸ ⟨f, hfN, rfl⟩
          exact hM.not_isLoopAt hfM x (hloop.mono deleteVerts_le)
        · have hfM : Set.inclusion deleteVerts_le.edgeSet_mono f ∈ M := hN ▸ ⟨f, hfN, rfl⟩
          have hgM : Set.inclusion deleteVerts_le.edgeSet_mono g ∈ M := hN ▸ ⟨g, hgN, rfl⟩
          exact (isMatching_def.mp hM).2 _ hfM _ hgM
            (fun h ↦ hfg (Subtype.ext (congrArg (Subtype.val : E(G) → β) h))) x
            ⟨hfx.mono deleteVerts_le, hgx.mono deleteVerts_le⟩
    rw [hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]
  rw [hosoyaIndex_def, ← hunion,
    Set.ncard_union_eq hdisj (G.finite_matchingSet.subset (fun _ h ↦ h.1))
      (G.finite_satMatchingSet v), hunsat, satHosoyaIndex_def]

private theorem deleteVerts_ends_eq_of_isLink {G : Graph α β} {e : β} {u v : α}
    (he : G.IsLink e u v) : G.deleteVerts {x | G.Inc e x} = G.deleteVerts {u, v} := by
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  exact ⟨fun hx ↦ hx.eq_or_eq_of_isLink he, fun h ↦ h.elim (· ▸ he.inc_left) (· ▸ he.inc_right)⟩

/-- **Incident-edge summation**: for a loopless finite-edge multigraph `G` and vertex `v`,
`Z_{\mathrm{sat}}(G, v) = \sum_{e \in I_G(v)} Z(G - \mathrm{ends}(e))`. -/
theorem satHosoyaIndex_eq_sum_incidenceSet (G : Graph α β) [G.Loopless] [Finite E(G)] (v : α) :
    G.satHosoyaIndex v =
      ∑ e ∈ (G.finite_incidenceSet v).toFinset,
        (G.deleteVerts {x | G.Inc e x}).hosoyaIndex := by
  classical
  let fiber : β → Set (Set E(G)) :=
    fun e ↦ {M ∈ G.matchingSet | ∃ he : e ∈ E(G), (⟨e, he⟩ : E(G)) ∈ M}
  have hbiUnion :
      (⋃ e ∈ ((G.finite_incidenceSet v).toFinset : Set β), fiber e) = G.satMatchingSet v := by
    ext M
    simp only [mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset, mem_incidenceSet, fiber,
      mem_ofPred_eq, mem_satMatchingSet_iff, exists_prop]
    constructor
    · rintro ⟨e, hev, hM, heG, heM⟩
      exact ⟨hM, ⟨e, heG⟩, heM, hev⟩
    · rintro ⟨hM, e, heM, hev⟩
      exact ⟨e.val, hev, hM, e.property, heM⟩
  have hdisj :
      ((G.finite_incidenceSet v).toFinset : Set β).PairwiseDisjoint fiber := by
    intro e hev f hfv hef
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    rintro M ⟨hM, _, heM⟩ ⟨_, _, hfM⟩
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_incidenceSet] at hev hfv
    exact hef (congrArg Subtype.val (hM.eq_of_inc heM hfM hev hfv))
  have hfin : ∀ e ∈ ((G.finite_incidenceSet v).toFinset : Set β), (fiber e).Finite :=
    fun _ _ ↦ G.finite_matchingSet.subset (fun _ h ↦ h.1)
  rw [satHosoyaIndex_def, ← hbiUnion,
    (G.finite_incidenceSet v).toFinset.finite_toSet.ncard_biUnion hfin hdisj,
    finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun e hev ↦ ?_
  have heinc : G.Inc e v := (Set.Finite.mem_toFinset _).mp hev
  obtain ⟨u, heuv⟩ := heinc
  have huv : u ≠ v := heuv.ne.symm
  rw [deleteVerts_ends_eq_of_isLink heuv]
  let lift : Set E(G.deleteVerts {v, u}) → Set E(G) :=
    fun N ↦ insert ⟨e, heuv.edge_mem⟩ (Set.inclusion deleteVerts_le.edgeSet_mono '' N)
  have hnot (N : Set E(G.deleteVerts {v, u})) :
      (⟨e, heuv.edge_mem⟩ : E(G)) ∉ Set.inclusion deleteVerts_le.edgeSet_mono '' N := by
    rintro ⟨f, _, hfe⟩
    have hf : f.val ∈ E(G.deleteVerts {v, u}) := f.property
    simp only [edgeSet_deleteVerts, mem_ofPred_eq] at hf
    obtain ⟨x, y, hxy, hx, _⟩ := hf
    have hfe' : f.val = e := congrArg (Subtype.val : E(G) → β) hfe
    rw [hfe'] at hxy
    rcases hxy.eq_and_eq_or_eq_and_eq heuv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hx
  have hinj : Function.Injective lift := by
    intro N₁ N₂ h
    have himg : Set.inclusion deleteVerts_le.edgeSet_mono '' N₁ =
        Set.inclusion deleteVerts_le.edgeSet_mono '' N₂ := by
      have h1 := congrArg (fun S : Set E(G) ↦ S \ {⟨e, heuv.edge_mem⟩}) h
      simpa [lift, Set.insert_sdiff_self_of_notMem (hnot N₁),
        Set.insert_sdiff_self_of_notMem (hnot N₂)] using h1
    exact (Set.inclusion_injective deleteVerts_le.edgeSet_mono).image_injective himg
  have heq : lift '' (G.deleteVerts {v, u}).matchingSet = fiber e := by
    ext M
    rw [mem_image]
    constructor
    · rintro ⟨N, hN, rfl⟩
      refine ⟨?_, heuv.edge_mem, Set.mem_insert _ _⟩
      rw [mem_matchingSet_iff, isMatching_insert_of_isLink heuv huv.symm (hnot N)]
      exact ⟨N, hN, rfl⟩
    · rintro ⟨hM, _, heM⟩
      have hM' : G.IsMatching (insert ⟨e, heuv.edge_mem⟩ (M \ {⟨e, heuv.edge_mem⟩})) := by
        simpa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heM] using hM
      obtain ⟨N, hN, hMdiff⟩ :=
        (isMatching_insert_of_isLink heuv huv.symm
          (Set.notMem_sdiff_of_mem (Set.mem_singleton _))).1 hM'
      refine ⟨N, hN, ?_⟩
      simp only [lift, ← hMdiff, Set.insert_sdiff_singleton, Set.insert_eq_of_mem heM]
  rw [hosoyaIndex_def, ← heq, Set.ncard_image_of_injective _ hinj]

/-- **Multiplicity-weighted neighbor summation**: for a loopless finite multigraph `G` and vertex
`v`, `Z(G) = Z(G - {v}) + \sum_{u \sim_G v} \mu_G(v, u) \, Z(G - \{v, u\})`. -/
theorem hosoyaIndex_eq_deleteVerts_add_sum_neighbors (G : Graph α β) [G.Loopless]
    [Finite V(G)] [Finite E(G)] (v : α) :
    G.hosoyaIndex = (G.deleteVerts {v}).hosoyaIndex +
      ∑ u ∈ (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset,
        G.edgeMultiplicity v u * (G.deleteVerts {v, u}).hosoyaIndex := by
  classical
  rw [hosoyaIndex_eq_deleteVerts_add_satHosoyaIndex G v, satHosoyaIndex_eq_sum_incidenceSet G v]
  congr 1
  let incFin := (G.finite_incidenceSet v).toFinset
  let nbrFin := (Set.toFinite (V(G) ∩ {u | G.Adj v u})).toFinset
  let otherEnd : β → α := fun e ↦ if h : G.Inc e v then h.other else v
  have hmaps : ∀ e ∈ incFin, otherEnd e ∈ nbrFin := by
    intro e he
    have hinc : G.Inc e v := (Set.Finite.mem_toFinset _).mp he
    rw [Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq]
    simp only [otherEnd, hinc, ↓reduceDIte]
    exact ⟨hinc.isLink_other.right_mem, hinc.isLink_other.adj⟩
  have hcongr : ∑ e ∈ incFin, (G.deleteVerts {x | G.Inc e x}).hosoyaIndex =
      ∑ e ∈ incFin, (G.deleteVerts {v, otherEnd e}).hosoyaIndex := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hinc : G.Inc e v := (Set.Finite.mem_toFinset _).mp he
    have hlink : G.IsLink e v (otherEnd e) := by
      simp only [otherEnd, hinc, ↓reduceDIte]
      exact hinc.isLink_other
    rw [deleteVerts_ends_eq_of_isLink hlink]
  rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsub : ∑ e ∈ incFin with otherEnd e = u, (G.deleteVerts {v, otherEnd e}).hosoyaIndex =
      ∑ e ∈ incFin with otherEnd e = u, (G.deleteVerts {v, u}).hosoyaIndex :=
    Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
  rw [hsub, Finset.sum_const, smul_eq_mul]
  congr 1
  have hfinE : E(G).Finite := Set.finite_coe_iff.mp ‹_›
  rw [edgeMultiplicity_def, ← Set.Finite.coe_toFinset (G.finite_linkEdgeSet hfinE v u),
    Set.ncard_coe_finset]
  congr 1
  ext e
  simp only [Finset.mem_filter, incFin, Set.Finite.mem_toFinset, mem_incidenceSet,
    mem_linkEdgeSet_iff]
  constructor
  · rintro ⟨hinc, hother⟩
    have h1 : G.IsLink e v (otherEnd e) := by
      simp only [otherEnd, hinc, ↓reduceDIte]
      exact hinc.isLink_other
    rwa [hother] at h1
  · intro hlink
    refine ⟨hlink.inc_left, ?_⟩
    simp only [otherEnd, hlink.inc_left, ↓reduceDIte]
    exact Graph.IsLink.right_unique (Graph.Inc.isLink_other hlink.inc_left) hlink

end VertexDeletion

end Graph
