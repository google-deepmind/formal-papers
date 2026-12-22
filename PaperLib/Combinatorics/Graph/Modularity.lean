module

public import PaperLib.Combinatorics.Graph.Degree
public import PaperLib.Combinatorics.Graph.TreePacking
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Volume, Edge Expansion, and Newman–Girvan Modularity

This module develops edge-cut, volume, edge-expansion, and Newman–Girvan modularity invariants for
undirected multigraphs with loops and parallel edges (`Graph α β`) following Newman and Girvan
(*Phys. Rev. E* 69, 026113, 2004) and Newman (*Networks: An Introduction*, Oxford University Press,
2010), proved under standard Lean axioms:

1. **Edge, cut, volume, and edge-expansion invariants**: total edge count `Graph.edgeCount`,
   induced internal edge count `Graph.innerEdges`, inter-set edge count `Graph.edgesBetween`,
   subset and total degree volumes `Graph.volume` and `Graph.graphVolume`, and Cheeger-type edge
   expansion `Graph.edgeExpansion`.
2. **Handshaking, partition summation, and expansion attainment**: disjoint volume additivity and
   monotonicity, `\mathrm{vol}_G(S) = 2 e_G(S) + e_G(S, V(G) \setminus S)`, `\mathrm{vol}(G) =
   2 e(G)`, three-way edge decomposition, volume and cardinality summation over
   `Graph.IsVertexPartition`, and nonnegativity and finite attainment of `Graph.edgeExpansion`.
3. **Newman–Girvan modularity and two-part identities**: `Graph.modularityScore` and
   `Graph.modularity`, finite attainment, `[0, 1)` range bounds, cut rewriting, and two-part
   complement symmetry identities, together with parallel-edge and looped multigraph witnesses.

## Main declarations

* `Graph.edgeCount`, `Graph.innerEdges`, `Graph.edgesBetween`, `Graph.volume`,
  `Graph.graphVolume`, `Graph.edgeExpansion`: multigraph edge, cut, volume, and expansion
  invariants.
* `Graph.volume_eq_two_mul_innerEdges_add_edgesBetween`, `Graph.graphVolume_eq_two_mul_edgeCount`,
  `Graph.innerEdges_add_edgesBetween_add_innerEdges_compl`,
  `Graph.finsum_volume_of_isVertexPartition`, `Graph.finsum_ncard_of_isVertexPartition`,
  `Graph.edgeExpansion_nonneg`, `Graph.edgeExpansion_le_div`,
  `Graph.exists_subset_edgeExpansion_eq`: handshaking, partition sums, and expansion attainment.
* `Graph.modularityScore`, `Graph.modularity`, `Graph.exists_isVertexPartition_modularityScore_eq`,
  `Graph.modularityScore_le_modularity`, `Graph.modularity_nonneg`, `Graph.modularity_lt_one`,
  `Graph.modularityScore_eq_one_sub_cut_sub_sq`, `Graph.innerEdges_div_sub_sq_compl`,
  `Graph.isVertexPartition_pair_compl`, `Graph.modularityScore_pair_compl`,
  `Graph.modularityScore_pair_compl_eq_mul_volume_sub`: modularity API and structural identities.
* `Graph.modularity_banana_fin_two`, `Graph.exists_loop_multigraph_modularity_eq_quarter`:
  concrete non-vacuity and exact modularity witnesses.

## References

* Katarzyna Rybarczyk, Małgorzata Sulkowska, *Modularity of preferential attachment graphs*,
  arXiv:2501.06771 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Function
open scoped Graph

universe u v

namespace Graph

/-! ### Multigraph Edge, Cut, Volume, and Edge-Expansion Invariants -/

section Invariants

variable {α : Type u} {β : Type v}

/-- Total number of edges `e(G) = |E(G)|` of a multigraph `G`. -/
noncomputable def edgeCount (G : Graph α β) : ℕ := E(G).ncard

/-- Unfolding characterization of `Graph.edgeCount`. -/
theorem edgeCount_def (G : Graph α β) : G.edgeCount = E(G).ncard := by rw [edgeCount]

/-- An edgeless multigraph (`E(G) = ∅`) has `G.edgeCount = 0`. -/
@[simp, grind =] theorem edgeCount_of_edgeSet_eq_empty {G : Graph α β} (hE : E(G) = ∅) :
    G.edgeCount = 0 := by rw [edgeCount_def, hE, ncard_empty]

/-- On a finite-edge multigraph with `E(G)` nonempty, `0 < G.edgeCount`. -/
theorem edgeCount_pos {G : Graph α β} [Finite E(G)] (hE : E(G).Nonempty) : 0 < G.edgeCount :=
  (Set.ncard_pos (Set.toFinite E(G))).mpr hE

/-- Number of internal edges `e_G(S) = |E(G[S])|` with all endpoints inside `S`. -/
noncomputable def innerEdges (G : Graph α β) (S : Set α) : ℕ := E(G.induce S).ncard

/-- Unfolding characterization of `Graph.innerEdges`. -/
theorem innerEdges_def (G : Graph α β) (S : Set α) : G.innerEdges S = E(G.induce S).ncard := by
  rw [innerEdges]

/-- The empty vertex subset contains `0` internal edges. -/
@[simp, grind =] theorem innerEdges_empty (G : Graph α β) : G.innerEdges ∅ = 0 := by
  have hempty : E(G.induce (∅ : Set α)) = ∅ := by ext e; simp [Graph.edgeSet_induce]
  rw [innerEdges_def, hempty, ncard_empty]

/-- The internal edge count on `V(G)` equals `G.edgeCount`. -/
@[simp, grind =] theorem innerEdges_vertexSet (G : Graph α β) :
    G.innerEdges V(G) = G.edgeCount := by rw [innerEdges_def, G.induce_vertexSet, edgeCount_def]

/-- Intersecting `S` with `V(G)` leaves `G.innerEdges S` unchanged. -/
@[simp, grind =] theorem innerEdges_inter_vertexSet (G : Graph α β) (S : Set α) :
    G.innerEdges (S ∩ V(G)) = G.innerEdges S := by
  have hEq : E(G.induce (S ∩ V(G))) = E(G.induce S) := by
    ext e; simp only [Graph.edgeSet_induce, mem_inter_iff]
    exact ⟨fun ⟨x, y, hxy, ⟨hxS, _⟩, ⟨hyS, _⟩⟩ ↦ ⟨x, y, hxy, hxS, hyS⟩,
      fun ⟨x, y, hxy, hxS, hyS⟩ ↦ ⟨x, y, hxy, ⟨hxS, hxy.left_mem⟩, ⟨hyS, hxy.right_mem⟩⟩⟩
  rw [innerEdges_def, innerEdges_def, hEq]

private theorem edgeSet_induce_subset_edgeSet (G : Graph α β) (S : Set α) :
    E(G.induce S) ⊆ E(G) := fun _ ⟨_, _, hxy, _, _⟩ ↦ hxy.edge_mem

/-- Monotonicity of `G.innerEdges` on finite-edge multigraphs. -/
theorem innerEdges_mono {G : Graph α β} [Finite E(G)] {S U : Set α} (hSU : S ⊆ U) :
    G.innerEdges S ≤ G.innerEdges U :=
  ncard_le_ncard (fun _ ⟨x, y, hxy, hx, hy⟩ ↦ ⟨x, y, hxy, hSU hx, hSU hy⟩)
    ((Set.toFinite E(G)).subset (edgeSet_induce_subset_edgeSet G U))

/-- For every subset `S`, `G.innerEdges S ≤ G.edgeCount` on a finite-edge multigraph. -/
theorem innerEdges_le_edgeCount (G : Graph α β) [Finite E(G)] (S : Set α) :
    G.innerEdges S ≤ G.edgeCount := by
  rw [← innerEdges_vertexSet G, ← innerEdges_inter_vertexSet G S]
  exact innerEdges_mono inter_subset_right

/-- Number of edges `e_G(S, U)` of `G` incident with at least one vertex in `S` and one in `U`. -/
noncomputable def edgesBetween (G : Graph α β) (S U : Set α) : ℕ :=
  {e ∈ E(G) | (∃ x ∈ S, G.Inc e x) ∧ (∃ y ∈ U, G.Inc e y)}.ncard

/-- Unfolding characterization of `Graph.edgesBetween`. -/
theorem edgesBetween_def (G : Graph α β) (S U : Set α) :
    G.edgesBetween S U = {e ∈ E(G) | (∃ x ∈ S, G.Inc e x) ∧ (∃ y ∈ U, G.Inc e y)}.ncard := by
  rw [edgesBetween]

/-- Symmetry of `edgesBetween`: `e_G(S, U) = e_G(U, S)`. -/
theorem edgesBetween_comm (G : Graph α β) (S U : Set α) :
    G.edgesBetween S U = G.edgesBetween U S := by
  rw [edgesBetween_def, edgesBetween_def]; congr 1; ext e; exact and_congr_right' and_comm

/-- No edges lie between `∅` and `U`. -/
@[simp, grind =] theorem edgesBetween_empty_left (G : Graph α β) (U : Set α) :
    G.edgesBetween ∅ U = 0 := by rw [edgesBetween_def]; simp

/-- No edges lie between `S` and `∅`. -/
@[simp, grind =] theorem edgesBetween_empty_right (G : Graph α β) (S : Set α) :
    G.edgesBetween S ∅ = 0 := by rw [edgesBetween_comm, edgesBetween_empty_left]

/-- Intersecting the left vertex set with `V(G)` leaves `G.edgesBetween S U` unchanged. -/
@[simp, grind =] theorem edgesBetween_inter_vertexSet_left (G : Graph α β) (S U : Set α) :
    G.edgesBetween (S ∩ V(G)) U = G.edgesBetween S U := by
  rw [edgesBetween_def, edgesBetween_def]; congr 1; ext e
  simp only [Set.mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun ⟨he, ⟨x, ⟨hxS, _⟩, hx⟩, hy⟩ ↦ ⟨he, ⟨x, hxS, hx⟩, hy⟩,
    fun ⟨he, ⟨x, hxS, hx⟩, hy⟩ ↦ ⟨he, ⟨x, ⟨hxS, hx.vertex_mem⟩, hx⟩, hy⟩⟩

/-- Intersecting the right vertex set with `V(G)` leaves `G.edgesBetween S U` unchanged. -/
@[simp, grind =] theorem edgesBetween_inter_vertexSet_right (G : Graph α β) (S U : Set α) :
    G.edgesBetween S (U ∩ V(G)) = G.edgesBetween S U := by
  rw [edgesBetween_comm, edgesBetween_inter_vertexSet_left, edgesBetween_comm]

/-- The count of edges between `S` and `V(G) \ S` equals `(G.edgeCut S).ncard`. -/
@[simp, grind =] theorem edgesBetween_compl_eq_ncard_edgeCut (G : Graph α β) (S : Set α) :
    G.edgesBetween S (V(G) \ S) = (G.edgeCut S).ncard := by
  rw [edgesBetween_def]; congr 1; ext e
  simp only [Set.mem_ofPred_eq, Graph.mem_edgeCut_iff, mem_sdiff]
  refine ⟨fun ⟨_, ⟨x, hxS, z, hxz⟩, ⟨y, ⟨_, hyS⟩, hincy⟩⟩ ↦ ?_,
    fun ⟨u, v, huv, huS, hvS⟩ ↦
      ⟨huv.edge_mem, ⟨u, huS, huv.inc_left⟩, ⟨v, ⟨huv.right_mem, hvS⟩, huv.inc_right⟩⟩⟩
  rcases hincy.eq_or_eq_of_isLink hxz with rfl | rfl
  exacts [(hyS hxS).elim, ⟨x, y, hxz, hxS, hyS⟩]

/-- Volume `\mathrm{vol}_G(S) = \sum_{v \in S \cap V(G)} \deg_G(v)` of a vertex subset `S` in `G`,
counting nonloop incidences once and loops twice via `Graph.degree`. -/
noncomputable def volume (G : Graph α β) (S : Set α) : ℕ :=
  ∑ᶠ v ∈ (S ∩ V(G) : Set α), G.degree v

/-- Total volume `\mathrm{vol}(G) = \mathrm{vol}_G(V(G))` of a multigraph `G`. -/
noncomputable def graphVolume (G : Graph α β) : ℕ := G.volume V(G)

/-- Unfolding characterization of `Graph.volume`. -/
theorem volume_def (G : Graph α β) (S : Set α) :
    G.volume S = ∑ᶠ v ∈ (S ∩ V(G) : Set α), G.degree v := by rw [volume]

/-- Unfolding characterization of `Graph.graphVolume`. -/
theorem graphVolume_def (G : Graph α β) : G.graphVolume = G.volume V(G) := by rw [graphVolume]

/-- The empty vertex set has volume `0`. -/
@[simp, grind =] theorem volume_empty (G : Graph α β) : G.volume ∅ = 0 := by
  rw [volume_def, empty_inter, finsum_mem_empty]

/-- Intersecting `S` with `V(G)` leaves `G.volume S` unchanged. -/
@[simp, grind =] theorem volume_inter_vertexSet (G : Graph α β) (S : Set α) :
    G.volume (S ∩ V(G)) = G.volume S := by rw [volume_def, volume_def, inter_assoc, inter_self]

/-- For `S ⊆ V(G)`, `G.volume S` equals `∑ᶠ v ∈ S, G.degree v`. -/
theorem volume_eq_finsum_of_subset {G : Graph α β} {S : Set α} (hS : S ⊆ V(G)) :
    G.volume S = ∑ᶠ v ∈ S, G.degree v := by rw [volume_def, inter_eq_self_of_subset_left hS]

/-- When `S ∩ V(G)` is finite, `G.volume S` equals the `Finset` degree sum over `S ∩ V(G)`. -/
theorem volume_eq_sum_toFinset {G : Graph α β} {S : Set α} (hS : (S ∩ V(G)).Finite) :
    G.volume S = ∑ v ∈ hS.toFinset, G.degree v := by
  rw [volume_def, finsum_mem_eq_finite_toFinset_sum G.degree hS]

/-- Finite additivity of `G.volume` over disjoint vertex sets on a finite-vertex multigraph. -/
theorem volume_union_disjoint {G : Graph α β} [Finite V(G)] {S U : Set α} (hSU : Disjoint S U) :
    G.volume (S ∪ U) = G.volume S + G.volume U := by
  have hSfin : (S ∩ V(G)).Finite := (Set.toFinite V(G)).subset inter_subset_right
  have hUfin : (U ∩ V(G)).Finite := (Set.toFinite V(G)).subset inter_subset_right
  rw [volume_def, union_inter_distrib_right,
    finsum_mem_union (hSU.mono inter_subset_left inter_subset_left) hSfin hUfin,
    ← volume_def, ← volume_def]

/-- Monotonicity of `G.volume` on finite-vertex multigraphs. -/
theorem volume_mono {G : Graph α β} [Finite V(G)] {S U : Set α} (hSU : S ⊆ U) :
    G.volume S ≤ G.volume U := by
  rw [← union_sdiff_cancel hSU, volume_union_disjoint disjoint_sdiff_self_right]
  exact Nat.le_add_right _ _

/-- For every subset `S`, `G.volume S ≤ G.graphVolume` on a finite-vertex multigraph. -/
theorem volume_le_graphVolume (G : Graph α β) [Finite V(G)] (S : Set α) :
    G.volume S ≤ G.graphVolume := by
  rw [← volume_inter_vertexSet G S, graphVolume_def]; exact volume_mono inter_subset_right

/-- Subset volume–cut identity `\mathrm{vol}_G(S) = 2 e_G(S) + e_G(S, V(G) \setminus S)`. -/
theorem volume_eq_two_mul_innerEdges_add_edgesBetween (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (S : Set α) : G.volume S = 2 * G.innerEdges S + G.edgesBetween S (V(G) \ S) := by
  have hfin : (S ∩ V(G)).Finite := (Set.toFinite V(G)).subset inter_subset_right
  have hcut : G.edgeCut (S ∩ V(G)) = G.edgeCut S := by
    ext e; simp only [Graph.mem_edgeCut_iff, mem_inter_iff]
    exact ⟨fun ⟨u, v, huv, ⟨huS, _⟩, hv⟩ ↦ ⟨u, v, huv, huS, fun hvS ↦ hv ⟨hvS, huv.right_mem⟩⟩,
      fun ⟨u, v, huv, huS, hvS⟩ ↦ ⟨u, v, huv, ⟨huS, huv.left_mem⟩, fun ⟨hv, _⟩ ↦ hvS hv⟩⟩
  rw [volume_eq_sum_toFinset hfin,
    G.sum_degree_toFinset_eq_two_mul_ncard_induce_add_ncard_edgeCut inter_subset_right hfin,
    ← innerEdges_def, innerEdges_inter_vertexSet, hcut, ← edgesBetween_compl_eq_ncard_edgeCut]

/-- Handshaking identity `\mathrm{vol}(G) = 2 e(G)` on any finite multigraph. -/
@[simp, grind =] theorem graphVolume_eq_two_mul_edgeCount (G : Graph α β) [Finite V(G)]
    [Finite E(G)] : G.graphVolume = 2 * G.edgeCount := by
  rw [graphVolume_def, volume_eq_two_mul_innerEdges_add_edgesBetween, innerEdges_vertexSet,
    sdiff_self, edgesBetween_empty_right, add_zero]

/-- On a finite multigraph with at least one edge, `0 < G.graphVolume`. -/
theorem graphVolume_pos {G : Graph α β} [Finite V(G)] [Finite E(G)] (hE : E(G).Nonempty) :
    0 < G.graphVolume := by
  rw [graphVolume_eq_two_mul_edgeCount]; exact Nat.mul_pos two_pos (edgeCount_pos hE)

/-- Three-way edge-set decomposition
`e_G(S) + e_G(S, V(G) \setminus S) + e_G(V(G) \setminus S) = e(G)`. -/
theorem innerEdges_add_edgesBetween_add_innerEdges_compl (G : Graph α β) [Finite E(G)]
    (S : Set α) :
    G.innerEdges S + G.edgesBetween S (V(G) \ S) + G.innerEdges (V(G) \ S) = G.edgeCount := by
  let A : Set β := E(G.induce S)
  let B : Set β := G.edgeCut S
  let C : Set β := E(G.induce (V(G) \ S))
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hAfin : A.Finite := hEfin.subset (edgeSet_induce_subset_edgeSet G S)
  have hBfin : B.Finite := hEfin.subset G.edgeCut_subset_edgeSet
  have hCfin : C.Finite := hEfin.subset (edgeSet_induce_subset_edgeSet G (V(G) \ S))
  have hAB : Disjoint A B := by
    rw [disjoint_left]; rintro e ⟨x, y, hxy, hxS, hyS⟩ heB
    rcases hxy.mem_edgeCut_iff.mp heB with ⟨_, hy⟩ | ⟨_, hx⟩ <;> [exact hy hyS; exact hx hxS]
  have hABC : Disjoint (A ∪ B) C := by
    rw [disjoint_left]; rintro e heAB ⟨x, y, hxy, ⟨_, hxS⟩, ⟨_, hyS⟩⟩
    rcases heAB with ⟨x', y', hx'y', hx'S, _⟩ | heB
    · rcases hxy.eq_and_eq_or_eq_and_eq hx'y' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hxS hx'S, hyS hx'S]
    · rcases hxy.mem_edgeCut_iff.mp heB with ⟨hx, _⟩ | ⟨hy, _⟩ <;> [exact hxS hx; exact hyS hy]
  have hcov : A ∪ B ∪ C = E(G) := by
    refine Subset.antisymm (union_subset
      (union_subset (edgeSet_induce_subset_edgeSet G S) G.edgeCut_subset_edgeSet)
      (edgeSet_induce_subset_edgeSet G (V(G) \ S))) fun e he ↦ ?_
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
    · exact Or.inl (Or.inl ⟨x, y, hxy, hxS, hyS⟩)
    · exact Or.inl (Or.inr (Graph.mem_edgeCut_iff.mpr ⟨x, y, hxy, hxS, hyS⟩))
    · exact Or.inl (Or.inr (Graph.mem_edgeCut_iff.mpr ⟨y, x, hxy.symm, hyS, hxS⟩))
    · exact Or.inr ⟨x, y, hxy, ⟨hxy.left_mem, hxS⟩, ⟨hxy.right_mem, hyS⟩⟩
  rw [innerEdges_def, edgesBetween_compl_eq_ncard_edgeCut, innerEdges_def, edgeCount_def, ← hcov,
    ncard_union_eq hABC (hAfin.union hBfin) hCfin, ncard_union_eq hAB hAfin hBfin]

/-- Summing `G.volume S` over all parts `S` of a vertex partition `𝒜` recovers `G.graphVolume`. -/
theorem finsum_volume_of_isVertexPartition {G : Graph α β} [Finite V(G)] {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) : (∑ᶠ S ∈ 𝒜, G.volume S) = G.graphVolume := by
  have hcongr : ∑ᶠ S ∈ 𝒜, G.volume S = ∑ᶠ S ∈ 𝒜, ∑ᶠ v ∈ S, G.degree v :=
    finsum_mem_congr rfl fun S hS ↦ volume_eq_finsum_of_subset (h𝒜.subset_vertexSet hS)
  rw [hcongr, ← finsum_mem_sUnion h𝒜.pairwiseDisjoint h𝒜.finite
    (fun S hS ↦ (Set.toFinite V(G)).subset (h𝒜.subset_vertexSet hS)), h𝒜.sUnion_eq,
    graphVolume_def, volume_eq_finsum_of_subset Subset.rfl]

private theorem finsum_one_eq_ncard {X : Set α} (hX : X.Finite) :
    (∑ᶠ _ ∈ X, (1 : ℕ)) = X.ncard := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hX, Finset.sum_const, smul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card X hX]

/-- Summing `S.ncard` over all parts `S` of a vertex partition `𝒜` recovers `V(G).ncard`. -/
theorem finsum_ncard_of_isVertexPartition {G : Graph α β} [Finite V(G)] {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) : (∑ᶠ S ∈ 𝒜, S.ncard) = V(G).ncard := by
  have hcongr : ∑ᶠ S ∈ 𝒜, S.ncard = ∑ᶠ S ∈ 𝒜, ∑ᶠ _ ∈ S, (1 : ℕ) :=
    finsum_mem_congr rfl fun S hS ↦
      (finsum_one_eq_ncard ((Set.toFinite V(G)).subset (h𝒜.subset_vertexSet hS))).symm
  rw [hcongr, ← finsum_mem_sUnion h𝒜.pairwiseDisjoint h𝒜.finite
    (fun S hS ↦ (Set.toFinite V(G)).subset (h𝒜.subset_vertexSet hS)), h𝒜.sUnion_eq,
    finsum_one_eq_ncard (Set.toFinite V(G))]

/-- Edge expansion
`\delta(G) = \min_{S \subseteq V(G), 1 \le |S| \le |V(G)|/2} e_G(S, V(G) \setminus S)/|S|`
when `2 ≤ V(G).ncard` (forcing `V(G).Finite`), and `0` otherwise. -/
noncomputable def edgeExpansion (G : Graph α β) : ℝ :=
  if 2 ≤ V(G).ncard then
    sInf ((fun S : Set α ↦ (G.edgesBetween S (V(G) \ S) : ℝ) / (S.ncard : ℝ)) ''
      {S : Set α | S ⊆ V(G) ∧ 1 ≤ S.ncard ∧ 2 * S.ncard ≤ V(G).ncard})
  else 0

/-- Unfolding characterization of `Graph.edgeExpansion`. -/
theorem edgeExpansion_def (G : Graph α β) :
    G.edgeExpansion =
      if 2 ≤ V(G).ncard then
        sInf ((fun S : Set α ↦ (G.edgesBetween S (V(G) \ S) : ℝ) / (S.ncard : ℝ)) ''
          {S : Set α | S ⊆ V(G) ∧ 1 ≤ S.ncard ∧ 2 * S.ncard ≤ V(G).ncard})
      else 0 := by rw [edgeExpansion]

private theorem finite_edgeExpansionDomains (G : Graph α β) [Finite V(G)] :
    {S : Set α | S ⊆ V(G) ∧ 1 ≤ S.ncard ∧ 2 * S.ncard ≤ V(G).ncard}.Finite :=
  ((Set.toFinite V(G)).powerset).subset fun _ hS ↦ hS.1

private theorem nonempty_edgeExpansionDomains {G : Graph α β} [Finite V(G)]
    (hV : 2 ≤ V(G).ncard) :
    {S : Set α | S ⊆ V(G) ∧ 1 ≤ S.ncard ∧ 2 * S.ncard ≤ V(G).ncard}.Nonempty := by
  obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite V(G))).mp (by omega)
  exact ⟨{v}, singleton_subset_iff.mpr hv, by rw [ncard_singleton],
    by rw [ncard_singleton]; omega⟩

/-- Edge expansion is always nonnegative (`0 ≤ G.edgeExpansion`). -/
theorem edgeExpansion_nonneg (G : Graph α β) : 0 ≤ G.edgeExpansion := by
  rw [edgeExpansion_def]; split_ifs with h
  · have _ : Finite V(G) := (Set.finite_of_ncard_pos (by omega : 0 < V(G).ncard)).to_subtype
    refine le_csInf ((nonempty_edgeExpansionDomains h).image _) ?_
    rintro _ ⟨S, -, rfl⟩; positivity
  · exact le_rfl

/-- Every admissible `S ⊆ V(G)` with `1 ≤ |S|` and `2 |S| ≤ |V(G)|` bounds `G.edgeExpansion`. -/
theorem edgeExpansion_le_div {G : Graph α β} [Finite V(G)] {S : Set α}
    (hSV : S ⊆ V(G)) (hS1 : 1 ≤ S.ncard) (hS2 : 2 * S.ncard ≤ V(G).ncard) :
    G.edgeExpansion ≤ (G.edgesBetween S (V(G) \ S) : ℝ) / (S.ncard : ℝ) := by
  have hV : 2 ≤ V(G).ncard := by omega
  rw [edgeExpansion_def]; split_ifs
  exact csInf_le ((finite_edgeExpansionDomains G).image _).bddBelow
    (mem_image_of_mem _ ⟨hSV, hS1, hS2⟩)

/-- On a finite multigraph with `2 ≤ |V(G)|`, `G.edgeExpansion` is attained on `S ⊆ V(G)`. -/
theorem exists_subset_edgeExpansion_eq {G : Graph α β} [Finite V(G)] (hV : 2 ≤ V(G).ncard) :
    ∃ S ⊆ V(G), 1 ≤ S.ncard ∧ 2 * S.ncard ≤ V(G).ncard ∧
      (G.edgesBetween S (V(G) \ S) : ℝ) / (S.ncard : ℝ) = G.edgeExpansion := by
  obtain ⟨S, ⟨hSV, hS1, hS2⟩, hEq⟩ := Set.Nonempty.csInf_mem
    ((nonempty_edgeExpansionDomains hV).image
      (fun S : Set α ↦ (G.edgesBetween S (V(G) \ S) : ℝ) / (S.ncard : ℝ)))
    ((finite_edgeExpansionDomains G).image _)
  refine ⟨S, hSV, hS1, hS2, ?_⟩; rw [edgeExpansion_def]; split_ifs; exact hEq

end Invariants

/-! ### Newman–Girvan Modularity and Basic Structural Identities -/

section Modularity

variable {α : Type u} {β : Type v}

private theorem sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-- Newman–Girvan modularity score `\mathrm{mod}_{\mathcal{A}}(G)` of `𝒜 : Set (Set α)` on `G`,
conventionally `0` when `E(G) = ∅`. -/
noncomputable def modularityScore (G : Graph α β) (𝒜 : Set (Set α)) : ℝ :=
  if E(G) = ∅ then 0
  else ∑ᶠ S ∈ 𝒜, ((G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
    ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2)

/-- Newman–Girvan modularity `\mathrm{mod}(G) = \sup_{\mathcal{A}} \mathrm{mod}_{\mathcal{A}}(G)`
over all vertex partitions `𝒜` of `G`, conventionally `0` when `E(G) = ∅`. -/
noncomputable def modularity (G : Graph α β) : ℝ :=
  if E(G) = ∅ then 0 else sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜})

/-- Unfolding characterization of `Graph.modularityScore`. -/
theorem modularityScore_def (G : Graph α β) (𝒜 : Set (Set α)) :
    G.modularityScore 𝒜 =
      if E(G) = ∅ then 0
      else ∑ᶠ S ∈ 𝒜, ((G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2) := by rw [modularityScore]

/-- Unfolding characterization of `Graph.modularity`. -/
theorem modularity_def (G : Graph α β) :
    G.modularity =
      if E(G) = ∅ then 0 else sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜}) := by
  rw [modularity]

/-- On an edgeless multigraph (`E(G) = ∅`), `G.modularityScore 𝒜 = 0`. -/
@[simp, grind =] theorem modularityScore_of_edgeSet_eq_empty {G : Graph α β} (hE : E(G) = ∅)
    (𝒜 : Set (Set α)) : G.modularityScore 𝒜 = 0 := by rw [modularityScore_def]; split_ifs; rfl

/-- On an edgeless multigraph (`E(G) = ∅`), `G.modularity = 0`. -/
@[simp, grind =] theorem modularity_of_edgeSet_eq_empty {G : Graph α β} (hE : E(G) = ∅) :
    G.modularity = 0 := by rw [modularity_def]; split_ifs; rfl

/-- Evaluation of `G.modularityScore 𝒜` when `E(G)` is nonempty. -/
theorem modularityScore_of_edgeSet_nonempty {G : Graph α β} (hE : E(G).Nonempty)
    (𝒜 : Set (Set α)) :
    G.modularityScore 𝒜 =
      ∑ᶠ S ∈ 𝒜, ((G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2) := by
  rw [modularityScore_def]; split_ifs with h <;> [exact (hE.ne_empty h).elim; rfl]

/-- Evaluation of `G.modularity` when `E(G)` is nonempty. -/
theorem modularity_of_edgeSet_nonempty {G : Graph α β} (hE : E(G).Nonempty) :
    G.modularity = sSup (G.modularityScore '' {𝒜 | G.IsVertexPartition 𝒜}) := by
  rw [modularity_def]; split_ifs with h <;> [exact (hE.ne_empty h).elim; rfl]

/-- A finite-vertex multigraph admits only finitely many vertex partitions. -/
theorem finite_isVertexPartition (G : Graph α β) [Finite V(G)] :
    {𝒜 : Set (Set α) | G.IsVertexPartition 𝒜}.Finite :=
  (((Set.toFinite V(G)).powerset).powerset).subset fun _ h𝒜 _ hS ↦ h𝒜.subset_vertexSet hS

/-- Every multigraph admits at least one vertex partition (for instance `singleton '' V(G)`). -/
theorem nonempty_isVertexPartition (G : Graph α β) :
    {𝒜 : Set (Set α) | G.IsVertexPartition 𝒜}.Nonempty :=
  ⟨singleton '' V(G), G.isVertexPartition_singletons⟩

/-- On any finite-vertex multigraph, `G.modularity` is attained by a vertex partition `𝒜`. -/
theorem exists_isVertexPartition_modularityScore_eq (G : Graph α β) [Finite V(G)] :
    ∃ 𝒜, G.IsVertexPartition 𝒜 ∧ G.modularityScore 𝒜 = G.modularity := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · refine ⟨singleton '' V(G), G.isVertexPartition_singletons, ?_⟩
    rw [modularityScore_of_edgeSet_eq_empty hE, modularity_of_edgeSet_eq_empty hE]
  · obtain ⟨𝒜, h𝒜, hEq⟩ := Set.Nonempty.csSup_mem
      ((nonempty_isVertexPartition G).image G.modularityScore)
      ((finite_isVertexPartition G).image G.modularityScore)
    exact ⟨𝒜, h𝒜, hEq.trans (modularity_of_edgeSet_nonempty hE).symm⟩

/-- Every vertex partition `𝒜` of a finite-vertex multigraph has score at most `G.modularity`. -/
theorem modularityScore_le_modularity {G : Graph α β} [Finite V(G)] {𝒜 : Set (Set α)}
    (h𝒜 : G.IsVertexPartition 𝒜) : G.modularityScore 𝒜 ≤ G.modularity := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · rw [modularityScore_of_edgeSet_eq_empty hE, modularity_of_edgeSet_eq_empty hE]
  · rw [modularity_of_edgeSet_nonempty hE]
    exact le_csSup ((finite_isVertexPartition G).image G.modularityScore).bddAbove
      (mem_image_of_mem G.modularityScore h𝒜)

/-- The trivial one-part family `{V(G)}` has modularity score `0`. -/
@[simp, grind =] theorem modularityScore_singleton_vertexSet (G : Graph α β) [Finite V(G)]
    [Finite E(G)] : G.modularityScore {V(G)} = 0 := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · exact modularityScore_of_edgeSet_eq_empty hE _
  · have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeCount_pos hE).ne'
    have hVol : (G.graphVolume : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (graphVolume_pos hE).ne'
    rw [modularityScore_of_edgeSet_nonempty hE, finsum_mem_singleton, innerEdges_vertexSet,
      div_self hM, ← graphVolume_def, div_self hVol, one_pow, sub_self]

private theorem vertexSet_nonempty_of_edgeSet_nonempty {G : Graph α β} (hE : E(G).Nonempty) :
    V(G).Nonempty :=
  let ⟨_, he⟩ := hE; let ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he; ⟨x, hxy.left_mem⟩

/-- Modularity of any finite multigraph is nonnegative (`0 ≤ G.modularity`). -/
theorem modularity_nonneg (G : Graph α β) [Finite V(G)] [Finite E(G)] : 0 ≤ G.modularity := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · rw [modularity_of_edgeSet_eq_empty hE]
  · rw [← modularityScore_singleton_vertexSet G]
    exact modularityScore_le_modularity
      (G.isVertexPartition_singleton (vertexSet_nonempty_of_edgeSet_nonempty hE))

/-- Cut-rewritten modularity score identity for any vertex partition `𝒜` of a finite multigraph
with at least one edge. -/
theorem modularityScore_eq_one_sub_cut_sub_sq {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) :
    G.modularityScore 𝒜 =
      1 - (∑ᶠ S ∈ 𝒜, (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ))) -
        ∑ᶠ S ∈ 𝒜, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
  have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeCount_pos hE).ne'
  have hfin : 𝒜.Finite := h𝒜.finite
  have hvol_nat : ∑ S ∈ hfin.toFinset, G.volume S = 2 * G.edgeCount := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_volume_of_isVertexPartition h𝒜,
      graphVolume_eq_two_mul_edgeCount]
  have hsplit : ∀ S ∈ hfin.toFinset,
      (G.volume S : ℝ) = 2 * (G.innerEdges S : ℝ) + (G.edgesBetween S (V(G) \ S) : ℝ) :=
    fun S _ ↦ by exact_mod_cast volume_eq_two_mul_innerEdges_add_edgesBetween G S
  have hsum_real : 2 * (∑ S ∈ hfin.toFinset, (G.innerEdges S : ℝ)) +
      ∑ S ∈ hfin.toFinset, (G.edgesBetween S (V(G) \ S) : ℝ) = 2 * (G.edgeCount : ℝ) := by
    have h1 : (∑ S ∈ hfin.toFinset, (G.volume S : ℝ)) = 2 * (G.edgeCount : ℝ) := by
      exact_mod_cast hvol_nat
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at h1; exact h1
  rw [modularityScore_of_edgeSet_nonempty hE, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_sub_distrib]
  congr 1; rw [sum_div_eq, sum_div_eq]
  have hdiv : (∑ x ∈ hfin.toFinset, (G.innerEdges x : ℝ)) / (G.edgeCount : ℝ) +
      (∑ x ∈ hfin.toFinset, (G.edgesBetween x (V(G) \ x) : ℝ)) / (2 * (G.edgeCount : ℝ)) = 1 := by
    field_simp; linarith
  linarith

/-- On a finite multigraph with at least one edge, every vertex partition `𝒜` satisfies
`G.modularityScore 𝒜 < 1`. -/
theorem modularityScore_lt_one {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G).Nonempty) {𝒜 : Set (Set α)} (h𝒜 : G.IsVertexPartition 𝒜) :
    G.modularityScore 𝒜 < 1 := by
  have hfin : 𝒜.Finite := h𝒜.finite
  have hcut_nonneg :
      0 ≤ ∑ᶠ S ∈ 𝒜, (G.edgesBetween S (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hvol_pos : 0 < G.graphVolume := graphVolume_pos hE
  have hsum_ne : (∑ᶠ S ∈ 𝒜, G.volume S) ≠ 0 := by
    rw [finsum_volume_of_isVertexPartition h𝒜]; exact hvol_pos.ne'
  obtain ⟨S₀, hS₀, hS₀_ne⟩ := exists_ne_zero_of_finsum_mem_ne_zero hsum_ne
  have hS₀_pos : 0 < ((G.volume S₀ : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
    have hvpos : 0 < (G.volume S₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS₀_ne)
    have hgpos : 0 < (G.graphVolume : ℝ) := Nat.cast_pos.mpr hvol_pos
    positivity
  have hsq_pos : 0 < ∑ᶠ S ∈ 𝒜, ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact lt_of_lt_of_le hS₀_pos
      (Finset.single_le_sum (f := fun S ↦ ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (hfin.mem_toFinset.mpr hS₀))
  rw [modularityScore_eq_one_sub_cut_sub_sq hE h𝒜]; linarith

/-- On a finite multigraph with at least one edge, `G.modularity < 1`. -/
theorem modularity_lt_one {G : Graph α β} [Finite V(G)] [Finite E(G)] (hE : E(G).Nonempty) :
    G.modularity < 1 := by
  obtain ⟨𝒜, h𝒜, hEq⟩ := exists_isVertexPartition_modularityScore_eq G
  exact hEq ▸ modularityScore_lt_one hE h𝒜

/-- Two-part modularity summand symmetry: `V(G) \ S` and `S` have identical modularity summands. -/
theorem innerEdges_div_sub_sq_compl (G : Graph α β) [Finite V(G)] [Finite E(G)] (S : Set α) :
    (G.innerEdges (V(G) \ S) : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume (V(G) \ S) : ℝ) / (G.graphVolume : ℝ)) ^ 2 =
      (G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2 := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · simp [edgeCount_of_edgeSet_eq_empty hE, graphVolume_eq_two_mul_edgeCount]
  · have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeCount_pos hE).ne'
    have hcut_symm :
        G.edgesBetween (V(G) \ S) (V(G) \ (V(G) \ S)) = G.edgesBetween S (V(G) \ S) := by
      rw [edgesBetween_compl_eq_ncard_edgeCut, G.edgeCut_vertexSet_diff,
        ← edgesBetween_compl_eq_ncard_edgeCut]
    have hv1 : (G.volume S : ℝ) =
        2 * (G.innerEdges S : ℝ) + (G.edgesBetween S (V(G) \ S) : ℝ) := by
      exact_mod_cast volume_eq_two_mul_innerEdges_add_edgesBetween G S
    have hv2 : (G.volume (V(G) \ S) : ℝ) =
        2 * (G.innerEdges (V(G) \ S) : ℝ) + (G.edgesBetween S (V(G) \ S) : ℝ) := by
      have h := volume_eq_two_mul_innerEdges_add_edgesBetween G (V(G) \ S)
      rw [hcut_symm] at h; exact_mod_cast h
    have he : (G.innerEdges S : ℝ) + (G.edgesBetween S (V(G) \ S) : ℝ) +
        (G.innerEdges (V(G) \ S) : ℝ) = (G.edgeCount : ℝ) := by
      exact_mod_cast innerEdges_add_edgesBetween_add_innerEdges_compl G S
    have hg : (G.graphVolume : ℝ) = 2 * (G.edgeCount : ℝ) := by
      exact_mod_cast graphVolume_eq_two_mul_edgeCount G
    rw [hg, hv1, hv2, ← he]; field_simp; ring

/-- If `S ⊆ V(G)` and both `S` and `V(G) \ S` are nonempty, `{S, V(G) \ S}` is a vertex partition
of `G`. -/
theorem isVertexPartition_pair_compl {G : Graph α β} {S : Set α} (hS : S ⊆ V(G))
    (hSne : S.Nonempty) (hCne : (V(G) \ S).Nonempty) :
    G.IsVertexPartition {S, V(G) \ S} := by
  refine (Graph.isVertexPartition_def _ _).mpr ⟨?_, ?_, ?_⟩
  · intro A hA B hB hAB
    rcases mem_insert_iff.mp hA with rfl | hA' <;> rcases mem_insert_iff.mp hB with rfl | hB'
    · exact (hAB rfl).elim
    · rw [mem_singleton_iff.mp hB']; exact disjoint_sdiff_self_right
    · rw [mem_singleton_iff.mp hA']; exact disjoint_sdiff_self_left
    · exact (hAB ((mem_singleton_iff.mp hA').trans (mem_singleton_iff.mp hB').symm)).elim
  · intro A hA; rcases mem_insert_iff.mp hA with rfl | hA'
    exacts [hSne, (mem_singleton_iff.mp hA') ▸ hCne]
  · rw [sUnion_insert, sUnion_singleton, union_sdiff_cancel hS]

/-- Modularity score of a two-part partition `{S, V(G) \ S}` equals twice the summand of `S`. -/
theorem modularityScore_pair_compl {G : Graph α β} [Finite V(G)] [Finite E(G)] {S : Set α}
    (hSne : S.Nonempty) :
    G.modularityScore {S, V(G) \ S} =
      2 * ((G.innerEdges S : ℝ) / (G.edgeCount : ℝ) -
        ((G.volume S : ℝ) / (G.graphVolume : ℝ)) ^ 2) := by
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · simp [modularityScore_of_edgeSet_eq_empty hE, edgeCount_of_edgeSet_eq_empty hE,
      graphVolume_eq_two_mul_edgeCount, zero_pow two_ne_zero]
  · have hne : S ≠ V(G) \ S := fun hEq ↦
      let ⟨x, hx⟩ := hSne; (hEq ▸ hx : x ∈ V(G) \ S).2 hx
    rw [modularityScore_of_edgeSet_nonempty hE, finsum_mem_pair hne, innerEdges_div_sub_sq_compl,
      two_mul]

/-- Volume–cut expression for the modularity score of a two-part partition `{S, V(G) \ S}`. -/
theorem modularityScore_pair_compl_eq_mul_volume_sub {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {S : Set α} (hSne : S.Nonempty) :
    G.modularityScore {S, V(G) \ S} =
      (G.volume S : ℝ) * (G.volume (V(G) \ S) : ℝ) / (2 * (G.edgeCount : ℝ) ^ 2) -
        (G.edgesBetween S (V(G) \ S) : ℝ) / (G.edgeCount : ℝ) := by
  rw [modularityScore_pair_compl hSne]
  rcases E(G).eq_empty_or_nonempty with hE | hE
  · simp [edgeCount_of_edgeSet_eq_empty hE, graphVolume_eq_two_mul_edgeCount, zero_pow two_ne_zero]
  · have hM : (G.edgeCount : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (edgeCount_pos hE).ne'
    have hdisj : Disjoint (S ∩ V(G)) (V(G) \ S) :=
      disjoint_sdiff_self_right.mono_left inter_subset_left
    have hunion : (S ∩ V(G)) ∪ (V(G) \ S) = V(G) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    have hv_union : G.volume S + G.volume (V(G) \ S) = G.graphVolume := by
      rw [← volume_inter_vertexSet G S, ← volume_union_disjoint hdisj, hunion, graphVolume_def]
    have hv_sum : (G.volume S : ℝ) + (G.volume (V(G) \ S) : ℝ) = 2 * (G.edgeCount : ℝ) := by
      rw [graphVolume_eq_two_mul_edgeCount] at hv_union; exact_mod_cast hv_union
    have hv1 : (G.volume S : ℝ) =
        2 * (G.innerEdges S : ℝ) + (G.edgesBetween S (V(G) \ S) : ℝ) := by
      exact_mod_cast volume_eq_two_mul_innerEdges_add_edgesBetween G S
    have hg : (G.graphVolume : ℝ) = 2 * (G.edgeCount : ℝ) := by
      exact_mod_cast graphVolume_eq_two_mul_edgeCount G
    have hv2 : (G.volume (V(G) \ S) : ℝ) = 2 * (G.edgeCount : ℝ) - (G.volume S : ℝ) := by linarith
    rw [hg, hv2, hv1]; field_simp; ring

end Modularity

/-! ### Concrete Non-Vacuity and Exact Modularity Witnesses -/

section Witnesses

private theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private theorem fin_two_edgeExpansion_eq {β : Type v} {G : Graph (Fin 2) β}
    (hV : V(G) = Set.univ) : G.edgeExpansion = ((G.edgeCut {0}).ncard : ℝ) := by
  have hV_card : V(G).ncard = 2 := by rw [hV]; simp
  have hcompl0 : V(G) \ ({0} : Set (Fin 2)) = {1} := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [hV]
  have hcut1 : (G.edgeCut ({1} : Set (Fin 2))).ncard = (G.edgeCut ({0} : Set (Fin 2))).ncard := by
    rw [← hcompl0, G.edgeCut_vertexSet_diff]
  refine le_antisymm ?_ ?_
  · have hle := edgeExpansion_le_div (G := G) (S := {0}) (by rw [hV]; exact subset_univ _)
      (by rw [ncard_singleton]) (by rw [ncard_singleton, hV_card])
    simpa [edgesBetween_compl_eq_ncard_edgeCut] using hle
  · obtain ⟨S, _, hS1, hS2, hEq⟩ := exists_subset_edgeExpansion_eq (G := G) (by omega)
    obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp (by omega : S.ncard = 1)
    rw [← hEq, ncard_singleton, Nat.cast_one, div_one, edgesBetween_compl_eq_ncard_edgeCut]
    rcases fin_two_eq_zero_or_one x with rfl | rfl <;> [exact le_rfl; rw [hcut1]]

private theorem fin_two_modularity_eq {β : Type v} {G : Graph (Fin 2) β} [Finite E(G)]
    (hV : V(G) = Set.univ) : G.modularity = max 0 (G.modularityScore {{0}, {1}}) := by
  have hV_card : V(G).ncard = 2 := by rw [hV]; simp
  have hcompl0 : V(G) \ ({0} : Set (Fin 2)) = {1} := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [hV]
  have hcompl1 : V(G) \ ({1} : Set (Fin 2)) = {0} := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [hV]
  refine le_antisymm ?_ (max_le (modularity_nonneg G) ?_)
  · obtain ⟨𝒜, h𝒜, hEq⟩ := exists_isVertexPartition_modularityScore_eq G
    rw [← hEq]
    have hle2 : 𝒜.ncard ≤ 2 := h𝒜.ncard_le_ncard_vertexSet.trans_eq hV_card
    have hpos : 0 < 𝒜.ncard := h𝒜.ncard_pos ⟨0, by simp [hV]⟩
    rcases (by omega : 𝒜.ncard = 1 ∨ 𝒜.ncard = 2) with h1 | h2
    · obtain ⟨S, rfl⟩ := Set.ncard_eq_one.mp h1
      have hSV : S = V(G) := by simpa using h𝒜.sUnion_eq
      rw [hSV, modularityScore_singleton_vertexSet]; exact le_max_left _ _
    · obtain ⟨S₁, S₂, hne, rfl⟩ := Set.ncard_eq_two.mp h2
      have hdisj : Disjoint S₁ S₂ := h𝒜.pairwiseDisjoint (mem_insert S₁ {S₂})
        (mem_insert_of_mem S₁ (mem_singleton S₂)) hne
      have hunion : S₁ ∪ S₂ = V(G) := by simpa using h𝒜.sUnion_eq
      have hS₁_card : S₁.ncard = 1 := by
        have hsum := ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂)
        have hc1 : 1 ≤ S₁.ncard :=
          (Set.ncard_pos (Set.toFinite S₁)).mpr (h𝒜.nonempty_of_mem (mem_insert S₁ {S₂}))
        have hc2 : 1 ≤ S₂.ncard := (Set.ncard_pos (Set.toFinite S₂)).mpr
          (h𝒜.nonempty_of_mem (mem_insert_of_mem S₁ (mem_singleton S₂)))
        rw [hunion, hV_card] at hsum; omega
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hS₁_card
      have hS₂_eq : S₂ = V(G) \ {x} := by
        ext y; simp only [mem_sdiff, ← hunion, mem_union, mem_singleton_iff]
        exact ⟨fun hy ↦ ⟨Or.inr hy, fun hyx ↦ disjoint_left.mp hdisj (hyx ▸ rfl) hy⟩,
          fun ⟨hy, hne_x⟩ ↦ hy.resolve_left hne_x⟩
      rw [hS₂_eq]
      rcases fin_two_eq_zero_or_one x with rfl | rfl
      · rw [hcompl0]; exact le_max_right _ _
      · rw [hcompl1, pair_comm]; exact le_max_right _ _
  · rw [← hcompl0]
    exact modularityScore_le_modularity
      (isVertexPartition_pair_compl (by rw [hV]; exact subset_univ _) (singleton_nonempty 0)
        (by rw [hcompl0]; exact singleton_nonempty 1))

/-- Exact invariants and modularity of `Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))`. -/
theorem modularity_banana_fin_two :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    G.edgeCount = 2 ∧ G.graphVolume = 4 ∧ G.edgeExpansion = 2 ∧
      G.modularityScore {{0}, {1}} = -1 / 2 ∧ G.modularity = 0 := by
  dsimp only; let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hV_univ : V(G) = (Set.univ : Set (Fin 2)) := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [G]
  have hedge : G.edgeCount = 2 := by rw [edgeCount_def, Graph.edgeSet_banana]; simp
  have hvol : G.graphVolume = 4 := by rw [graphVolume_eq_two_mul_edgeCount, hedge]
  have hcompl0 : V(G) \ ({0} : Set (Fin 2)) = {1} := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [G]
  have hinner0 : G.innerEdges {0} = 0 := by
    have hempty : E(G.induce ({0} : Set (Fin 2))) = ∅ := by ext e; simp [G, Graph.edgeSet_induce]
    rw [innerEdges_def, hempty, ncard_empty]
  have hvol0 : G.volume {0} = 2 := by
    rw [volume_eq_two_mul_innerEdges_add_edgesBetween, hinner0,
      edgesBetween_compl_eq_ncard_edgeCut, Graph.edgeCut_banana_singleton h01]; simp
  have hscore_pair : G.modularityScore {{0}, {1}} = -1 / 2 := by
    rw [← hcompl0, modularityScore_pair_compl (singleton_nonempty (0 : Fin 2)),
      hinner0, hedge, hvol0, hvol]; norm_num
  exact ⟨hedge, hvol,
    by rw [fin_two_edgeExpansion_eq hV_univ, Graph.edgeCut_banana_singleton h01]; simp,
    hscore_pair, by rw [fin_two_modularity_eq hV_univ, hscore_pair]; norm_num⟩

/-- Concrete positive-modularity witness: an `8`-edge looped multigraph `G` on `Fin 2` with
minimum degree `≥ 4`, `G.edgeExpansion = 2`, and `G.modularity = 1 / 4`. -/
theorem exists_loop_multigraph_modularity_eq_quarter :
    ∃ G : Graph (Fin 2) (Fin 8),
      V(G).ncard = 2 ∧ G.edgeCount = 4 * V(G).ncard ∧ (∀ v ∈ V(G), 4 ≤ G.degree v) ∧
        G.edgeExpansion = 2 ∧ G.modularity = 1 / 4 := by
  let G : Graph (Fin 2) (Fin 8) :=
    { vertexSet := Set.univ, edgeSet := Set.univ
      IsLink := fun e x y ↦ (e.val < 3 ∧ x = 0 ∧ y = 0) ∨ (3 ≤ e.val ∧ e.val < 6 ∧ x = 1 ∧ y = 1) ∨
        (6 ≤ e.val ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [Or.inl ⟨h1, rfl, rfl⟩, Or.inr (Or.inl ⟨h1, h2, rfl, rfl⟩),
          Or.inr (Or.inr ⟨h1, Or.inr ⟨rfl, rfl⟩⟩), Or.inr (Or.inr ⟨h1, Or.inl ⟨rfl, rfl⟩⟩)]⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
        rcases h1 with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          rcases h2 with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
      edge_mem_iff_exists_isLink := fun e ↦ by
        simp only [mem_univ, true_iff]
        by_cases h3 : e.val < 3
        · exact ⟨0, 0, Or.inl ⟨h3, rfl, rfl⟩⟩
        · by_cases h6 : e.val < 6
          exacts [⟨1, 1, Or.inr (Or.inl ⟨by omega, h6, rfl, rfl⟩)⟩,
            ⟨0, 1, Or.inr (Or.inr ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩)⟩] }
  have hV_univ : V(G) = Set.univ := rfl
  have hV_card : V(G).ncard = 2 := by rw [hV_univ]; simp
  have hedge : G.edgeCount = 8 := by
    rw [edgeCount_def]; change (Set.univ : Set (Fin 8)).ncard = 8; simp
  have hvol : G.graphVolume = 16 := by rw [graphVolume_eq_two_mul_edgeCount, hedge]
  have hinner0 : G.innerEdges {0} = 3 := by
    have hset : E(G.induce ({0} : Set (Fin 2))) = (({0, 1, 2} : Finset (Fin 8)) : Set (Fin 8)) := by
      ext e; simp only [Graph.edgeSet_induce, mem_singleton_iff, Finset.mem_coe]
      refine ⟨fun ⟨x, y, hxy, hx0, hy0⟩ ↦ ?_, fun he ↦ ?_⟩
      · subst hx0 hy0; rcases hxy with ⟨h, -, -⟩ | ⟨_, _, h01, -⟩ | ⟨_, ⟨_, h01⟩ | ⟨h10, _⟩⟩
        exacts [by revert e h; decide, absurd h01 (by decide),
          absurd h01 (by decide), absurd h10 (by decide)]
      · refine ⟨0, 0, Or.inl ⟨?_, rfl, rfl⟩, rfl, rfl⟩; revert e he; decide
    rw [innerEdges_def, hset, Set.ncard_coe_finset]; decide
  have hcut0 : (G.edgeCut ({0} : Set (Fin 2))).ncard = 2 := by
    have hset : G.edgeCut ({0} : Set (Fin 2)) = (({6, 7} : Finset (Fin 8)) : Set (Fin 8)) := by
      ext e; simp only [Graph.mem_edgeCut_iff, mem_singleton_iff, Finset.mem_coe]
      refine ⟨fun ⟨u, v, huv, hu0, hv⟩ ↦ ?_, fun he ↦ ?_⟩
      · subst hu0; rcases huv with ⟨_, -, hv0⟩ | ⟨_, _, h01, -⟩ | ⟨h6, _⟩
        exacts [(hv hv0).elim, absurd h01 (by decide), by revert e h6; decide]
      · refine ⟨0, 1, Or.inr (Or.inr ⟨?_, Or.inl ⟨rfl, rfl⟩⟩), rfl, by decide⟩; revert e he; decide
    rw [hset, Set.ncard_coe_finset]; decide
  have hvol0 : G.volume {0} = 8 := by
    rw [volume_eq_two_mul_innerEdges_add_edgesBetween, hinner0,
      edgesBetween_compl_eq_ncard_edgeCut, hcut0]
  have hdeg0 : G.degree 0 = 8 := by
    have hv := volume_eq_finsum_of_subset (G := G) (subset_univ ({0} : Set (Fin 2)))
    rw [finsum_mem_singleton, hvol0] at hv; exact hv.symm
  have hcompl0 : V(G) \ ({0} : Set (Fin 2)) = {1} := by
    ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [G]
  have hdeg1 : G.degree 1 = 8 := by
    have hunion : ({0} : Set (Fin 2)) ∪ {1} = V(G) := by
      ext x; rcases fin_two_eq_zero_or_one x with rfl | rfl <;> simp [G]
    have hsum := volume_union_disjoint (G := G) (by simp : Disjoint ({0} : Set (Fin 2)) {1})
    rw [hunion, ← graphVolume_def, hvol, hvol0,
      volume_eq_finsum_of_subset (subset_univ ({1} : Set (Fin 2))), finsum_mem_singleton] at hsum
    omega
  have hscore_pair : G.modularityScore {{0}, {1}} = 1 / 4 := by
    rw [← hcompl0, modularityScore_pair_compl (singleton_nonempty (0 : Fin 2)),
      hinner0, hedge, hvol0, hvol]; norm_num
  exact ⟨G, hV_card, by rw [hedge, hV_card],
    fun v _ ↦ by rcases fin_two_eq_zero_or_one v with rfl | rfl <;> omega,
    by rw [fin_two_edgeExpansion_eq hV_univ, hcut0]; norm_num,
    by rw [fin_two_modularity_eq hV_univ, hscore_pair]; norm_num⟩

end Witnesses

end Graph
