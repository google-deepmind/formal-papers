module

public import PaperLib.Combinatorics.Graph.Degree
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Combinatorics.Graph.Bipartition

import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Combinatorics.Graph.Regular.Basic

/-!
# Biadjacency Matrices and Spanning Subgraphs of Bipartite Multigraphs

This module develops `k`-regularity (`Graph.IsRegularOfDegree`), edge-multiplicity sets
(`Graph.linkEdgeSet`), natural-number edge multiplicities (`Graph.edgeMultiplicity`), and
biadjacency matrices (`Graph.biadjMatrix`) directly on Mathlib's multigraph carrier `Graph α β`,
connects row and column sums of `G.biadjMatrix L R` to vertex valencies (`Graph.degree`) and
`k`-regularity (`Graph.IsRegularOfDegree`) under a displayed bipartition `G.IsBipartition L R`,
proves that a nonnegative integer matrix `B : Matrix L R ℕ` is realized by the edge multiplicities
of a spanning subgraph `H ≤s G` if and only if `∀ x y, B x y ≤ G.biadjMatrix L R x y`, and
constructs the canonical bipartite multigraph `Graph.ofBiadjMatrix A` from an arbitrary matrix
`A : Matrix X Y ℕ`.

## Main declarations

* 
  
  `Graph.isRegularOfDegree_ofSimpleGraph_iff`: `k`-regularity
  for multigraphs via incidence-set cardinality, isomorphism invariance, and `SimpleGraph` bridge.
* `Graph.linkEdgeSet`: the set `{e | G.IsLink e x y}` of edges linking `x` and `y` in `G`.
* `Graph.edgeMultiplicity`: the edge multiplicity `(G.linkEdgeSet x y).ncard` between `x` and `y`.
* `Graph.biadjMatrix`: the `L × R` biadjacency matrix
  `Matrix.of fun x y ↦ G.edgeMultiplicity x.1 y.1` for finite subsets `L, R : Finset V(G)`.
* `Graph.IsBipartition.incidenceSet_eq_biUnion_linkEdgeSet_left`,
  `Graph.IsBipartition.incidenceSet_eq_biUnion_linkEdgeSet_right`: disjoint decomposition of the
  incidence set of a vertex on one side into link edge sets across the opposite side.
* `Graph.IsBipartition.sum_biadjMatrix_row`, `Graph.IsBipartition.sum_biadjMatrix_col`: row and
  column sums of the biadjacency matrix equal vertex degrees (and incidence counts).
* `Graph.IsBipartition.isRegularOfDegree_iff_biadjMatrix`: `k`-regularity of a finite-edge
  bipartite multigraph is equivalent to all row and column sums of its biadjacency matrix equalling
  `k`.
* `Graph.IsBipartition.exists_isSpanningSubgraph_edgeMultiplicity_eq_iff`: a matrix
  `B : Matrix L R ℕ` arises as the edge multiplicities of a spanning subgraph `H ≤s G` if and only
  if `∀ x y, B x y ≤ G.biadjMatrix L R x y`.
* `Graph.IsBipartition.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left`,
  `Graph.IsBipartition.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right`,
  `Graph.IsBipartition.exists_isSpanningSubgraph_degree_eq_of_le_biadjMatrix`: vertex degrees of
  spanning subgraphs of a bipartite multigraph and existence of spanning subgraphs realizing row
  and column sums of any entrywise dominated matrix `B`.
* `Graph.ofBiadjMatrix`, `Graph.ofBiadjMatrixLeftFinset`, `Graph.ofBiadjMatrixRightFinset`,
  `Graph.isBipartition_ofBiadjMatrix`, `Graph.edgeMultiplicity_ofBiadjMatrix_inl_inr`,
  `Graph.degree_ofBiadjMatrix_inl`, `Graph.degree_ofBiadjMatrix_inr`,
  `Graph.isRegularOfDegree_ofBiadjMatrix_iff`: canonical bipartite multigraph on `X ⊕ Y` with edge
  type `X × Y × ℕ` associated to `A : Matrix X Y ℕ`, together with its bipartition, multiplicities,
  degrees, regularity characterization, and `[Nontrivial]` non-vacuity witnesses on `Fin 2`.
-/

public section

open Set
open scoped Graph Matrix

universe u v u' v'

namespace Graph

/-! ### Regular Multigraphs -/

section Regular

variable {α : Type u} {β : Type v} {G : Graph α β} {α' : Type u'} {β' : Type v'} {H : Graph α' β'}
variable {k : ℕ}

end Regular

private theorem ncard_biUnion_finset {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-! ### Link Edge Sets, Edge Multiplicities, and Biadjacency Matrices -/

section LinkMultiplicity

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- The set of edges of `G` linking the vertices `x` and `y`. -/
def linkEdgeSet (G : Graph α β) (x y : α) : Set β :=
  {e | G.IsLink e x y}

/-- Unfolding characterization of `Graph.linkEdgeSet`. -/
theorem linkEdgeSet_def (G : Graph α β) (x y : α) :
    G.linkEdgeSet x y = {e | G.IsLink e x y} := (rfl)

/-- Membership in `G.linkEdgeSet x y` is equivalent to `G.IsLink e x y`. -/
@[simp, grind =]
theorem mem_linkEdgeSet_iff (G : Graph α β) (x y : α) (e : β) :
    e ∈ G.linkEdgeSet x y ↔ G.IsLink e x y := Iff.rfl

/-- The link edge set is symmetric in its two endpoint vertices. -/
theorem linkEdgeSet_symm (G : Graph α β) (x y : α) :
    G.linkEdgeSet x y = G.linkEdgeSet y x := by
  ext e
  exact G.isLink_comm

/-- Every edge linking `x` and `y` belongs to the edge set `E(G)`. -/
theorem linkEdgeSet_subset_edgeSet (G : Graph α β) (x y : α) :
    G.linkEdgeSet x y ⊆ E(G) :=
  fun _ h ↦ h.edge_mem

/-- Every edge linking `x` and `y` is incident with `x`. -/
theorem linkEdgeSet_subset_incidenceSet_left (G : Graph α β) (x y : α) :
    G.linkEdgeSet x y ⊆ G.incidenceSet x :=
  fun _ h ↦ h.inc_left

/-- Every edge linking `x` and `y` is incident with `y`. -/
theorem linkEdgeSet_subset_incidenceSet_right (G : Graph α β) (x y : α) :
    G.linkEdgeSet x y ⊆ G.incidenceSet y :=
  fun _ h ↦ h.inc_right

/-- When `E(G)` is finite, every link edge set `G.linkEdgeSet x y` is finite. -/
theorem finite_linkEdgeSet (hfin : E(G).Finite) (x y : α) :
    (G.linkEdgeSet x y).Finite :=
  hfin.subset (G.linkEdgeSet_subset_edgeSet x y)

/-- Link edge sets are monotone with respect to the subgraph partial order `H ≤ G`. -/
@[gcongr]
theorem linkEdgeSet_mono (h : H ≤ G) (x y : α) :
    H.linkEdgeSet x y ⊆ G.linkEdgeSet x y :=
  fun _ he ↦ he.mono h

/-- Deleting a set of edges `F` removes `F` from every link edge set. -/
@[simp, grind =]
theorem linkEdgeSet_deleteEdges (G : Graph α β) (F : Set β) (x y : α) :
    (G.deleteEdges F).linkEdgeSet x y = G.linkEdgeSet x y \ F := by
  ext e
  simp only [mem_linkEdgeSet_iff, deleteEdges_isLink, mem_sdiff]

/-- For fixed `x` and distinct right endpoints `y ≠ z`, the link edge sets are disjoint. -/
theorem disjoint_linkEdgeSet_of_ne_right (G : Graph α β) (x : α) {y z : α} (hyz : y ≠ z) :
    Disjoint (G.linkEdgeSet x y) (G.linkEdgeSet x z) :=
  Set.disjoint_left.mpr fun _ hxy hxz ↦ hyz (hxy.right_unique hxz)

/-- For distinct left endpoints `x ≠ z` and fixed `y`, the link edge sets are disjoint. -/
theorem disjoint_linkEdgeSet_of_ne_left (G : Graph α β) {x z : α} (hxz : x ≠ z) (y : α) :
    Disjoint (G.linkEdgeSet x y) (G.linkEdgeSet z y) :=
  Set.disjoint_left.mpr fun _ hxy hzy ↦ hxz (hxy.left_unique hzy)

/-- The natural-number multiplicity of parallel edges linking `x` and `y` in `G`, defined as
`(G.linkEdgeSet x y).ncard` (returning `0` if `G.linkEdgeSet x y` is infinite). -/
noncomputable def edgeMultiplicity (G : Graph α β) (x y : α) : ℕ :=
  (G.linkEdgeSet x y).ncard

/-- Unfolding characterization of `Graph.edgeMultiplicity`. -/
theorem edgeMultiplicity_def (G : Graph α β) (x y : α) :
    G.edgeMultiplicity x y = (G.linkEdgeSet x y).ncard := (rfl)

/-- Edge multiplicity is symmetric in its two endpoint vertices. -/
theorem edgeMultiplicity_symm (G : Graph α β) (x y : α) :
    G.edgeMultiplicity x y = G.edgeMultiplicity y x := by
  rw [edgeMultiplicity_def, edgeMultiplicity_def, G.linkEdgeSet_symm]

/-- Edge multiplicity is monotone under subgraphs `H ≤ G` when `E(G)` is finite. -/
theorem edgeMultiplicity_mono (h : H ≤ G) (hfin : E(G).Finite) (x y : α) :
    H.edgeMultiplicity x y ≤ G.edgeMultiplicity x y :=
  Set.ncard_le_ncard (linkEdgeSet_mono h x y) (finite_linkEdgeSet hfin x y)

/-- Edge multiplicity after deleting `F` counts surviving parallel edges between `x` and `y`. -/
theorem edgeMultiplicity_deleteEdges (G : Graph α β) (F : Set β) (x y : α) :
    (G.deleteEdges F).edgeMultiplicity x y = (G.linkEdgeSet x y \ F).ncard := by
  rw [edgeMultiplicity_def, linkEdgeSet_deleteEdges]

/-- Deleting a set of edges cannot increase finite edge multiplicities. -/
theorem edgeMultiplicity_deleteEdges_le (hfin : E(G).Finite) (F : Set β) (x y : α) :
    (G.deleteEdges F).edgeMultiplicity x y ≤ G.edgeMultiplicity x y :=
  edgeMultiplicity_mono deleteEdges_le hfin x y

/-- The `L × R` biadjacency matrix of `G` with respect to finite actual vertex subsets
`L, R : Finset V(G)`, whose `(x, y)`-entry is `G.edgeMultiplicity x.1 y.1`. -/
noncomputable def biadjMatrix (G : Graph α β) (L R : Finset V(G)) : Matrix L R ℕ :=
  Matrix.of fun x y ↦ G.edgeMultiplicity x.val y.val

/-- Unfolding characterization of `Graph.biadjMatrix`. -/
theorem biadjMatrix_def (G : Graph α β) (L R : Finset V(G)) :
    G.biadjMatrix L R = Matrix.of fun x y ↦ G.edgeMultiplicity x.val y.val := (rfl)

/-- Entrywise evaluation of `Graph.biadjMatrix`. -/
@[simp, grind =]
theorem biadjMatrix_apply (G : Graph α β) (L R : Finset V(G)) (x : L) (y : R) :
    G.biadjMatrix L R x y = G.edgeMultiplicity x.val y.val := (rfl)

/-- Transposing the biadjacency matrix swaps the two vertex subsets `L` and `R`. -/
theorem biadjMatrix_transpose (G : Graph α β) (L R : Finset V(G)) :
    (G.biadjMatrix L R)ᵀ = G.biadjMatrix R L := by
  ext y x
  exact G.edgeMultiplicity_symm x.val y.val

end LinkMultiplicity

/-! ### Biadjacency Row/Column Sums, Regularity, and Spanning Subgraph Realization -/

namespace IsBipartition

variable {α : Type u} {β : Type v} {G H : Graph α β} {L R : Finset V(G)}

private theorem incidenceSet_of_le_eq_biUnion_left (hB : G.IsBipartition L R) (hHG : H ≤ G)
    (x : L) :
    H.incidenceSet x.val = ⋃ y ∈ R, H.linkEdgeSet x.val y.val := by
  ext e
  simp only [mem_incidenceSet, mem_iUnion, mem_linkEdgeSet_iff, exists_prop]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ ⟨y.val, hy⟩⟩
  have hwG : G.IsLink e x.val w := hw.mono hHG
  exact ⟨⟨w, hwG.right_mem⟩, hB.mem_right_of_isLink hwG x.property, hw⟩

private theorem incidenceSet_of_le_eq_biUnion_right (hB : G.IsBipartition L R) (hHG : H ≤ G)
    (y : R) :
    H.incidenceSet y.val = ⋃ x ∈ L, H.linkEdgeSet x.val y.val := by
  rw [hB.symm.incidenceSet_of_le_eq_biUnion_left hHG y]
  refine iUnion₂_congr fun x _ ↦ H.linkEdgeSet_symm y.val x.val

private theorem degree_of_le_eq_sum_edgeMultiplicity_left (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) (hHG : H ≤ G) (x : L) :
    H.degree x.val = ∑ y : R, H.edgeMultiplicity x.val y.val := by
  have hloopG : G.Loopless := hB.loopless
  have hloopH : H.Loopless := ⟨fun e v hv ↦ hloopG.not_isLoopAt e v (hv.mono hHG)⟩
  have hfinH : E(H).Finite := hfin.subset hHG.edgeSet_mono
  rw [H.degree_eq_incidenceCount, incidenceCount_def,
    hB.incidenceSet_of_le_eq_biUnion_left hHG x, ncard_biUnion_finset]
  · exact (Finset.sum_coe_sort R fun y ↦ H.edgeMultiplicity x.val y.val).symm
  · intro y₁ _ y₂ _ hne
    exact H.disjoint_linkEdgeSet_of_ne_right x.val (Subtype.coe_ne_coe.mpr hne)
  · intro y _
    exact finite_linkEdgeSet hfinH x.val y.val

private theorem degree_of_le_eq_sum_edgeMultiplicity_right (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) (hHG : H ≤ G) (y : R) :
    H.degree y.val = ∑ x : L, H.edgeMultiplicity x.val y.val := by
  rw [hB.symm.degree_of_le_eq_sum_edgeMultiplicity_left hfin hHG y]
  exact Finset.sum_congr rfl fun x _ ↦ H.edgeMultiplicity_symm y.val x.val

/-- Under a bipartition `G.IsBipartition L R`, the incidence set of `x ∈ L` partitions into the
disjoint link edge sets `G.linkEdgeSet x.1 y.1` over `y ∈ R`. -/
theorem incidenceSet_eq_biUnion_linkEdgeSet_left (hB : G.IsBipartition L R) (x : L) :
    G.incidenceSet x.val = ⋃ y ∈ R, G.linkEdgeSet x.val y.val :=
  hB.incidenceSet_of_le_eq_biUnion_left le_rfl x

/-- Under a bipartition `G.IsBipartition L R`, the incidence set of `y ∈ R` partitions into the
disjoint link edge sets `G.linkEdgeSet x.1 y.1` over `x ∈ L`. -/
theorem incidenceSet_eq_biUnion_linkEdgeSet_right (hB : G.IsBipartition L R) (y : R) :
    G.incidenceSet y.val = ⋃ x ∈ L, G.linkEdgeSet x.val y.val :=
  hB.incidenceSet_of_le_eq_biUnion_right le_rfl y

/-- Each row sum of `G.biadjMatrix L R` equals the degree of the corresponding left vertex. -/
theorem sum_biadjMatrix_row (hB : G.IsBipartition L R) (hfin : E(G).Finite) (x : L) :
    ∑ y : R, G.biadjMatrix L R x y = G.degree x.val :=
  (hB.degree_of_le_eq_sum_edgeMultiplicity_left hfin le_rfl x).symm

/-- Each row sum of `G.biadjMatrix L R` equals the incidence count of the corresponding left
vertex. -/
theorem sum_biadjMatrix_row_eq_incidenceCount (hB : G.IsBipartition L R) (hfin : E(G).Finite)
    (x : L) :
    ∑ y : R, G.biadjMatrix L R x y = G.incidenceCount x.val := by
  have : G.Loopless := hB.loopless
  rw [hB.sum_biadjMatrix_row hfin x, G.degree_eq_incidenceCount]

/-- Each column sum of `G.biadjMatrix L R` equals the degree of the corresponding right vertex. -/
theorem sum_biadjMatrix_col (hB : G.IsBipartition L R) (hfin : E(G).Finite) (y : R) :
    ∑ x : L, G.biadjMatrix L R x y = G.degree y.val :=
  (hB.degree_of_le_eq_sum_edgeMultiplicity_right hfin le_rfl y).symm

/-- Each column sum of `G.biadjMatrix L R` equals the incidence count of the corresponding right
vertex. -/
theorem sum_biadjMatrix_col_eq_incidenceCount (hB : G.IsBipartition L R) (hfin : E(G).Finite)
    (y : R) :
    ∑ x : L, G.biadjMatrix L R x y = G.incidenceCount y.val := by
  have : G.Loopless := hB.loopless
  rw [hB.sum_biadjMatrix_col hfin y, G.degree_eq_incidenceCount]

/-- A finite-edge multigraph with bipartition `(L, R)` is `k`-regular if and only if every row sum
and every column sum of its biadjacency matrix `G.biadjMatrix L R` equals `k`. -/
theorem isRegularOfDegree_iff_biadjMatrix (hB : G.IsBipartition L R) (hfin : E(G).Finite)
    (k : ℕ) :
    G.IsRegularOfDegree k ↔
      (∀ x : L, ∑ y : R, G.biadjMatrix L R x y = k) ∧
        (∀ y : R, ∑ x : L, G.biadjMatrix L R x y = k) := by
  rw [G.isRegularOfDegree_iff_incidenceCount_eq
    (fun x _ ↦ hfin.subset (G.incidenceSet_subset_edgeSet x))]
  constructor
  · intro hk
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [hB.sum_biadjMatrix_row_eq_incidenceCount hfin x]
      exact hk x.val x.val.property
    · rw [hB.sum_biadjMatrix_col_eq_incidenceCount hfin y]
      exact hk y.val y.val.property
  · rintro ⟨hrow, hcol⟩ v hv
    rcases hB.mem_or_mem ⟨v, hv⟩ with hvL | hvR
    · simpa only [hB.sum_biadjMatrix_row_eq_incidenceCount hfin ⟨⟨v, hv⟩, hvL⟩] using
        hrow ⟨⟨v, hv⟩, hvL⟩
    · simpa only [hB.sum_biadjMatrix_col_eq_incidenceCount hfin ⟨⟨v, hv⟩, hvR⟩] using
        hcol ⟨⟨v, hv⟩, hvR⟩

/-- **Spanning subgraph realization**: for a finite-edge multigraph `G` with bipartition `(L, R)`,
a nonnegative integer matrix `B : Matrix L R ℕ` is realized as the edge multiplicities of a
spanning subgraph `H ≤s G` if and only if `∀ x y, B x y ≤ G.biadjMatrix L R x y`. -/
theorem exists_isSpanningSubgraph_edgeMultiplicity_eq_iff (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) (B : Matrix L R ℕ) :
    (∃ H : Graph α β, H ≤s G ∧ ∀ x : L, ∀ y : R, H.edgeMultiplicity x.val y.val = B x y) ↔
      ∀ (x : L) (y : R), B x y ≤ G.biadjMatrix L R x y := by
  constructor
  · rintro ⟨H, hHG, hmult⟩ x y
    rw [← hmult x y, biadjMatrix_apply]
    exact edgeMultiplicity_mono hHG.le hfin x.val y.val
  · intro hle
    have hchoose : ∀ (x : L) (y : R),
        ∃ S : Finset β, S ⊆ (finite_linkEdgeSet hfin x.val y.val).toFinset ∧ S.card = B x y := by
      intro x y
      refine Finset.exists_subset_card_eq ?_
      have hcard :
          (finite_linkEdgeSet hfin x.val y.val).toFinset.card = G.edgeMultiplicity x.val y.val := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, edgeMultiplicity_def]
      rw [hcard]
      exact hle x y
    choose S hSsub hScard using hchoose
    let F : Set β := ⋃ x : L, ⋃ y : R, (S x y : Set β)
    refine ⟨G.deleteEdges (E(G) \ F), ⟨deleteEdges_le, rfl⟩, fun x y ↦ ?_⟩
    have hlink : (G.deleteEdges (E(G) \ F)).linkEdgeSet x.val y.val = (S x y : Set β) := by
      ext e
      simp only [linkEdgeSet_deleteEdges, mem_sdiff, mem_linkEdgeSet_iff, not_and, not_not,
        Finset.mem_coe]
      constructor
      · rintro ⟨hexy, hF⟩
        have heF : e ∈ F := hF hexy.edge_mem
        simp only [F, mem_iUnion, Finset.mem_coe] at heF
        obtain ⟨x', y', heS⟩ := heF
        have hex'y' : G.IsLink e x'.val y'.val :=
          (Set.Finite.mem_toFinset _).mp (hSsub x' y' heS)
        rcases hexy.eq_and_eq_or_eq_and_eq hex'y' with ⟨hxx', hyy'⟩ | ⟨hxy', _⟩
        · have hx : x = x' := Subtype.ext (Subtype.ext hxx')
          have hy : y = y' := Subtype.ext (Subtype.ext hyy')
          simpa only [hx, hy] using heS
        · have hxR : x.val ∈ R := Subtype.ext hxy' ▸ y'.property
          exact absurd hxR (Finset.disjoint_left.mp hB.disjoint x.property)
      · intro heS
        refine ⟨(Set.Finite.mem_toFinset _).mp (hSsub x y heS), fun _ ↦ ?_⟩
        exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y, heS⟩⟩
    rw [edgeMultiplicity_def, hlink, Set.ncard_coe_finset, hScard x y]

/-- For any spanning subgraph `H ≤s G` of a finite-edge bipartite multigraph `(G, L, R)`, the
degree of every left vertex `x : L` in `H` is the sum of its edge multiplicities across `R`. -/
theorem degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) (hHG : H ≤s G) (x : L) :
    H.degree x.val = ∑ y : R, H.edgeMultiplicity x.val y.val :=
  hB.degree_of_le_eq_sum_edgeMultiplicity_left hfin hHG.le x

/-- For any spanning subgraph `H ≤s G` of a finite-edge bipartite multigraph `(G, L, R)`, the
degree of every right vertex `y : R` in `H` is the sum of its edge multiplicities across `L`. -/
theorem degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) (hHG : H ≤s G) (y : R) :
    H.degree y.val = ∑ x : L, H.edgeMultiplicity x.val y.val :=
  hB.degree_of_le_eq_sum_edgeMultiplicity_right hfin hHG.le y

/-- Any matrix `B : Matrix L R ℕ` bounded entrywise by `G.biadjMatrix L R` yields a spanning
subgraph `H ≤s G` whose vertex degrees on `L` and `R` equal the row and column sums of `B`. -/
theorem exists_isSpanningSubgraph_degree_eq_of_le_biadjMatrix (hB : G.IsBipartition L R)
    (hfin : E(G).Finite) {B : Matrix L R ℕ}
    (hle : ∀ (x : L) (y : R), B x y ≤ G.biadjMatrix L R x y) :
    ∃ H : Graph α β, H ≤s G ∧
      (∀ x : L, H.degree x.val = ∑ y : R, B x y) ∧
      (∀ y : R, H.degree y.val = ∑ x : L, B x y) := by
  obtain ⟨H, hHG, hmult⟩ := (hB.exists_isSpanningSubgraph_edgeMultiplicity_eq_iff hfin B).2 hle
  refine ⟨H, hHG, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [hB.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_left hfin hHG x]
    exact Finset.sum_congr rfl fun y _ ↦ hmult x y
  · rw [hB.degree_of_isSpanningSubgraph_eq_sum_edgeMultiplicity_right hfin hHG y]
    exact Finset.sum_congr rfl fun x _ ↦ hmult x y

end IsBipartition

/-! ### Canonical Bipartite Multigraph of a Biadjacency Matrix -/

section OfBiadjMatrix

variable {X : Type u} {Y : Type v}

/-- The canonical bipartite multigraph on vertex set `X ⊕ Y` and edge type `X × Y × ℕ` associated
to a nonnegative integer biadjacency matrix `A : Matrix X Y ℕ`, placing `A x y` parallel edges
`(x, y, 0), ..., (x, y, A x y - 1)` between `Sum.inl x` and `Sum.inr y`. -/
def ofBiadjMatrix (A : Matrix X Y ℕ) : Graph (X ⊕ Y) (X × Y × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | e.2.2 < A e.1 e.2.1}
  IsLink e u v :=
    e.2.2 < A e.1 e.2.1 ∧
      ((u = .inl e.1 ∧ v = .inr e.2.1) ∨ (u = .inr e.2.1 ∧ v = .inl e.1))
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm.imp And.symm And.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e :=
    ⟨fun h ↦ ⟨.inl e.1, .inr e.2.1, h, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `Graph.ofBiadjMatrix A` is `Set.univ`. -/
@[simp, grind =]
theorem vertexSet_ofBiadjMatrix (A : Matrix X Y ℕ) : V(ofBiadjMatrix A) = Set.univ := (rfl)

/-- Link characterization of `Graph.ofBiadjMatrix A`. -/
@[simp, grind =]
theorem isLink_ofBiadjMatrix_iff (A : Matrix X Y ℕ) (e : X × Y × ℕ) (u v : X ⊕ Y) :
    (ofBiadjMatrix A).IsLink e u v ↔
      e.2.2 < A e.1 e.2.1 ∧
        ((u = .inl e.1 ∧ v = .inr e.2.1) ∨ (u = .inr e.2.1 ∧ v = .inl e.1)) := Iff.rfl

/-- Edge-set membership characterization of `Graph.ofBiadjMatrix A`. -/
@[simp, grind =]
theorem mem_edgeSet_ofBiadjMatrix_iff (A : Matrix X Y ℕ) (e : X × Y × ℕ) :
    e ∈ E(ofBiadjMatrix A) ↔ e.2.2 < A e.1 e.2.1 := Iff.rfl

/-- Every multigraph `Graph.ofBiadjMatrix A` is loopless. -/
theorem ofBiadjMatrix_loopless (A : Matrix X Y ℕ) : (ofBiadjMatrix A).Loopless where
  not_isLoopAt e u hu := by
    rw [← isLink_self_iff, isLink_ofBiadjMatrix_iff] at hu
    rcases hu.2 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
    · exact Sum.inl_ne_inr (hu1.symm.trans hu2)
    · exact Sum.inr_ne_inl (hu1.symm.trans hu2)

/-- When `X` and `Y` are finite, `Graph.ofBiadjMatrix A` has finitely many edges. -/
theorem finite_edgeSet_ofBiadjMatrix [Finite X] [Finite Y] (A : Matrix X Y ℕ) :
    E(ofBiadjMatrix A).Finite := by
  have hsub : E(ofBiadjMatrix A) ⊆
      ⋃ x : X, ⋃ y : Y, (fun k ↦ (x, y, k)) '' Set.Iio (A x y) := by
    intro ⟨x, y, k⟩ hk
    exact mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨y, ⟨k, hk, rfl⟩⟩⟩
  exact (Set.finite_iUnion fun x ↦ Set.finite_iUnion fun y ↦
    (Set.finite_Iio (A x y)).image _).subset hsub

/-- The left vertex class `Sum.inl '' univ` of `Graph.ofBiadjMatrix A` as a `Finset`. -/
def ofBiadjMatrixLeftFinset [Fintype X] (A : Matrix X Y ℕ) : Finset V(ofBiadjMatrix A) :=
  Finset.univ.map ⟨fun x ↦ ⟨.inl x, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩

/-- The right vertex class `Sum.inr '' univ` of `Graph.ofBiadjMatrix A` as a `Finset`. -/
def ofBiadjMatrixRightFinset [Fintype Y] (A : Matrix X Y ℕ) : Finset V(ofBiadjMatrix A) :=
  Finset.univ.map ⟨fun y ↦ ⟨.inr y, Set.mem_univ _⟩,
    fun _ _ h ↦ Sum.inr_injective (congrArg Subtype.val h)⟩

/-- Membership characterization for `Graph.ofBiadjMatrixLeftFinset`. -/
@[simp, grind =]
theorem mem_ofBiadjMatrixLeftFinset_iff [Fintype X] (A : Matrix X Y ℕ)
    (v : V(ofBiadjMatrix A)) :
    v ∈ ofBiadjMatrixLeftFinset A ↔ ∃ x : X, v.val = .inl x := by
  simp only [ofBiadjMatrixLeftFinset, Finset.mem_map, Finset.mem_univ, true_and, Subtype.ext_iff,
    eq_comm]
  rfl

/-- Membership characterization for `Graph.ofBiadjMatrixRightFinset`. -/
@[simp, grind =]
theorem mem_ofBiadjMatrixRightFinset_iff [Fintype Y] (A : Matrix X Y ℕ)
    (v : V(ofBiadjMatrix A)) :
    v ∈ ofBiadjMatrixRightFinset A ↔ ∃ y : Y, v.val = .inr y := by
  simp only [ofBiadjMatrixRightFinset, Finset.mem_map, Finset.mem_univ, true_and, Subtype.ext_iff,
    eq_comm]
  rfl

/-- The left vertex class of `Graph.ofBiadjMatrix A` has cardinality `Fintype.card X`. -/
@[simp]
theorem card_ofBiadjMatrixLeftFinset [Fintype X] (A : Matrix X Y ℕ) :
    (ofBiadjMatrixLeftFinset A).card = Fintype.card X := by
  simp only [ofBiadjMatrixLeftFinset, Finset.card_map, Finset.card_univ]

/-- The right vertex class of `Graph.ofBiadjMatrix A` has cardinality `Fintype.card Y`. -/
@[simp]
theorem card_ofBiadjMatrixRightFinset [Fintype Y] (A : Matrix X Y ℕ) :
    (ofBiadjMatrixRightFinset A).card = Fintype.card Y := by
  simp only [ofBiadjMatrixRightFinset, Finset.card_map, Finset.card_univ]

/-- The left and right vertex classes form a displayed bipartition of `Graph.ofBiadjMatrix A`. -/
theorem isBipartition_ofBiadjMatrix [Fintype X] [Fintype Y] (A : Matrix X Y ℕ) :
    (ofBiadjMatrix A).IsBipartition (ofBiadjMatrixLeftFinset A) (ofBiadjMatrixRightFinset A) where
  disjoint := Finset.disjoint_left.mpr fun v hvL hvR ↦ by
    obtain ⟨x, hx⟩ := (mem_ofBiadjMatrixLeftFinset_iff A v).mp hvL
    obtain ⟨y, hy⟩ := (mem_ofBiadjMatrixRightFinset_iff A v).mp hvR
    exact Sum.inl_ne_inr (hx.symm.trans hy)
  mem_or_mem v := by
    rw [mem_ofBiadjMatrixLeftFinset_iff, mem_ofBiadjMatrixRightFinset_iff]
    cases hv : v.val with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩
  isLink {e u v} he := by
    rw [isLink_ofBiadjMatrix_iff] at he
    rw [mem_ofBiadjMatrixLeftFinset_iff, mem_ofBiadjMatrixRightFinset_iff,
      mem_ofBiadjMatrixRightFinset_iff, mem_ofBiadjMatrixLeftFinset_iff]
    rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨e.1, hu⟩, ⟨e.2.1, hv⟩⟩
    · exact Or.inr ⟨⟨e.2.1, hu⟩, ⟨e.1, hv⟩⟩

/-- The link edge set between `Sum.inl x` and `Sum.inr y` in `Graph.ofBiadjMatrix A` is the image
of `Finset.range (A x y)` under `fun k ↦ (x, y, k)`. -/
theorem linkEdgeSet_ofBiadjMatrix_inl_inr (A : Matrix X Y ℕ) (x : X) (y : Y) :
    (ofBiadjMatrix A).linkEdgeSet (.inl x) (.inr y) =
      (fun k ↦ (x, y, k)) '' (Finset.range (A x y) : Set ℕ) := by
  ext ⟨x', y', k⟩
  simp only [mem_linkEdgeSet_iff, isLink_ofBiadjMatrix_iff, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, and_false, or_false, mem_image, Finset.mem_coe, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hk, rfl, rfl⟩
    exact ⟨k, hk, rfl, rfl, rfl⟩
  · rintro ⟨k', hk', rfl, rfl, rfl⟩
    exact ⟨hk', rfl, rfl⟩

/-- The edge multiplicity between `Sum.inl x` and `Sum.inr y` in `Graph.ofBiadjMatrix A` is
`A x y`. -/
@[simp, grind =]
theorem edgeMultiplicity_ofBiadjMatrix_inl_inr (A : Matrix X Y ℕ) (x : X) (y : Y) :
    (ofBiadjMatrix A).edgeMultiplicity (.inl x) (.inr y) = A x y := by
  rw [edgeMultiplicity_def, linkEdgeSet_ofBiadjMatrix_inl_inr,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2),
    Set.ncard_coe_finset, Finset.card_range]

/-- The edge multiplicity between `Sum.inr y` and `Sum.inl x` in `Graph.ofBiadjMatrix A` is
`A x y`. -/
@[simp, grind =]
theorem edgeMultiplicity_ofBiadjMatrix_inr_inl (A : Matrix X Y ℕ) (y : Y) (x : X) :
    (ofBiadjMatrix A).edgeMultiplicity (.inr y) (.inl x) = A x y := by
  rw [edgeMultiplicity_symm, edgeMultiplicity_ofBiadjMatrix_inl_inr]

/-- No edges of `Graph.ofBiadjMatrix A` connect two left vertices. -/
@[simp, grind =]
theorem edgeMultiplicity_ofBiadjMatrix_inl_inl (A : Matrix X Y ℕ) (x₁ x₂ : X) :
    (ofBiadjMatrix A).edgeMultiplicity (.inl x₁) (.inl x₂) = 0 := by
  have hempty : (ofBiadjMatrix A).linkEdgeSet (.inl x₁) (.inl x₂) = ∅ := by
    ext e
    simp only [mem_linkEdgeSet_iff, isLink_ofBiadjMatrix_iff, reduceCtorEq, and_false, false_and,
      or_self, mem_empty_iff_false]
  rw [edgeMultiplicity_def, hempty, Set.ncard_empty]

/-- No edges of `Graph.ofBiadjMatrix A` connect two right vertices. -/
@[simp, grind =]
theorem edgeMultiplicity_ofBiadjMatrix_inr_inr (A : Matrix X Y ℕ) (y₁ y₂ : Y) :
    (ofBiadjMatrix A).edgeMultiplicity (.inr y₁) (.inr y₂) = 0 := by
  have hempty : (ofBiadjMatrix A).linkEdgeSet (.inr y₁) (.inr y₂) = ∅ := by
    ext e
    simp only [mem_linkEdgeSet_iff, isLink_ofBiadjMatrix_iff, reduceCtorEq, and_false, false_and,
      or_self, mem_empty_iff_false]
  rw [edgeMultiplicity_def, hempty, Set.ncard_empty]

/-- The degree of a left vertex `Sum.inl x` in `Graph.ofBiadjMatrix A` equals the `x`-th row sum
`∑ y, A x y`. -/
theorem degree_ofBiadjMatrix_inl [Fintype Y] (A : Matrix X Y ℕ) (x : X) :
    (ofBiadjMatrix A).degree (.inl x) = ∑ y : Y, A x y := by
  have : (ofBiadjMatrix A).Loopless := ofBiadjMatrix_loopless A
  have hinc : (ofBiadjMatrix A).incidenceSet (.inl x) =
      ⋃ y ∈ (Finset.univ : Finset Y), (ofBiadjMatrix A).linkEdgeSet (.inl x) (.inr y) := by
    ext e
    simp only [mem_incidenceSet, Inc, isLink_ofBiadjMatrix_iff, mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, mem_linkEdgeSet_iff]
    constructor
    · rintro ⟨w, hk, ⟨hx, rfl⟩ | ⟨habs, _⟩⟩
      · exact ⟨e.2.1, hk, Or.inl ⟨hx, rfl⟩⟩
      · exact absurd habs Sum.inl_ne_inr
    · rintro ⟨y, hk, hxy⟩
      exact ⟨.inr y, hk, hxy⟩
  rw [(ofBiadjMatrix A).degree_eq_incidenceCount, incidenceCount_def, hinc, ncard_biUnion_finset]
  · simp only [← edgeMultiplicity_def, edgeMultiplicity_ofBiadjMatrix_inl_inr]
  · intro y₁ _ y₂ _ hne
    exact (ofBiadjMatrix A).disjoint_linkEdgeSet_of_ne_right (.inl x)
      (fun h ↦ hne (Sum.inr_injective h))
  · intro y _
    rw [linkEdgeSet_ofBiadjMatrix_inl_inr]
    exact (Finset.finite_toSet _).image _

/-- The degree of a right vertex `Sum.inr y` in `Graph.ofBiadjMatrix A` equals the `y`-th column
sum `∑ x, A x y`. -/
theorem degree_ofBiadjMatrix_inr [Fintype X] (A : Matrix X Y ℕ) (y : Y) :
    (ofBiadjMatrix A).degree (.inr y) = ∑ x : X, A x y := by
  have : (ofBiadjMatrix A).Loopless := ofBiadjMatrix_loopless A
  have hinc : (ofBiadjMatrix A).incidenceSet (.inr y) =
      ⋃ x ∈ (Finset.univ : Finset X), (ofBiadjMatrix A).linkEdgeSet (.inl x) (.inr y) := by
    ext e
    simp only [mem_incidenceSet, Inc, isLink_ofBiadjMatrix_iff, mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, mem_linkEdgeSet_iff]
    constructor
    · rintro ⟨w, hk, ⟨habs, _⟩ | ⟨hy, rfl⟩⟩
      · exact absurd habs Sum.inr_ne_inl
      · exact ⟨e.1, hk, Or.inl ⟨rfl, hy⟩⟩
    · rintro ⟨x, hk, ⟨hx, hy⟩ | ⟨habs, _⟩⟩
      · exact ⟨.inl x, hk, Or.inr ⟨hy, hx⟩⟩
      · exact absurd habs Sum.inl_ne_inr
  rw [(ofBiadjMatrix A).degree_eq_incidenceCount, incidenceCount_def, hinc, ncard_biUnion_finset]
  · simp only [← edgeMultiplicity_def, edgeMultiplicity_ofBiadjMatrix_inl_inr]
  · intro x₁ _ x₂ _ hne
    exact (ofBiadjMatrix A).disjoint_linkEdgeSet_of_ne_left
      (fun h ↦ hne (Sum.inl_injective h)) (.inr y)
  · intro x _
    rw [linkEdgeSet_ofBiadjMatrix_inl_inr]
    exact (Finset.finite_toSet _).image _

/-- For finite `X` and `Y`, `Graph.ofBiadjMatrix A` is `k`-regular if and only if every row sum
and every column sum of `A` equals `k`. -/
theorem isRegularOfDegree_ofBiadjMatrix_iff [Fintype X] [Fintype Y] (A : Matrix X Y ℕ) (k : ℕ) :
    (ofBiadjMatrix A).IsRegularOfDegree k ↔
      (∀ x : X, ∑ y : Y, A x y = k) ∧ (∀ y : Y, ∑ x : X, A x y = k) := by
  have : (ofBiadjMatrix A).Loopless := ofBiadjMatrix_loopless A
  have hfin : E(ofBiadjMatrix A).Finite := finite_edgeSet_ofBiadjMatrix A
  rw [(ofBiadjMatrix A).isRegularOfDegree_iff_incidenceCount_eq
    (fun v _ ↦ hfin.subset ((ofBiadjMatrix A).incidenceSet_subset_edgeSet v))]
  constructor
  · intro hk
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [← degree_ofBiadjMatrix_inl A x, (ofBiadjMatrix A).degree_eq_incidenceCount]
      exact hk (.inl x) (Set.mem_univ _)
    · rw [← degree_ofBiadjMatrix_inr A y, (ofBiadjMatrix A).degree_eq_incidenceCount]
      exact hk (.inr y) (Set.mem_univ _)
  · rintro ⟨hrow, hcol⟩ v _
    cases v with
    | inl x =>
      rw [← (ofBiadjMatrix A).degree_eq_incidenceCount, degree_ofBiadjMatrix_inl A x]
      exact hrow x
    | inr y =>
      rw [← (ofBiadjMatrix A).degree_eq_incidenceCount, degree_ofBiadjMatrix_inr A y]
      exact hcol y

end OfBiadjMatrix

/-! ### Non-Vacuity Witnesses on `Fin 2` -/

section Witnesses

/-- Positive non-vacuity witness on the nontrivial index type `Fin 2`: the matrix with diagonal
entries `2` and off-diagonal entries `1` produces a `3`-regular bipartite multigraph with parallel
edges that admits a `1`-regular spanning subgraph. -/
theorem exists_regular_ofBiadjMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      (ofBiadjMatrix A).IsRegularOfDegree 3 ∧
      (ofBiadjMatrix A).edgeMultiplicity (.inl 0) (.inr 0) = 2 ∧
      ∃ H : Graph (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2 × ℕ),
        H ≤s ofBiadjMatrix A ∧ H.IsRegularOfDegree 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hreg : (ofBiadjMatrix A).IsRegularOfDegree 3 := by
    rw [isRegularOfDegree_ofBiadjMatrix_iff]
    constructor <;> intro i <;> fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hmult : (ofBiadjMatrix A).edgeMultiplicity (.inl 0) (.inr 0) = 2 := by
    simp [A]
  have hB := isBipartition_ofBiadjMatrix A
  have hfin := finite_edgeSet_ofBiadjMatrix A
  let B : Matrix (ofBiadjMatrixLeftFinset A) (ofBiadjMatrixRightFinset A) ℕ :=
    Matrix.of fun x y ↦ if ∃ i : Fin 2, x.val.val = .inl i ∧ y.val.val = .inr i then 1 else 0
  have hle : ∀ (x : ofBiadjMatrixLeftFinset A) (y : ofBiadjMatrixRightFinset A),
      B x y ≤ (ofBiadjMatrix A).biadjMatrix
        (ofBiadjMatrixLeftFinset A) (ofBiadjMatrixRightFinset A) x y := by
    intro x y
    obtain ⟨i, hi⟩ := (mem_ofBiadjMatrixLeftFinset_iff A x.val).mp x.property
    obtain ⟨j, hj⟩ := (mem_ofBiadjMatrixRightFinset_iff A y.val).mp y.property
    simp only [B, Matrix.of_apply, biadjMatrix_apply, hi, hj,
      edgeMultiplicity_ofBiadjMatrix_inl_inr, A]
    split_ifs <;> omega
  obtain ⟨H, hHG, hdegL, hdegR⟩ :=
    hB.exists_isSpanningSubgraph_degree_eq_of_le_biadjMatrix hfin hle
  have hHreg : H.IsRegularOfDegree 1 := by
    have hloopA := ofBiadjMatrix_loopless A
    have hloopH : H.Loopless := ⟨fun e v hv ↦ hloopA.not_isLoopAt e v (hv.mono hHG.le)⟩
    have hfinH : E(H).Finite := hfin.subset hHG.le.edgeSet_mono
    rw [H.isRegularOfDegree_iff_incidenceCount_eq
      (fun v _ ↦ hfinH.subset (H.incidenceSet_subset_edgeSet v))]
    intro v hv
    rw [← H.degree_eq_incidenceCount]
    have hv' : v ∈ V(ofBiadjMatrix A) := hHG.vertexSet_eq ▸ hv
    cases v with
    | inl i =>
      have hvL : ⟨.inl i, hv'⟩ ∈ ofBiadjMatrixLeftFinset A :=
        (mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨i, rfl⟩
      rw [hdegL ⟨⟨.inl i, hv'⟩, hvL⟩]
      let y₀ : ofBiadjMatrixRightFinset A :=
        ⟨⟨.inr i, Set.mem_univ _⟩, (mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨i, rfl⟩⟩
      rw [Finset.sum_eq_single y₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨i, rfl, rfl⟩ h
      · intro y _ hyne
        simp only [B, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_exists,
          not_and]
        intro k hk1 hk2
        have hki : k = i := (Sum.inl_injective hk1).symm
        subst hki
        exact hyne (Subtype.ext (Subtype.ext hk2))
      · intro hnot
        exact absurd (Finset.mem_univ y₀) hnot
    | inr j =>
      have hvR : ⟨.inr j, hv'⟩ ∈ ofBiadjMatrixRightFinset A :=
        (mem_ofBiadjMatrixRightFinset_iff A _).mpr ⟨j, rfl⟩
      rw [hdegR ⟨⟨.inr j, hv'⟩, hvR⟩]
      let x₀ : ofBiadjMatrixLeftFinset A :=
        ⟨⟨.inl j, Set.mem_univ _⟩, (mem_ofBiadjMatrixLeftFinset_iff A _).mpr ⟨j, rfl⟩⟩
      rw [Finset.sum_eq_single x₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨j, rfl, rfl⟩ h
      · intro x _ hxne
        simp only [B, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_exists,
          not_and]
        intro k hk1 hk2
        have hkj : k = j := (Sum.inr_injective hk2).symm
        subst hkj
        exact hxne (Subtype.ext (Subtype.ext hk1))
      · intro hnot
        exact absurd (Finset.mem_univ x₀) hnot
  exact ⟨A, hreg, hmult, H, hHG, hHreg⟩

/-- Negative non-vacuity witness on `Fin 2`: a bipartite multigraph whose left vertices have
distinct degrees `3` and `2` is not `k`-regular for any `k`, and admits no spanning subgraph
realizing a strictly larger multiplicity entry. -/
theorem exists_nonregular_ofBiadjMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℕ,
      (∀ k : ℕ, ¬ (ofBiadjMatrix A).IsRegularOfDegree k) ∧
      ¬ ∃ H : Graph (Fin 2 ⊕ Fin 2) (Fin 2 × Fin 2 × ℕ),
        H ≤s ofBiadjMatrix A ∧ H.edgeMultiplicity (.inl 1) (.inr 1) = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  refine ⟨A, fun k hk ↦ ?_, ?_⟩
  · rw [isRegularOfDegree_ofBiadjMatrix_iff] at hk
    have h0 : 3 = k := by simpa [A, Fin.sum_univ_two] using hk.1 0
    have h1 : 2 = k := by simpa [A, Fin.sum_univ_two] using hk.1 1
    omega
  · rintro ⟨H, hHG, hmult⟩
    have hle := edgeMultiplicity_mono hHG.le (finite_edgeSet_ofBiadjMatrix A) (.inl 1) (.inr 1)
    rw [hmult, edgeMultiplicity_ofBiadjMatrix_inl_inr] at hle
    simp [A] at hle

end Witnesses

end Graph
