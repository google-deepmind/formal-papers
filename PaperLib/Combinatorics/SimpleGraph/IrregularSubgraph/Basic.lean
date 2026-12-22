/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Iso

/-!
# Degree Multiplicities, Level-Set Partitions, and Spanning-Complement Duality

This module develops the foundational degree-multiplicity calculus and spanning-complement duality
for multigraphs (`Graph α β`) and simple graphs (`SimpleGraph V`) underlying irregular-subgraph
extremal combinatorics. For each multigraph `G` and target valency `k : ℕ`, we introduce the
extended-valency-guarded degree level set
`PaperLib.Graph.degreeLevelSet G k = {v ∈ V(G) | G.eDegree v = k}`, its cardinality
`PaperLib.Graph.degreeMultiplicity G k`, and the maximum degree multiplicity
`PaperLib.Graph.maxDegreeMultiplicity G` (so infinite-incidence vertices with `G.eDegree v = ⊤`
are excluded from every finite level set). On finite locally finite bounded-degree multigraphs,
the pairwise-disjoint degree level sets partition `V(G)` and yield
`V(G).ncard ≤ (d + 1) * PaperLib.Graph.maxDegreeMultiplicity G`.

We further define the spanning complement `PaperLib.Graph.spanCompl G H = G.deleteEdges E(H)` of
any subgraph `H ≤ G`, establish its involutive law
`PaperLib.Graph.spanCompl G (PaperLib.Graph.spanCompl G H) = H` on spanning subgraphs `H ≤s G`
together with pointwise degree additivity
`H.degree v + (PaperLib.Graph.spanCompl G H).degree v = G.degree v`, and deduce the `d`-regular
spanning-complement symmetry
`PaperLib.Graph.degreeMultiplicity (PaperLib.Graph.spanCompl G H) k =`
`PaperLib.Graph.degreeMultiplicity H (d - k)` (`k ≤ d`) and
`PaperLib.Graph.maxDegreeMultiplicity (PaperLib.Graph.spanCompl G H) =`
`PaperLib.Graph.maxDegreeMultiplicity H` on loopless `d`-regular multigraphs. Finally, we
establish unconditional `Set.encard`-based simple-graph counterparts on `SimpleGraph V`,
`@[simp]` bridges to `Graph.ofSimpleGraph`, an exact correspondence between simple subgraphs
`H ≤ G` and multigraph spanning subgraphs `H' ≤s Graph.ofSimpleGraph G`, and concrete non-vacuity
and non-junk witnesses on `K_2^3`, `K_2^∞`, and `completeGraph (Fin 4)`.

## Main declarations

* `PaperLib.Graph.degreeLevelSet`, `PaperLib.Graph.degreeMultiplicity`,
  `PaperLib.Graph.maxDegreeMultiplicity`: degree level sets, degree multiplicities, and maximum
  degree multiplicity of a multigraph.
* `PaperLib.Graph.sum_degreeMultiplicity_eq_ncard_vertexSet`,
  `PaperLib.Graph.ncard_vertexSet_le_mul_maxDegreeMultiplicity`: degree-level partition identity and
  pigeonhole lower bound on `PaperLib.Graph.maxDegreeMultiplicity G` for finite locally finite
  multigraphs.
* `PaperLib.Graph.spanCompl`, `PaperLib.Graph.spanCompl_spanCompl`,
  `PaperLib.Graph.degree_add_degree_spanCompl`: spanning complement `G.deleteEdges E(H)`,
  double-complement involution on `H ≤s G`, and degree additivity.
* `PaperLib.Graph.IsRegularOfDegree.degreeLevelSet_spanCompl`,
  `PaperLib.Graph.IsRegularOfDegree.degreeMultiplicity_spanCompl`,
  `PaperLib.Graph.IsRegularOfDegree.maxDegreeMultiplicity_spanCompl`: reflection of degree level
  sets and degree multiplicities across `k ↦ d - k` and invariance of
  `PaperLib.Graph.maxDegreeMultiplicity` on loopless `d`-regular multigraphs.
* `PaperLib.SimpleGraph.degreeLevelSet`, `PaperLib.SimpleGraph.degreeMultiplicity`,
  `PaperLib.SimpleGraph.maxDegreeMultiplicity`: finiteness- and decidability-free simple-graph
  invariants together with unconditional `@[simp]` bridges to `Graph.ofSimpleGraph` and the
  spanning-subgraph transfer equivalence `PaperLib.SimpleGraph.exists_le_and_ofSimpleGraph_iff`.

## References

* Jie Ma, Shengjie Xie, *Finding irregular subgraphs via local adjustments*, arXiv:2406.05675
  (2024) (source licensed under CC0 1.0).
-/

public section

open Function Set
open scoped Graph Sym2

universe u v u' v'

namespace PaperLib.Graph
open _root_.Graph

/-! ### Degree Level Sets, Multiplicities, and Partition Bounds on Multigraphs -/

section DegreeMultiplicity

variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'}
variable {G : Graph α β} {H : Graph α' β'}

/-- The set `{v ∈ V(G) | G.eDegree v = k}` of actual vertices of `G` having finite extended valency
`(k : ℕ∞)`. -/
def degreeLevelSet (G : Graph α β) (k : ℕ) : Set α :=
  {v ∈ V(G) | G.eDegree v = k}

/-- Unfolding characterization of `PaperLib.Graph.degreeLevelSet`. -/
theorem degreeLevelSet_def (G : Graph α β) (k : ℕ) :
    degreeLevelSet G k = {v ∈ V(G) | G.eDegree v = k} := (rfl)

/-- An ambient point belongs to `degreeLevelSet G k` if and only if it is an actual vertex of `G`
of extended valency `(k : ℕ∞)`. -/
@[simp, grind =] theorem mem_degreeLevelSet_iff {k : ℕ} {v : α} :
    v ∈ degreeLevelSet G k ↔ v ∈ V(G) ∧ G.eDegree v = k := Iff.rfl

/-- At any vertex `v` with finite incidence set, membership in `degreeLevelSet G k` is equivalent
to `v ∈ V(G)` and `G.degree v = k`. -/
theorem mem_degreeLevelSet_iff_degree {k : ℕ} {v : α} (hfin : (G.incidenceSet v).Finite) :
    v ∈ degreeLevelSet G k ↔ v ∈ V(G) ∧ G.degree v = k := by
  rw [mem_degreeLevelSet_iff, ← G.cast_degree_eq hfin, Nat.cast_inj]

/-- Every degree level set of `G` is contained in the actual vertex set `V(G)`. -/
theorem degreeLevelSet_subset_vertexSet (G : Graph α β) (k : ℕ) :
    degreeLevelSet G k ⊆ V(G) := fun _ hv ↦ hv.1

/-- On a multigraph with finitely many actual vertices, every degree level set is finite. -/
theorem finite_degreeLevelSet (hV : V(G).Finite) (k : ℕ) :
    (degreeLevelSet G k).Finite :=
  hV.subset (degreeLevelSet_subset_vertexSet G k)

/-- On a locally finite multigraph whose vertex degrees are bounded by `d`, any degree level
strictly above `d` is empty. -/
theorem degreeLevelSet_eq_empty_of_gt {d k : ℕ} (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) (hk : d < k) :
    degreeLevelSet G k = ∅ :=
  eq_empty_of_forall_notMem fun v hv ↦
    (((mem_degreeLevelSet_iff_degree (hfin v hv.1)).mp hv).2 ▸ hdeg v hv.1).not_gt hk

/-- Distinct degree level sets of `G` are disjoint. -/
theorem pairwiseDisjoint_degreeLevelSet (G : Graph α β) :
    Pairwise (Disjoint on degreeLevelSet G) :=
  fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hvi hvj ↦ hij (Nat.cast_inj.mp (hvi.2.symm.trans hvj.2))

/-- On a locally finite multigraph, the indexed union of all degree level sets `degreeLevelSet G k`
recovers `V(G)`. -/
theorem iUnion_degreeLevelSet_eq_vertexSet (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) :
    (⋃ k, degreeLevelSet G k) = V(G) := by
  ext v
  simp only [mem_iUnion]
  exact ⟨fun ⟨k, hv⟩ ↦ degreeLevelSet_subset_vertexSet G k hv,
    fun hv ↦ ⟨G.degree v, (mem_degreeLevelSet_iff_degree (hfin v hv)).mpr ⟨hv, rfl⟩⟩⟩

/-- When `G` is locally finite and every actual vertex has degree at most `d`, the bounded union of
`degreeLevelSet G k` over `k ≤ d` recovers `V(G)`. -/
theorem biUnion_degreeLevelSet_eq_vertexSet {d : ℕ} (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) :
    (⋃ k ≤ d, degreeLevelSet G k) = V(G) := by
  ext v
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨k, _, hv⟩ ↦ degreeLevelSet_subset_vertexSet G k hv, fun hv ↦
    ⟨G.degree v, hdeg v hv, (mem_degreeLevelSet_iff_degree (hfin v hv)).mpr ⟨hv, rfl⟩⟩⟩

/-- Pulling back `degreeLevelSet H k` along `Φ.vertexEquiv` recovers `degreeLevelSet G k` on
actual vertices. -/
theorem Iso.preimage_degreeLevelSet (Φ : G.Iso H) (k : ℕ) :
    Φ.vertexEquiv ⁻¹' (Subtype.val ⁻¹' degreeLevelSet H k) =
      Subtype.val ⁻¹' degreeLevelSet G k := by
  ext x
  simp [x.property, (Φ.vertexEquiv x).property]

/-- Pushing forward `degreeLevelSet G k` on actual vertices along `Φ.vertexEquiv` yields
`degreeLevelSet H k` on actual vertices. -/
theorem Iso.image_degreeLevelSet (Φ : G.Iso H) (k : ℕ) :
    Φ.vertexEquiv '' (Subtype.val ⁻¹' degreeLevelSet G k) =
      Subtype.val ⁻¹' degreeLevelSet H k := by
  rw [← Iso.preimage_degreeLevelSet Φ k, Equiv.image_preimage]

/-- Transporting `degreeLevelSet G k` along a multigraph isomorphism `Φ` via `Iso.mapVertexSet`
yields `degreeLevelSet H k`. -/
@[simp]
theorem Iso.mapVertexSet_degreeLevelSet (Φ : G.Iso H) (k : ℕ) :
    Φ.mapVertexSet (degreeLevelSet G k) = degreeLevelSet H k := by
  ext y
  by_cases hy : y ∈ V(H)
  · let y' : V(H) := ⟨y, hy⟩
    have hy_coe : (y' : α') = y := rfl
    rw [← hy_coe, Φ.mem_mapVertexSet_iff]
    have hdeg := Φ.symm.eDegree_eq y'
    rw [Φ.symm_vertexEquiv] at hdeg
    simp [y'.property, (Φ.vertexEquiv.symm y').property, hdeg]
  · refine iff_of_false (fun h ↦ hy (Φ.mapVertexSet_subset_vertexSet _ h)) (fun h ↦ hy h.1)

/-- The number `(degreeLevelSet G k).ncard` of actual vertices of `G` having finite degree `k`. -/
noncomputable def degreeMultiplicity (G : Graph α β) (k : ℕ) : ℕ :=
  (degreeLevelSet G k).ncard

/-- Unfolding characterization of `PaperLib.Graph.degreeMultiplicity`. -/
theorem degreeMultiplicity_def (G : Graph α β) (k : ℕ) :
    degreeMultiplicity G k = (degreeLevelSet G k).ncard := (rfl)

/-- On a multigraph with finitely many actual vertices, every degree multiplicity is bounded by
`V(G).ncard`. -/
theorem degreeMultiplicity_le_ncard_vertexSet (hV : V(G).Finite) (k : ℕ) :
    degreeMultiplicity G k ≤ V(G).ncard :=
  Set.ncard_le_ncard (degreeLevelSet_subset_vertexSet G k) hV

/-- On a locally finite multigraph whose vertex degrees are bounded by `d`, any target degree
strictly above `d` has multiplicity `0`. -/
theorem degreeMultiplicity_eq_zero_of_gt {d k : ℕ} (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite)
    (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) (hk : d < k) : degreeMultiplicity G k = 0 := by
  rw [degreeMultiplicity_def, degreeLevelSet_eq_empty_of_gt hfin hdeg hk, ncard_empty]

/-- Multigraph isomorphisms preserve degree multiplicities at every target degree `k`. -/
theorem Iso.degreeMultiplicity_eq (Φ : G.Iso H) (k : ℕ) :
    degreeMultiplicity H k = degreeMultiplicity G k := by
  have hG : (Subtype.val ⁻¹' degreeLevelSet G k).ncard = degreeMultiplicity G k :=
    Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (by simpa using degreeLevelSet_subset_vertexSet G k)
  have hH : (Subtype.val ⁻¹' degreeLevelSet H k).ncard = degreeMultiplicity H k :=
    Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (by simpa using degreeLevelSet_subset_vertexSet H k)
  have himg := congrArg Set.ncard (Iso.image_degreeLevelSet Φ k)
  rw [Set.ncard_image_of_injective _ Φ.vertexEquiv.injective] at himg
  exact hH.symm.trans (himg.symm.trans hG)

/-- **Degree-Level Partition Identity (`Finset.range` form)**: on a locally finite multigraph with
finite vertex set `V(G)` whose vertices all have degree at most `d`, the degree multiplicities over
`0, …, d` sum to `V(G).ncard`. -/
theorem sum_degreeMultiplicity_eq_ncard_vertexSet {d : ℕ} (hV : V(G).Finite)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) :
    ∑ k ∈ Finset.range (d + 1), degreeMultiplicity G k = V(G).ncard := by
  classical
  have hcard : ∀ k, degreeMultiplicity G k =
      (hV.toFinset.filter fun v ↦ G.degree v = k).card := fun k ↦ by
    rw [degreeMultiplicity_def, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard (Set.ext fun v ↦ ?_)
    simp only [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset]
    exact ⟨fun hv ↦ ⟨hv.1, ((mem_degreeLevelSet_iff_degree (hfin v hv.1)).mp hv).2⟩,
      fun ⟨hv, hvk⟩ ↦ (mem_degreeLevelSet_iff_degree (hfin v hv)).mpr ⟨hv, hvk⟩⟩
  simp_rw [hcard]
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem,
    ← Set.ncard_eq_toFinset_card V(G) hV]
  exact fun v hv ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg v (hV.mem_toFinset.mp hv)))

/-- **Degree-Level Partition Identity (`Finset.Iic` form)**: on a locally finite multigraph with
finite vertex set `V(G)` whose vertices all have degree at most `d`,
`∑ k ∈ Finset.Iic d, degreeMultiplicity G k = V(G).ncard`. -/
theorem sum_Iic_degreeMultiplicity_eq_ncard_vertexSet {d : ℕ} (hV : V(G).Finite)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) :
    ∑ k ∈ Finset.Iic d, degreeMultiplicity G k = V(G).ncard := by
  rw [show Finset.Iic d = Finset.range (d + 1) by ext; simp,
    sum_degreeMultiplicity_eq_ncard_vertexSet hV hfin hdeg]

/-- The maximum degree multiplicity `sSup (Set.range (degreeMultiplicity G))` across all target
valencies `k : ℕ`. -/
noncomputable def maxDegreeMultiplicity (G : Graph α β) : ℕ :=
  sSup (Set.range (degreeMultiplicity G))

/-- Unfolding characterization of `PaperLib.Graph.maxDegreeMultiplicity`. -/
theorem maxDegreeMultiplicity_def (G : Graph α β) :
    maxDegreeMultiplicity G = sSup (Set.range (degreeMultiplicity G)) :=
  (rfl)

/-- When `V(G)` is finite, the range of `degreeMultiplicity G` is bounded above in `ℕ`. -/
theorem bddAbove_range_degreeMultiplicity (hV : V(G).Finite) :
    BddAbove (Set.range (degreeMultiplicity G)) :=
  ⟨V(G).ncard, by rintro _ ⟨k, rfl⟩; exact degreeMultiplicity_le_ncard_vertexSet hV k⟩

/-- On a multigraph with finite vertex set, every individual degree multiplicity is at most
`maxDegreeMultiplicity G`. -/
theorem degreeMultiplicity_le_maxDegreeMultiplicity (hV : V(G).Finite) (k : ℕ) :
    degreeMultiplicity G k ≤ maxDegreeMultiplicity G :=
  le_csSup (bddAbove_range_degreeMultiplicity hV) (Set.mem_range_self k)

/-- On a multigraph with finite vertex set, `maxDegreeMultiplicity G ≤ m` if and only if every
degree multiplicity is at most `m`. -/
theorem maxDegreeMultiplicity_le_iff (hV : V(G).Finite) {m : ℕ} :
    maxDegreeMultiplicity G ≤ m ↔ ∀ k, degreeMultiplicity G k ≤ m := by
  rw [maxDegreeMultiplicity_def,
    csSup_le_iff (bddAbove_range_degreeMultiplicity hV) (Set.range_nonempty _),
    Set.forall_mem_range]

/-- On a multigraph with finite vertex set, `maxDegreeMultiplicity G ≤ V(G).ncard`. -/
theorem maxDegreeMultiplicity_le_ncard_vertexSet (hV : V(G).Finite) :
    maxDegreeMultiplicity G ≤ V(G).ncard :=
  (maxDegreeMultiplicity_le_iff hV).mpr (degreeMultiplicity_le_ncard_vertexSet hV)

/-- On a multigraph with finite vertex set, `maxDegreeMultiplicity G` is attained at some degree
`k : ℕ`. -/
theorem exists_degreeMultiplicity_eq_maxDegreeMultiplicity (hV : V(G).Finite) :
    ∃ k, degreeMultiplicity G k = maxDegreeMultiplicity G :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_degreeMultiplicity hV)

/-- On a locally finite multigraph with finite vertex set, `0 < maxDegreeMultiplicity G` holds if
and only if `V(G)` is nonempty. -/
theorem maxDegreeMultiplicity_pos_iff (hV : V(G).Finite)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) :
    0 < maxDegreeMultiplicity G ↔ V(G).Nonempty := by
  refine ⟨fun hpos ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle := maxDegreeMultiplicity_le_ncard_vertexSet hV
    rw [hemp, ncard_empty, Nat.le_zero] at hle
    exact hpos.ne' hle
  · have hmem : v ∈ degreeLevelSet G (G.degree v) :=
      (mem_degreeLevelSet_iff_degree (hfin v hv)).mpr ⟨hv, rfl⟩
    have hpos_k : 0 < degreeMultiplicity G (G.degree v) :=
      Set.ncard_pos (finite_degreeLevelSet hV _) |>.mpr ⟨v, hmem⟩
    exact hpos_k.trans_le (degreeMultiplicity_le_maxDegreeMultiplicity hV _)

/-- Multigraph isomorphisms preserve `maxDegreeMultiplicity`. -/
theorem Iso.maxDegreeMultiplicity_eq (Φ : G.Iso H) :
    maxDegreeMultiplicity H = maxDegreeMultiplicity G := by
  rw [maxDegreeMultiplicity_def, maxDegreeMultiplicity_def]
  congr 1; ext m; simp only [Set.mem_range, Iso.degreeMultiplicity_eq Φ]

/-- **Pigeonhole Lower Bound on Maximum Degree Multiplicity**: if `G` is locally finite with finite
vertex set `V(G)` and every actual vertex of `G` has degree at most `d`, then
`V(G).ncard ≤ (d + 1) * maxDegreeMultiplicity G`. -/
theorem ncard_vertexSet_le_mul_maxDegreeMultiplicity {d : ℕ} (hV : V(G).Finite)
    (hfin : ∀ v ∈ V(G), (G.incidenceSet v).Finite) (hdeg : ∀ v ∈ V(G), G.degree v ≤ d) :
    V(G).ncard ≤ (d + 1) * maxDegreeMultiplicity G := by
  rw [← sum_degreeMultiplicity_eq_ncard_vertexSet hV hfin hdeg]
  calc
    ∑ k ∈ Finset.range (d + 1), degreeMultiplicity G k
      ≤ ∑ _k ∈ Finset.range (d + 1), maxDegreeMultiplicity G :=
        Finset.sum_le_sum fun k _ ↦ degreeMultiplicity_le_maxDegreeMultiplicity hV k
    _ = (d + 1) * maxDegreeMultiplicity G := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end DegreeMultiplicity

/-! ### Regularity, Subgraph Degree Monotonicity, and Spanning-Complement Duality -/

section RegularAndSpanCompl

variable {α : Type u} {β : Type v} {G H : Graph α β} {d k : ℕ}

/-- Every vertex (actual or ambient) of a `d`-regular multigraph has finite incidence set. -/
theorem IsRegularOfDegree.finite_incidenceSet (hreg : G.IsRegularOfDegree d) (v : α) :
    (G.incidenceSet v).Finite := by
  by_cases hv : v ∈ V(G)
  · rw [← Set.encard_lt_top_iff, isRegularOfDegree_def.mp hreg v hv]
    exact ENat.natCast_lt_top d
  · rw [G.incidenceSet_eq_empty_of_notMem hv]
    exact Set.finite_empty

/-- On a loopless `d`-regular multigraph, every actual vertex `v ∈ V(G)` has `G.degree v = d`. -/
theorem IsRegularOfDegree.degree_eq [G.Loopless] (hreg : G.IsRegularOfDegree d) {v : α}
    (hv : v ∈ V(G)) : G.degree v = d := by
  rw [G.degree_eq_incidenceCount v, hreg.incidenceCount_eq hv]

/-- On a loopless `d`-regular multigraph, every ambient vertex `v : α` satisfies
`G.degree v ≤ d`. -/
theorem IsRegularOfDegree.degree_le [G.Loopless] (hreg : G.IsRegularOfDegree d) (v : α) :
    G.degree v ≤ d := by
  by_cases hv : v ∈ V(G)
  · exact (IsRegularOfDegree.degree_eq hreg hv).le
  · rw [G.degree_eq_zero_of_notMem hv]
    exact Nat.zero_le d

/-- Any subgraph of a loopless multigraph is loopless. -/
theorem IsSubgraph.loopless [G.Loopless] (h : H ≤ G) : H.Loopless :=
  Loopless.anti h

/-- Incidence sets are monotone with respect to the subgraph order `H ≤ G`. -/
theorem IsSubgraph.incidenceSet_subset (h : H ≤ G) (v : α) :
    H.incidenceSet v ⊆ G.incidenceSet v :=
  fun _ he ↦ he.mono h

/-- Loop sets are monotone with respect to the subgraph order `H ≤ G`. -/
theorem IsSubgraph.loopSet_subset (h : H ≤ G) (v : α) :
    H.loopSet v ⊆ G.loopSet v :=
  fun _ he ↦ he.mono h

/-- Under `H ≤ G`, finiteness of `G.incidenceSet v` transfers to `H.incidenceSet v`. -/
theorem IsSubgraph.finite_incidenceSet (h : H ≤ G) {v : α} (hfin : (G.incidenceSet v).Finite) :
    (H.incidenceSet v).Finite :=
  hfin.subset (IsSubgraph.incidenceSet_subset h v)

/-- Under `H ≤ G` and finite incidence at `v` in `G`, `H.degree v ≤ G.degree v`. -/
theorem IsSubgraph.degree_le (h : H ≤ G) {v : α} (hfin : (G.incidenceSet v).Finite) :
    H.degree v ≤ G.degree v := by
  rw [H.degree_eq_ncard_add_ncard (IsSubgraph.finite_incidenceSet h hfin),
    G.degree_eq_ncard_add_ncard hfin]
  exact Nat.add_le_add (Set.ncard_le_ncard (IsSubgraph.incidenceSet_subset h v) hfin)
    (Set.ncard_le_ncard (IsSubgraph.loopSet_subset h v)
      (hfin.subset (G.loopSet_subset_incidenceSet v)))

/-- For any subgraph `H ≤ G` of a `d`-regular multigraph `G`, membership in `degreeLevelSet H k`
is equivalent to `v ∈ V(H)` and `H.degree v = k`. -/
theorem IsRegularOfDegree.mem_degreeLevelSet_iff_of_le (hreg : G.IsRegularOfDegree d) (h : H ≤ G)
    {k : ℕ} {v : α} :
    v ∈ degreeLevelSet H k ↔ v ∈ V(H) ∧ H.degree v = k :=
  mem_degreeLevelSet_iff_degree
    (IsSubgraph.finite_incidenceSet h (IsRegularOfDegree.finite_incidenceSet hreg v))

/-- Every subgraph `H ≤ G` of a loopless `d`-regular multigraph has finite incidence sets and
satisfies `H.degree v ≤ d` at every vertex `v`. -/
theorem IsRegularOfDegree.degree_le_of_le [G.Loopless] (hreg : G.IsRegularOfDegree d)
    (h : H ≤ G) (v : α) : H.degree v ≤ d :=
  (IsSubgraph.degree_le h (IsRegularOfDegree.finite_incidenceSet hreg v)).trans
    (IsRegularOfDegree.degree_le hreg v)

/-- For any spanning subgraph `H ≤s G` of a finite-vertex loopless `d`-regular multigraph `G`,
`∑ k ∈ Finset.range (d + 1), degreeMultiplicity H k = V(G).ncard`. -/
theorem IsRegularOfDegree.sum_degreeMultiplicity_eq_ncard_vertexSet [G.Loopless]
    (hreg : G.IsRegularOfDegree d) (hV : V(G).Finite) (h : H ≤s G) :
    ∑ k ∈ Finset.range (d + 1), degreeMultiplicity H k = V(G).ncard := by
  have hVH : V(H).Finite := h.vertexSet_eq ▸ hV
  rw [PaperLib.Graph.sum_degreeMultiplicity_eq_ncard_vertexSet hVH
    (fun v _ ↦ IsSubgraph.finite_incidenceSet h.le (IsRegularOfDegree.finite_incidenceSet hreg v))
    (fun v _ ↦ IsRegularOfDegree.degree_le_of_le hreg h.le v), h.vertexSet_eq]

/-- For any spanning subgraph `H ≤s G` of a finite-vertex loopless `d`-regular multigraph `G`,
`V(G).ncard ≤ (d + 1) * maxDegreeMultiplicity H`. -/
theorem IsRegularOfDegree.ncard_vertexSet_le_mul_maxDegreeMultiplicity [G.Loopless]
    (hreg : G.IsRegularOfDegree d) (hV : V(G).Finite) (h : H ≤s G) :
    V(G).ncard ≤ (d + 1) * maxDegreeMultiplicity H := by
  have hVH : V(H).Finite := h.vertexSet_eq ▸ hV
  rw [← h.vertexSet_eq]
  exact PaperLib.Graph.ncard_vertexSet_le_mul_maxDegreeMultiplicity hVH
    (fun v _ ↦ IsSubgraph.finite_incidenceSet h.le (IsRegularOfDegree.finite_incidenceSet hreg v))
    (fun v _ ↦ IsRegularOfDegree.degree_le_of_le hreg h.le v)

/-- The spanning complement `G.deleteEdges E(H)` obtained from `G` by deleting all edges of `H`
while retaining the full vertex set `V(G)`. -/
def spanCompl (G H : Graph α β) : Graph α β := G.deleteEdges E(H)

/-- Unfolding characterization of `PaperLib.Graph.spanCompl`. -/
theorem spanCompl_def (G H : Graph α β) : spanCompl G H = G.deleteEdges E(H) := (rfl)

/-- The spanning complement `spanCompl G H` preserves the vertex set `V(G)`. -/
@[simp, grind =] theorem spanCompl_vertexSet (G H : Graph α β) : V(spanCompl G H) = V(G) :=
  G.vertexSet_deleteEdges E(H)

/-- The edge set of `spanCompl G H` is `E(G) \ E(H)`. -/
@[simp, grind =] theorem spanCompl_edgeSet (G H : Graph α β) : E(spanCompl G H) = E(G) \ E(H) :=
  G.edgeSet_deleteEdges E(H)

/-- Link characterization for the spanning complement `spanCompl G H`. -/
@[simp, grind =] theorem spanCompl_isLink {e : β} {x y : α} :
    (spanCompl G H).IsLink e x y ↔ G.IsLink e x y ∧ e ∉ E(H) := by simp [spanCompl_def]

/-- Unary incidence characterization for the spanning complement `spanCompl G H`. -/
@[simp, grind =] theorem spanCompl_inc {e : β} {x : α} :
    (spanCompl G H).Inc e x ↔ G.Inc e x ∧ e ∉ E(H) := G.deleteEdges_inc

/-- Incidence set of a vertex in the spanning complement `spanCompl G H`. -/
@[simp, grind =] theorem incidenceSet_spanCompl (G H : Graph α β) (x : α) :
    (spanCompl G H).incidenceSet x = G.incidenceSet x \ E(H) := G.incidenceSet_deleteEdges E(H) x

/-- `spanCompl G H` is a subgraph of `G`. -/
@[simp] theorem spanCompl_le (G H : Graph α β) : spanCompl G H ≤ G := deleteEdges_le

/-- `spanCompl G H` is always a spanning subgraph of `G`. -/
theorem spanCompl_isSpanningSubgraph (G H : Graph α β) : spanCompl G H ≤s G :=
  G.deleteEdges_isSpanningSubgraph E(H)

/-- The spanning complement of any graph inside a loopless multigraph `G` is loopless. -/
instance instLooplessSpanCompl (G H : Graph α β) [G.Loopless] : (spanCompl G H).Loopless :=
  Loopless.anti (spanCompl_le G H)

/-- The spanning complement of any graph inside a simple multigraph `G` is simple. -/
instance instSimpleSpanCompl (G H : Graph α β) [G.Simple] : (spanCompl G H).Simple :=
  Simple.anti (spanCompl_le G H)

/-- The edge sets of `H` and `spanCompl G H` are disjoint. -/
theorem disjoint_edgeSet_spanCompl (G H : Graph α β) : Disjoint E(H) E(spanCompl G H) := by
  rw [spanCompl_edgeSet]; exact disjoint_sdiff_right

/-- When `H ≤ G`, the disjoint edge sets `E(H)` and `E(spanCompl G H)` partition `E(G)`. -/
theorem edgeSet_union_spanCompl (h : H ≤ G) : E(H) ∪ E(spanCompl G H) = E(G) := by
  rw [spanCompl_edgeSet, union_sdiff_cancel h.edgeSet_mono]

/-- **Double Spanning-Complement Involution**: for every spanning subgraph `H ≤s G`,
`spanCompl G (spanCompl G H) = H`. -/
@[simp] theorem spanCompl_spanCompl (h : H ≤s G) : spanCompl G (spanCompl G H) = H := by
  refine (Compatible.of_le_le (spanCompl_le G _) h.le).ext ?_ ?_
  · rw [spanCompl_vertexSet, h.vertexSet_eq]
  · rw [spanCompl_edgeSet, spanCompl_edgeSet, sdiff_sdiff_right_self,
      inf_eq_right.mpr h.edgeSet_mono]

/-- **Subgraph--Complement Degree Additivity**: for any subgraph `H ≤ G` and any vertex `v : α`
with `(G.incidenceSet v).Finite`, `H.degree v + (spanCompl G H).degree v = G.degree v`. -/
theorem degree_add_degree_spanCompl (h : H ≤ G) {v : α} (hfin : (G.incidenceSet v).Finite) :
    H.degree v + (spanCompl G H).degree v = G.degree v := by
  have hinc : G.incidenceSet v ∩ E(H) = H.incidenceSet v := by
    ext e
    simp only [mem_inter_iff, mem_incidenceSet]
    exact ⟨fun ⟨heG, heH⟩ ↦ (h.inc_congr heH).mpr heG, fun heH ↦ ⟨heH.mono h, heH.edge_mem⟩⟩
  have hloop : G.loopSet v ∩ E(H) = H.loopSet v := by
    ext e
    simp only [mem_inter_iff, mem_loopSet]
    exact ⟨fun ⟨heG, heH⟩ ↦ (h.isLoopAt_congr heH).mpr heG,
      fun heH ↦ ⟨heH.mono h, heH.edge_mem⟩⟩
  have hdel := G.degree_deleteEdges_add_ncard_inter E(H) hfin
  have hHdeg := H.degree_eq_ncard_add_ncard (IsSubgraph.finite_incidenceSet h hfin)
  rw [← spanCompl_def, hinc, hloop] at hdel
  omega

/-- On a loopless `d`-regular multigraph `G`, every spanning subgraph `H ≤s G` satisfies
`(spanCompl G H).degree v = d - H.degree v` at every actual vertex `v ∈ V(G)`. -/
theorem IsRegularOfDegree.degree_spanCompl_eq_sub [G.Loopless] (hreg : G.IsRegularOfDegree d)
    (h : H ≤s G) {v : α} (hv : v ∈ V(G)) :
    (spanCompl G H).degree v = d - H.degree v := by
  have hadd := degree_add_degree_spanCompl h.le (IsRegularOfDegree.finite_incidenceSet hreg v)
  rw [IsRegularOfDegree.degree_eq hreg hv] at hadd
  omega

/-- **Regular Spanning-Complement Level-Set Duality**: on a loopless `d`-regular multigraph `G`,
for every spanning subgraph `H ≤s G` and every `k ≤ d`,
`degreeLevelSet (spanCompl G H) k = degreeLevelSet H (d - k)`. -/
theorem IsRegularOfDegree.degreeLevelSet_spanCompl [G.Loopless] (hreg : G.IsRegularOfDegree d)
    (h : H ≤s G) (hk : k ≤ d) :
    degreeLevelSet (spanCompl G H) k = degreeLevelSet H (d - k) := by
  ext v
  rw [IsRegularOfDegree.mem_degreeLevelSet_iff_of_le hreg (spanCompl_le G H),
    IsRegularOfDegree.mem_degreeLevelSet_iff_of_le hreg h.le, spanCompl_vertexSet]
  refine ⟨fun ⟨hv, hdeg⟩ ↦ ⟨h.vertexSet_eq.symm ▸ hv, ?_⟩, fun ⟨hv, hdeg⟩ ↦ ?_⟩
  · have hadd := degree_add_degree_spanCompl h.le (IsRegularOfDegree.finite_incidenceSet hreg v)
    rw [hdeg, IsRegularOfDegree.degree_eq hreg hv] at hadd
    omega
  · have hvG : v ∈ V(G) := h.vertexSet_eq ▸ hv
    refine ⟨hvG, ?_⟩
    have hadd := degree_add_degree_spanCompl h.le (IsRegularOfDegree.finite_incidenceSet hreg v)
    rw [hdeg, IsRegularOfDegree.degree_eq hreg hvG] at hadd
    omega

/-- **Regular Spanning-Complement Multiplicity Duality**: on a loopless `d`-regular multigraph
`G`, for every spanning subgraph `H ≤s G` and every `k ≤ d`,
`degreeMultiplicity (spanCompl G H) k = degreeMultiplicity H (d - k)`. -/
theorem IsRegularOfDegree.degreeMultiplicity_spanCompl [G.Loopless] (hreg : G.IsRegularOfDegree d)
    (h : H ≤s G) (hk : k ≤ d) :
    degreeMultiplicity (spanCompl G H) k = degreeMultiplicity H (d - k) := by
  rw [degreeMultiplicity_def, degreeMultiplicity_def,
    IsRegularOfDegree.degreeLevelSet_spanCompl hreg h hk]

private theorem IsRegularOfDegree.maxDegreeMultiplicity_spanCompl_le [G.Loopless]
    (hreg : G.IsRegularOfDegree d) (h : H ≤s G) (hV : V(G).Finite) :
    maxDegreeMultiplicity (spanCompl G H) ≤ maxDegreeMultiplicity H := by
  have hVH : V(H).Finite := h.vertexSet_eq ▸ hV
  have hVC : V(spanCompl G H).Finite := by simpa using hV
  refine (maxDegreeMultiplicity_le_iff hVC).mpr fun k ↦ ?_
  by_cases hk : k ≤ d
  · rw [IsRegularOfDegree.degreeMultiplicity_spanCompl hreg h hk]
    exact degreeMultiplicity_le_maxDegreeMultiplicity hVH (d - k)
  · rw [degreeMultiplicity_eq_zero_of_gt
      (fun v _ ↦ IsSubgraph.finite_incidenceSet (spanCompl_le G H)
        (IsRegularOfDegree.finite_incidenceSet hreg v))
      (fun v _ ↦ IsRegularOfDegree.degree_le_of_le hreg (spanCompl_le G H) v)
      (Nat.lt_of_not_ge hk)]
    exact Nat.zero_le _

/-- **Regular Spanning-Complement Maximum Multiplicity Invariance**: on a finite-vertex loopless
`d`-regular multigraph `G`, every spanning subgraph `H ≤s G` satisfies
`maxDegreeMultiplicity (spanCompl G H) = maxDegreeMultiplicity H`. -/
theorem IsRegularOfDegree.maxDegreeMultiplicity_spanCompl [G.Loopless]
    (hreg : G.IsRegularOfDegree d) (h : H ≤s G) (hV : V(G).Finite) :
    maxDegreeMultiplicity (spanCompl G H) = maxDegreeMultiplicity H := by
  refine le_antisymm (IsRegularOfDegree.maxDegreeMultiplicity_spanCompl_le hreg h hV) ?_
  have hle := IsRegularOfDegree.maxDegreeMultiplicity_spanCompl_le
    hreg (spanCompl_isSpanningSubgraph G H) hV
  rwa [spanCompl_spanCompl h] at hle

end RegularAndSpanCompl

end PaperLib.Graph

/-! ### Simple-Graph Counterparts and Unconditional `Graph.ofSimpleGraph` Bridges -/

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

section DefinitionsAndBridges

variable {V : Type u} {W : Type v}

/-- The set `{v : V | (G.neighborSet v).encard = k}` of vertices of `G` whose neighbor set has
extended cardinality `(k : ℕ∞)`. -/
def degreeLevelSet (G : SimpleGraph V) (k : ℕ) : Set V :=
  {v : V | (G.neighborSet v).encard = k}

/-- Unfolding characterization of `PaperLib.SimpleGraph.degreeLevelSet`. -/
theorem degreeLevelSet_def (G : SimpleGraph V) (k : ℕ) :
    degreeLevelSet G k = {v : V | (G.neighborSet v).encard = k} := (rfl)

/-- The number `(degreeLevelSet G k).ncard` of vertices of `G` whose neighbor set has finite
cardinality `k`. -/
noncomputable def degreeMultiplicity (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (degreeLevelSet G k).ncard

/-- Unfolding characterization of `PaperLib.SimpleGraph.degreeMultiplicity`. -/
theorem degreeMultiplicity_def (G : SimpleGraph V) (k : ℕ) :
    degreeMultiplicity G k = (degreeLevelSet G k).ncard := (rfl)

/-- The maximum degree multiplicity `sSup (Set.range (degreeMultiplicity G))` of a simple graph
`G`. -/
noncomputable def maxDegreeMultiplicity (G : SimpleGraph V) : ℕ :=
  sSup (Set.range (degreeMultiplicity G))

/-- Unfolding characterization of `PaperLib.SimpleGraph.maxDegreeMultiplicity`. -/
theorem maxDegreeMultiplicity_def (G : SimpleGraph V) :
    maxDegreeMultiplicity G = sSup (Set.range (degreeMultiplicity G)) := (rfl)

/-- Membership in `degreeLevelSet G k` holds iff `(G.neighborSet v).encard = k`. -/
@[simp, grind =] theorem mem_degreeLevelSet_iff {G : SimpleGraph V} {k : ℕ} {v : V} :
    v ∈ degreeLevelSet G k ↔ (G.neighborSet v).encard = k := Iff.rfl

/-- At any vertex `v` with finite neighbor set, `v ∈ degreeLevelSet G k` holds iff
`(G.neighborSet v).ncard = k`. -/
theorem mem_degreeLevelSet_iff_ncard {G : SimpleGraph V} {k : ℕ} {v : V}
    (hfin : (G.neighborSet v).Finite) :
    v ∈ degreeLevelSet G k ↔ (G.neighborSet v).ncard = k := by
  rw [mem_degreeLevelSet_iff, ← hfin.cast_ncard_eq, Nat.cast_inj]

/-- At a locally finite vertex `v`, `v ∈ degreeLevelSet G k` holds iff `G.degree v = k`. -/
theorem mem_degreeLevelSet_iff_degree {G : SimpleGraph V} {k : ℕ} {v : V}
    [Fintype (G.neighborSet v)] :
    v ∈ degreeLevelSet G k ↔ G.degree v = k := by
  rw [mem_degreeLevelSet_iff_ncard (Set.toFinite _), G.ncard_neighborSet v]

/-- On a finite simple graph with decidable adjacency, `degreeMultiplicity G k` equals the
cardinality of `Finset.univ.filter fun v ↦ G.degree v = k`. -/
theorem degreeMultiplicity_eq_card_filter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (k : ℕ) :
    degreeMultiplicity G k = (Finset.univ.filter fun v ↦ G.degree v = k).card := by
  rw [degreeMultiplicity_def, ← Set.ncard_coe_finset]
  congr 1; ext v; simp

/-- Unconditional bridge: `(Graph.ofSimpleGraph G).eDegree v = (G.neighborSet v).encard` without
finiteness or decidability hypotheses. -/
theorem eDegree_ofSimpleGraph_eq_encard (G : SimpleGraph V) (v : V) :
    (Graph.ofSimpleGraph G).eDegree v = (G.neighborSet v).encard := by
  classical
  rw [Graph.eDegree_eq_encard_incidenceSet, Graph.incidenceSet_ofSimpleGraph,
    Set.encard_congr (G.incidenceSetEquivNeighborSet v)]

/-- Unconditional bridge: `(Graph.ofSimpleGraph G).incidenceCount v = (G.neighborSet v).ncard`
without finiteness or decidability hypotheses. -/
theorem incidenceCount_ofSimpleGraph_eq_ncard (G : SimpleGraph V) (v : V) :
    (Graph.ofSimpleGraph G).incidenceCount v = (G.neighborSet v).ncard := by
  classical
  rw [Graph.incidenceCount_def, Graph.incidenceSet_ofSimpleGraph, Set.ncard_def, Set.ncard_def,
    Set.encard_congr (G.incidenceSetEquivNeighborSet v)]

/-- Unconditional bridge: `(Graph.ofSimpleGraph G).degree v = (G.neighborSet v).ncard` without
finiteness or decidability hypotheses. -/
theorem degree_ofSimpleGraph_eq_ncard (G : SimpleGraph V) (v : V) :
    (Graph.ofSimpleGraph G).degree v = (G.neighborSet v).ncard := by
  rw [Graph.degree_eq_incidenceCount, incidenceCount_ofSimpleGraph_eq_ncard G v]

/-- Unconditional `@[simp]` bridge identifying
`PaperLib.Graph.degreeLevelSet (Graph.ofSimpleGraph G) k` with `degreeLevelSet G k`. -/
@[simp] theorem degreeLevelSet_ofSimpleGraph (G : SimpleGraph V) (k : ℕ) :
    PaperLib.Graph.degreeLevelSet (Graph.ofSimpleGraph G) k = degreeLevelSet G k := by
  ext v
  simp only [PaperLib.Graph.mem_degreeLevelSet_iff, Graph.vertexSet_ofSimpleGraph, Set.mem_univ,
    true_and, mem_degreeLevelSet_iff, eDegree_ofSimpleGraph_eq_encard]

/-- Unconditional `@[simp]` bridge identifying
`PaperLib.Graph.degreeMultiplicity (Graph.ofSimpleGraph G) k` with `degreeMultiplicity G k`. -/
@[simp] theorem degreeMultiplicity_ofSimpleGraph (G : SimpleGraph V) (k : ℕ) :
    PaperLib.Graph.degreeMultiplicity (Graph.ofSimpleGraph G) k = degreeMultiplicity G k := by
  rw [PaperLib.Graph.degreeMultiplicity_def, degreeLevelSet_ofSimpleGraph, degreeMultiplicity_def]

/-- Unconditional `@[simp]` bridge identifying
`PaperLib.Graph.maxDegreeMultiplicity (Graph.ofSimpleGraph G)` with `maxDegreeMultiplicity G`. -/
@[simp] theorem maxDegreeMultiplicity_ofSimpleGraph (G : SimpleGraph V) :
    PaperLib.Graph.maxDegreeMultiplicity (Graph.ofSimpleGraph G) = maxDegreeMultiplicity G := by
  rw [PaperLib.Graph.maxDegreeMultiplicity_def, maxDegreeMultiplicity_def]
  congr 1; ext m; simp only [Set.mem_range, degreeMultiplicity_ofSimpleGraph]

/-- Simple-graph isomorphisms pull back degree level sets. -/
theorem Iso.preimage_degreeLevelSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    e ⁻¹' degreeLevelSet H k = degreeLevelSet G k := by
  ext v
  simp only [Set.mem_preimage, mem_degreeLevelSet_iff]
  rw [Set.encard_congr (e.mapNeighborSet v).symm]

/-- Simple-graph isomorphisms push forward degree level sets. -/
theorem Iso.image_degreeLevelSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    e '' degreeLevelSet G k = degreeLevelSet H k := by
  rw [← Iso.preimage_degreeLevelSet e k, Function.Surjective.image_preimage e.surjective]

/-- Simple-graph isomorphisms preserve degree multiplicities at every target degree `k`. -/
theorem Iso.degreeMultiplicity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    degreeMultiplicity H k = degreeMultiplicity G k := by
  rw [degreeMultiplicity_def, ← Iso.image_degreeLevelSet e k,
    Set.ncard_image_of_injective _ e.injective, ← degreeMultiplicity_def]

/-- Simple-graph isomorphisms preserve `maxDegreeMultiplicity`. -/
theorem Iso.maxDegreeMultiplicity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxDegreeMultiplicity H = maxDegreeMultiplicity G := by
  rw [maxDegreeMultiplicity_def, maxDegreeMultiplicity_def]
  congr 1; ext m; simp only [Set.mem_range, Iso.degreeMultiplicity_eq e]

/-- On a finite vertex type, the range of `degreeMultiplicity G` is bounded above. -/
theorem bddAbove_range_degreeMultiplicity [Finite V] (G : SimpleGraph V) :
    BddAbove (Set.range (degreeMultiplicity G)) := by
  have hfin : V(Graph.ofSimpleGraph G).Finite := by simp [Set.finite_univ]
  rw [show Set.range (degreeMultiplicity G) =
      Set.range (PaperLib.Graph.degreeMultiplicity (Graph.ofSimpleGraph G)) by
    ext m; simp]
  exact PaperLib.Graph.bddAbove_range_degreeMultiplicity hfin

/-- On a finite vertex type, `degreeMultiplicity G k ≤ maxDegreeMultiplicity G`. -/
theorem degreeMultiplicity_le_maxDegreeMultiplicity [Finite V] (G : SimpleGraph V) (k : ℕ) :
    degreeMultiplicity G k ≤ maxDegreeMultiplicity G :=
  le_csSup (bddAbove_range_degreeMultiplicity G) (Set.mem_range_self k)

/-- On a finite vertex type, `maxDegreeMultiplicity G ≤ m` iff every degree multiplicity of `G` is
at most `m`. -/
theorem maxDegreeMultiplicity_le_iff [Finite V] (G : SimpleGraph V) {m : ℕ} :
    maxDegreeMultiplicity G ≤ m ↔ ∀ k, degreeMultiplicity G k ≤ m := by
  rw [maxDegreeMultiplicity_def,
    csSup_le_iff (bddAbove_range_degreeMultiplicity G) (Set.range_nonempty _), Set.forall_mem_range]

/-- On a `Fintype` vertex type, every degree multiplicity of `G` is at most `Fintype.card V`. -/
theorem degreeMultiplicity_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    degreeMultiplicity G k ≤ Fintype.card V := by
  have hfin : V(Graph.ofSimpleGraph G).Finite := by simp [Set.finite_univ]
  have hle := PaperLib.Graph.degreeMultiplicity_le_ncard_vertexSet hfin k
  rwa [degreeMultiplicity_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hle

/-- On a `Fintype` vertex type, `maxDegreeMultiplicity G ≤ Fintype.card V`. -/
theorem maxDegreeMultiplicity_le_card [Fintype V] (G : SimpleGraph V) :
    maxDegreeMultiplicity G ≤ Fintype.card V :=
  (maxDegreeMultiplicity_le_iff G).mpr (degreeMultiplicity_le_card G)

/-- On any `Fintype` vertex type, every vertex neighbor set in `G` has cardinality at most
`Fintype.card V - 1` (without decidability hypotheses). -/
theorem ncard_neighborSet_le_card_sub_one [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.neighborSet v).ncard ≤ Fintype.card V - 1 := by
  have hsub : G.neighborSet v ⊆ ({v} : Set V)ᶜ := fun w hw hvw ↦
    G.ne_of_adj hw (Set.mem_singleton_iff.mp hvw).symm
  calc
    (G.neighborSet v).ncard ≤ (({v} : Set V)ᶜ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Fintype.card V - 1 := by
      rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- **Simple-Graph Degree-Level Partition Identity**: for `G : SimpleGraph V` on `[Fintype V]` with
`∀ v, (G.neighborSet v).ncard ≤ d`, `∑ k ∈ Finset.range (d + 1), degreeMultiplicity G k =
Fintype.card V`. -/
theorem sum_degreeMultiplicity_eq_card [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) :
    ∑ k ∈ Finset.range (d + 1), degreeMultiplicity G k = Fintype.card V := by
  have hfin : V(Graph.ofSimpleGraph G).Finite := by simp [Set.finite_univ]
  have hsum := PaperLib.Graph.sum_degreeMultiplicity_eq_ncard_vertexSet hfin
    (fun _ _ ↦ Set.toFinite _) (fun v _ ↦ by rw [degree_ofSimpleGraph_eq_ncard]; exact hdeg v)
  simpa only [degreeMultiplicity_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
    Nat.card_eq_fintype_card] using hsum

/-- **Simple-Graph Pigeonhole Lower Bound**: for `G : SimpleGraph V` on `[Fintype V]` with
`∀ v, (G.neighborSet v).ncard ≤ d`, `Fintype.card V ≤ (d + 1) * maxDegreeMultiplicity G`. -/
theorem card_le_mul_maxDegreeMultiplicity [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) :
    Fintype.card V ≤ (d + 1) * maxDegreeMultiplicity G := by
  have hfin : V(Graph.ofSimpleGraph G).Finite := by simp [Set.finite_univ]
  have hle := PaperLib.Graph.ncard_vertexSet_le_mul_maxDegreeMultiplicity hfin
    (fun _ _ ↦ Set.toFinite _) (fun v _ ↦ by rw [degree_ofSimpleGraph_eq_ncard]; exact hdeg v)
  simpa only [maxDegreeMultiplicity_ofSimpleGraph, Graph.vertexSet_ofSimpleGraph, Set.ncard_univ,
    Nat.card_eq_fintype_card] using hle

/-! ### Spanning-Subgraph Correspondence Between `SimpleGraph V` and `Graph.ofSimpleGraph G` -/

/-- `Graph.ofSimpleGraph` reflects and preserves the subgraph order `H₁ ≤ H₂`. -/
theorem ofSimpleGraph_le_iff {H₁ H₂ : SimpleGraph V} :
    Graph.ofSimpleGraph H₁ ≤ Graph.ofSimpleGraph H₂ ↔ H₁ ≤ H₂ := by
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ ⟨Subset.rfl, fun e x y he ↦ ?_⟩⟩
  · have hlink : (Graph.ofSimpleGraph H₁).IsLink s(x, y) x y := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, (mem_edgeSet H₁).mpr hxy⟩
    have hlink₂ := hlink.mono h
    rw [Graph.ofSimpleGraph_isLink] at hlink₂
    exact (mem_edgeSet H₂).mp hlink₂.2
  · rw [Graph.ofSimpleGraph_isLink] at he ⊢
    obtain ⟨rfl, he⟩ := he
    exact ⟨rfl, (mem_edgeSet H₂).mpr (h ((mem_edgeSet H₁).mp he))⟩

/-- `Graph.ofSimpleGraph` reflects and preserves the spanning-subgraph order:
`Graph.ofSimpleGraph H₁ ≤s Graph.ofSimpleGraph H₂ ↔ H₁ ≤ H₂`. -/
theorem ofSimpleGraph_isSpanningSubgraph_iff {H₁ H₂ : SimpleGraph V} :
    Graph.ofSimpleGraph H₁ ≤s Graph.ofSimpleGraph H₂ ↔ H₁ ≤ H₂ :=
  ⟨fun h ↦ ofSimpleGraph_le_iff.mp h.le, fun h ↦ ⟨ofSimpleGraph_le_iff.mpr h, rfl⟩⟩

/-- Spanning complement on `Graph.ofSimpleGraph` corresponds to simple-graph edge difference
`G \ H`. -/
@[simp]
theorem spanCompl_ofSimpleGraph (G H : SimpleGraph V) :
    PaperLib.Graph.spanCompl (Graph.ofSimpleGraph G) (Graph.ofSimpleGraph H) =
      Graph.ofSimpleGraph (G \ H) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [PaperLib.Graph.spanCompl_isLink, Graph.ofSimpleGraph_isLink,
    Graph.edgeSet_ofSimpleGraph, edgeSet_sdiff, Set.mem_sdiff]
  tauto

/-- Every multigraph spanning subgraph `H ≤s Graph.ofSimpleGraph G` arises as
`Graph.ofSimpleGraph H₀` for a simple subgraph `H₀ ≤ G`. -/
theorem isSpanningSubgraph_ofSimpleGraph_iff {G : SimpleGraph V} {H : Graph V (Sym2 V)} :
    H ≤s Graph.ofSimpleGraph G ↔ ∃ H₀ : SimpleGraph V, H₀ ≤ G ∧ H = Graph.ofSimpleGraph H₀ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hloop : H.Loopless := Graph.Loopless.anti h.le
    let H₀ : SimpleGraph V :=
      { Adj := H.Adj
        symm := ⟨fun _ _ hxy ↦ hxy.symm⟩
        loopless := ⟨fun x ↦ H.not_adj_self x⟩ }
    refine ⟨H₀, fun x y hxy ↦ (Graph.ofSimpleGraph_adj_iff x y).mp (hxy.mono h.le), ?_⟩
    refine Graph.ext (h.vertexSet_eq.trans (Graph.vertexSet_ofSimpleGraph G)) fun e x y ↦ ?_
    simp only [Graph.ofSimpleGraph_isLink]
    refine ⟨fun he ↦ ?_, ?_⟩
    · have heG := he.mono h.le
      rw [Graph.ofSimpleGraph_isLink] at heG
      exact ⟨heG.1, heG.1 ▸ (mem_edgeSet H₀).mpr he.adj⟩
    · rintro ⟨rfl, he₀⟩
      obtain ⟨e', he'⟩ : H.Adj x y := (mem_edgeSet H₀).mp he₀
      have he'G := he'.mono h.le
      rw [Graph.ofSimpleGraph_isLink] at he'G
      exact he'G.1 ▸ he'
  · rintro ⟨H₀, hle, rfl⟩
    exact ofSimpleGraph_isSpanningSubgraph_iff.mpr hle

/-- Existential spanning-subgraph transfer between `SimpleGraph V` and `Graph.ofSimpleGraph G`. -/
theorem exists_le_and_ofSimpleGraph_iff {G : SimpleGraph V} {P : Graph V (Sym2 V) → Prop} :
    (∃ H : SimpleGraph V, H ≤ G ∧ P (Graph.ofSimpleGraph H)) ↔
      (∃ H : Graph V (Sym2 V), H ≤s Graph.ofSimpleGraph G ∧ P H) := by
  constructor
  · rintro ⟨H, hle, hP⟩
    exact ⟨Graph.ofSimpleGraph H, ofSimpleGraph_isSpanningSubgraph_iff.mpr hle, hP⟩
  · rintro ⟨H, hspan, hP⟩
    obtain ⟨H₀, hle, rfl⟩ := isSpanningSubgraph_ofSimpleGraph_iff.mp hspan
    exact ⟨H₀, hle, hP⟩

/-- Universal spanning-subgraph transfer between `SimpleGraph V` and `Graph.ofSimpleGraph G`. -/
theorem forall_isSpanningSubgraph_ofSimpleGraph_iff {G : SimpleGraph V}
    {P : Graph V (Sym2 V) → Prop} :
    (∀ H : Graph V (Sym2 V), H ≤s Graph.ofSimpleGraph G → P H) ↔
      (∀ H : SimpleGraph V, H ≤ G → P (Graph.ofSimpleGraph H)) := by
  constructor
  · intro h H hle
    exact h (Graph.ofSimpleGraph H) (ofSimpleGraph_isSpanningSubgraph_iff.mpr hle)
  · intro h H hspan
    obtain ⟨H₀, hle, rfl⟩ := isSpanningSubgraph_ofSimpleGraph_iff.mp hspan
    exact h H₀ hle

/-- On a locally finite `d`-regular simple graph `G`, for every `H ≤ G` and `k ≤ d`,
`degreeMultiplicity (G \ H) k = degreeMultiplicity H (d - k)`. -/
theorem IsRegularOfDegree.degreeMultiplicity_sdiff {G H : SimpleGraph V} [G.LocallyFinite]
    {d k : ℕ} (hreg : G.IsRegularOfDegree d) (h : H ≤ G) (hk : k ≤ d) :
    degreeMultiplicity (G \ H) k = degreeMultiplicity H (d - k) := by
  have hreg' : (Graph.ofSimpleGraph G).IsRegularOfDegree d :=
    Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg
  have hspan : Graph.ofSimpleGraph H ≤s Graph.ofSimpleGraph G :=
    ofSimpleGraph_isSpanningSubgraph_iff.mpr h
  simpa only [spanCompl_ofSimpleGraph, degreeMultiplicity_ofSimpleGraph] using
    PaperLib.Graph.IsRegularOfDegree.degreeMultiplicity_spanCompl hreg' hspan hk

/-- On a finite `d`-regular simple graph `G`, every subgraph `H ≤ G` satisfies
`maxDegreeMultiplicity (G \ H) = maxDegreeMultiplicity H`. -/
theorem IsRegularOfDegree.maxDegreeMultiplicity_sdiff {G H : SimpleGraph V} [Finite V]
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (h : H ≤ G) :
    maxDegreeMultiplicity (G \ H) = maxDegreeMultiplicity H := by
  have hreg' : (Graph.ofSimpleGraph G).IsRegularOfDegree d :=
    Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr hreg
  have hspan : Graph.ofSimpleGraph H ≤s Graph.ofSimpleGraph G :=
    ofSimpleGraph_isSpanningSubgraph_iff.mpr h
  have hfin : V(Graph.ofSimpleGraph G).Finite := by simp [Set.finite_univ]
  simpa only [spanCompl_ofSimpleGraph, maxDegreeMultiplicity_ofSimpleGraph] using
    PaperLib.Graph.IsRegularOfDegree.maxDegreeMultiplicity_spanCompl hreg' hspan hfin

end DefinitionsAndBridges

end PaperLib.SimpleGraph

/-! ### Concrete Non-Vacuity Witnesses -/

namespace PaperLib.Graph
open _root_.Graph

/-- Concrete multigraph witness on `K_2^3 = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))`:
`K_2^3` is loopless `3`-regular with `degreeMultiplicity G 3 = 2`, `degreeMultiplicity G 2 = 0`,
and `maxDegreeMultiplicity G = 2`; deleting `{(0 : Fin 3)}` yields a spanning subgraph
`H ≤s K_2^3` with `degreeMultiplicity H 2 = 2` and spanning complement
`degreeMultiplicity (spanCompl K_2^3 H) 1 = 2`. -/
theorem banana_fin_two_three_degreeMultiplicity_and_spanCompl :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
    let H := G.deleteEdges {(0 : Fin 3)}
    degreeMultiplicity G 3 = 2 ∧ degreeMultiplicity G 2 = 0 ∧ maxDegreeMultiplicity G = 2 ∧
      H ≤s G ∧ degreeMultiplicity H 2 = 2 ∧ degreeMultiplicity (spanCompl G H) 1 = 2 := by
  dsimp only
  let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
  let H := G.deleteEdges {(0 : Fin 3)}
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hVG : V(G) = Set.univ := by ext x; fin_cases x <;> simp [G]
  have hVfin : V(G).Finite := hVG ▸ Set.finite_univ
  have hVcard : V(G).ncard = 2 := by rw [hVG, Set.ncard_univ, Nat.card_fin]
  have hdegG0 : G.degree 0 = 3 := by
    rw [show G = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3)) from rfl,
      degree_banana_left h01 Set.finite_univ]; simp
  have hdegG1 : G.degree 1 = 3 := by
    rw [show G = Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3)) from rfl,
      degree_banana_right h01 Set.finite_univ]; simp
  have hdegG : ∀ x : Fin 2, G.degree x = 3 := fun x ↦ by fin_cases x; exacts [hdegG0, hdegG1]
  have hlevG3 : degreeLevelSet G 3 = Set.univ := by
    ext x; rw [mem_degreeLevelSet_iff_degree (Set.toFinite _)]; simp [hVG, hdegG x]
  have hmultG3 : degreeMultiplicity G 3 = 2 := by
    rw [degreeMultiplicity_def, hlevG3, Set.ncard_univ, Nat.card_fin]
  have hmultG2 : degreeMultiplicity G 2 = 0 := by
    have hempty : degreeLevelSet G 2 = ∅ := by
      ext x; rw [mem_degreeLevelSet_iff_degree (Set.toFinite _)]; simp [hdegG x]
    rw [degreeMultiplicity_def, hempty, Set.ncard_empty]
  have hmaxG : maxDegreeMultiplicity G = 2 :=
    le_antisymm ((maxDegreeMultiplicity_le_ncard_vertexSet hVfin).trans_eq hVcard)
      (hmultG3.symm.trans_le (degreeMultiplicity_le_maxDegreeMultiplicity hVfin 3))
  have hspan : H ≤s G := G.deleteEdges_isSpanningSubgraph {(0 : Fin 3)}
  have hH_eq : H = Graph.banana (0 : Fin 2) 1 ((Set.univ : Set (Fin 3)) \ {(0 : Fin 3)}) :=
    banana_deleteEdges 0 1 Set.univ {(0 : Fin 3)}
  have hcard_diff : ((Set.univ : Set (Fin 3)) \ {(0 : Fin 3)}).ncard = 2 := by
    rw [← compl_eq_univ_sdiff, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]
  have hdegH0 : H.degree 0 = 2 := by
    rw [hH_eq, degree_banana_left h01 (Set.toFinite _), hcard_diff]
  have hdegH1 : H.degree 1 = 2 := by
    rw [hH_eq, degree_banana_right h01 (Set.toFinite _), hcard_diff]
  have hdegH : ∀ x : Fin 2, H.degree x = 2 := fun x ↦ by fin_cases x; exacts [hdegH0, hdegH1]
  have hlevH2 : degreeLevelSet H 2 = Set.univ := by
    ext x; rw [mem_degreeLevelSet_iff_degree (Set.toFinite _)]
    simp [hspan.vertexSet_eq, hVG, hdegH x]
  have hmultH2 : degreeMultiplicity H 2 = 2 := by
    rw [degreeMultiplicity_def, hlevH2, Set.ncard_univ, Nat.card_fin]
  have hloopG : G.Loopless := ⟨by intro e x; simp [G, h01]⟩
  have hregG : G.IsRegularOfDegree 3 := by
    refine (G.isRegularOfDegree_iff_incidenceCount_eq fun x _ ↦ ?_).mpr fun x _ ↦ ?_
    · fin_cases x <;> simp [G, Set.finite_univ]
    · rw [← G.degree_eq_incidenceCount x, hdegG x]
  have hmultC1 : degreeMultiplicity (spanCompl G H) 1 = 2 := by
    simpa [hmultH2] using
      IsRegularOfDegree.degreeMultiplicity_spanCompl hregG hspan (k := 1) (by decide)
  exact ⟨hmultG3, hmultG2, hmaxG, hspan, hmultH2, hmultC1⟩

/-- Concrete non-junk witness on the infinite-edge dipole
`Graph.banana (0 : Fin 2) 1 (Set.univ : Set ℕ)`: both vertices have infinite incidence set and
extended valency `⊤`, so every finite degree level set `degreeLevelSet k` (`k : ℕ`) is empty
(confirming infinite-incidence vertices never collapse into `degreeLevelSet 0`). -/
theorem degreeLevelSet_banana_univ_nat_eq_empty (k : ℕ) :
    degreeLevelSet (Graph.banana (0 : Fin 2) 1 (Set.univ : Set ℕ)) k = ∅ := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  ext x
  simp only [mem_degreeLevelSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _
  fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [eDegree_banana_left Set.univ h01, Set.infinite_univ.encard_eq]; exact ENat.top_ne_natCast k
  · rw [eDegree_banana_right Set.univ h01, Set.infinite_univ.encard_eq]; exact ENat.top_ne_natCast k

end PaperLib.Graph

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-- Concrete simple-graph witness: every vertex of `completeGraph (Fin 4)` has degree `3`, so
`degreeMultiplicity (completeGraph (Fin 4)) 3 = 4`. -/
theorem degreeMultiplicity_completeGraph_fin_four :
    degreeMultiplicity (completeGraph (Fin 4)) 3 = 4 := by
  have hlev : degreeLevelSet (completeGraph (Fin 4)) 3 = Set.univ := by
    ext v
    rw [mem_degreeLevelSet_iff_degree, complete_graph_degree, Fintype.card_fin]
    simp
  rw [degreeMultiplicity_def, hlev, Set.ncard_univ, Nat.card_fin]

/-- Concrete simple-graph witness: `maxDegreeMultiplicity (completeGraph (Fin 4)) = 4`. -/
theorem maxDegreeMultiplicity_completeGraph_fin_four :
    maxDegreeMultiplicity (completeGraph (Fin 4)) = 4 :=
  le_antisymm (by simpa using maxDegreeMultiplicity_le_card (completeGraph (Fin 4)))
    (degreeMultiplicity_completeGraph_fin_four.symm.trans_le
      (degreeMultiplicity_le_maxDegreeMultiplicity (completeGraph (Fin 4)) 3))

end PaperLib.SimpleGraph
