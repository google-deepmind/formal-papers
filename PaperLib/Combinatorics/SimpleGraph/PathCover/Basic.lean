module

public import PaperLib.Combinatorics.SimpleGraph.PathCover.Defs
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Subadditivity, Gallai–Milgram Bound, Cycle Ramsey Bound, and Canonical Evaluations

This module establishes core structural inequalities and exact evaluations for path covers, path
partitions, cycle covers, and cycle partitions on finite simple graphs:

1. **Independence and cover/partition subadditivity**:
   monotonicity and finite subadditivity of `SimpleGraph.indepNum` on induced subgraphs,
   existence of singleton partitions, empty/nonempty/spanning/isomorphism bounds, and
   vertex-partition subadditivity for `pathCoverNum`, `pathPartitionNum`, `cycleCoverNum`, and
   `cyclePartitionNum`.
2. **Undirected Gallai–Milgram path partition bound**:
   $\mathrm{pc}(G) \le \mathrm{pp}(G) \le \alpha(G)$ and the Hamiltonian path equivalence
   $\mathrm{pc}(G) = 1 \iff \mathrm{pp}(G) = 1$.
3. **Degree-one and acyclic cover lower bounds**:
   bounds on `pathCoverNum` via vertices of degree at most `1`, bounds on `cycleCoverNum` via
   independent degree-one sets, and the acyclic lower bound $|V(G)| \le 2\,\mathrm{cc}(G)$.
4. **Ramsey bound for cycle partition numbers**:
   $\mathrm{cc}(G) \le \mathrm{cp}(G) \le R(\alpha(G) + 1, \alpha(G) + 1) - 1$.
5. **Exact evaluations**: exact evaluations of `pc`, `pp`, `cc`, and
   `cp` on `pathGraph m` and `completeBipartiteGraph Unit (Fin m)`.

## Main results

- `PaperLib.SimpleGraph.indepNum_induce_le_of_subset`,
  `PaperLib.SimpleGraph.indepNum_induce_le_sum`, `PaperLib.SimpleGraph.indepNum_le_sum_induce`,
  `PaperLib.SimpleGraph.indepNum_induce_union_le`.
- `PaperLib.SimpleGraph.exists_isPathPartition`, `PaperLib.SimpleGraph.exists_isCyclePartition`,
  `PaperLib.SimpleGraph.pathCoverNum_le_pathPartitionNum`,
  `PaperLib.SimpleGraph.cycleCoverNum_le_cyclePartitionNum`,
  `PaperLib.SimpleGraph.pathCoverNum_le_sum_induce`,
  `PaperLib.SimpleGraph.pathPartitionNum_le_sum_induce`,
  `PaperLib.SimpleGraph.cycleCoverNum_le_sum_induce`,
  `PaperLib.SimpleGraph.cyclePartitionNum_le_sum_induce`.
- `PaperLib.SimpleGraph.pathPartitionNum_le_indepNum`,
  `PaperLib.SimpleGraph.pathCoverNum_le_indepNum`,
  `PaperLib.SimpleGraph.pathPartitionNum_eq_one_iff_exists_spanning_isPath`,
  `PaperLib.SimpleGraph.pathPartitionNum_eq_one_iff_exists_isHamiltonian`,
  `PaperLib.SimpleGraph.pathCoverNum_eq_one_iff_pathPartitionNum_eq_one`.
- `PaperLib.SimpleGraph.card_deg_le_one_le_two_mul_pathCoverNum`,
  `PaperLib.SimpleGraph.card_indep_deg_le_one_le_cycleCoverNum`,
  `PaperLib.SimpleGraph.card_le_two_mul_cycleCoverNum_of_isAcyclic`.
- `PaperLib.SimpleGraph.cyclePartitionNum_le_cliqueRamsey`,
  `PaperLib.SimpleGraph.cycleCoverNum_le_cliqueRamsey`.
- `PaperLib.SimpleGraph.pathCoverNum_pathGraph`, `PaperLib.SimpleGraph.pathPartitionNum_pathGraph`,
  `PaperLib.SimpleGraph.cycleCoverNum_pathGraph`,
  `PaperLib.SimpleGraph.cyclePartitionNum_pathGraph`,
  `PaperLib.SimpleGraph.pathCoverNum_star`, `PaperLib.SimpleGraph.cycleCoverNum_star`,
  `PaperLib.SimpleGraph.cyclePartitionNum_star`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, London,
  2008, `doi:10.1007/978-1-84628-970-5`.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, Berlin, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* P. Erdős, A. Gyárfás, and L. Pyber, "Vertex coverings by monochromatic cycles and trees",
  *J. Combin. Theory Ser. B* (1991), `doi:10.1016/0095-8956(91)90007-7`.
* B. Reed, "Paths, Stars and the Number Three", *Combin. Probab. Comput.* (1996),
  `doi:10.1017/s0963548300002042`.
* Shuya Chiba, Michitaka Furuya, *Ramsey-type results for path covers and path partitions*,
  arXiv:2111.00141 (2021) (source licensed under CC BY 4.0).

## Tags

simple graph, path cover, path partition, cycle cover, cycle partition, Gallai–Milgram theorem,
Ramsey number
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Independence Number Monotonicity and Subadditivity -/

section IndepSubadditivity

variable {V : Type*}

/-- Monotonicity of induced independence number under subset inclusion. -/
theorem indepNum_induce_le_of_subset [Finite V] {G : SimpleGraph V} {s t : Set V} (hst : s ⊆ t) :
    (G.induce s).indepNum ≤ (G.induce t).indepNum := by
  let f : G.induce s ↪g G.induce t :=
    ⟨⟨fun x ↦ ⟨x.val, hst x.property⟩, by rintro ⟨a, ha⟩ ⟨b, hb⟩ h; cases h; rfl⟩, Iff.rfl⟩
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := (G.induce s).exists_isNIndepSet_indepNum
  have hi : (G.induce t).IsIndepSet (u.map f.toEmbedding : Set t) := by
    rintro _ ha _ hb hne hadj
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact hu.isIndepSet ha' hb' (fun e ↦ hne (congrArg f.toEmbedding e)) (f.map_rel_iff.mp hadj)
  simpa [hu.card_eq] using hi.card_le_indepNum

/-- Induced independence number is subadditive over any finite cover of a vertex subset. -/
theorem indepNum_induce_le_sum [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) {s : Set V} (hs : s ⊆ ⋃ i ∈ I, X i) :
    (G.induce s).indepNum ≤ ∑ i ∈ I, (G.induce (X i)).indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := (G.induce s).exists_isNIndepSet_indepNum
  have hS_indep : G.IsIndepSet {v : V | ∃ hv : v ∈ s, (⟨v, hv⟩ : s) ∈ S} := by
    rintro a ⟨ha, haS⟩ b ⟨hb, hbS⟩ hab
    exact hS.isIndepSet haS hbS fun h ↦ hab (congrArg Subtype.val h)
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS'_card : S'.card = (G.induce s).indepNum := by
    rw [Finset.card_map, hS.card_eq]
  have hS'_sub : (S' : Set V) ⊆ ⋃ i ∈ I, X i := by
    intro v hv
    rw [Finset.coe_map, Set.mem_image] at hv
    obtain ⟨⟨v, hv_s⟩, _, rfl⟩ := hv
    exact hs hv_s
  have hpart : S'.card ≤ ∑ i ∈ I, (S'.filter (· ∈ X i)).card := by
    calc S'.card ≤ (I.biUnion fun i ↦ S'.filter (· ∈ X i)).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          have hvU := hS'_sub hv
          simp only [Set.mem_iUnion, exists_prop] at hvU
          obtain ⟨i, hiI, hiX⟩ := hvU
          exact Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_filter.mpr ⟨hv, hiX⟩⟩
      _ ≤ ∑ i ∈ I, (S'.filter (· ∈ X i)).card := Finset.card_biUnion_le
  refine hS'_card ▸ hpart.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let T : Finset (X i) := Finset.univ.filter fun x : X i ↦ x.val ∈ S'
  have hT_card : (S'.filter (· ∈ X i)).card ≤ T.card := by
    calc (S'.filter (· ∈ X i)).card ≤ (T.image Subtype.val).card :=
          Finset.card_le_card fun v hv ↦ by
            obtain ⟨hvS', hvX⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_image.mpr
              ⟨⟨v, hvX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS'⟩, rfl⟩
      _ ≤ T.card := Finset.card_image_le
  have hT_indep : (G.induce (X i)).IsIndepSet (T : Set (X i)) := by
    intro a ha b hb hab
    have haS' : a.val ∈ S' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    have hbS' : b.val ∈ S' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    obtain ⟨⟨a', ha's⟩, ha'S, haeq⟩ := Finset.mem_map.mp haS'
    obtain ⟨⟨b', hb's⟩, hb'S, hbeq⟩ := Finset.mem_map.mp hbS'
    dsimp at haeq hbeq
    intro hadj
    exact hS_indep ⟨ha's, ha'S⟩ ⟨hb's, hb'S⟩
      (fun h ↦ hab (Subtype.ext (haeq.symm.trans (h.trans hbeq))))
      (by simpa [← haeq, ← hbeq] using hadj)
  exact hT_card.trans hT_indep.card_le_indepNum

/-- Independence number is subadditive over any finite cover of the vertex set. -/
theorem indepNum_le_sum_induce [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ) :
    G.indepNum ≤ ∑ i ∈ I, (G.induce (X i)).indepNum := by
  have hiso : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  rw [← indepNum_congr hiso]
  exact indepNum_induce_le_sum G I X (hcov ▸ le_rfl)

/-- Subadditivity of induced independence number for binary unions. -/
theorem indepNum_induce_union_le [Finite V] (G : SimpleGraph V) (s t : Set V) :
    (G.induce (s ∪ t)).indepNum ≤ (G.induce s).indepNum + (G.induce t).indepNum := by
  let f : Bool → Set V := fun b ↦ if b then s else t
  have h := indepNum_induce_le_sum G Finset.univ f (by
    intro x hx
    rcases (Set.mem_union x s t).mp hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hx⟩⟩
    · exact Set.mem_iUnion.mpr ⟨false, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hx⟩⟩)
  simpa [f] using h

end IndepSubadditivity

/-! ### 2. Singleton Partitions, Basic Bounds, and Subadditivity -/

section SubadditivityAndBounds

variable {V V' : Type*}

private def topFinOneIsoPathGraphOne : (⊤ : SimpleGraph (Fin 1)) ≃g pathGraph 1 where
  toEquiv := Equiv.refl (Fin 1)
  map_rel_iff' := by intro a b; simp [Fin.eq_zero a, Fin.eq_zero b]

/-- Every finite graph admits an $\mathcal{A}$-partition whenever $\mathcal{A}$ contains $K_1$. -/
theorem exists_isSubgraphPartition_of_singleton [Finite V] (G : SimpleGraph V)
    {ι : Type*} {W : ι → Type*} {A : ∀ i : ι, SimpleGraph (W i)}
    (hK1 : ∃ i : ι, Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g A i)) :
    ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨i₀, ⟨e₀⟩⟩ := hK1
  refine ⟨Finset.univ.image G.singletonSubgraph, ⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, ?_⟩
  · exact ⟨G.singletonSubgraph v, Finset.mem_image_of_mem _ (Finset.mem_univ v), rfl⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hH
    let ev : (G.singletonSubgraph v).coe ≃g (⊤ : SimpleGraph (Fin 1)) :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ ⟨v, rfl⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm
        right_inv := fun x ↦ (Fin.eq_zero x).symm
        map_rel_iff' := by
          intro ⟨a, ha⟩ ⟨b, hb⟩
          have ha' : a = v := ha
          have hb' : b = v := hb
          subst ha' hb'
          simp }
    exact ⟨i₀, ⟨ev.trans e₀⟩⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hH₁
    obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp hH₂
    have hvne : v₁ ≠ v₂ := fun heq ↦ hne (heq ▸ rfl)
    change Disjoint (G.singletonSubgraph v₁).verts (G.singletonSubgraph v₂).verts
    simp [singletonSubgraph_verts, hvne]

/-- Every finite graph admits a finite path partition. -/
theorem exists_isPathPartition [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset G.Subgraph, IsPathSubgraphPartition G P :=
  exists_isSubgraphPartition_of_singleton G ⟨0, ⟨topFinOneIsoPathGraphOne⟩⟩

/-- Every finite graph admits a finite path cover. -/
theorem exists_isPathCover [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset G.Subgraph, IsPathCover G P :=
  let ⟨P, hP⟩ := exists_isPathPartition G
  ⟨P, IsPathSubgraphPartition.isPathCover hP⟩

/-- Every finite graph admits a finite cycle partition. -/
theorem exists_isCyclePartition [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset G.Subgraph, IsCyclePartition G P :=
  exists_isSubgraphPartition_of_singleton G ⟨0,
    ⟨cycleGraph_one_eq_top ▸ _root_.SimpleGraph.Iso.refl⟩⟩

/-- Every finite graph admits a finite cycle cover. -/
theorem exists_isCycleCover [Finite V] (G : SimpleGraph V) :
    ∃ P : Finset G.Subgraph, IsCycleCover G P :=
  let ⟨P, hP⟩ := exists_isCyclePartition G
  ⟨P, IsCyclePartition.isCycleCover hP⟩

theorem pathCoverNum_le_pathPartitionNum [Finite V] (G : SimpleGraph V) :
    pathCoverNum G ≤ pathPartitionNum G := by
  rw [pathCoverNum_def, pathPartitionNum_def]
  exact subgraphCoverNum_le_subgraphPartitionNum (exists_isPathPartition G)

theorem cycleCoverNum_le_cyclePartitionNum [Finite V] (G : SimpleGraph V) :
    cycleCoverNum G ≤ cyclePartitionNum G := by
  rw [cycleCoverNum_def, cyclePartitionNum_def]
  exact subgraphCoverNum_le_subgraphPartitionNum (exists_isCyclePartition G)

lemma pathCoverNum_le_of_isPathCover {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsPathCover G P) : pathCoverNum G ≤ P.card := by
  rw [pathCoverNum_def]
  exact subgraphCoverNum_le_of_isSubgraphCover hP

lemma pathPartitionNum_le_of_isPathPartition {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsPathSubgraphPartition G P) : pathPartitionNum G ≤ P.card := by
  rw [pathPartitionNum_def]
  exact subgraphPartitionNum_le_of_isSubgraphPartition hP

lemma cycleCoverNum_le_of_isCycleCover {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsCycleCover G P) : cycleCoverNum G ≤ P.card := by
  rw [cycleCoverNum_def]
  exact subgraphCoverNum_le_of_isSubgraphCover hP

lemma cyclePartitionNum_le_of_isCyclePartition {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsCyclePartition G P) : cyclePartitionNum G ≤ P.card := by
  rw [cyclePartitionNum_def]
  exact subgraphPartitionNum_le_of_isSubgraphPartition hP

@[simp]
lemma pathCoverNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : pathCoverNum G = 0 :=
  Nat.eq_zero_of_le_zero (pathCoverNum_le_of_isPathCover (P := ∅) ⟨fun v ↦ isEmptyElim v, by simp⟩)

@[simp]
lemma pathPartitionNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : pathPartitionNum G = 0 :=
  Nat.eq_zero_of_le_zero
    (pathPartitionNum_le_of_isPathPartition (P := ∅) ⟨⟨fun v ↦ isEmptyElim v, by simp⟩, by simp⟩)

@[simp]
lemma cycleCoverNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : cycleCoverNum G = 0 :=
  Nat.eq_zero_of_le_zero
    (cycleCoverNum_le_of_isCycleCover (P := ∅) ⟨fun v ↦ isEmptyElim v, by simp⟩)

@[simp]
lemma cyclePartitionNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : cyclePartitionNum G = 0 :=
  Nat.eq_zero_of_le_zero (cyclePartitionNum_le_of_isCyclePartition (P := ∅)
    ⟨⟨fun v ↦ isEmptyElim v, by simp⟩, by simp⟩)

lemma one_le_pathCoverNum [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ pathCoverNum G := by
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isPathCover G)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨H, hHP, _⟩ := hP.1 v₀
  rw [pathCoverNum_def, ← hcard]
  exact Finset.card_pos.mpr ⟨H, hHP⟩

lemma one_le_pathPartitionNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ pathPartitionNum G :=
  (one_le_pathCoverNum G).trans (pathCoverNum_le_pathPartitionNum G)

lemma one_le_cycleCoverNum [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ cycleCoverNum G := by
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isCycleCover G)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨H, hHP, _⟩ := hP.1 v₀
  rw [cycleCoverNum_def, ← hcard]
  exact Finset.card_pos.mpr ⟨H, hHP⟩

lemma one_le_cyclePartitionNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ cyclePartitionNum G :=
  (one_le_cycleCoverNum G).trans (cycleCoverNum_le_cyclePartitionNum G)

lemma pathPartitionNum_le_natCard [Finite V] (G : SimpleGraph V) :
    pathPartitionNum G ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  let P : Finset G.Subgraph := Finset.univ.image G.singletonSubgraph
  have hP : IsPathSubgraphPartition G P := by
    refine ⟨⟨fun v ↦ ⟨G.singletonSubgraph v, Finset.mem_image_of_mem _ (Finset.mem_univ v), rfl⟩,
      fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hH
      exact isPathSubgraph_singletonSubgraph v
    · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hH₁
      obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp hH₂
      have hv : v₁ ≠ v₂ := fun heq ↦ hne (heq ▸ rfl)
      change Disjoint (G.singletonSubgraph v₁).verts (G.singletonSubgraph v₂).verts
      simp [singletonSubgraph_verts, hv]
  exact (pathPartitionNum_le_of_isPathPartition hP).trans Finset.card_image_le

lemma cyclePartitionNum_le_natCard [Finite V] (G : SimpleGraph V) :
    cyclePartitionNum G ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  let P : Finset G.Subgraph := Finset.univ.image G.singletonSubgraph
  have hP : IsCyclePartition G P := by
    refine ⟨⟨fun v ↦ ⟨G.singletonSubgraph v, Finset.mem_image_of_mem _ (Finset.mem_univ v), rfl⟩,
      fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hH
      exact isDegenerateCycleSubgraph_singletonSubgraph v
    · obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hH₁
      obtain ⟨v₂, -, rfl⟩ := Finset.mem_image.mp hH₂
      have hv : v₁ ≠ v₂ := fun heq ↦ hne (heq ▸ rfl)
      change Disjoint (G.singletonSubgraph v₁).verts (G.singletonSubgraph v₂).verts
      simp [singletonSubgraph_verts, hv]
  exact (cyclePartitionNum_le_of_isCyclePartition hP).trans Finset.card_image_le

lemma pathCoverNum_le_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    pathCoverNum G₂ ≤ pathCoverNum G₁ := by
  simp only [pathCoverNum_def]
  exact subgraphCoverNum_le_of_le h (exists_isPathCover G₁)

lemma pathPartitionNum_le_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    pathPartitionNum G₂ ≤ pathPartitionNum G₁ := by
  simp only [pathPartitionNum_def]
  exact subgraphPartitionNum_le_of_le h (exists_isPathPartition G₁)

lemma cycleCoverNum_le_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    cycleCoverNum G₂ ≤ cycleCoverNum G₁ := by
  simp only [cycleCoverNum_def]
  exact subgraphCoverNum_le_of_le h (exists_isCycleCover G₁)

lemma cyclePartitionNum_le_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    cyclePartitionNum G₂ ≤ cyclePartitionNum G₁ := by
  simp only [cyclePartitionNum_def]
  exact subgraphPartitionNum_le_of_le h (exists_isCyclePartition G₁)

lemma Iso.pathCoverNum_eq [Finite V] {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂) :
    pathCoverNum G₁ = pathCoverNum G₂ := by
  simp only [pathCoverNum_def]
  exact Iso.subgraphCoverNum_eq e (exists_isPathCover G₁)

lemma Iso.pathPartitionNum_eq [Finite V] {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (e : G₁ ≃g G₂) : pathPartitionNum G₁ = pathPartitionNum G₂ := by
  simp only [pathPartitionNum_def]
  exact Iso.subgraphPartitionNum_eq e (exists_isPathPartition G₁)

lemma Iso.cycleCoverNum_eq [Finite V] {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'} (e : G₁ ≃g G₂) :
    cycleCoverNum G₁ = cycleCoverNum G₂ := by
  simp only [cycleCoverNum_def]
  exact Iso.subgraphCoverNum_eq e (exists_isCycleCover G₁)

lemma Iso.cyclePartitionNum_eq [Finite V] {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (e : G₁ ≃g G₂) : cyclePartitionNum G₁ = cyclePartitionNum G₂ := by
  simp only [cyclePartitionNum_def]
  exact Iso.subgraphPartitionNum_eq e (exists_isCyclePartition G₁)

/-- Subadditivity of `subgraphCoverNum` across any finite cover of `V` by induced subgraphs. -/
theorem subgraphCoverNum_le_sum_induce [Finite V] {ι κ : Type*} {W : κ → Type*}
    (G : SimpleGraph V) (A : ∀ k : κ, SimpleGraph (W k))
    (hK1 : ∃ k : κ, Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g A k))
    (I : Finset ι) (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ) :
    subgraphCoverNum G A ≤ ∑ i ∈ I, subgraphCoverNum (G.induce (X i)) A := by
  classical
  have hP_exists : ∀ i : ι, ∃ P : Finset (G.induce (X i)).Subgraph,
      IsSubgraphCover (G.induce (X i)) A P ∧ P.card = subgraphCoverNum (G.induce (X i)) A :=
    fun i ↦ exists_isSubgraphCover_card_eq
      (let ⟨P, hP⟩ := exists_isSubgraphPartition_of_singleton (G.induce (X i)) hK1
       ⟨P, IsSubgraphPartition.isSubgraphCover hP⟩)
  choose P hP hcard using hP_exists
  let mapEmb (i : ι) : (G.induce (X i)) ↪g G := Embedding.induce (X i)
  let Q : Finset G.Subgraph := I.biUnion fun i ↦ (P i).image (Subgraph.map (mapEmb i).toHom)
  have hQ : IsSubgraphCover G A Q := by
    refine ⟨fun v ↦ ?_, fun H hH ↦ ?_⟩
    · have hv : v ∈ ⋃ i ∈ I, X i := hcov ▸ Set.mem_univ v
      simp only [Set.mem_iUnion, exists_prop] at hv
      obtain ⟨i, hiI, hiX⟩ := hv
      obtain ⟨K, hKP, hvK⟩ := (hP i).1 ⟨v, hiX⟩
      refine ⟨K.map (mapEmb i).toHom,
        Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_image_of_mem _ hKP⟩, ?_⟩
      exact ⟨⟨v, hiX⟩, hvK, rfl⟩
    · obtain ⟨i, -, hHi⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨K, hKP, rfl⟩ := Finset.mem_image.mp hHi
      obtain ⟨k, ⟨e⟩⟩ := (hP i).2 K hKP
      exact ⟨k, ⟨(subgraphMapIsoOfInjective (mapEmb i).toHom (mapEmb i).injective K).symm.trans
        e⟩⟩
  calc subgraphCoverNum G A ≤ Q.card := subgraphCoverNum_le_of_isSubgraphCover hQ
    _ ≤ ∑ i ∈ I, ((P i).image (Subgraph.map (mapEmb i).toHom)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, (P i).card := Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
    _ = ∑ i ∈ I, subgraphCoverNum (G.induce (X i)) A :=
      Finset.sum_congr rfl fun i _ ↦ hcard i

/-- Subadditivity of `subgraphPartitionNum` across any finite vertex partition. -/
theorem subgraphPartitionNum_le_sum_induce [Finite V] {ι κ : Type*} {W : κ → Type*}
    (G : SimpleGraph V) (A : ∀ k : κ, SimpleGraph (W k))
    (hK1 : ∃ k : κ, Nonempty ((⊤ : SimpleGraph (Fin 1)) ≃g A k))
    (I : Finset ι) (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ)
    (hdisj : (I : Set ι).PairwiseDisjoint X) :
    subgraphPartitionNum G A ≤ ∑ i ∈ I, subgraphPartitionNum (G.induce (X i)) A := by
  classical
  have hP_exists : ∀ i : ι, ∃ P : Finset (G.induce (X i)).Subgraph,
      IsSubgraphPartition (G.induce (X i)) A P ∧
        P.card = subgraphPartitionNum (G.induce (X i)) A :=
    fun i ↦ exists_isSubgraphPartition_card_eq (exists_isSubgraphPartition_of_singleton _ hK1)
  choose P hP hcard using hP_exists
  let mapEmb (i : ι) : (G.induce (X i)) ↪g G := Embedding.induce (X i)
  let Q : Finset G.Subgraph := I.biUnion fun i ↦ (P i).image (Subgraph.map (mapEmb i).toHom)
  have hQ_cov : IsSubgraphCover G A Q := by
    refine ⟨fun v ↦ ?_, fun H hH ↦ ?_⟩
    · have hv : v ∈ ⋃ i ∈ I, X i := hcov ▸ Set.mem_univ v
      simp only [Set.mem_iUnion, exists_prop] at hv
      obtain ⟨i, hiI, hiX⟩ := hv
      obtain ⟨K, hKP, hvK⟩ := (hP i).1.1 ⟨v, hiX⟩
      exact ⟨K.map (mapEmb i).toHom,
        Finset.mem_biUnion.mpr ⟨i, hiI, Finset.mem_image_of_mem _ hKP⟩, ⟨⟨v, hiX⟩, hvK, rfl⟩⟩
    · obtain ⟨i, -, hHi⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨K, hKP, rfl⟩ := Finset.mem_image.mp hHi
      obtain ⟨k, ⟨e⟩⟩ := (hP i).1.2 K hKP
      exact ⟨k, ⟨(subgraphMapIsoOfInjective (mapEmb i).toHom (mapEmb i).injective K).symm.trans
        e⟩⟩
  have hQ_part : IsSubgraphPartition G A Q := by
    refine ⟨hQ_cov, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    obtain ⟨i₁, hi₁, hHi₁⟩ := Finset.mem_biUnion.mp hH₁
    obtain ⟨K₁, hK₁, rfl⟩ := Finset.mem_image.mp hHi₁
    obtain ⟨i₂, hi₂, hHi₂⟩ := Finset.mem_biUnion.mp hH₂
    obtain ⟨K₂, hK₂, rfl⟩ := Finset.mem_image.mp hHi₂
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨⟨x₁, hx₁⟩, hx₁K, rfl⟩ := hv₁
    obtain ⟨⟨x₂, hx₂⟩, hx₂K, heq⟩ := hv₂
    dsimp [mapEmb] at heq
    subst heq
    by_cases hij : i₁ = i₂
    · subst hij
      have hKne : K₁ ≠ K₂ := fun heqK ↦ hne (heqK ▸ rfl)
      exact Set.disjoint_left.mp ((hP i₁).2 hK₁ hK₂ hKne) hx₁K hx₂K
    · exact Set.disjoint_left.mp (hdisj hi₁ hi₂ hij) hx₁ hx₂
  calc subgraphPartitionNum G A ≤ Q.card := subgraphPartitionNum_le_of_isSubgraphPartition hQ_part
    _ ≤ ∑ i ∈ I, ((P i).image (Subgraph.map (mapEmb i).toHom)).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, (P i).card := Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
    _ = ∑ i ∈ I, subgraphPartitionNum (G.induce (X i)) A :=
      Finset.sum_congr rfl fun i _ ↦ hcard i

/-- Subadditivity of `pathCoverNum` across any finite cover of `V`. -/
theorem pathCoverNum_le_sum_induce [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ) :
    pathCoverNum G ≤ ∑ i ∈ I, pathCoverNum (G.induce (X i)) := by
  simp only [pathCoverNum_def]
  exact subgraphCoverNum_le_sum_induce G (fun n : ℕ ↦ pathGraph (n + 1))
    ⟨0, ⟨topFinOneIsoPathGraphOne⟩⟩ I X hcov

/-- Subadditivity of `pathPartitionNum` across any finite partition of `V`. -/
theorem pathPartitionNum_le_sum_induce [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ)
    (hdisj : (I : Set ι).PairwiseDisjoint X) :
    pathPartitionNum G ≤ ∑ i ∈ I, pathPartitionNum (G.induce (X i)) := by
  simp only [pathPartitionNum_def]
  exact subgraphPartitionNum_le_sum_induce G (fun n : ℕ ↦ pathGraph (n + 1))
    ⟨0, ⟨topFinOneIsoPathGraphOne⟩⟩ I X hcov hdisj

/-- Subadditivity of `cycleCoverNum` across any finite cover of `V`. -/
theorem cycleCoverNum_le_sum_induce [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ) :
    cycleCoverNum G ≤ ∑ i ∈ I, cycleCoverNum (G.induce (X i)) := by
  simp only [cycleCoverNum_def]
  exact subgraphCoverNum_le_sum_induce G (fun n : ℕ ↦ cycleGraph (n + 1))
    ⟨0, ⟨cycleGraph_one_eq_top ▸ _root_.SimpleGraph.Iso.refl⟩⟩ I X hcov

/-- Subadditivity of `cyclePartitionNum` across any finite partition of `V`. -/
theorem cyclePartitionNum_le_sum_induce [Finite V] {ι : Type*} (G : SimpleGraph V) (I : Finset ι)
    (X : ι → Set V) (hcov : (⋃ i ∈ I, X i) = Set.univ)
    (hdisj : (I : Set ι).PairwiseDisjoint X) :
    cyclePartitionNum G ≤ ∑ i ∈ I, cyclePartitionNum (G.induce (X i)) := by
  simp only [cyclePartitionNum_def]
  exact subgraphPartitionNum_le_sum_induce G (fun n : ℕ ↦ cycleGraph (n + 1))
    ⟨0, ⟨cycleGraph_one_eq_top ▸ _root_.SimpleGraph.Iso.refl⟩⟩ I X hcov hdisj

end SubadditivityAndBounds

/-! ### 3. Undirected Gallai–Milgram Bound and Hamiltonicity Equivalence -/

section GallaiMilgram

variable {V : Type*}

/-- The undirected Gallai–Milgram inequality: for every finite graph `G`,
`pathPartitionNum G ≤ G.indepNum`. -/
theorem pathPartitionNum_le_indepNum [Finite V] (G : SimpleGraph V) :
    pathPartitionNum G ≤ G.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isPathPartition G)
  have hex_path : ∀ H ∈ P, ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph :=
    fun H hHP ↦ isPathSubgraph_iff_exists_isPath.mp (hP.1.2 H hHP)
  let startOf (H : P) : V := (hex_path H.val H.property).choose
  have hstart_mem : ∀ H : P, startOf H ∈ H.val.verts := fun H ↦ by
    obtain ⟨v, p, _hp, heq⟩ := (hex_path H.val H.property).choose_spec
    rw [heq, Walk.mem_verts_toSubgraph]
    exact p.start_mem_support
  have hstart_inj : Function.Injective startOf := by
    intro H₁ H₂ heq
    by_contra hne
    have hne' : H₁.val ≠ H₂.val := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hP.2 H₁.property H₂.property hne') (hstart_mem H₁)
        (heq ▸ hstart_mem H₂)
  let S : Finset V := Finset.univ.image startOf
  have hS_card : S.card = pathPartitionNum G := by
    rw [pathPartitionNum_def, ← hcard, Finset.card_image_of_injective _ hstart_inj,
      Finset.card_univ, Fintype.card_coe]
  have hS_indep : G.IsIndepSet (S : Set V) := by
    intro a ha b hb hab
    obtain ⟨H₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨H₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hHne : H₁.val ≠ H₂.val := fun h ↦ hab (congrArg startOf (Subtype.ext h))
    intro hadj
    obtain ⟨v₁, p₁, hp₁, hH₁⟩ := (hex_path H₁.val H₁.property).choose_spec
    obtain ⟨v₂, p₂, hp₂, hH₂⟩ := (hex_path H₂.val H₂.property).choose_spec
    let q : G.Walk v₁ v₂ := p₁.reverse.append (Walk.cons hadj p₂)
    have hq_path : q.IsPath := by
      refine Walk.IsPath.mk' ?_
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse,
        List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hp₁.support_nodup, hp₂.support_nodup,
        fun w hw₁ w₂ hw₂ heq ↦ ?_⟩
      rw [List.mem_reverse] at hw₁
      have hw1V : w ∈ H₁.val.verts := by rw [hH₁, Walk.mem_verts_toSubgraph]; exact hw₁
      have hw2V : w ∈ H₂.val.verts := by rw [hH₂, Walk.mem_verts_toSubgraph]; exact heq ▸ hw₂
      exact Set.disjoint_left.mp (hP.2 H₁.property H₂.property hHne) hw1V hw2V
    have hq_verts : q.toSubgraph.verts = H₁.val.verts ∪ H₂.val.verts := by
      ext w
      simp only [q, hH₁, hH₂, Walk.mem_verts_toSubgraph, Walk.support_append, Walk.support_cons,
        List.tail_cons, Walk.support_reverse, List.mem_append, List.mem_reverse, Set.mem_union]
    let P' : Finset G.Subgraph := insert q.toSubgraph ((P.erase H₁.val).erase H₂.val)
    have hq_notMem : q.toSubgraph ∉ (P.erase H₁.val).erase H₂.val := by
      intro hmem
      have hmemP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      have hne1 : q.toSubgraph ≠ H₁.val := fun heq ↦
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)) heq
      have hdisj := hP.2 hmemP H₁.property hne1
      have hst : startOf H₁ ∈ q.toSubgraph.verts := hq_verts ▸ Or.inl (hstart_mem H₁)
      exact Set.disjoint_left.mp hdisj hst (hstart_mem H₁)
    have hP'_part : IsPathSubgraphPartition G P' := by
      refine ⟨⟨fun w ↦ ?_, fun K hK ↦ ?_⟩, fun K₁ hK₁ K₂ hK₂ hKne ↦ ?_⟩
      · obtain ⟨H, hHP, hwH⟩ := hP.1.1 w
        by_cases h1 : H = H₁.val
        · exact ⟨q.toSubgraph, Finset.mem_insert_self _ _, hq_verts ▸ Or.inl (h1 ▸ hwH)⟩
        · by_cases h2 : H = H₂.val
          · exact ⟨q.toSubgraph, Finset.mem_insert_self _ _, hq_verts ▸ Or.inr (h2 ▸ hwH)⟩
          · exact ⟨H, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2,
              Finset.mem_erase.mpr ⟨h1, hHP⟩⟩), hwH⟩
      · rcases Finset.mem_insert.mp hK with rfl | hK'
        · exact IsPathSubgraph.of_isPath hq_path
        · exact hP.1.2 K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK'))
      · rcases Finset.mem_insert.mp hK₁ with rfl | hK₁' <;>
          rcases Finset.mem_insert.mp hK₂ with rfl | hK₂'
        · exact absurd rfl hKne
        · have hK₂P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₂')
          have hne1 : K₂ ≠ H₁.val := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK₂')
          have hne2 : K₂ ≠ H₂.val := Finset.ne_of_mem_erase hK₂'
          change Disjoint q.toSubgraph.verts K₂.verts
          rw [hq_verts]
          exact Disjoint.union_left (hP.2 H₁.property hK₂P hne1.symm)
              (hP.2 H₂.property hK₂P hne2.symm)
        · have hK₁P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₁')
          have hne1 : K₁ ≠ H₁.val := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK₁')
          have hne2 : K₁ ≠ H₂.val := Finset.ne_of_mem_erase hK₁'
          change Disjoint K₁.verts q.toSubgraph.verts
          rw [hq_verts]
          exact Disjoint.union_right (hP.2 hK₁P H₁.property hne1) (hP.2 hK₁P H₂.property hne2)
        · exact hP.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₁'))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₂')) hKne
    have hP'_card : P'.card + 1 = P.card := by
      rw [Finset.card_insert_of_notMem hq_notMem]
      have hH₂' : H₂.val ∈ P.erase H₁.val := Finset.mem_erase.mpr ⟨hHne.symm, H₂.property⟩
      rw [Finset.card_erase_of_mem hH₂', Finset.card_erase_of_mem H₁.property]
      have h2le : 2 ≤ P.card :=
        Finset.one_lt_card.mpr ⟨H₁.val, H₁.property, H₂.val, H₂.property, hHne⟩
      omega
    have hle := pathPartitionNum_le_of_isPathPartition hP'_part
    rw [pathPartitionNum_def, ← hcard] at hle
    omega
  exact hS_card ▸ hS_indep.card_le_indepNum

theorem pathCoverNum_le_indepNum [Finite V] (G : SimpleGraph V) :
    pathCoverNum G ≤ G.indepNum :=
  (pathCoverNum_le_pathPartitionNum G).trans (pathPartitionNum_le_indepNum G)

/-- A finite nonempty graph has `pathPartitionNum = 1` iff it contains a spanning simple path. -/
theorem pathPartitionNum_eq_one_iff_exists_spanning_isPath [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    pathPartitionNum G = 1 ↔ ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ ∀ w : V, w ∈ p.support := by
  classical
  constructor
  · intro h1
    obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isPathPartition G)
    rw [← pathPartitionNum_def, h1] at hcard
    obtain ⟨H, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨u, v, p, hp, rfl⟩ := isPathSubgraph_iff_exists_isPath.mp
      (hP.1.2 H (Finset.mem_singleton_self H))
    refine ⟨u, v, p, hp, fun w ↦ ?_⟩
    obtain ⟨K, hK, hwK⟩ := hP.1.1 w
    rw [Finset.mem_singleton] at hK
    subst hK
    exact (Walk.mem_verts_toSubgraph p).mp hwK
  · rintro ⟨u, v, p, hp, hsupp⟩
    have hP : IsPathSubgraphPartition G {p.toSubgraph} := by
      refine ⟨⟨fun w ↦ ⟨p.toSubgraph, Finset.mem_singleton_self _,
        (Walk.mem_verts_toSubgraph p).mpr (hsupp w)⟩, fun K hK ↦ ?_⟩, ?_⟩
      · rw [Finset.mem_singleton] at hK; subst hK
        exact IsPathSubgraph.of_isPath hp
      · simp
    exact le_antisymm (by simpa using pathPartitionNum_le_of_isPathPartition hP)
      (one_le_pathPartitionNum G)

/-- A finite nonempty graph has `pathPartitionNum = 1` iff it contains a Hamiltonian path. -/
theorem pathPartitionNum_eq_one_iff_exists_isHamiltonian [Finite V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    pathPartitionNum G = 1 ↔ ∃ u v : V, ∃ p : G.Walk u v, p.IsHamiltonian := by
  rw [pathPartitionNum_eq_one_iff_exists_spanning_isPath]
  simp only [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]

/-- A finite nonempty graph has `pathCoverNum = 1` iff `pathPartitionNum = 1`. -/
theorem pathCoverNum_eq_one_iff_pathPartitionNum_eq_one [Finite V] [Nonempty V]
    (G : SimpleGraph V) : pathCoverNum G = 1 ↔ pathPartitionNum G = 1 := by
  classical
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ le_antisymm (h1 ▸ pathCoverNum_le_pathPartitionNum G)
    (one_le_pathCoverNum G)⟩
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isPathCover G)
  rw [← pathCoverNum_def, h1] at hcard
  obtain ⟨H, rfl⟩ := Finset.card_eq_one.mp hcard
  have hpart : IsPathSubgraphPartition G {H} := ⟨hP, by simp⟩
  exact le_antisymm (by simpa using pathPartitionNum_le_of_isPathPartition hpart)
    (one_le_pathPartitionNum G)

end GallaiMilgram

/-! ### 4. Degree-One and Acyclic Lower Bounds -/

section CoverLowerBounds

variable {V : Type*}

private lemma card_deg_le_one_le_two_of_isPathSubgraph [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : G.Subgraph} (hH : IsPathSubgraph G H)
    (L : Finset V) (hL : ∀ v ∈ L, G.degree v ≤ 1)
    [DecidablePred fun v : V ↦ v ∈ H.verts] :
    (L.filter (· ∈ H.verts)).card ≤ 2 := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := hH
  let LH := L.filter (· ∈ H.verts)
  let f : LH → Fin (n + 1) :=
    fun v ↦ e ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : H.verts ↦ z.val) (e.injective hab))
  have hf_end : ∀ v, f v = 0 ∨ f v = Fin.last n := by
    intro v
    have hvL : v.val ∈ L := (Finset.mem_filter.mp v.property).1
    have hvH : v.val ∈ H.verts := (Finset.mem_filter.mp v.property).2
    have hdegG : G.degree v.val ≤ 1 := hL v.val hvL
    have hdegH : H.coe.degree ⟨v.val, hvH⟩ ≤ 1 := by
      have hinj : Function.Injective
          (fun w : H.coe.neighborFinset ⟨v.val, hvH⟩ ↦ (⟨w.val.val, by
            have hw := (H.coe.mem_neighborFinset _ _).mp w.property
            exact (G.mem_neighborFinset _ _).mpr (H.adj_sub hw)⟩ : G.neighborFinset v.val)) := by
        rintro ⟨⟨a₁, ha₁⟩, h₁⟩ ⟨⟨a₂, ha₂⟩, h₂⟩ h
        have ha : a₁ = a₂ := congrArg (fun z : G.neighborFinset v.val ↦ z.val) h
        subst ha
        rfl
      calc H.coe.degree ⟨v.val, hvH⟩ = (H.coe.neighborFinset ⟨v.val, hvH⟩).card :=
            (H.coe.card_neighborFinset_eq_degree _).symm
        _ ≤ (G.neighborFinset v.val).card := by
            simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
        _ = G.degree v.val := G.card_neighborFinset_eq_degree v.val
        _ ≤ 1 := hdegG
    have hdegP : (pathGraph (n + 1)).degree (f v) ≤ 1 := by
      dsimp [f]
      convert hdegH using 1
      exact e.degree_eq ⟨v.val, hvH⟩
    by_contra hnot
    push Not at hnot
    have hpos : 0 < (f v).val := Nat.pos_of_ne_zero fun h0 ↦ hnot.1 (Fin.ext h0)
    have hlt : (f v).val < n := lt_of_le_of_ne (Nat.le_of_lt_succ (f v).isLt)
      fun hlast ↦ hnot.2 (Fin.ext hlast)
    let p₁ : Fin (n + 1) := ⟨(f v).val - 1, by omega⟩
    let p₂ : Fin (n + 1) := ⟨(f v).val + 1, by omega⟩
    have hp₁ : p₁ ∈ (pathGraph (n + 1)).neighborFinset (f v) := by
      rw [mem_neighborFinset, pathGraph_adj]; right; dsimp [p₁]; omega
    have hp₂ : p₂ ∈ (pathGraph (n + 1)).neighborFinset (f v) := by
      rw [mem_neighborFinset, pathGraph_adj]; left; rfl
    have hpne : p₁ ≠ p₂ := fun h ↦ by
      have hv1 := congrArg Fin.val h
      dsimp [p₁, p₂] at hv1
      omega
    have h2 : 2 ≤ (pathGraph (n + 1)).degree (f v) := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.one_lt_card.mpr ⟨p₁, hp₁, p₂, hp₂, hpne⟩
    omega
  let g : LH → Fin 2 := fun v ↦ if f v = 0 then 0 else 1
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : f a = 0 <;> by_cases hb : f b = 0
    · exact hf_inj (ha.trans hb.symm)
    · simp [g, ha, hb] at hab
    · simp [g, ha, hb] at hab
    · have ha' := (hf_end a).resolve_left ha
      have hb' := (hf_end b).resolve_left hb
      exact hf_inj (ha'.trans hb'.symm)
  calc LH.card = Fintype.card LH := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin 2) := Fintype.card_le_of_injective g hg_inj
    _ = 2 := Fintype.card_fin 2

/-- Every vertex of degree at most `1` contributes at most `2` per path in any path cover, so
`#{v | G.degree v ≤ 1} ≤ 2 * pathCoverNum G`. -/
theorem card_deg_le_one_le_two_mul_pathCoverNum [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : V ↦ G.degree v ≤ 1).card ≤ 2 * pathCoverNum G := by
  classical
  have : ∀ H : G.Subgraph, DecidablePred (· ∈ H.verts) := fun _ ↦ Classical.decPred _
  let L := Finset.univ.filter fun v : V ↦ G.degree v ≤ 1
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isPathCover G)
  have hcov : L ⊆ P.biUnion fun H ↦ L.filter (· ∈ H.verts) := by
    intro v hv
    obtain ⟨H, hHP, hvH⟩ := hP.1 v
    exact Finset.mem_biUnion.mpr ⟨H, hHP, Finset.mem_filter.mpr ⟨hv, hvH⟩⟩
  calc L.card ≤ (P.biUnion fun H ↦ L.filter (· ∈ H.verts)).card := Finset.card_le_card hcov
    _ ≤ ∑ H ∈ P, (L.filter (· ∈ H.verts)).card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ P, 2 := Finset.sum_le_sum fun H hHP ↦
        card_deg_le_one_le_two_of_isPathSubgraph (hP.2 H hHP) L fun v hv ↦
          (Finset.mem_filter.mp hv).2
    _ = 2 * P.card := by simp [Finset.sum_const, mul_comm]
    _ = 2 * pathCoverNum G := by rw [pathCoverNum_def, hcard]

/-- Any independent set of vertices of degree at most `1` has cardinality at most
`cycleCoverNum G`. -/
theorem card_indep_deg_le_one_le_cycleCoverNum [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hdeg : ∀ v ∈ S, (G.neighborSet v).ncard ≤ 1) :
    S.card ≤ cycleCoverNum G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isCycleCover G)
  have hcov : ∀ v ∈ S, ∃ H ∈ P, v ∈ H.verts := fun v _ ↦ hP.1 v
  choose f hfP hfv using fun v : S ↦ hcov v.val v.property
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    have hune : u.val ≠ v.val := fun h ↦ hne (Subtype.ext h)
    obtain ⟨n, ⟨e⟩⟩ := hP.2 (f u) (hfP u)
    have huH : u.val ∈ (f u).verts := hfv u
    have hvH : v.val ∈ (f u).verts := huv ▸ hfv v
    rcases n with _ | _ | k
    · exact hune (congrArg (fun z : (f u).verts ↦ z.val) (e.injective
        ((Fin.eq_zero (e ⟨u.val, huH⟩)).trans (Fin.eq_zero (e ⟨v.val, hvH⟩)).symm)))
    · have hadj_cyc : (cycleGraph 2).Adj (e ⟨u.val, huH⟩) (e ⟨v.val, hvH⟩) := by
        rw [cycleGraph_two_eq_top, top_adj]
        exact fun heq ↦ hune (congrArg (fun z : (f u).verts ↦ z.val) (e.injective heq))
      have hadjH : (f u).coe.Adj ⟨u.val, huH⟩ ⟨v.val, hvH⟩ := e.map_adj_iff.mp hadj_cyc
      exact hS u.property v.property hune ((f u).adj_sub hadjH)
    · have hdeg2 : (cycleGraph (k + 3)).degree (e ⟨u.val, huH⟩) = 2 :=
        cycleGraph_degree_three_le
      have hdegH : (f u).coe.degree ⟨u.val, huH⟩ = 2 := by
        convert (e.degree_eq ⟨u.val, huH⟩).symm.trans hdeg2
      have hsub : ((f u).coe.neighborFinset ⟨u.val, huH⟩).image (fun w ↦ w.val) ⊆
          G.neighborFinset u.val := by
        intro w hw
        obtain ⟨⟨x, hx⟩, hxw, rfl⟩ := Finset.mem_image.mp hw
        exact (G.mem_neighborFinset _ _).mpr ((f u).adj_sub (((f u).coe.mem_neighborFinset _ _).mp
          hxw))
      have h2le : 2 ≤ (G.neighborFinset u.val).card := by
        calc 2 = ((f u).coe.neighborFinset ⟨u.val, huH⟩).card := by
              rw [(f u).coe.card_neighborFinset_eq_degree, hdegH]
          _ = (((f u).coe.neighborFinset ⟨u.val, huH⟩).image fun w ↦ w.val).card :=
              (Finset.card_image_of_injective _ fun a b h ↦ Subtype.ext h).symm
          _ ≤ (G.neighborFinset u.val).card := Finset.card_le_card hsub
      have h1 := hdeg u.val u.property
      rw [← coe_neighborFinset, Set.ncard_coe_finset] at h1
      omega
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ P.card := by
        simpa only [Fintype.card_coe] using
          Fintype.card_le_of_injective (fun u : S ↦ (⟨f u, hfP u⟩ : P))
            fun a b h ↦ hf_inj (congrArg Subtype.val h)
    _ = cycleCoverNum G := by rw [cycleCoverNum_def, hcard]

/-- In an acyclic finite graph, every degenerate cycle subgraph has at most `2` vertices, so
`Nat.card V ≤ 2 * cycleCoverNum G`. -/
theorem card_le_two_mul_cycleCoverNum_of_isAcyclic [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : Nat.card V ≤ 2 * cycleCoverNum G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : ∀ H : G.Subgraph, DecidablePred (· ∈ H.verts) := fun _ ↦ Classical.decPred _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq (exists_isCycleCover G)
  have hle2 : ∀ H ∈ P, (Finset.univ.filter (· ∈ H.verts)).card ≤ 2 := by
    intro H hHP
    rcases isDegenerateCycleSubgraph_iff_singleton_or_adj_or_isCycle.mp (hP.2 H hHP) with
      ⟨v, rfl⟩ | ⟨u, v, h, rfl⟩ | ⟨u, c, hc, rfl⟩
    · calc (Finset.univ.filter (· ∈ (G.singletonSubgraph v).verts)).card
          ≤ ({v} : Finset V).card := Finset.card_le_card fun x hx ↦ by
            simpa [singletonSubgraph_verts] using hx
        _ = 1 := Finset.card_singleton v
        _ ≤ 2 := by decide
    · calc (Finset.univ.filter (· ∈ (G.subgraphOfAdj h).verts)).card
          ≤ ({u, v} : Finset V).card := Finset.card_le_card fun x hx ↦ by
            simpa [subgraphOfAdj_verts] using hx
        _ ≤ 2 := Finset.card_le_two
    · exact absurd hc (isAcyclic_iff_forall_not_isCycle.mp hG c)
  have hcov : Finset.univ ⊆ P.biUnion fun H ↦ Finset.univ.filter (· ∈ H.verts) := by
    intro v _
    obtain ⟨H, hHP, hvH⟩ := hP.1 v
    exact Finset.mem_biUnion.mpr ⟨H, hHP, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvH⟩⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ (P.biUnion fun H ↦ Finset.univ.filter (· ∈ H.verts)).card := Finset.card_le_card hcov
    _ ≤ ∑ H ∈ P, (Finset.univ.filter (· ∈ H.verts)).card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ P, 2 := Finset.sum_le_sum hle2
    _ = 2 * P.card := by simp [Finset.sum_const, mul_comm]
    _ = 2 * cycleCoverNum G := by rw [cycleCoverNum_def, hcard]

end CoverLowerBounds

/-! ### 5. Ramsey Bound for Cycle Partition Numbers -/

section CycleRamseyBound

variable {V : Type*}

private lemma exists_spanning_path_of_isDegenerateCycleSubgraph {G : SimpleGraph V}
    {H : G.Subgraph} (hH : IsDegenerateCycleSubgraph G H) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.toSubgraph.verts = H.verts := by
  rcases isDegenerateCycleSubgraph_iff_singleton_or_adj_or_isCycle.mp hH with
    ⟨v, rfl⟩ | ⟨u, v, hadj, rfl⟩ | ⟨u, c, hc, rfl⟩
  · exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  · refine ⟨u, v, hadj.toWalk, hadj.isPath_toWalk, ?_⟩
    ext x
    simp [subgraphOfAdj_verts]
  · refine ⟨u, c.snd, c.tail.reverse, hc.isPath_tail.reverse, ?_⟩
    ext w
    rw [Walk.verts_toSubgraph, Walk.support_reverse]
    simp only [Set.mem_ofPred_eq, List.mem_reverse, Walk.mem_verts_toSubgraph]
    constructor
    · intro hw
      rw [← c.cons_tail_eq hc.not_nil, Walk.support_cons]
      exact List.mem_cons_of_mem _ hw
    · intro hw
      rw [← c.cons_tail_eq hc.not_nil, Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact c.tail.end_mem_support
      · exact hw

/-- Every finite simple graph satisfies
`cyclePartitionNum G ≤ cliqueRamsey (G.indepNum + 1) (G.indepNum + 1) - 1`. -/
theorem cyclePartitionNum_le_cliqueRamsey [Finite V] (G : SimpleGraph V) :
    cyclePartitionNum G ≤ cliqueRamsey (G.indepNum + 1) (G.indepNum + 1) - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  by_contra! hlt
  have hle : cliqueRamsey (G.indepNum + 1) (G.indepNum + 1) ≤ cyclePartitionNum G := by omega
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq (exists_isCyclePartition G)
  let m := cyclePartitionNum G
  let e : Fin m ≃ P := (Fintype.equivFinOfCardEq (by simp [m, cyclePartitionNum_def, hcard])).symm
  have hex : ∀ i : Fin m, ∃ (x y : V) (p : G.Walk x y),
      p.IsPath ∧ p.toSubgraph.verts = (e i).val.verts :=
    fun i ↦ exists_spanning_path_of_isDegenerateCycleSubgraph (hP.1.2 (e i).val (e i).property)
  choose x y p hp hverts using hex
  have hx_mem : ∀ i : Fin m, x i ∈ (e i).val.verts := fun i ↦ by
    rw [← hverts i, Walk.mem_verts_toSubgraph]; exact (p i).start_mem_support
  have hy_mem : ∀ i : Fin m, y i ∈ (e i).val.verts := fun i ↦ by
    rw [← hverts i, Walk.mem_verts_toSubgraph]; exact (p i).end_mem_support
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have hneQ : (e i).val ≠ (e j).val := fun h ↦ hne (e.injective (Subtype.ext h))
    exact Set.disjoint_left.mp (hP.2 (e i).property (e j).property hneQ) (hx_mem i) (hij ▸ hx_mem j)
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hneQ : (e i).val ≠ (e j).val := fun h ↦ hne (e.injective (Subtype.ext h))
    exact Set.disjoint_left.mp (hP.2 (e i).property (e j).property hneQ) (hy_mem i) (hij ▸ hy_mem j)
  have hnot_both_adj : ∀ i j : Fin m, i ≠ j →
      G.Adj (x i) (x j) → ¬ G.Adj (y i) (y j) := by
    intro i j hij hadjX hadjY
    have hneQ : (e i).val ≠ (e j).val := fun h ↦ hij (e.injective (Subtype.ext h))
    have hdisj_verts : Disjoint (e i).val.verts (e j).val.verts :=
        hP.2 (e i).property (e j).property hneQ
    have hdisj_supp : (p i).support.Disjoint (p j).support := by
      intro w hwi hwj
      have h1 : w ∈ (e i).val.verts := hverts i ▸ (Walk.mem_verts_toSubgraph (p i)).mpr hwi
      have h2 : w ∈ (e j).val.verts := hverts j ▸ (Walk.mem_verts_toSubgraph (p j)).mpr hwj
      exact Set.disjoint_left.mp hdisj_verts h1 h2
    have hex_merged : ∃ Q : G.Subgraph,
        IsDegenerateCycleSubgraph G Q ∧ Q.verts = (e i).val.verts ∪ (e j).val.verts := by
      by_cases hnil : (p i).Nil ∧ (p j).Nil
      · refine ⟨G.subgraphOfAdj hadjX, isDegenerateCycleSubgraph_subgraphOfAdj hadjX, ?_⟩
        ext w
        rw [subgraphOfAdj_verts, Set.mem_union, ← hverts i, ← hverts j,
          Walk.mem_verts_toSubgraph, Walk.mem_verts_toSubgraph,
          Walk.nil_iff_support_eq.mp hnil.1, Walk.nil_iff_support_eq.mp hnil.2]
        simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      · have hsym2 : s(x i, x j) ≠ s(y j, y i) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Set.disjoint_left.mp hdisj_verts (hx_mem i) (h1 ▸ hy_mem j)
          · exact hnil ⟨(hp i).nil_iff_eq.mpr h1, (hp j).nil_iff_eq.mpr h2⟩
        let c := Walk.cons hadjX ((p j).append (Walk.cons hadjY.symm (p i).reverse))
        have hc : c.IsCycle :=
          Walk.IsPath.isCycle_cons_append_cons_reverse
            (hp i) (hp j) hdisj_supp hadjX hadjY.symm hsym2
        refine ⟨c.toSubgraph, IsDegenerateCycleSubgraph.of_isCycle hc, ?_⟩
        ext w
        simp only [c, Walk.verts_toSubgraph, Set.mem_ofPred_eq, Walk.support_cons,
          Walk.mem_support_append_iff, List.mem_cons, Walk.support_reverse, List.mem_reverse,
          Set.mem_union, ← hverts i, ← hverts j]
        exact ⟨by rintro (rfl | h | rfl | h); exacts [Or.inl (p i).start_mem_support, Or.inr h,
            Or.inr (p j).end_mem_support, Or.inl h],
          by rintro (h | h); exacts [Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inl h)]⟩
    obtain ⟨Q, hQ_cyc, hQ_verts⟩ := hex_merged
    let P' : Finset G.Subgraph := insert Q ((P.erase (e i).val).erase (e j).val)
    have hQ_notMem : Q ∉ (P.erase (e i).val).erase (e j).val := by
      intro hmem
      have hmemP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
      have hne1 : Q ≠ (e i).val := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)
      exact Set.disjoint_left.mp (hP.2 hmemP (e i).property hne1)
        (hQ_verts ▸ Or.inl (hx_mem i)) (hx_mem i)
    have hP'_part : IsCyclePartition G P' := by
      refine ⟨⟨fun w ↦ ?_, fun K hK ↦ ?_⟩, fun K₁ hK₁ K₂ hK₂ hKne ↦ ?_⟩
      · obtain ⟨H, hHP, hwH⟩ := hP.1.1 w
        by_cases h1 : H = (e i).val
        · exact ⟨Q, Finset.mem_insert_self _ _, hQ_verts ▸ Or.inl (h1 ▸ hwH)⟩
        · by_cases h2 : H = (e j).val
          · exact ⟨Q, Finset.mem_insert_self _ _, hQ_verts ▸ Or.inr (h2 ▸ hwH)⟩
          · exact ⟨H, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2,
              Finset.mem_erase.mpr ⟨h1, hHP⟩⟩), hwH⟩
      · rcases Finset.mem_insert.mp hK with rfl | hK'
        · exact hQ_cyc
        · exact hP.1.2 K (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK'))
      · rcases Finset.mem_insert.mp hK₁ with rfl | hK₁' <;>
          rcases Finset.mem_insert.mp hK₂ with rfl | hK₂'
        · exact absurd rfl hKne
        · have hK₂P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₂')
          have hne1 : K₂ ≠ (e i).val := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK₂')
          have hne2 : K₂ ≠ (e j).val := Finset.ne_of_mem_erase hK₂'
          change Disjoint K₁.verts K₂.verts
          rw [hQ_verts]
          exact Disjoint.union_left (hP.2 (e i).property hK₂P hne1.symm)
            (hP.2 (e j).property hK₂P hne2.symm)
        · have hK₁P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₁')
          have hne1 : K₁ ≠ (e i).val := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hK₁')
          have hne2 : K₁ ≠ (e j).val := Finset.ne_of_mem_erase hK₁'
          change Disjoint K₁.verts K₂.verts
          rw [hQ_verts]
          exact Disjoint.union_right (hP.2 hK₁P (e i).property hne1) (hP.2 hK₁P (e j).property hne2)
        · exact hP.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₁'))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hK₂')) hKne
    have hP'_card : P'.card + 1 = P.card := by
      rw [Finset.card_insert_of_notMem hQ_notMem]
      have hj_in : (e j).val ∈ P.erase (e i).val := Finset.mem_erase.mpr ⟨hneQ.symm, (e j).property⟩
      rw [Finset.card_erase_of_mem hj_in, Finset.card_erase_of_mem (e i).property]
      have h2le : 2 ≤ P.card :=
          Finset.one_lt_card.mpr ⟨(e i).val, (e i).property, (e j).val, (e j).property, hneQ⟩
      omega
    have hle' := cyclePartitionNum_le_of_isCyclePartition hP'_part
    rw [cyclePartitionNum_def, ← hcard] at hle'
    omega
  let C : TopEdgeLabeling (Fin m) (Fin 2) := EdgeLabeling.mk
    (fun i j _ ↦ if G.Adj (x i) (x j) then 1 else 0)
    (fun i j _ ↦ by simp only [adj_comm])
  have hram := isEdgeRamsey₂_iff.mp (cliqueRamsey_le_iff.mp hle) C
  rcases hram with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · let S : Finset V := Finset.univ.image (fun t : Fin (G.indepNum + 1) ↦ x (f t))
    have hS_card : S.card = G.indepNum + 1 := by
      have hinj : Function.Injective (fun t : Fin (G.indepNum + 1) ↦ x (f t)) :=
        fun a b h ↦ f.injective (hx_inj h)
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hS_indep : G.IsIndepSet (S : Set V) := by
      intro u hu v hv huv
      obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have ht : t₁ ≠ t₂ := fun h ↦ huv (congrArg (fun t ↦ x (f t)) h)
      have hcol := f.toHom.map_adj (by simpa [top_adj] using ht)
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f t₁) (f t₂)).mp hcol
      simp only [C, EdgeLabeling.get_mk] at hget
      split_ifs at hget with hadj
      · exact absurd hget (by decide)
      · exact hadj
    have hbound := hS_indep.card_le_indepNum
    omega
  · let S : Finset V := Finset.univ.image (fun t : Fin (G.indepNum + 1) ↦ y (f t))
    have hS_card : S.card = G.indepNum + 1 := by
      have hinj : Function.Injective (fun t : Fin (G.indepNum + 1) ↦ y (f t)) :=
        fun a b h ↦ f.injective (hy_inj h)
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    have hS_indep : G.IsIndepSet (S : Set V) := by
      intro u hu v hv huv
      obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have ht : t₁ ≠ t₂ := fun h ↦ huv (congrArg (fun t ↦ y (f t)) h)
      have hcol := f.toHom.map_adj (by simpa [top_adj] using ht)
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f t₁) (f t₂)).mp hcol
      simp only [C, EdgeLabeling.get_mk] at hget
      split_ifs at hget with hadjX
      · exact hnot_both_adj (f t₁) (f t₂) (f.injective.ne ht) hadjX
      · exact absurd hget (by decide)
    have hbound := hS_indep.card_le_indepNum
    omega

theorem cycleCoverNum_le_cliqueRamsey [Finite V] (G : SimpleGraph V) :
    cycleCoverNum G ≤ cliqueRamsey (G.indepNum + 1) (G.indepNum + 1) - 1 :=
  (cycleCoverNum_le_cyclePartitionNum G).trans (cyclePartitionNum_le_cliqueRamsey G)

end CycleRamseyBound

/-! ### 6. Canonical Evaluations on Paths and Stars -/

section CanonicalEvaluations

/-- For `1 ≤ m`, `pathGraph m` has `pathPartitionNum = 1`. -/
theorem pathPartitionNum_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    pathPartitionNum (pathGraph m) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine le_antisymm ?_ (one_le_pathPartitionNum _)
  have hP : IsPathSubgraphPartition (pathGraph m) {⊤} := by
    refine ⟨⟨fun v ↦ ⟨⊤, Finset.mem_singleton_self _, trivial⟩, fun H hH ↦ ?_⟩, by simp⟩
    rw [Finset.mem_singleton] at hH; subst hH
    exact ⟨m - 1, ⟨Nat.sub_add_cancel hm ▸ Subgraph.topIso⟩⟩
  simpa using pathPartitionNum_le_of_isPathPartition hP

/-- For `1 ≤ m`, `pathGraph m` has `pathCoverNum = 1`. -/
theorem pathCoverNum_pathGraph {m : ℕ} (hm : 1 ≤ m) :
    pathCoverNum (pathGraph m) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (pathCoverNum_eq_one_iff_pathPartitionNum_eq_one _).mpr (pathPartitionNum_pathGraph hm)

private lemma isAcyclic_pathGraph_local (m : ℕ) : (pathGraph m).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (fun v : Fin m ↦ v.val) fun v u w hvu hvw hu hw ↦ ?_
  rw [pathGraph_adj] at hvu hvw
  ext; omega

/-- Every path graph `pathGraph m` satisfies `cyclePartitionNum = (m + 1) / 2`. -/
theorem cyclePartitionNum_pathGraph (m : ℕ) :
    cyclePartitionNum (pathGraph m) = (m + 1) / 2 := by
  classical
  have hlow : (m + 1) / 2 ≤ cycleCoverNum (pathGraph m) := by
    have h2 := card_le_two_mul_cycleCoverNum_of_isAcyclic (isAcyclic_pathGraph_local m)
    rw [Nat.card_fin] at h2
    omega
  refine le_antisymm ?_ (hlow.trans (cycleCoverNum_le_cyclePartitionNum _))
  let pairSub (j : ℕ) : (pathGraph m).Subgraph :=
    if hj : 2 * j + 1 < m then
      (pathGraph m).subgraphOfAdj (by rw [pathGraph_adj]; left; rfl :
        (pathGraph m).Adj ⟨2 * j, by omega⟩ ⟨2 * j + 1, hj⟩)
    else ⊥
  let pairs : Finset (pathGraph m).Subgraph := (Finset.range (m / 2)).image pairSub
  let P : Finset (pathGraph m).Subgraph :=
    if h : Odd m then
      insert ((pathGraph m).singletonSubgraph ⟨m - 1, Nat.sub_lt h.pos zero_lt_one⟩) pairs
    else pairs
  have hpairs_verts : ∀ j (hj : j < m / 2),
      (pairSub j).verts = {⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩} := by
    intro j hj
    dsimp [pairSub]
    split_ifs with hj'
    · rfl
    · omega
  have hP : IsCyclePartition (pathGraph m) P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · by_cases hlt : v.val / 2 < m / 2
      · refine ⟨pairSub (v.val / 2), ?_, ?_⟩
        · have hmem : pairSub (v.val / 2) ∈ pairs :=
            Finset.mem_image_of_mem pairSub (Finset.mem_range.mpr hlt)
          dsimp only [P]
          split_ifs
          · exact Finset.mem_insert_of_mem hmem
          · exact hmem
        · rw [hpairs_verts (v.val / 2) hlt, Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases heven : v.val % 2 = 0
          · left; exact Fin.ext (by dsimp; omega)
          · right; exact Fin.ext (by dsimp; omega)
      · have hodd : Odd m := by rw [Nat.odd_iff]; have := v.isLt; omega
        have hveq : v = ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ :=
          Fin.ext (by have := v.isLt; dsimp; omega)
        refine ⟨(pathGraph m).singletonSubgraph ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩, ?_, ?_⟩
        · dsimp only [P]; split_ifs; exact Finset.mem_insert_self _ _
        · simp [hveq, singletonSubgraph_verts]
    · have hpairs_cyc : ∀ j < m / 2, IsDegenerateCycleSubgraph (pathGraph m) (pairSub j) :=
        fun j hj ↦ by
          dsimp [pairSub]
          split_ifs with hj'
          · exact isDegenerateCycleSubgraph_subgraphOfAdj _
          · omega
      dsimp only [P] at hH
      split_ifs at hH with hodd
      · rcases Finset.mem_insert.mp hH with rfl | hH'
        · exact isDegenerateCycleSubgraph_singletonSubgraph _
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hH'
          exact hpairs_cyc j (Finset.mem_range.mp hj)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hH
        exact hpairs_cyc j (Finset.mem_range.mp hj)
    · have hpair_disj : ∀ a < m / 2, ∀ b < m / 2, pairSub a ≠ pairSub b →
          Disjoint (pairSub a).verts (pairSub b).verts := by
        intro a ha b hb hab
        have hab_ne : a ≠ b := fun h ↦ hab (h ▸ rfl)
        refine Set.disjoint_left.mpr fun w hwa hwb ↦ ?_
        rw [hpairs_verts a ha, Set.mem_insert_iff, Set.mem_singleton_iff] at hwa
        rw [hpairs_verts b hb, Set.mem_insert_iff, Set.mem_singleton_iff] at hwb
        rcases hwa with rfl | rfl <;> rcases hwb with hwb | hwb <;>
          simp only [Fin.ext_iff] at hwb <;> omega
      rw [Finset.mem_coe] at hH₁ hH₂
      dsimp only [P] at hH₁ hH₂
      split_ifs at hH₁ hH₂ with hodd
      · have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
        rcases Finset.mem_insert.mp hH₁ with rfl | hH₁' <;>
          rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
        · exact absurd rfl hne
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂'
          refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
          rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₁
          rw [hpairs_verts b (Finset.mem_range.mp hb), Set.mem_insert_iff,
            Set.mem_singleton_iff] at hw₂
          have hb' := Finset.mem_range.mp hb
          subst hw₁
          rcases hw₂ with hw₂ | hw₂ <;> simp only [Fin.ext_iff] at hw₂ <;> omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hH₁'
          refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
          rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₂
          rw [hpairs_verts a (Finset.mem_range.mp ha), Set.mem_insert_iff,
            Set.mem_singleton_iff] at hw₁
          have ha' := Finset.mem_range.mp ha
          subst hw₂
          rcases hw₁ with hw₁ | hw₁ <;> simp only [Fin.ext_iff] at hw₁ <;> omega
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hH₁'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂'
          exact hpair_disj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hH₁
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hH₂
        exact hpair_disj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hne
  have hP_card : P.card ≤ (m + 1) / 2 := by
    have hpairs_card : pairs.card ≤ m / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_range (m / 2))
    by_cases hodd : Odd m
    · have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      have hle : P.card ≤ pairs.card + 1 := by
        simp only [P, hodd, ↓reduceDIte]
        exact Finset.card_insert_le _ _
      omega
    · have hm0 : m % 2 = 0 := Nat.not_odd_iff_even.mp hodd |> Nat.even_iff.mp
      simp only [P, hodd, ↓reduceDIte]
      omega
  exact (cyclePartitionNum_le_of_isCyclePartition hP).trans hP_card

theorem cycleCoverNum_pathGraph (m : ℕ) :
    cycleCoverNum (pathGraph m) = (m + 1) / 2 := by
  have h2 := card_le_two_mul_cycleCoverNum_of_isAcyclic (isAcyclic_pathGraph_local m)
  rw [Nat.card_fin] at h2
  have hup := (cycleCoverNum_le_cyclePartitionNum (pathGraph m)).trans_eq
    (cyclePartitionNum_pathGraph m)
  omega

/-- For `1 ≤ m`, the star `K_{1, m}` has `pathCoverNum = (m + 1) / 2`. -/
theorem pathCoverNum_star {m : ℕ} (hm : 1 ≤ m) :
    pathCoverNum (completeBipartiteGraph Unit (Fin m)) = (m + 1) / 2 := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  have hlow : (m + 1) / 2 ≤ pathCoverNum K := by
    rcases eq_or_lt_of_le hm with rfl | _hm2
    · exact one_le_pathCoverNum K
    · have hdeg := card_deg_le_one_le_two_mul_pathCoverNum K
      have hsub : (Finset.univ.image Sum.inr : Finset (Unit ⊕ Fin m)) ⊆
          Finset.univ.filter fun v : Unit ⊕ Fin m ↦ K.degree v ≤ 1 := by
        intro v hv
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← card_neighborFinset_eq_degree]
        have hnf : K.neighborFinset (Sum.inr i) = {Sum.inl ()} := by
          ext w; rcases w with ⟨⟩ | j <;> simp [K]
        rw [hnf, Finset.card_singleton]
      have hcard : m ≤ (Finset.univ.filter fun v : Unit ⊕ Fin m ↦ K.degree v ≤ 1).card := by
        have hinj : Function.Injective (Sum.inr : Fin m → Unit ⊕ Fin m) := Sum.inr_injective
        calc m = (Finset.univ.image (Sum.inr : Fin m → Unit ⊕ Fin m)).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          _ ≤ (Finset.univ.filter fun v : Unit ⊕ Fin m ↦ K.degree v ≤ 1).card :=
              Finset.card_le_card hsub
      omega
  refine le_antisymm ?_ hlow
  let pairWalk (a b : Fin m) (_ : a ≠ b) : K.Walk (Sum.inr a) (Sum.inr b) :=
    Walk.cons (v := Sum.inl ()) (by simp [K])
      (Walk.cons (v := Sum.inr b) (by simp [K]) Walk.nil)
  have hpair_isPath : ∀ a b : Fin m, ∀ hab : a ≠ b, (pairWalk a b hab).IsPath := by
    intro a b hab
    refine Walk.IsPath.mk' ?_
    simp [pairWalk, hab]
  let edgeWalk (a : Fin m) : K.Walk (Sum.inl ()) (Sum.inr a) :=
    Walk.cons (by simp [K]) Walk.nil
  have hedge_isPath : ∀ a : Fin m, (edgeWalk a).IsPath := fun a ↦
    Adj.isPath_toWalk (by simp [K])
  let pairSub (j : ℕ) : K.Subgraph :=
    if hj : 2 * j + 1 < m then
      (pairWalk ⟨2 * j, by omega⟩ ⟨2 * j + 1, hj⟩
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)).toSubgraph
    else ⊥
  let pairSubs : Finset K.Subgraph := (Finset.range (m / 2)).image pairSub
  let P : Finset K.Subgraph :=
    if h : Odd m then insert (edgeWalk ⟨m - 1, Nat.sub_lt h.pos zero_lt_one⟩).toSubgraph pairSubs
    else pairSubs
  have hP : IsPathCover K P := by
    refine ⟨fun v ↦ ?_, fun H hH ↦ ?_⟩
    · rcases v with ⟨⟩ | i
      · by_cases hodd : Odd m
        · refine ⟨(edgeWalk ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩).toSubgraph, ?_, ?_⟩
          · simp [P, hodd]
          · rw [Walk.mem_verts_toSubgraph]; simp [edgeWalk]
        · have hm2 : 2 ≤ m := by
            by_contra hlt
            have : m = 1 := by omega
            subst this
            exact hodd odd_one
          have h0 : 0 ∈ Finset.range (m / 2) := Finset.mem_range.mpr (by omega)
          have h01 : 2 * 0 + 1 < m := by omega
          refine ⟨pairSub 0, ?_, ?_⟩
          · simp only [P, hodd, ↓reduceDIte]
            exact Finset.mem_image_of_mem pairSub h0
          · simp [pairSub, h01, pairWalk]
      · by_cases hlt : i.val / 2 < m / 2
        · have hi' : 2 * (i.val / 2) + 1 < m := by omega
          refine ⟨pairSub (i.val / 2), ?_, ?_⟩
          · have hmem : pairSub (i.val / 2) ∈ pairSubs :=
              Finset.mem_image_of_mem pairSub (Finset.mem_range.mpr hlt)
            by_cases hodd : Odd m
            · simp only [P, hodd, ↓reduceDIte, Finset.mem_insert]; exact Or.inr hmem
            · simp only [P, hodd, ↓reduceDIte]; exact hmem
          · simp only [pairSub, hi', ↓reduceDIte, Walk.mem_verts_toSubgraph, pairWalk,
              Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
              Sum.inr.injEq, reduceCtorEq, false_or]
            by_cases hev : i.val % 2 = 0
            · left; exact Fin.ext (by dsimp; omega)
            · right; exact Fin.ext (by dsimp; omega)
        · have hodd : Odd m := by rw [Nat.odd_iff]; have := i.isLt; omega
          have hieq : i = ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩ :=
            Fin.ext (by have := i.isLt; dsimp; omega)
          refine ⟨(edgeWalk ⟨m - 1, Nat.sub_lt hodd.pos zero_lt_one⟩).toSubgraph, ?_, ?_⟩
          · simp [P, hodd]
          · rw [Walk.mem_verts_toSubgraph, hieq]; simp [edgeWalk]
    · have hpairSub_path : ∀ j < m / 2, IsPathSubgraph K (pairSub j) := fun j hj ↦ by
        dsimp [pairSub]
        split_ifs with hj'
        · exact IsPathSubgraph.of_isPath (hpair_isPath ⟨2 * j, by omega⟩ ⟨2 * j + 1, hj'⟩
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
        · omega
      by_cases hodd : Odd m
      · simp only [P, hodd, ↓reduceDIte, Finset.mem_insert] at hH
        rcases hH with rfl | hH'
        · exact IsPathSubgraph.of_isPath (hedge_isPath _)
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hH'
          exact hpairSub_path j (Finset.mem_range.mp hj)
      · simp only [P, hodd, ↓reduceDIte] at hH
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hH
        exact hpairSub_path j (Finset.mem_range.mp hj)
  have hP_card : P.card ≤ (m + 1) / 2 := by
    have hpairs_card : pairSubs.card ≤ m / 2 :=
      Finset.card_image_le.trans_eq (Finset.card_range (m / 2))
    by_cases hodd : Odd m
    · have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      have hle : P.card ≤ pairSubs.card + 1 := by
        simp only [P, hodd, ↓reduceDIte]
        exact Finset.card_insert_le _ _
      omega
    · have hm0 : m % 2 = 0 := Nat.not_odd_iff_even.mp hodd |> Nat.even_iff.mp
      simp only [P, hodd, ↓reduceDIte]
      omega
  exact (pathCoverNum_le_of_isPathCover hP).trans hP_card

/-- For `1 ≤ m`, the star `K_{1, m}` has `cyclePartitionNum = m`. -/
theorem cyclePartitionNum_star {m : ℕ} (hm : 1 ≤ m) :
    cyclePartitionNum (completeBipartiteGraph Unit (Fin m)) = m := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  let leaves : Finset (Unit ⊕ Fin m) := Finset.univ.image Sum.inr
  have hlow : m ≤ cycleCoverNum K := by
    calc m = leaves.card := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ cycleCoverNum K := by
        refine card_indep_deg_le_one_le_cycleCoverNum (G := K) ?_ ?_
        · intro u hu v hv huv
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
          simp [K]
        · intro v hv
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
          have hnf : K.neighborSet (Sum.inr a) = {Sum.inl ()} := by
            ext w; rcases w with ⟨⟩ | b <;> simp [K]
          rw [hnf, Set.ncard_singleton]
  refine le_antisymm ?_ (hlow.trans (cycleCoverNum_le_cyclePartitionNum K))
  let edge0 : K.Subgraph := K.subgraphOfAdj (by simp [K] : K.Adj (Sum.inl ()) (Sum.inr ⟨0, hm⟩))
  let singletons : Finset K.Subgraph :=
    (Finset.univ.erase (⟨0, hm⟩ : Fin m)).image fun i ↦ K.singletonSubgraph (Sum.inr i)
  let P : Finset K.Subgraph := insert edge0 singletons
  have hP : IsCyclePartition K P := by
    refine ⟨⟨fun v ↦ ?_, fun H hH ↦ ?_⟩, fun H₁ hH₁ H₂ hH₂ hne ↦ ?_⟩
    · rcases v with ⟨⟩ | i
      · exact ⟨edge0, Finset.mem_insert_self _ _, by simp [edge0, subgraphOfAdj_verts]⟩
      · by_cases hi : i = ⟨0, hm⟩
        · exact ⟨edge0, Finset.mem_insert_self _ _, by simp [edge0, hi, subgraphOfAdj_verts]⟩
        · exact ⟨K.singletonSubgraph (Sum.inr i),
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi,
              Finset.mem_univ _⟩)), by simp [singletonSubgraph_verts]⟩
    · rcases Finset.mem_insert.mp hH with rfl | hH'
      · exact isDegenerateCycleSubgraph_subgraphOfAdj _
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH'
        exact isDegenerateCycleSubgraph_singletonSubgraph _
    · rcases Finset.mem_insert.mp hH₁ with rfl | hH₁' <;>
        rcases Finset.mem_insert.mp hH₂ with rfl | hH₂'
      · exact absurd rfl hne
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH₂'
        have hi0 := Finset.ne_of_mem_erase hi
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₂
        subst hw₂
        simp [edge0, subgraphOfAdj_verts, hi0] at hw₁
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH₁'
        have hi0 := Finset.ne_of_mem_erase hi
        refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rw [singletonSubgraph_verts, Set.mem_singleton_iff] at hw₁
        subst hw₁
        simp [edge0, subgraphOfAdj_verts, hi0] at hw₂
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hH₁'
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hH₂'
        have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
        change Disjoint (K.singletonSubgraph (Sum.inr i)).verts
          (K.singletonSubgraph (Sum.inr j)).verts
        simp [singletonSubgraph_verts, hij]
  have hP_card : P.card ≤ m := by
    calc P.card ≤ singletons.card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ.erase (⟨0, hm⟩ : Fin m)).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
      _ = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
  exact (cyclePartitionNum_le_of_isCyclePartition hP).trans hP_card

/-- For `1 ≤ m`, the star `K_{1, m}` has `cycleCoverNum = m`. -/
theorem cycleCoverNum_star {m : ℕ} (hm : 1 ≤ m) :
    cycleCoverNum (completeBipartiteGraph Unit (Fin m)) = m := by
  classical
  let K := completeBipartiteGraph Unit (Fin m)
  let leaves : Finset (Unit ⊕ Fin m) := Finset.univ.image Sum.inr
  have hlow : m ≤ cycleCoverNum K := by
    calc m = leaves.card := by
          rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ cycleCoverNum K := by
        refine card_indep_deg_le_one_le_cycleCoverNum (G := K) ?_ ?_
        · intro u hu v hv huv
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
          simp [K]
        · intro v hv
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
          have hnf : K.neighborSet (Sum.inr a) = {Sum.inl ()} := by
            ext w; rcases w with ⟨⟩ | b <;> simp [K]
          rw [hnf, Set.ncard_singleton]
  have hup : cycleCoverNum K ≤ m :=
    (cycleCoverNum_le_cyclePartitionNum K).trans_eq (cyclePartitionNum_star hm)
  exact le_antisymm hup hlow

end CanonicalEvaluations

end PaperLib.SimpleGraph
