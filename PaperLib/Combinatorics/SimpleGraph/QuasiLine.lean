module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

/-!
# Quasi-Line Graphs, Strict Class Hierarchy, and Chawin–Haviv Clique-Cover Bounds

This module develops the theory of **quasi-line graphs** (`SimpleGraph.IsQuasiLine`) — graphs in
which the open neighborhood of every vertex can be partitioned into two cliques — together with
their hereditary closure, canonical inclusions (`LineGraph ⊂ QuasiLine ⊂ ClawFree`), the
Chawin–Haviv factor-`2` clique-cover bound `θ(G) ≤ 2 * α(G)`, and the asymptotic tightness of the
constant `2` on line graphs of complete graphs `L(K_n) ≃g J(n, 2)`.

## Main declarations

- **Definition & characterizations**: `SimpleGraph.IsQuasiLine`,
  `SimpleGraph.isQuasiLine_def`, `SimpleGraph.isQuasiLine_iff`,
  `SimpleGraph.isQuasiLine_iff_exists_union`, `SimpleGraph.isQuasiLine_iff_exists_subset_union`,
  `SimpleGraph.isQuasiLine_iff_isCliqueCoverable_induce_neighborSet`,
  `SimpleGraph.isQuasiLine_iff_exists_isCliquePartition_induce_neighborSet`,
  `SimpleGraph.isQuasiLine_iff_isBipartite_compl_induce_neighborSet`,
  `SimpleGraph.isQuasiLine_iff_closedNeighborSet`,
  `SimpleGraph.IsQuasiLine.exists_closedNeighborSet_eq_union`.
- **Hereditary closure & canonical families**: `SimpleGraph.IsQuasiLine.of_embedding`,
  `SimpleGraph.IsQuasiLine.induce`, `SimpleGraph.Iso.isQuasiLine_iff`,
  `SimpleGraph.isHereditaryGraphClass_isQuasiLine`, `SimpleGraph.isQuasiLine_bot`,
  `SimpleGraph.isQuasiLine_top`, `SimpleGraph.isQuasiLine_cycleGraph`,
  `SimpleGraph.isQuasiLine_pathGraph`, `SimpleGraph.IsBipartite.isQuasiLine_compl`,
  `SimpleGraph.isQuasiLine_lineGraph`, `SimpleGraph.lineGraphInduceIso`,
  `SimpleGraph.lineGraphInduceIso_apply_coe`, `SimpleGraph.lineGraphInduceIso_symm_apply_coe`.
- **Claw-freeness & strict hierarchy**: `SimpleGraph.IsQuasiLine.isClawFree`,
  `SimpleGraph.isClawFree_lineGraph`, `SimpleGraph.k5MinusEdgeGraph`,
  `SimpleGraph.k5MinusEdgeGraph_def`, `SimpleGraph.k5MinusEdgeGraph_adj`,
  `SimpleGraph.instDecidableRelK5MinusEdgeGraphAdj`, `SimpleGraph.isQuasiLine_k5MinusEdgeGraph`,
  `SimpleGraph.lineGraph_four_adj_exists_mem`,
  `SimpleGraph.isEmpty_embedding_k5MinusEdgeGraph_lineGraph`,
  `SimpleGraph.exists_isQuasiLine_not_iso_lineGraph`, `SimpleGraph.isClawFree_wheelGraph_five`,
  `SimpleGraph.not_isQuasiLine_wheelGraph_five`, `SimpleGraph.exists_isClawFree_not_isQuasiLine`,
  `SimpleGraph.not_isQuasiLine_completeBipartiteGraph_one_three`.
- **Chawin–Haviv `2`-approximation clique-cover bound**:
  `SimpleGraph.IsQuasiLine.exists_isIndepSet_isCliquePartition`,
  `SimpleGraph.IsQuasiLine.isCliqueCoverable_two_mul_indepNum`,
  `SimpleGraph.IsQuasiLine.cliqueCoverNumber_le_two_mul_indepNum`,
  `SimpleGraph.IsQuasiLine.toNat_cliqueCoverNumber_le_two_mul_indepNum`,
  `SimpleGraph.IsQuasiLine.cliqueCoverNumber_le_two_mul_of_indepNum_le`,
  `SimpleGraph.isQuasiLine_bot_nat_guard`.
- **Tightness via `L(K_n) ≃g J(n, 2)`**: `SimpleGraph.lineGraphTopIsoJohnsonGraph`,
  `SimpleGraph.lineGraphTopIsoJohnsonGraph_apply_coe`,
  `SimpleGraph.lineGraphTopIsoJohnsonGraph_symm_apply`, `SimpleGraph.indepNum_lineGraph_top`,
  `SimpleGraph.cliqueCoverNumber_lineGraph_top`,
  `SimpleGraph.toNat_cliqueCoverNumber_lineGraph_top`,
  `SimpleGraph.cliqueCoverNumber_lineGraph_top_fin_two_guard`,
  `SimpleGraph.lineGraph_top_fin_four_invariants`, `SimpleGraph.lineGraph_top_fin_six_invariants`,
  `SimpleGraph.exists_lineGraph_top_ratio_gt_nat`,
  `SimpleGraph.exists_lineGraph_top_ratio_gt_real`.

## References

* Dror Chawin, Ishay Haviv, *Improved Approximation Algorithms for Index Coding*,
  arXiv:2408.08382 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph (IsCliquePartition isCliquePartition_iff IsCliqueCoverable
  isCliqueCoverable_iff isCliqueCoverable_iff_exists_isCliquePartition cliqueCoverNumber
  cliqueCoverNumber_def cliqueCoverNumber_le_iff_isCliqueCoverable
  cliqueCoverNumber_ne_top_of_finite)

/-! ### 1. Definition and Neighborhood-Cover Characterizations -/

section Definition

variable {V : Type*} (G : SimpleGraph V)

/-- A simple graph `G` is **quasi-line** if the open neighborhood of every vertex can be
partitioned into two cliques of `G`. -/
def IsQuasiLine : Prop :=
  ∀ v : V, ∃ C₁ C₂ : Set V,
    G.IsClique C₁ ∧ G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.neighborSet v

/-- Definitional expansion of `SimpleGraph.IsQuasiLine`. -/
lemma isQuasiLine_def :
    G.IsQuasiLine = ∀ v : V, ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.neighborSet v := rfl

/-- Logical characterization of `SimpleGraph.IsQuasiLine`. -/
@[grind =]
theorem isQuasiLine_iff :
    G.IsQuasiLine ↔ ∀ v : V, ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.neighborSet v :=
  Iff.rfl

/-- A graph is quasi-line if and only if every vertex neighborhood is a union of two cliques
(without requiring disjointness). -/
theorem isQuasiLine_iff_exists_union :
    G.IsQuasiLine ↔ ∀ v : V, ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ C₁ ∪ C₂ = G.neighborSet v := by
  refine ⟨fun h v ↦ let ⟨C₁, C₂, h₁, h₂, _, hu⟩ := h v; ⟨C₁, C₂, h₁, h₂, hu⟩, fun h v ↦ ?_⟩
  obtain ⟨C₁, C₂, h₁, h₂, hu⟩ := h v
  refine ⟨C₁, C₂ \ C₁, h₁, h₂.subset Set.sdiff_subset, disjoint_sdiff_self_right, ?_⟩
  rw [Set.union_sdiff_self, hu]

/-- A graph is quasi-line if and only if every vertex neighborhood is contained in a union of two
cliques of `G`. -/
theorem isQuasiLine_iff_exists_subset_union :
    G.IsQuasiLine ↔ ∀ v : V, ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ G.neighborSet v ⊆ C₁ ∪ C₂ := by
  rw [isQuasiLine_iff_exists_union]
  refine forall_congr' fun v ↦ ⟨fun ⟨C₁, C₂, h₁, h₂, hu⟩ ↦ ⟨C₁, C₂, h₁, h₂, hu.ge⟩, ?_⟩
  rintro ⟨C₁, C₂, h₁, h₂, hsub⟩
  refine ⟨C₁ ∩ G.neighborSet v, C₂ ∩ G.neighborSet v,
    h₁.inter_left _, h₂.inter_left _, ?_⟩
  rw [← Set.union_inter_distrib_right, Set.inter_eq_right.mpr hsub]

/-- A graph is quasi-line if and only if the subgraph induced by every vertex's open neighborhood
admits a partition into `2` cliques. -/
theorem isQuasiLine_iff_exists_isCliquePartition_induce_neighborSet :
    G.IsQuasiLine ↔ ∀ v : V, ∃ P : Fin 2 → Set (G.neighborSet v),
      IsCliquePartition (G.induce (G.neighborSet v)) P := by
  constructor
  · intro h v
    obtain ⟨C₁, C₂, h₁, h₂, hdisj, hu⟩ := h v
    let S₁ : Set (G.neighborSet v) := Subtype.val ⁻¹' C₁
    let S₂ : Set (G.neighborSet v) := Subtype.val ⁻¹' C₂
    refine ⟨Fin.cases S₁ (fun _ ↦ S₂), ?_⟩
    rw [isCliquePartition_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · change G.induce (G.neighborSet v) |>.IsClique S₁
        rw [isClique_induce_iff]
        exact h₁.subset (Set.image_preimage_subset Subtype.val C₁)
      · change G.induce (G.neighborSet v) |>.IsClique S₂
        rw [isClique_induce_iff]
        exact h₂.subset (Set.image_preimage_subset Subtype.val C₂)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj.preimage Subtype.val
      · exact hdisj.symm.preimage Subtype.val
      · exact absurd rfl hij
    · ext x
      have hx : x.val ∈ C₁ ∪ C₂ := hu.symm ▸ x.property
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases hx with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
  · intro h v
    obtain ⟨P, hP⟩ := h v
    rw [isCliquePartition_iff] at hP
    refine ⟨Subtype.val '' P 0, Subtype.val '' P 1,
      isClique_induce_iff.mp (hP.1 0), isClique_induce_iff.mp (hP.1 1), ?_, ?_⟩
    · exact Set.disjoint_image_of_injective Subtype.val_injective (hP.2.1 0 1 (by decide))
    · ext w
      constructor
      · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact x.property
      · intro hw
        have hmem : (⟨w, hw⟩ : G.neighborSet v) ∈ ⋃ i : Fin 2, P i := by
          rw [hP.2.2]; exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
        fin_cases i
        · exact Or.inl ⟨⟨w, hw⟩, hi, rfl⟩
        · exact Or.inr ⟨⟨w, hw⟩, hi, rfl⟩

/-- A graph is quasi-line if and only if the subgraph induced by every vertex's open neighborhood
is `2`-clique-coverable. -/
theorem isQuasiLine_iff_isCliqueCoverable_induce_neighborSet :
    G.IsQuasiLine ↔ ∀ v : V, IsCliqueCoverable (G.induce (G.neighborSet v)) 2 := by
  rw [isQuasiLine_iff_exists_isCliquePartition_induce_neighborSet]
  exact forall_congr' fun v ↦ (isCliqueCoverable_iff_exists_isCliquePartition _ 2).symm

/-- A graph is quasi-line if and only if the complement of the subgraph induced by every vertex's
open neighborhood is bipartite. -/
theorem isQuasiLine_iff_isBipartite_compl_induce_neighborSet :
    G.IsQuasiLine ↔ ∀ v : V, (G.induce (G.neighborSet v))ᶜ.IsBipartite := by
  rw [isQuasiLine_iff_isCliqueCoverable_induce_neighborSet]
  exact forall_congr' fun v ↦ isCliqueCoverable_iff

/-- A graph is quasi-line if and only if the closed neighborhood of every vertex can be
partitioned into two cliques. -/
theorem isQuasiLine_iff_closedNeighborSet :
    G.IsQuasiLine ↔ ∀ v : V, ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.closedNeighborSet v := by
  constructor
  · intro h v
    obtain ⟨C₁, C₂, h₁, h₂, hdisj, hu⟩ := h v
    have h1sub : C₁ ⊆ G.neighborSet v := hu ▸ Set.subset_union_left
    have h2sub : C₂ ⊆ G.neighborSet v := hu ▸ Set.subset_union_right
    have hv1 : v ∉ C₁ := fun hv ↦ G.notMem_neighborSet_self (h1sub hv)
    have hv2 : v ∉ C₂ := fun hv ↦ G.notMem_neighborSet_self (h2sub hv)
    refine ⟨insert v C₁, C₂, (isClique_insert_of_notMem hv1).mpr ⟨h₁, fun _ hw ↦ h1sub hw⟩,
      h₂, Set.disjoint_insert_left.mpr ⟨hv2, hdisj⟩, ?_⟩
    rw [Set.insert_union, hu, closedNeighborSet_def]
  · intro h v
    obtain ⟨C₁, C₂, h₁, h₂, hdisj, hu⟩ := h v
    refine ⟨C₁ \ {v}, C₂ \ {v}, h₁.subset Set.sdiff_subset, h₂.subset Set.sdiff_subset,
      hdisj.mono Set.sdiff_subset Set.sdiff_subset, ?_⟩
    rw [← Set.union_sdiff_distrib, hu, closedNeighborSet_def,
      Set.insert_sdiff_self_of_notMem G.notMem_neighborSet_self]

/-- In a quasi-line graph, the closed neighborhood of any vertex `v` can be partitioned into two
cliques. -/
theorem IsQuasiLine.exists_closedNeighborSet_eq_union {G : SimpleGraph V} (hG : G.IsQuasiLine)
    (v : V) : ∃ C₁ C₂ : Set V,
      G.IsClique C₁ ∧ G.IsClique C₂ ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = G.closedNeighborSet v :=
  (isQuasiLine_iff_closedNeighborSet G).mp hG v

end Definition

/-! ### 2. Hereditary Closure and Canonical Families -/

section HereditaryAndFamilies

variable {V W : Type*}

/-- Quasi-lineness pulls back along induced graph embeddings. -/
theorem IsQuasiLine.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.IsQuasiLine) (f : G ↪g H) : G.IsQuasiLine := by
  intro v
  obtain ⟨C₁, C₂, h₁, h₂, hdisj, hu⟩ := hH (f v)
  refine ⟨f ⁻¹' C₁, f ⁻¹' C₂, fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_,
    hdisj.preimage f, ?_⟩
  · exact f.map_adj_iff.mp (h₁ ha hb (f.injective.ne hab))
  · exact f.map_adj_iff.mp (h₂ ha hb (f.injective.ne hab))
  · rw [← Set.preimage_union, hu]
    ext u
    simp [mem_neighborSet]

/-- Every induced subgraph of a quasi-line graph is quasi-line. -/
theorem IsQuasiLine.induce {G : SimpleGraph V} (hG : G.IsQuasiLine) (s : Set V) :
    (G.induce s).IsQuasiLine :=
  hG.of_embedding (Embedding.induce s)

/-- Graph isomorphisms preserve quasi-lineness. -/
theorem Iso.isQuasiLine_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsQuasiLine ↔ H.IsQuasiLine :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- The class of quasi-line graphs is hereditary. -/
theorem isHereditaryGraphClass_isQuasiLine :
    IsHereditaryGraphClass (fun ⦃_⦄ G ↦ G.IsQuasiLine) :=
  ⟨fun _ _ _ _ e hG ↦ (e.isQuasiLine_iff).mp hG, fun _ _ s hG ↦ hG.induce s⟩

/-- Every edgeless graph `⊥` is quasi-line. -/
@[simp]
theorem isQuasiLine_bot (V : Type*) : (⊥ : SimpleGraph V).IsQuasiLine := by
  intro v
  refine ⟨∅, ∅, isClique_empty, isClique_empty, by simp, ?_⟩
  ext w; simp

/-- Every complete graph `⊤` is quasi-line. -/
@[simp]
theorem isQuasiLine_top (V : Type*) : (⊤ : SimpleGraph V).IsQuasiLine := by
  intro v
  refine ⟨{v}ᶜ, ∅, IsClique.top _, isClique_empty, by simp, ?_⟩
  ext w; simp [eq_comm]

/-- Every cycle graph `cycleGraph n` is quasi-line. -/
@[simp]
theorem isQuasiLine_cycleGraph (n : ℕ) : (cycleGraph n).IsQuasiLine := by
  rw [isQuasiLine_iff_exists_union]
  intro v
  rcases n with _ | _ | m
  · exact v.elim0
  · refine ⟨∅, ∅, isClique_empty, isClique_empty, ?_⟩
    ext w; simp
  · refine ⟨{v - 1}, {v + 1}, isClique_singleton _, isClique_singleton _, ?_⟩
    rw [cycleGraph_neighborSet, Set.singleton_union, Set.pair_comm]

/-- Every path graph `pathGraph n` is quasi-line. -/
@[simp]
theorem isQuasiLine_pathGraph (n : ℕ) : (pathGraph n).IsQuasiLine := by
  rw [isQuasiLine_iff_exists_union]
  intro v
  refine ⟨{w : Fin n | w.val + 1 = v.val}, {w : Fin n | v.val + 1 = w.val}, ?_, ?_, ?_⟩
  · exact IsClique.of_subsingleton fun a ha b hb ↦
      Fin.ext (by simp only [Set.mem_ofPred_eq] at ha hb; omega)
  · exact IsClique.of_subsingleton fun a ha b hb ↦
      Fin.ext (by simp only [Set.mem_ofPred_eq] at ha hb; omega)
  · ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_neighborSet, pathGraph_adj, or_comm]

/-- The complement of any bipartite graph (every co-bipartite graph) is quasi-line. -/
theorem IsBipartite.isQuasiLine_compl {G : SimpleGraph V} (hG : G.IsBipartite) :
    Gᶜ.IsQuasiLine := by
  obtain ⟨c⟩ := hG
  rw [isQuasiLine_iff_exists_subset_union]
  intro v
  refine ⟨{w : V | c w = 0}, {w : V | c w = 1}, ?_, ?_, fun w _ ↦ ?_⟩
  · intro x hx y hy hxy
    exact ⟨hxy, fun hadj ↦ c.valid hadj (hx.trans hy.symm)⟩
  · intro x hx y hy hxy
    exact ⟨hxy, fun hadj ↦ c.valid hadj (hx.trans hy.symm)⟩
  · have hcw : c w = 0 ∨ c w = 1 := by omega
    rcases hcw with h | h <;> simp [h]

/-- Every line graph `H.lineGraph` is quasi-line. -/
theorem isQuasiLine_lineGraph (H : SimpleGraph W) : H.lineGraph.IsQuasiLine := by
  intro e
  obtain ⟨u, v, he⟩ : ∃ u v : W, (e : Sym2 W) = s(u, v) :=
    Sym2.ind (fun x y ↦ ⟨x, y, rfl⟩) e.val
  have hadj : H.Adj u v := by simpa [he] using e.property
  have huv : u ≠ v := hadj.ne
  refine ⟨{e' : H.edgeSet | e' ≠ e ∧ u ∈ (e' : Sym2 W)},
    {e' : H.edgeSet | e' ≠ e ∧ v ∈ (e' : Sym2 W)}, ?_, ?_, ?_, ?_⟩
  · intro e₁ ⟨_, h1⟩ e₂ ⟨_, h2⟩ hne
    exact lineGraph_adj_iff_exists.mpr ⟨hne, u, h1, h2⟩
  · intro e₁ ⟨_, h1⟩ e₂ ⟨_, h2⟩ hne
    exact lineGraph_adj_iff_exists.mpr ⟨hne, v, h1, h2⟩
  · refine Set.disjoint_left.mpr fun e' ⟨hne, hu⟩ ⟨_, hv⟩ ↦ hne (Subtype.ext ?_)
    exact ((Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩).trans he.symm
  · ext e'
    simp only [Set.mem_union, Set.mem_ofPred_eq, mem_neighborSet, lineGraph_adj_iff_exists]
    constructor
    · rintro (⟨hne, hu⟩ | ⟨hne, hv⟩)
      · exact ⟨hne.symm, u, he ▸ Sym2.mem_mk_left u v, hu⟩
      · exact ⟨hne.symm, v, he ▸ Sym2.mem_mk_right u v, hv⟩
    · rintro ⟨hne, w, hwe, hwe'⟩
      rcases Sym2.mem_iff.mp (he ▸ hwe) with rfl | rfl
      · exact Or.inl ⟨hne.symm, hwe'⟩
      · exact Or.inr ⟨hne.symm, hwe'⟩

/-- Every induced subgraph of a line graph is isomorphic to the line graph of a subgraph. -/
noncomputable def lineGraphInduceIso (H : SimpleGraph W) (S : Set H.edgeSet) :
    (fromEdgeSet (Subtype.val '' S)).lineGraph ≃g H.lineGraph.induce S :=
  have hmem : ∀ {z}, z ∈ (fromEdgeSet (Subtype.val '' S)).edgeSet ↔ z ∈ Subtype.val '' S :=
    fun {z} ↦ by
      rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
      exact ⟨fun h ↦ h.1, fun ⟨e, he, hze⟩ ↦
        ⟨⟨e, he, hze⟩, hze ▸ H.not_isDiag_of_mem_edgeSet e.property⟩⟩
  { toFun := fun e ↦ ⟨(hmem.mp e.property).choose, (hmem.mp e.property).choose_spec.1⟩
    invFun := fun e ↦ ⟨e.val.val, hmem.mpr ⟨e.val, e.property, rfl⟩⟩
    left_inv := fun e ↦ Subtype.ext ((hmem.mp e.property).choose_spec.2)
    right_inv := fun e ↦ by
      apply Subtype.ext; apply Subtype.ext
      exact (hmem.mp (hmem.mpr ⟨e.val, e.property, rfl⟩)).choose_spec.2
    map_rel_iff' := fun {e₁ e₂} ↦ by
      change (H.lineGraph.induce S).Adj
          ⟨(hmem.mp e₁.property).choose, _⟩ ⟨(hmem.mp e₂.property).choose, _⟩ ↔
        (fromEdgeSet (Subtype.val '' S)).lineGraph.Adj e₁ e₂
      rw [induce_adj, lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
      have hc₁ : ((hmem.mp e₁.property).choose : Sym2 W) = e₁.val :=
          (hmem.mp e₁.property).choose_spec.2
      have hc₂ : ((hmem.mp e₂.property).choose : Sym2 W) = e₂.val :=
          (hmem.mp e₂.property).choose_spec.2
      constructor <;> rintro ⟨hne, w, hw1, hw2⟩
      · refine ⟨fun he' ↦ hne (Subtype.ext ?_), w, hc₁ ▸ hw1, hc₂ ▸ hw2⟩
        exact hc₁.trans ((congrArg Subtype.val he').trans hc₂.symm)
      · refine ⟨fun he' ↦ hne (Subtype.ext ?_), w, hc₁.symm ▸ hw1, hc₂.symm ▸ hw2⟩
        exact hc₁.symm.trans ((congrArg Subtype.val he').trans hc₂) }

/-- Evaluation of `SimpleGraph.lineGraphInduceIso` on underlying `Sym2 W` pairs. -/
@[simp]
theorem lineGraphInduceIso_apply_coe (H : SimpleGraph W) (S : Set H.edgeSet)
    (e : (fromEdgeSet (Subtype.val '' S)).edgeSet) :
    ((lineGraphInduceIso H S e).val : Sym2 W) = e.val := by
  dsimp only [lineGraphInduceIso]
  have he : e.val ∈ Subtype.val '' S :=
    ((Set.ext_iff.mp (edgeSet_fromEdgeSet (Subtype.val '' S)) e.val).mp e.property).1
  exact (Exists.choose_spec he).2

/-- Evaluation of the inverse of `SimpleGraph.lineGraphInduceIso` on underlying pairs. -/
@[simp]
theorem lineGraphInduceIso_symm_apply_coe (H : SimpleGraph W) (S : Set H.edgeSet) (e : S) :
    ((lineGraphInduceIso H S).symm e).val = e.val.val := rfl

end HereditaryAndFamilies

/-! ### 3. Claw-Freeness and Strict Class Inclusions -/

section ClawFreeAndSeparations

variable {V W : Type*} {G : SimpleGraph V}

/-- Every quasi-line graph is claw-free. -/
theorem IsQuasiLine.isClawFree (hG : G.IsQuasiLine) : G.IsClawFree := by
  intro v
  obtain ⟨C₁, C₂, h₁, h₂, _, hu⟩ := hG v
  let C : Bool → Set V := fun b ↦ bif b then C₁ else C₂
  have hC : ∀ b, G.IsClique (C b) := fun b ↦ by cases b <;> assumption
  have hsub : G.neighborSet v ⊆ ⋃ b : Bool, C b := by
    rw [← hu]
    intro w hw
    rcases hw with hw1 | hw2
    · exact Set.mem_iUnion.mpr ⟨true, hw1⟩
    · exact Set.mem_iUnion.mpr ⟨false, hw2⟩
  simpa using indepSetFreeOn_neighborSet_of_subset_iUnion_isClique hC hsub

/-- Every line graph is claw-free. -/
theorem isClawFree_lineGraph (H : SimpleGraph W) : H.lineGraph.IsClawFree :=
  (isQuasiLine_lineGraph H).isClawFree

/-- The `5`-vertex graph `K₅ - e` obtained by deleting the edge `{3, 4}` from `K₅`. -/
def k5MinusEdgeGraph : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)}

/-- Definitional expansion of `SimpleGraph.k5MinusEdgeGraph`. -/
lemma k5MinusEdgeGraph_def :
    k5MinusEdgeGraph = (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)} := rfl

/-- Adjacency characterization for `SimpleGraph.k5MinusEdgeGraph`. -/
@[simp, grind =]
theorem k5MinusEdgeGraph_adj {u v : Fin 5} :
    k5MinusEdgeGraph.Adj u v ↔ u ≠ v ∧ s(u, v) ≠ s(3, 4) := by
  simp [k5MinusEdgeGraph_def]

/-- Decidable adjacency instance for `SimpleGraph.k5MinusEdgeGraph`. -/
instance instDecidableRelK5MinusEdgeGraphAdj : DecidableRel k5MinusEdgeGraph.Adj :=
  inferInstanceAs <| DecidableRel ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(3, 4)}).Adj

/-- `K₅ - e` is quasi-line (its complement has a single edge `{3, 4}`, hence is bipartite). -/
theorem isQuasiLine_k5MinusEdgeGraph : k5MinusEdgeGraph.IsQuasiLine := by
  let c : k5MinusEdgeGraphᶜ.Coloring (Fin 2) :=
    Coloring.mk (fun i : Fin 5 ↦ if i = 3 then 0 else 1) fun {u v} hadj ↦ by
      rw [compl_adj, k5MinusEdgeGraph_adj] at hadj
      rcases hadj with ⟨huv, hnot⟩
      have hpair : s(u, v) = s(3, 4) := by
        by_contra hne
        exact hnot ⟨huv, hne⟩
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbip : k5MinusEdgeGraphᶜ.IsBipartite := ⟨c⟩
  simpa using hbip.isQuasiLine_compl

/-- In any line graph `H.lineGraph`, any four pairwise adjacent vertices share a common
endpoint in `H`. -/
theorem lineGraph_four_adj_exists_mem {H : SimpleGraph W} {e₀ e₁ e₂ e₃ : H.edgeSet}
    (h01 : H.lineGraph.Adj e₀ e₁) (h02 : H.lineGraph.Adj e₀ e₂) (h03 : H.lineGraph.Adj e₀ e₃)
    (h12 : H.lineGraph.Adj e₁ e₂) (h13 : H.lineGraph.Adj e₁ e₃) (h23 : H.lineGraph.Adj e₂ e₃) :
    ∃ v : W, v ∈ (e₀ : Sym2 W) ∧ v ∈ (e₁ : Sym2 W) ∧ v ∈ (e₂ : Sym2 W) ∧
      v ∈ (e₃ : Sym2 W) := by
  obtain ⟨hne01, v, hv0, hv1⟩ := lineGraph_adj_iff_exists.mp h01
  let x : W := hv0.other
  let y : W := hv1.other
  have hx0 : s(v, x) = (e₀ : Sym2 W) := Sym2.other_spec hv0
  have hy1 : s(v, y) = (e₁ : Sym2 W) := Sym2.other_spec hv1
  have hxv : x ≠ v := Sym2.other_ne (H.not_isDiag_of_mem_edgeSet e₀.property) hv0
  have hyv : y ≠ v := Sym2.other_ne (H.not_isDiag_of_mem_edgeSet e₁.property) hv1
  have hxy : x ≠ y := fun h ↦ hne01 (Subtype.ext (hx0.symm.trans ((h ▸ hy1))))
  by_cases hv2 : v ∈ (e₂ : Sym2 W)
  · let z : W := hv2.other
    have hz2 : s(v, z) = (e₂ : Sym2 W) := Sym2.other_spec hv2
    have hzx : z ≠ x := fun h ↦ h02.ne' (Subtype.ext (hz2.symm.trans (h ▸ hx0)))
    have hzy : z ≠ y := fun h ↦ h12.ne' (Subtype.ext (hz2.symm.trans (h ▸ hy1)))
    by_cases hv3 : v ∈ (e₃ : Sym2 W)
    · exact ⟨v, hv0, hv1, hv2, hv3⟩
    · obtain ⟨_, a, ha0, ha3⟩ := lineGraph_adj_iff_exists.mp h03
      obtain ⟨_, b, hb1, hb3⟩ := lineGraph_adj_iff_exists.mp h13
      obtain ⟨_, c, hc2, hc3⟩ := lineGraph_adj_iff_exists.mp h23
      have hx3 : x ∈ (e₃ : Sym2 W) := by
        rcases Sym2.mem_iff.mp (hx0 ▸ ha0) with rfl | rfl
        · exact absurd ha3 hv3
        · exact ha3
      have hy3 : y ∈ (e₃ : Sym2 W) := by
        rcases Sym2.mem_iff.mp (hy1 ▸ hb1) with rfl | rfl
        · exact absurd hb3 hv3
        · exact hb3
      have hz3 : z ∈ (e₃ : Sym2 W) := by
        rcases Sym2.mem_iff.mp (hz2 ▸ hc2) with rfl | rfl
        · exact absurd hc3 hv3
        · exact hc3
      have he3 : (e₃ : Sym2 W) = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx3, hy3⟩
      rcases Sym2.mem_iff.mp (he3 ▸ hz3) with hzx' | hzy'
      · exact absurd hzx' hzx
      · exact absurd hzy' hzy
  · obtain ⟨_, a, ha0, ha2⟩ := lineGraph_adj_iff_exists.mp h02
    obtain ⟨_, b, hb1, hb2⟩ := lineGraph_adj_iff_exists.mp h12
    have hx2 : x ∈ (e₂ : Sym2 W) := by
      rcases Sym2.mem_iff.mp (hx0 ▸ ha0) with rfl | rfl
      · exact absurd ha2 hv2
      · exact ha2
    have hy2 : y ∈ (e₂ : Sym2 W) := by
      rcases Sym2.mem_iff.mp (hy1 ▸ hb1) with rfl | rfl
      · exact absurd hb2 hv2
      · exact hb2
    have he2 : (e₂ : Sym2 W) = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx2, hy2⟩
    by_cases hv3 : v ∈ (e₃ : Sym2 W)
    · obtain ⟨_, c, hc2, hc3⟩ := lineGraph_adj_iff_exists.mp h23
      rcases Sym2.mem_iff.mp (he2 ▸ hc2) with rfl | rfl
      · exact absurd (Subtype.ext (((Sym2.mem_and_mem_iff hxv.symm).mp ⟨hv3, hc3⟩).trans hx0))
          h03.ne'
      · exact absurd (Subtype.ext (((Sym2.mem_and_mem_iff hyv.symm).mp ⟨hv3, hc3⟩).trans hy1))
          h13.ne'
    · obtain ⟨_, a', ha'0, ha'3⟩ := lineGraph_adj_iff_exists.mp h03
      obtain ⟨_, b', hb'1, hb'3⟩ := lineGraph_adj_iff_exists.mp h13
      have hx3 : x ∈ (e₃ : Sym2 W) := by
        rcases Sym2.mem_iff.mp (hx0 ▸ ha'0) with rfl | rfl
        · exact absurd ha'3 hv3
        · exact ha'3
      have hy3 : y ∈ (e₃ : Sym2 W) := by
        rcases Sym2.mem_iff.mp (hy1 ▸ hb'1) with rfl | rfl
        · exact absurd hb'3 hv3
        · exact hb'3
      have he3 : (e₃ : Sym2 W) = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx3, hy3⟩
      exact absurd (Subtype.ext (he2.trans he3.symm)) h23.ne

/-- No line graph contains `K₅ - e` as an induced subgraph (nor is isomorphic to `K₅ - e`). -/
theorem isEmpty_embedding_k5MinusEdgeGraph_lineGraph (H : SimpleGraph W) :
    IsEmpty (k5MinusEdgeGraph ↪g H.lineGraph) := by
  refine ⟨fun f ↦ ?_⟩
  have hadj : ∀ {i j : Fin 5}, k5MinusEdgeGraph.Adj i j → H.lineGraph.Adj (f i) (f j) :=
    fun h ↦ f.map_rel_iff'.mpr h
  obtain ⟨v, hv0, hv1, _, hv3⟩ := lineGraph_four_adj_exists_mem
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 1))
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 2))
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 3))
    (hadj (by decide : k5MinusEdgeGraph.Adj 1 2))
    (hadj (by decide : k5MinusEdgeGraph.Adj 1 3))
    (hadj (by decide : k5MinusEdgeGraph.Adj 2 3))
  obtain ⟨w, hw0, hw1, _, hw4⟩ := lineGraph_four_adj_exists_mem
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 1))
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 2))
    (hadj (by decide : k5MinusEdgeGraph.Adj 0 4))
    (hadj (by decide : k5MinusEdgeGraph.Adj 1 2))
    (hadj (by decide : k5MinusEdgeGraph.Adj 1 4))
    (hadj (by decide : k5MinusEdgeGraph.Adj 2 4))
  have hvw : v = w := by
    by_contra hne
    have heq : (f 0 : Sym2 W) = (f 1 : Sym2 W) := Sym2.eq_of_ne_mem hne hv0 hw0 hv1 hw1
    exact f.injective.ne (by decide : (0 : Fin 5) ≠ 1) (Subtype.ext heq)
  have h34 : H.lineGraph.Adj (f 3) (f 4) := lineGraph_adj_iff_exists.mpr
    ⟨f.injective.ne (by decide : (3 : Fin 5) ≠ 4), v, hv3, hvw ▸ hw4⟩
  exact (by decide : ¬ k5MinusEdgeGraph.Adj 3 4) (f.map_rel_iff'.mp h34)

/-- Strict separation of quasi-line graphs from line graphs: `K₅ - e` is quasi-line, yet is not
isomorphic to (or even an induced subgraph of) any line graph. -/
theorem exists_isQuasiLine_not_iso_lineGraph :
    ∃ G : SimpleGraph (Fin 5), G.IsQuasiLine ∧
      ∀ {W : Type*} (H : SimpleGraph W), IsEmpty (G ≃g H.lineGraph) :=
  ⟨k5MinusEdgeGraph, isQuasiLine_k5MinusEdgeGraph, fun H ↦
    ⟨fun e ↦ (isEmpty_embedding_k5MinusEdgeGraph_lineGraph H).false e.toEmbedding⟩⟩

/-- The `5`-wheel graph `W₆ = wheelGraph 5` is claw-free. -/
theorem isClawFree_wheelGraph_five : (wheelGraph 5).IsClawFree := by
  rw [isClawFree_iff]
  rintro (i | i) t ht hnt
  · have htri : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
        (cycleGraph 5).Adj a b ∨ (cycleGraph 5).Adj b c ∨ (cycleGraph 5).Adj a c := by decide
    have hnone : none ∉ t := fun hmem ↦ wheelGraph_adj_none_none 5 (ht hmem)
    let s : Finset (Fin 5) := t.preimage some (Option.some_injective _).injOn
    have hsmap : s.map ⟨some, Option.some_injective _⟩ = t := by
      ext x
      cases x with
      | none => simp [s, hnone]
      | some j => simp [s]
    have hscard : s.card = 3 := by
      rw [← Finset.card_map ⟨some, Option.some_injective _⟩, hsmap, hnt.card_eq]
    obtain ⟨a, b, c, hab, hac, hbc, hs_eq⟩ := Finset.card_eq_three.mp hscard
    have hadj : ∀ u v : Fin 5, u ∈ ({a, b, c} : Finset (Fin 5)) →
        v ∈ ({a, b, c} : Finset (Fin 5)) → u ≠ v → ¬ (cycleGraph 5).Adj u v := by
      intro u v hu hv huv hadj
      have hu' : some u ∈ t := by rw [← hsmap]; exact Finset.mem_map_of_mem _ (hs_eq ▸ hu)
      have hv' : some v ∈ t := by rw [← hsmap]; exact Finset.mem_map_of_mem _ (hs_eq ▸ hv)
      exact hnt.isIndepSet hu' hv' (fun h ↦ huv (Option.some.inj h))
        ((wheelGraph_adj_some_some 5 u v).mpr hadj)
    rcases htri a b c hab hbc hac with h | h | h
    · exact hadj a b (by simp) (by simp) hab h
    · exact hadj b c (by simp) (by simp) hbc h
    · exact hadj a c (by simp) (by simp) hac h
  · have hsub : t ⊆ {none, some (i - 1), some (i + 1)} := by
      intro x hx
      have hnx := ht hx
      rw [mem_neighborSet] at hnx
      cases x with
      | none => simp
      | some j =>
        rw [wheelGraph_adj_some_some] at hnx
        have hj : j ∈ (cycleGraph 5).neighborSet i := hnx
        rw [cycleGraph_neighborSet] at hj
        rcases hj with rfl | rfl <;> simp
    have hcard_le : ({none, some (i - 1), some (i + 1)} : Finset (Option (Fin 5))).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq : t = {none, some (i - 1), some (i + 1)} :=
      Finset.eq_of_subset_of_card_le hsub (hnt.card_eq.symm ▸ hcard_le)
    have hnone_mem : none ∈ t := by rw [heq]; simp
    have hsucc_mem : some (i + 1) ∈ t := by rw [heq]; simp
    exact hnt.isIndepSet hnone_mem hsucc_mem (by simp) (wheelGraph_adj_none_some 5 (i + 1))

/-- The `5`-wheel graph `W₆ = wheelGraph 5` is not quasi-line. -/
theorem not_isQuasiLine_wheelGraph_five : ¬ (wheelGraph 5).IsQuasiLine := by
  intro h
  obtain ⟨C₁, C₂, h₁, h₂, _, hu⟩ := h none
  classical
  let S₁ : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ some i ∈ C₁
  let S₂ : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ some i ∈ C₂
  have hno_tri : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
      ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj b c ∧ (cycleGraph 5).Adj a c) := by decide
  have hle_two : ∀ S : Finset (Fin 5), (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (cycleGraph 5).Adj i j) →
      S.card ≤ 2 := fun S hcl ↦ by
    by_contra hgt
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htcard
    exact hno_tri a b c hab hbc hac
      ⟨hcl a (hts (by simp)) b (hts (by simp)) hab,
       hcl b (hts (by simp)) c (hts (by simp)) hbc,
       hcl a (hts (by simp)) c (hts (by simp)) hac⟩
  have hS₁ : S₁.card ≤ 2 := hle_two S₁ fun a ha b hb hab ↦ by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact (wheelGraph_adj_some_some 5 a b).mp (h₁ ha hb (Option.some_injective _ |>.ne hab))
  have hS₂ : S₂.card ≤ 2 := hle_two S₂ fun a ha b hb hab ↦ by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact (wheelGraph_adj_some_some 5 a b).mp (h₂ ha hb (Option.some_injective _ |>.ne hab))
  have huniv : S₁ ∪ S₂ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
    have hi : some i ∈ (wheelGraph 5).neighborSet none := wheelGraph_adj_none_some 5 i
    rw [← hu] at hi
    exact hi
  have hcard5 : (Finset.univ : Finset (Fin 5)).card ≤ S₁.card + S₂.card := by
    rw [← huniv]
    exact Finset.card_union_le S₁ S₂
  simp only [Finset.card_univ, Fintype.card_fin] at hcard5
  omega

/-- Strict separation of claw-free graphs from quasi-line graphs: `wheelGraph 5` is claw-free
but not quasi-line. -/
theorem exists_isClawFree_not_isQuasiLine :
    ∃ G : SimpleGraph (Option (Fin 5)), G.IsClawFree ∧ ¬ G.IsQuasiLine :=
  ⟨wheelGraph 5, isClawFree_wheelGraph_five, not_isQuasiLine_wheelGraph_five⟩

/-- Negative witness on a bipartite carrier: the claw `K_{1,3}` is not quasi-line. -/
theorem not_isQuasiLine_completeBipartiteGraph_one_three :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsQuasiLine := by
  intro h
  have hcf := h.isClawFree
  rw [isClawFree_iff] at hcf
  let t : Finset (Fin 1 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  refine hcf (.inl 0) t (fun x hx ↦ ?_) ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [t]⟩
  · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
      Set.mem_range, t] at hx
    obtain ⟨j, rfl⟩ := hx
    simp
  · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
      Set.mem_range, t] at hx hy
    obtain ⟨j₁, rfl⟩ := hx
    obtain ⟨j₂, rfl⟩ := hy
    simp at hadj

end ClawFreeAndSeparations

/-! ### 4. Chawin–Haviv Clique-Cover Bound -/

section CliqueCoverBound

private lemma exists_indepSet_cliqueList_of_isQuasiLine {V : Type*}
    {G : SimpleGraph V} (hG : G.IsQuasiLine) (s : Finset V) :
    ∃ (I : Finset V) (L : List (Set V)),
      G.IsIndepSet (I : Set V) ∧ (I : Set V) ⊆ s ∧
      (∀ C ∈ L, G.IsClique C) ∧ (∀ C ∈ L, C ⊆ (s : Set V)) ∧
      L.Pairwise Disjoint ∧ (⋃ C ∈ L, C) = (s : Set V) ∧ L.length ≤ 2 * I.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs
      exact ⟨∅, [], by simp, Set.Subset.rfl, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
        List.Pairwise.nil, by simp, by simp⟩
    · obtain ⟨u, hu⟩ := Finset.ne_empty_iff_nonempty.mp hs
      obtain ⟨C₁, C₂, hC₁, hC₂, hdisj, hcov⟩ := hG.exists_closedNeighborSet_eq_union u
      let s' : Finset V := s.filter fun x ↦ x ∉ C₁ ∧ x ∉ C₂
      have hu_cov : u ∈ C₁ ∪ C₂ := hcov.symm ▸ G.self_mem_closedNeighborSet u
      have hus' : u ∉ s' := by
        simp only [Finset.mem_filter, not_and, not_not, s']
        intro _
        rcases hu_cov with h1 | h2
        · exact fun hnot ↦ absurd h1 hnot
        · exact fun _ ↦ h2
      have hs'_lt : s'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ hus' (heq ▸ hu)⟩)
      obtain ⟨I', L', hI'ind, hI'sub, hL'cl, hL'sub, hL'pair, hL'cov, hL'len⟩ :=
        ih s'.card hs'_lt s' rfl
      have hs'sub : (s' : Set V) ⊆ s := Finset.coe_subset.mpr (Finset.filter_subset _ _)
      have huI' : u ∉ I' := fun hmem ↦ hus' (hI'sub hmem)
      let D₁ : Set V := C₁ ∩ (s : Set V)
      let D₂ : Set V := C₂ ∩ (s : Set V)
      refine ⟨insert u I', D₁ :: D₂ :: L', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx y hy hxy hadj
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hx'
        · rcases hy with rfl | hy'
          · exact absurd rfl hxy
          · have hmem : y ∈ s' := hI'sub hy'
            simp only [Finset.mem_filter, s'] at hmem
            have hnot : y ∉ G.closedNeighborSet x := by
              rw [← hcov]; exact fun h ↦ h.elim hmem.2.1 hmem.2.2
            exact hnot (G.neighborSet_subset_closedNeighborSet x hadj)
        · rcases hy with rfl | hy'
          · have hmem : x ∈ s' := hI'sub hx'
            simp only [Finset.mem_filter, s'] at hmem
            have hnot : x ∉ G.closedNeighborSet y := by
              rw [← hcov]; exact fun h ↦ h.elim hmem.2.1 hmem.2.2
            exact hnot (G.neighborSet_subset_closedNeighborSet y hadj.symm)
          · exact hI'ind hx' hy' hxy hadj
      · rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hu, hI'sub.trans hs'sub⟩
      · intro C hC
        simp only [List.mem_cons] at hC
        rcases hC with rfl | rfl | hC'
        · exact hC₁.inter_left _
        · exact hC₂.inter_left _
        · exact hL'cl C hC'
      · intro C hC
        simp only [List.mem_cons] at hC
        rcases hC with rfl | rfl | hC'
        · exact Set.inter_subset_right
        · exact Set.inter_subset_right
        · exact (hL'sub C hC').trans hs'sub
      · refine List.pairwise_cons.mpr
          ⟨fun C hC ↦ ?_, List.pairwise_cons.mpr ⟨fun C hC ↦ ?_, hL'pair⟩⟩
        · simp only [List.mem_cons] at hC
          rcases hC with rfl | hC'
          · exact hdisj.mono Set.inter_subset_left Set.inter_subset_left
          · exact Set.disjoint_left.mpr fun x hx1 hxC ↦ by
              have hxs' : x ∈ s' := hL'sub C hC' hxC
              simp only [Finset.mem_filter, s'] at hxs'
              exact hxs'.2.1 hx1.1
        · exact Set.disjoint_left.mpr fun x hx2 hxC ↦ by
            have hxs' : x ∈ s' := hL'sub C hC hxC
            simp only [Finset.mem_filter, s'] at hxs'
            exact hxs'.2.2 hx2.1
      · ext x
        simp only [List.mem_cons, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨C, rfl | rfl | hC', hxC⟩
          · exact hxC.2
          · exact hxC.2
          · exact hs'sub (hL'sub C hC' hxC)
        · intro hxs
          by_cases hx1 : x ∈ C₁
          · exact ⟨D₁, Or.inl rfl, hx1, hxs⟩
          · by_cases hx2 : x ∈ C₂
            · exact ⟨D₂, Or.inr (Or.inl rfl), hx2, hxs⟩
            · have hxs' : x ∈ (s' : Set V) := by
                simp only [Finset.mem_coe, Finset.mem_filter, s']
                exact ⟨hxs, hx1, hx2⟩
              rw [← hL'cov] at hxs'
              obtain ⟨C, hC', hxC⟩ := Set.mem_iUnion₂.mp hxs'
              exact ⟨C, Or.inr (Or.inr hC'), hxC⟩
      · rw [List.length_cons, List.length_cons, Finset.card_insert_of_notMem huI']
        omega

variable {V : Type*} {G : SimpleGraph V}

/-- **Chawin–Haviv greedy clique-cover theorem (partition form)**: every finite quasi-line graph
`G` admits an independent set `I` and a partition of `V` into `2 * I.card` cliques. -/
theorem IsQuasiLine.exists_isIndepSet_isCliquePartition [Finite V] (hG : G.IsQuasiLine) :
    ∃ (I : Finset V) (P : Fin (2 * I.card) → Set V),
      G.IsIndepSet (I : Set V) ∧ IsCliquePartition G P := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨I, L, hIind, _, hLcl, _, hLpair, hLcov, hLlen⟩ :=
    exists_indepSet_cliqueList_of_isQuasiLine hG Finset.univ
  let P : Fin (2 * I.card) → Set V := fun i ↦ if hi : i.val < L.length then L[i.val] else ∅
  refine ⟨I, P, hIind, ?_⟩
  rw [isCliquePartition_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · dsimp only [P]
    split_ifs with hi
    · exact hLcl _ (List.getElem_mem hi)
    · exact isClique_empty
  · dsimp only [P]
    split_ifs with hi hj
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact (List.pairwise_iff_getElem.mp hLpair) i.val j.val hi hj hlt
      · exact ((List.pairwise_iff_getElem.mp hLpair) j.val i.val hj hi hlt).symm
    · simp
    · simp
    · simp
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hv' : v ∈ (⋃ C ∈ L, C) := by rw [hLcov]; simp
    obtain ⟨C, hCL, hvC⟩ := Set.mem_iUnion₂.mp hv'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hCL
    refine ⟨⟨k, hk.trans_le hLlen⟩, ?_⟩
    dsimp only [P]
    simp only [hk, ↓reduceDIte, hvC]

/-- Every finite quasi-line graph is `(2 * G.indepNum)`-clique-coverable. -/
theorem IsQuasiLine.isCliqueCoverable_two_mul_indepNum [Finite V] (hG : G.IsQuasiLine) :
    IsCliqueCoverable G (2 * G.indepNum) := by
  obtain ⟨I, P, hI, hP⟩ := hG.exists_isIndepSet_isCliquePartition
  have hcov : IsCliqueCoverable G (2 * I.card) :=
    (isCliqueCoverable_iff_exists_isCliquePartition G _).mpr ⟨P, hP⟩
  exact hcov.mono (Nat.mul_le_mul_left 2 hI.card_le_indepNum)

/-- **Chawin–Haviv theorem**: every finite quasi-line graph satisfies `θ(G) ≤ 2 * α(G)`. -/
theorem IsQuasiLine.cliqueCoverNumber_le_two_mul_indepNum [Finite V] (hG : G.IsQuasiLine) :
    cliqueCoverNumber G ≤ (2 * G.indepNum : ℕ) :=
  cliqueCoverNumber_le_iff_isCliqueCoverable.mpr hG.isCliqueCoverable_two_mul_indepNum

/-- Natural-valued Chawin–Haviv bound: `θ(G).toNat ≤ 2 * α(G)` for every finite quasi-line
graph. -/
theorem IsQuasiLine.toNat_cliqueCoverNumber_le_two_mul_indepNum [Finite V] (hG : G.IsQuasiLine) :
    (cliqueCoverNumber G).toNat ≤ 2 * G.indepNum := by
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat (cliqueCoverNumber_ne_top_of_finite G)]
  exact hG.cliqueCoverNumber_le_two_mul_indepNum

/-- **Chawin–Haviv sandwich approximation bound**: any graph invariant `ψ` bounded below by
`G.indepNum` on a finite quasi-line graph satisfies `θ(G) ≤ 2 * ψ` (and `θ(G).toNat ≤ 2 * ψ`). -/
theorem IsQuasiLine.cliqueCoverNumber_le_two_mul_of_indepNum_le [Finite V] (hG : G.IsQuasiLine)
    {ψ : ℕ} (hψ : G.indepNum ≤ ψ) :
    cliqueCoverNumber G ≤ (2 * ψ : ℕ) ∧ (cliqueCoverNumber G).toNat ≤ 2 * ψ := by
  have h1 : cliqueCoverNumber G ≤ (2 * ψ : ℕ) :=
    hG.cliqueCoverNumber_le_two_mul_indepNum.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hψ))
  have h2 : (cliqueCoverNumber G).toNat ≤ 2 * ψ :=
    hG.toNat_cliqueCoverNumber_le_two_mul_indepNum.trans (Nat.mul_le_mul_left 2 hψ)
  exact ⟨h1, h2⟩

/-- Guard witness for `[Finite V]` in `IsQuasiLine.cliqueCoverNumber_le_two_mul_indepNum`:
`⊥ : SimpleGraph ℕ` is quasi-line, has totalized `indepNum = 0`, yet `cliqueCoverNumber = ⊤`. -/
theorem isQuasiLine_bot_nat_guard :
    (⊥ : SimpleGraph ℕ).IsQuasiLine ∧ (⊥ : SimpleGraph ℕ).indepNum = 0 ∧
      cliqueCoverNumber (⊥ : SimpleGraph ℕ) = ⊤ := by
  refine ⟨isQuasiLine_bot ℕ, ?_, ?_⟩
  · rw [indepNum_bot, Nat.card_eq_zero_of_infinite]
  · rw [cliqueCoverNumber_def, compl_bot, chromaticNumber_top_eq_top_of_infinite]

end CliqueCoverBound

/-! ### 5. Tightness via Line Graphs of Complete Graphs -/

section Tightness

/-- Canonical isomorphism identifying `L(K_V) = (⊤ : SimpleGraph V).lineGraph` with the Johnson
graph `J(V, 2)`. -/
noncomputable def lineGraphTopIsoJohnsonGraph (V : Type*) [DecidableEq V] :
    (⊤ : SimpleGraph V).lineGraph ≃g johnsonGraph V 2 where
  toFun e := ⟨e.val.toFinset,
    Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.property)⟩
  invFun s :=
    let h := Finset.card_eq_two.mp s.property
    ⟨s(h.choose, h.choose_spec.choose), by
      rw [mem_edgeSet, top_adj]
      exact h.choose_spec.choose_spec.1⟩
  left_inv e := by
    apply Subtype.ext
    let s : Finset V := e.val.toFinset
    have hs : s.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e.property)
    have h := Finset.card_eq_two.mp hs
    set a := h.choose
    set b := h.choose_spec.choose
    have hab : a ≠ b := h.choose_spec.choose_spec.1
    have hs_eq : s = {a, b} := h.choose_spec.choose_spec.2
    have ha : a ∈ e.val := Sym2.mem_toFinset.mp (by change a ∈ s; rw [hs_eq]; simp)
    have hb : b ∈ e.val := Sym2.mem_toFinset.mp (by change b ∈ s; rw [hs_eq]; simp)
    exact ((Sym2.mem_and_mem_iff hab).mp ⟨ha, hb⟩).symm
  right_inv s := by
    apply Subtype.ext
    dsimp only
    have h := Finset.card_eq_two.mp s.property
    rw [Sym2.toFinset_mk_eq]
    exact h.choose_spec.choose_spec.2.symm
  map_rel_iff' {e₁ e₂} := by
    change (e₁.val.toFinset ∩ e₂.val.toFinset).card + 1 = 2 ↔
        (⊤ : SimpleGraph V).lineGraph.Adj e₁ e₂
    rw [lineGraph_adj_iff_exists]
    have hcard1 : e₁.val.toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e₁.property)
    have hcard2 : e₂.val.toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ ((⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet e₂.property)
    constructor
    · intro hinter
      have hne : e₁ ≠ e₂ := fun heq ↦ by
        subst heq; rw [Finset.inter_self, hcard1] at hinter; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.val.toFinset ∩ e₂.val.toFinset).card)
      rw [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_toFinset] at hv
      exact ⟨hne, v, hv.1, hv.2⟩
    · rintro ⟨hne, v, hv1, hv2⟩
      have hpos : 1 ≤ (e₁.val.toFinset ∩ e₂.val.toFinset).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
          ⟨Sym2.mem_toFinset.mpr hv1, Sym2.mem_toFinset.mpr hv2⟩⟩
      have hlt : (e₁.val.toFinset ∩ e₂.val.toFinset).card < 2 := by
        have hne_fin : e₁.val.toFinset ≠ e₂.val.toFinset := fun hfin ↦ hne <| Subtype.ext <|
          Sym2.ext fun z ↦ by
            simpa only [← Sym2.mem_toFinset] using iff_of_eq (congrArg (z ∈ ·) hfin)
        have hss : e₁.val.toFinset ∩ e₂.val.toFinset ⊂ e₁.val.toFinset :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦
            hne_fin (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
              (hcard2.trans hcard1.symm).le)⟩
        simpa [hcard1] using Finset.card_lt_card hss
      omega

/-- Evaluation of `SimpleGraph.lineGraphTopIsoJohnsonGraph` on underlying finsets. -/
@[simp]
theorem lineGraphTopIsoJohnsonGraph_apply_coe (V : Type*) [DecidableEq V]
    (e : (⊤ : SimpleGraph V).edgeSet) :
    (lineGraphTopIsoJohnsonGraph V e).val = e.val.toFinset := rfl

/-- Evaluation of the inverse of `SimpleGraph.lineGraphTopIsoJohnsonGraph`. -/
@[simp]
theorem lineGraphTopIsoJohnsonGraph_symm_apply (V : Type*) [DecidableEq V]
    (s : {s : Finset V // s.card = 2}) :
    (lineGraphTopIsoJohnsonGraph V).symm s =
      ⟨s((Finset.card_eq_two.mp s.property).choose,
          (Finset.card_eq_two.mp s.property).choose_spec.choose), by
        rw [mem_edgeSet, top_adj]
        exact (Finset.card_eq_two.mp s.property).choose_spec.choose_spec.1⟩ := rfl

/-- Exact independence number of `L(K_V)`: `((⊤ : SimpleGraph V).lineGraph).indepNum =
Fintype.card V / 2`. -/
theorem indepNum_lineGraph_top (V : Type*) [Fintype V] :
    ((⊤ : SimpleGraph V).lineGraph).indepNum = Fintype.card V / 2 := by
  classical
  rw [indepNum_eq_of_iso (lineGraphTopIsoJohnsonGraph V), indepNum_johnsonGraph_two]

/-- Exact clique cover number of `L(K_V)` for `4 ≤ Fintype.card V`:
`cliqueCoverNumber (⊤ : SimpleGraph V).lineGraph = (Fintype.card V - 2 : ℕ)`. -/
theorem cliqueCoverNumber_lineGraph_top (V : Type*) [Fintype V] (h4 : 4 ≤ Fintype.card V) :
    cliqueCoverNumber (⊤ : SimpleGraph V).lineGraph = (Fintype.card V - 2 : ℕ) := by
  classical
  rw [PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq (lineGraphTopIsoJohnsonGraph V),
    cliqueCoverNumber_def, compl_johnsonGraph_two,
    chromaticNumber_kneserGraph (by omega) (by omega)]
  have hsub : Fintype.card V - 2 * 2 + 2 = Fintype.card V - 2 := by omega
  rw [hsub]

/-- Natural-valued clique cover number of `L(K_V)` for `4 ≤ Fintype.card V`:
`(cliqueCoverNumber (⊤ : SimpleGraph V).lineGraph).toNat = Fintype.card V - 2`. -/
theorem toNat_cliqueCoverNumber_lineGraph_top (V : Type*) [Fintype V] (h4 : 4 ≤ Fintype.card V) :
    (cliqueCoverNumber (⊤ : SimpleGraph V).lineGraph).toNat = Fintype.card V - 2 := by
  rw [cliqueCoverNumber_lineGraph_top V h4, ENat.toNat_natCast]

/-- Guard witness for `4 ≤ Fintype.card V` in `cliqueCoverNumber_lineGraph_top`: `L(K_2)` has
`cliqueCoverNumber = 1 ≠ 2 - 2 = 0`. -/
theorem cliqueCoverNumber_lineGraph_top_fin_two_guard :
    cliqueCoverNumber (⊤ : SimpleGraph (Fin 2)).lineGraph = 1 ∧ (2 - 2 : ℕ) = 0 := by
  refine ⟨?_, rfl⟩
  rw [PaperLib.SimpleGraph.Iso.cliqueCoverNumber_eq (lineGraphTopIsoJohnsonGraph (Fin 2)),
    cliqueCoverNumber_def, compl_johnsonGraph_two]
  have hbot : kneserGraph (Fin 2) 2 = ⊥ :=
    kneserGraph_eq_bot_of_card_lt_two_mul (by decide)
  have hne : Nonempty {s : Finset (Fin 2) // s.card = 2} := ⟨⟨Finset.univ, by decide⟩⟩
  rw [hbot, chromaticNumber_bot]

/-- Concrete witness on `L(K_4)`: `α(L(K_4)) = 2` and `θ(L(K_4)) = 2`. -/
theorem lineGraph_top_fin_four_invariants :
    ((⊤ : SimpleGraph (Fin 4)).lineGraph).indepNum = 2 ∧
      cliqueCoverNumber (⊤ : SimpleGraph (Fin 4)).lineGraph = 2 := by
  refine ⟨?_, ?_⟩
  · rw [indepNum_lineGraph_top]; decide
  · rw [cliqueCoverNumber_lineGraph_top (Fin 4) (by decide)]; decide

/-- Concrete witness on `L(K_6)`: `α(L(K_6)) = 3` and `θ(L(K_6)) = 4`. -/
theorem lineGraph_top_fin_six_invariants :
    ((⊤ : SimpleGraph (Fin 6)).lineGraph).indepNum = 3 ∧
      cliqueCoverNumber (⊤ : SimpleGraph (Fin 6)).lineGraph = 4 := by
  refine ⟨?_, ?_⟩
  · rw [indepNum_lineGraph_top]; decide
  · rw [cliqueCoverNumber_lineGraph_top (Fin 6) (by decide)]; decide

/-- **Asymptotic tightness of the factor `2` (rational `ℕ` form)**: for every rational threshold
`p / q < 2` (`0 < q` and `p < 2 * q`), there exists `n ≥ 4` such that the line graph `L(K_n)`
(which is quasi-line) satisfies `p * α(L(K_n)) < q * θ(L(K_n)).toNat`. -/
theorem exists_lineGraph_top_ratio_gt_nat {p q : ℕ} (hq : 0 < q) (hpq : p < 2 * q) :
    ∃ n : ℕ, 4 ≤ n ∧ ((⊤ : SimpleGraph (Fin n)).lineGraph).IsQuasiLine ∧
      p * ((⊤ : SimpleGraph (Fin n)).lineGraph).indepNum <
        q * (cliqueCoverNumber (⊤ : SimpleGraph (Fin n)).lineGraph).toNat := by
  let m : ℕ := 2 * q + 1
  let n : ℕ := 2 * m
  have hn4 : 4 ≤ n := by omega
  refine ⟨n, hn4, isQuasiLine_lineGraph _, ?_⟩
  rw [indepNum_lineGraph_top, toNat_cliqueCoverNumber_lineGraph_top (Fin n) (by simpa using hn4),
    Fintype.card_fin]
  have hdiv : n / 2 = m := by omega
  rw [hdiv]
  have h1 : p * m + m ≤ 2 * q * m := by
    have hpq_le : p + 1 ≤ 2 * q := hpq
    calc p * m + m = (p + 1) * m := by ring
      _ ≤ 2 * q * m := Nat.mul_le_mul_right m hpq_le
  have h2 : 2 * q < m := by omega
  calc p * m < 2 * q * m - 2 * q := by omega
    _ = q * (2 * m - 2) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_comm q 2, show q * (2 * m) = 2 * q * m by ring]

/-- **Asymptotic tightness of the factor `2` (real `ℝ` form)**: for every `c < 2`, there exists
`n ≥ 4` such that the line graph `L(K_n)` (which is quasi-line) satisfies
`c * α(L(K_n)) < θ(L(K_n))`. -/
theorem exists_lineGraph_top_ratio_gt_real {c : ℝ} (hc : c < 2) :
    ∃ n : ℕ, 4 ≤ n ∧ ((⊤ : SimpleGraph (Fin n)).lineGraph).IsQuasiLine ∧
      c * (((⊤ : SimpleGraph (Fin n)).lineGraph).indepNum : ℝ) <
        ((cliqueCoverNumber (⊤ : SimpleGraph (Fin n)).lineGraph).toNat : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / (2 - c))
  let m' : ℕ := max m 2
  let n : ℕ := 2 * m'
  have hm_lt : 2 / (2 - c) < (m' : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 2)
  have h2c : (0 : ℝ) < 2 - c := by linarith
  have hkey : 2 < (2 - c) * (m' : ℝ) := (div_lt_iff₀' h2c).mp hm_lt
  have hn4 : 4 ≤ n := by omega
  refine ⟨n, hn4, isQuasiLine_lineGraph _, ?_⟩
  rw [indepNum_lineGraph_top, toNat_cliqueCoverNumber_lineGraph_top (Fin n) (by simpa using hn4),
    Fintype.card_fin]
  have hdiv : n / 2 = m' := by omega
  have hsub : ((n - 2 : ℕ) : ℝ) = 2 * (m' : ℝ) - 2 := by
    have hn2 : 2 ≤ n := by omega
    rw [Nat.cast_sub hn2]; push_cast [n]; ring
  rw [hdiv, hsub]; linarith

end Tightness

end SimpleGraph
