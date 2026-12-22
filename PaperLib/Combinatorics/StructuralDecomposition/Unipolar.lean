module

public import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Unipolar, Co-Unipolar, and Generalized Split Graphs

This module develops cluster equivalence relations, unipolar partitions, unipolar graphs,
co-unipolar graphs, and generalized split (GSP) graphs on canonical `SimpleGraph` carriers (reusing
`SimpleGraph.IsClusterGraph` and `SimpleGraph.IsPolar` from
`PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph`), proves elementary Berge perfection for
all three classes under standard Lean axioms (via Hall's Marriage Theorem for unipolar graphs and
constructive multipartite coloring for co-unipolar graphs), establishes the co-unipolar
edge-connectivity dichotomy, and provides concrete separation witnesses.

## Main declarations

- `SimpleGraph.isClusterGraph_iff_adj_trans`, `SimpleGraph.isClusterGraph_disjCliques`,
  `SimpleGraph.IsClusterGraph.of_forall_degree_le_one`,
  `SimpleGraph.IsClusterGraph.sameClusterSetoid`
- `SimpleGraph.IsUnipolarPartition`, `SimpleGraph.IsUnipolar`, `SimpleGraph.IsCoUnipolar`,
  `SimpleGraph.IsGeneralizedSplit`, `SimpleGraph.IsUnipolar.isPolar`,
  `SimpleGraph.IsCoUnipolar.isPolar`, `SimpleGraph.IsGeneralizedSplit.isPolar`
- `SimpleGraph.IsUnipolar.chromaticNumber_eq_cliqueNum`, `SimpleGraph.IsUnipolar.isPerfect`,
  `SimpleGraph.IsCoUnipolar.chromaticNumber_eq_cliqueNum`, `SimpleGraph.IsCoUnipolar.isPerfect`,
  `SimpleGraph.IsGeneralizedSplit.chromaticNumber_eq_cliqueNum`,
  `SimpleGraph.IsGeneralizedSplit.isPerfect`
- `SimpleGraph.IsCoUnipolar.isBipartite_or_forall_adj_reachable`
- `SimpleGraph.isUnipolar_disjCliques_two_three`,
  `SimpleGraph.not_isCoUnipolar_disjCliques_two_three`,
  `SimpleGraph.not_isSplit_disjCliques_two_three`,
  `SimpleGraph.isCoUnipolar_completeBipartite_three_three`,
  `SimpleGraph.not_isUnipolar_completeBipartite_three_three`,
  `SimpleGraph.not_isGeneralizedSplit_cycleGraph_five`

## References

* Márton Marits, *Cover numbers by certain graph families*, arXiv:2412.08980 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Cluster Equivalence Relations and Disjoint Cliques -/

section ClusterGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is a cluster graph if and only if adjacency is transitive up to vertex
equality: `G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c`. -/
theorem isClusterGraph_iff_adj_trans :
    G.IsClusterGraph ↔ ∀ ⦃a b c : V⦄, G.Adj a b → G.Adj b c → a = c ∨ G.Adj a c := by
  rw [isClusterGraph_iff]
  refine ⟨fun h a b c hab hbc ↦ ?_, fun h a b c hab hbc hne ↦ (h hab hbc).resolve_left hne⟩
  rcases eq_or_ne a c with rfl | hne
  · exact .inl rfl
  · exact .inr (h hab hbc hne)

/-- Every disjoint union of cliques `disjCliques n l` is a cluster graph. -/
theorem isClusterGraph_disjCliques (n l : ℕ) : (disjCliques n l).IsClusterGraph := by
  rw [isClusterGraph_iff_adj_trans]
  intro a b c hab hbc
  rw [disjCliques_adj] at hab hbc
  rcases eq_or_ne a.2 c.2 with heq | hne
  · exact .inl (Prod.ext (hab.1.trans hbc.1) heq)
  · exact .inr ((disjCliques_adj n l a c).mpr ⟨hab.1.trans hbc.1, hne⟩)

/-- Any locally finite graph in which every vertex has degree at most `1` is a cluster graph. -/
theorem IsClusterGraph.of_forall_degree_le_one [G.LocallyFinite]
    (hdeg : ∀ v : V, G.degree v ≤ 1) : G.IsClusterGraph := by
  rw [isClusterGraph_iff_adj_trans]
  intro a b c hab hbc
  left
  by_contra hne
  have ha : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr hab.symm
  have hc : c ∈ G.neighborFinset b := (G.mem_neighborFinset b c).mpr hbc
  have hlt : 1 < (G.neighborFinset b).card := Finset.one_lt_card.mpr ⟨a, ha, c, hc, hne⟩
  have hb := hdeg b
  rw [← card_neighborFinset_eq_degree] at hb
  omega

/-- The equivalence relation `x = y ∨ G.Adj x y` on the vertices of a cluster graph `G`, whose
equivalence classes are the clique clusters of `G`. -/
@[instance_reducible]
def IsClusterGraph.sameClusterSetoid (hG : G.IsClusterGraph) : Setoid V where
  r x y := x = y ∨ G.Adj x y
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm),
     fun {a b c} hab hbc ↦ by
       rcases hab with rfl | hab
       · exact hbc
       · rcases hbc with rfl | hbc
         · exact Or.inr hab
         · exact (isClusterGraph_iff_adj_trans.mp hG) hab hbc⟩

/-- Membership characterization of `IsClusterGraph.sameClusterSetoid`. -/
theorem IsClusterGraph.sameClusterSetoid_r (hG : G.IsClusterGraph) {x y : V} :
    hG.sameClusterSetoid.r x y ↔ x = y ∨ G.Adj x y := Iff.rfl

/-- Each equivalence class of `IsClusterGraph.sameClusterSetoid` is a clique in `G`. -/
theorem IsClusterGraph.isClique_sameClusterClass (hG : G.IsClusterGraph)
    (c : Quotient hG.sameClusterSetoid) :
    G.IsClique {x | Quotient.mk hG.sameClusterSetoid x = c} := by
  intro x hx y hy hxy
  have hrel : hG.sameClusterSetoid.r x y := Quotient.exact (hx.trans hy.symm)
  exact hrel.resolve_left hxy

/-- Distinct equivalence classes of `IsClusterGraph.sameClusterSetoid` have no edges between
them. -/
theorem IsClusterGraph.not_adj_of_quotientMk_ne (hG : G.IsClusterGraph) {x y : V}
    (hne : Quotient.mk hG.sameClusterSetoid x ≠ Quotient.mk hG.sameClusterSetoid y) :
    ¬ G.Adj x y :=
  fun hadj ↦ hne (Quotient.sound (.inr hadj))

/-- In a cluster graph `G`, two vertices are adjacent if and only if they are distinct and lie in
the same `sameClusterSetoid` class. -/
theorem IsClusterGraph.adj_iff_ne_and_quotientMk_eq (hG : G.IsClusterGraph) {x y : V} :
    G.Adj x y ↔ x ≠ y ∧ Quotient.mk hG.sameClusterSetoid x = Quotient.mk hG.sameClusterSetoid y :=
  ⟨fun hadj ↦ ⟨hadj.ne, Quotient.sound (.inr hadj)⟩,
   fun ⟨hne, heq⟩ ↦ (Quotient.exact heq).resolve_left hne⟩

end ClusterGraphs

/-! ### 2. Unipolar, Co-Unipolar, and Generalized Split Graphs -/

section UnipolarAndGSP

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A pair `(A, B)` of vertex subsets is a *unipolar partition* of `G` if `A` and `B` are
disjoint, cover `Set.univ`, `A` is a clique in `G`, and `G.induce B` is a cluster graph. -/
def IsUnipolarPartition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsClique A ∧ (G.induce B).IsClusterGraph

/-- Definitional expansion of `SimpleGraph.IsUnipolarPartition`. -/
lemma isUnipolarPartition_def (G : SimpleGraph V) (A B : Set V) :
    G.IsUnipolarPartition A B =
      (Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsClique A ∧ (G.induce B).IsClusterGraph) := by rfl

-- `@[simp]` omitted on `isUnipolarPartition_iff` to match `isSplitPartition_iff`.
/-- Logical characterization of `SimpleGraph.IsUnipolarPartition`. -/
@[grind =]
theorem isUnipolarPartition_iff {A B : Set V} :
    G.IsUnipolarPartition A B ↔
      Disjoint A B ∧ A ∪ B = Set.univ ∧ G.IsClique A ∧ (G.induce B).IsClusterGraph :=
  Iff.rfl

/-- The clique part `A` and cluster part `B` of a unipolar partition are disjoint. -/
theorem IsUnipolarPartition.disjoint {A B : Set V} (h : G.IsUnipolarPartition A B) : Disjoint A B :=
  h.1

/-- The clique part `A` and cluster part `B` of a unipolar partition cover `Set.univ`. -/
theorem IsUnipolarPartition.union_eq_univ {A B : Set V} (h : G.IsUnipolarPartition A B) :
    A ∪ B = Set.univ := h.2.1

/-- The first part `A` of a unipolar partition `(A, B)` is a clique in `G`. -/
theorem IsUnipolarPartition.isClique {A B : Set V} (h : G.IsUnipolarPartition A B) :
    G.IsClique A := h.2.2.1

/-- The second part `B` of a unipolar partition `(A, B)` induces a cluster graph in `G`. -/
theorem IsUnipolarPartition.isClusterGraph_induce {A B : Set V} (h : G.IsUnipolarPartition A B) :
    (G.induce B).IsClusterGraph := h.2.2.2

/-- Every vertex belongs to either `A` or `B` in a unipolar partition `(A, B)`. -/
theorem IsUnipolarPartition.mem_or_mem {A B : Set V} (h : G.IsUnipolarPartition A B) (v : V) :
    v ∈ A ∨ v ∈ B := Set.eq_univ_iff_forall.mp h.union_eq_univ v

/-- In any unipolar partition `(A, B)`, `B = Aᶜ`. -/
theorem IsUnipolarPartition.eq_compl_right {A B : Set V} (h : G.IsUnipolarPartition A B) :
    B = Aᶜ :=
  Set.Subset.antisymm h.disjoint.subset_compl_left fun x hxA ↦ (h.mem_or_mem x).resolve_left hxA

/-- In any unipolar partition `(A, B)`, `A = Bᶜ`. -/
theorem IsUnipolarPartition.eq_compl_left {A B : Set V} (h : G.IsUnipolarPartition A B) :
    A = Bᶜ :=
  Set.Subset.antisymm h.disjoint.subset_compl_right fun x hxB ↦ (h.mem_or_mem x).resolve_right hxB

/-- `(A, Aᶜ)` is a unipolar partition of `G` if and only if `A` is a clique in `G` and `G.induce Aᶜ`
is a cluster graph. -/
theorem isUnipolarPartition_compl_right_iff {A : Set V} :
    G.IsUnipolarPartition A Aᶜ ↔ G.IsClique A ∧ (G.induce Aᶜ).IsClusterGraph :=
  ⟨fun h ↦ ⟨h.isClique, h.isClusterGraph_induce⟩,
    fun ⟨hA, hB⟩ ↦ ⟨disjoint_compl_right, Set.union_compl_self A, hA, hB⟩⟩

/-- `(Bᶜ, B)` is a unipolar partition of `G` if and only if `Bᶜ` is a clique in `G` and `G.induce B`
is a cluster graph. -/
theorem isUnipolarPartition_compl_left_iff {B : Set V} :
    G.IsUnipolarPartition Bᶜ B ↔ G.IsClique Bᶜ ∧ (G.induce B).IsClusterGraph :=
  ⟨fun h ↦ ⟨h.isClique, h.isClusterGraph_induce⟩,
    fun ⟨hA, hB⟩ ↦ ⟨disjoint_compl_left, Set.compl_union_self B, hA, hB⟩⟩

/-- A simple graph `G` is *unipolar* if it admits a unipolar partition `(A, B)` into a clique `A`
and a cluster graph `G.induce B`. -/
def IsUnipolar (G : SimpleGraph V) : Prop := ∃ A B : Set V, G.IsUnipolarPartition A B

/-- Definitional expansion of `SimpleGraph.IsUnipolar`. -/
lemma isUnipolar_def (G : SimpleGraph V) :
    G.IsUnipolar = ∃ A B : Set V, G.IsUnipolarPartition A B := by rfl

-- `@[simp]` omitted on `isUnipolar_iff` so `isUnipolar_bot` and `isUnipolar_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsUnipolar`. -/
@[grind =]
theorem isUnipolar_iff : G.IsUnipolar ↔ ∃ A B : Set V, G.IsUnipolarPartition A B := Iff.rfl

/-- A simple graph `G` is unipolar if and only if there exists a clique `A ⊆ V` such that
`G.induce Aᶜ` is a cluster graph. -/
theorem isUnipolar_iff_exists_isClique_isClusterGraph_compl :
    G.IsUnipolar ↔ ∃ A : Set V, G.IsClique A ∧ (G.induce Aᶜ).IsClusterGraph :=
  ⟨fun ⟨A, _, h⟩ ↦ ⟨A, h.isClique, h.eq_compl_right ▸ h.isClusterGraph_induce⟩,
    fun ⟨A, hA, hB⟩ ↦ ⟨A, Aᶜ, isUnipolarPartition_compl_right_iff.mpr ⟨hA, hB⟩⟩⟩

/-- A simple graph `G` is unipolar if and only if its vertex set is covered by a clique `A` and a
(not necessarily disjoint) subset `B` inducing a cluster graph. -/
theorem isUnipolar_iff_exists_union_eq_univ :
    G.IsUnipolar ↔
      ∃ A B : Set V, A ∪ B = Set.univ ∧ G.IsClique A ∧ (G.induce B).IsClusterGraph := by
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨A, B, h.union_eq_univ, h.isClique, h.isClusterGraph_induce⟩, ?_⟩
  rintro ⟨A, B, huniv, hA, hB⟩
  have hsub : Aᶜ ⊆ B := fun x hxA ↦ (Set.eq_univ_iff_forall.mp huniv x).resolve_left hxA
  exact isUnipolar_iff_exists_isClique_isClusterGraph_compl.mpr
    ⟨A, hA, hB.comap (G.induceHomOfLE hsub)⟩

/-- Pulling back a unipolar partition `(A, B)` of `G` along an induced graph embedding `f : H ↪g G`
gives a unipolar partition `(f ⁻¹' A, f ⁻¹' B)` of `H`. -/
theorem Embedding.isUnipolarPartition (f : H ↪g G) {A B : Set V}
    (h : G.IsUnipolarPartition A B) : H.IsUnipolarPartition (f ⁻¹' A) (f ⁻¹' B) := by
  refine ⟨h.disjoint.preimage f, ?_, ?_, ?_⟩
  · rw [← Set.preimage_union, h.union_eq_univ, Set.preimage_univ]
  · exact fun x hx y hy hne ↦ f.map_adj_iff.mp (h.isClique hx hy (f.injective.ne hne))
  · let fB : H.induce (f ⁻¹' B) ↪g G.induce B :=
      ⟨⟨fun x ↦ ⟨f x.val, x.property⟩, fun _ _ hxy ↦ Subtype.ext (f.injective
          (Subtype.mk.inj hxy))⟩,
        fun {_ _} ↦ f.map_adj_iff⟩
    exact h.isClusterGraph_induce.comap fB

/-- Pulling back along an induced graph embedding `H ↪g G` preserves unipolarity. -/
theorem Embedding.isUnipolar (f : H ↪g G) (hG : G.IsUnipolar) : H.IsUnipolar :=
  let ⟨A, B, h⟩ := hG; ⟨f ⁻¹' A, f ⁻¹' B, f.isUnipolarPartition h⟩

/-- Unipolarity is hereditary: every induced subgraph `G.induce S` of a unipolar graph is
unipolar. -/
theorem IsUnipolar.induce (hG : G.IsUnipolar) (S : Set V) : (G.induce S).IsUnipolar :=
  (Embedding.induce S).isUnipolar hG

/-- Unipolarity is invariant under graph isomorphism. -/
theorem Iso.isUnipolar_iff (e : G ≃g H) : G.IsUnipolar ↔ H.IsUnipolar :=
  ⟨e.symm.toEmbedding.isUnipolar, e.toEmbedding.isUnipolar⟩

/-- The edgeless graph `⊥` on any vertex type is unipolar. -/
@[simp]
theorem isUnipolar_bot : (⊥ : SimpleGraph V).IsUnipolar :=
  ⟨∅, Set.univ, disjoint_bot_left, Set.empty_union _, isClique_empty,
    by rw [induce_bot]; exact isClusterGraph_bot⟩

/-- The complete graph `⊤` on any vertex type is unipolar. -/
@[simp]
theorem isUnipolar_top : (⊤ : SimpleGraph V).IsUnipolar :=
  ⟨Set.univ, ∅, disjoint_bot_right, Set.union_empty _, IsClique.top _,
    by rw [induce_top]; exact isClusterGraph_top⟩

/-- Every split graph is unipolar. -/
theorem IsSplit.isUnipolar (hG : G.IsSplit) : G.IsUnipolar := by
  obtain ⟨K, I, hKI⟩ := isSplit_iff.mp hG
  exact ⟨K, I, hKI.disjoint, hKI.union_eq_univ, hKI.isClique, hKI.isIndepSet.isClusterGraph_induce⟩

/-- Every cluster graph is unipolar. -/
theorem IsClusterGraph.isUnipolar (hG : G.IsClusterGraph) : G.IsUnipolar :=
  ⟨∅, Set.univ, disjoint_bot_left, Set.empty_union _, isClique_empty, hG.induce Set.univ⟩

/-- Every disjoint union of cliques `disjCliques n l` is unipolar. -/
theorem isUnipolar_disjCliques (n l : ℕ) : (disjCliques n l).IsUnipolar :=
  (isClusterGraph_disjCliques n l).isUnipolar

/-- Every unipolar graph is polar (`SimpleGraph.IsPolar`). -/
theorem IsUnipolar.isPolar (hG : G.IsUnipolar) : G.IsPolar := by
  obtain ⟨A, hA, hB⟩ := isUnipolar_iff_exists_isClique_isClusterGraph_compl.mp hG
  refine ⟨A, ?_, hB⟩
  rw [induce_eq_top.mpr hA]
  exact IsCompleteMultipartite.top

/-- A simple graph `G` is *co-unipolar* if its complement `Gᶜ` is unipolar. -/
def IsCoUnipolar (G : SimpleGraph V) : Prop := Gᶜ.IsUnipolar

/-- Definitional expansion of `SimpleGraph.IsCoUnipolar`. -/
lemma isCoUnipolar_def (G : SimpleGraph V) : G.IsCoUnipolar = Gᶜ.IsUnipolar := by rfl

-- `@[simp]` omitted on `isCoUnipolar_iff` so `isCoUnipolar_bot` and `isCoUnipolar_top` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsCoUnipolar`. -/
@[grind =]
theorem isCoUnipolar_iff : G.IsCoUnipolar ↔ Gᶜ.IsUnipolar := Iff.rfl

/-- `Gᶜ` is co-unipolar if and only if `G` is unipolar. -/
theorem isCoUnipolar_compl_iff : Gᶜ.IsCoUnipolar ↔ G.IsUnipolar := by
  rw [isCoUnipolar_iff, compl_compl]

/-- `Gᶜ` is unipolar if and only if `G` is co-unipolar. -/
theorem isUnipolar_compl_iff : Gᶜ.IsUnipolar ↔ G.IsCoUnipolar := Iff.rfl

/-- Pulling back along an induced graph embedding `H ↪g G` preserves co-unipolarity. -/
theorem Embedding.isCoUnipolar (f : H ↪g G) (hG : G.IsCoUnipolar) : H.IsCoUnipolar :=
  (Embedding.complEquiv f).isUnipolar hG

/-- Co-unipolarity is hereditary: every induced subgraph `G.induce S` of a co-unipolar graph is
co-unipolar. -/
theorem IsCoUnipolar.induce (hG : G.IsCoUnipolar) (S : Set V) : (G.induce S).IsCoUnipolar :=
  (Embedding.induce S).isCoUnipolar hG

/-- Co-unipolarity is invariant under graph isomorphism. -/
theorem Iso.isCoUnipolar_iff (e : G ≃g H) : G.IsCoUnipolar ↔ H.IsCoUnipolar :=
  ⟨e.symm.toEmbedding.isCoUnipolar, e.toEmbedding.isCoUnipolar⟩

/-- The edgeless graph `⊥` on any vertex type is co-unipolar. -/
@[simp]
theorem isCoUnipolar_bot : (⊥ : SimpleGraph V).IsCoUnipolar := by
  rw [isCoUnipolar_iff, compl_bot]
  exact isUnipolar_top

/-- The complete graph `⊤` on any vertex type is co-unipolar. -/
@[simp]
theorem isCoUnipolar_top : (⊤ : SimpleGraph V).IsCoUnipolar := by
  rw [isCoUnipolar_iff, compl_top]
  exact isUnipolar_bot

/-- Every complete multipartite graph is co-unipolar. -/
theorem IsCompleteMultipartite.isCoUnipolar (hG : G.IsCompleteMultipartite) : G.IsCoUnipolar :=
  (compl_isClusterGraph_iff.mpr hG).isUnipolar

/-- Every graph bipartite in sets `A` and `B` (`G.IsBipartiteWith A B`) is co-unipolar. -/
theorem IsBipartiteWith.isCoUnipolar {A B : Set V}
    (h : G.IsBipartiteWith A B) : G.IsCoUnipolar := by
  have hA_indep : G.IsIndepSet A := fun u hu v hv _ hadj ↦
    (h.disjoint.le_bot ⟨hv, h.mem_of_mem_adj hu hadj⟩).elim
  have hAc_indep : G.IsIndepSet Aᶜ := fun u hu v hv _ hadj ↦ by
    rcases h.mem_of_adj hadj with ⟨huA, _⟩ | ⟨_, hvA⟩
    · exact hu huA
    · exact hv hvA
  have hAc_clique : Gᶜ.IsClique Aᶜ := G.isClique_compl.mpr hAc_indep
  refine isUnipolar_iff_exists_isClique_isClusterGraph_compl.mpr
    ⟨A, G.isClique_compl.mpr hA_indep, ?_⟩
  rw [induce_eq_top.mpr hAc_clique]
  exact isClusterGraph_top

/-- Every bipartite graph (`G.IsBipartite`) is co-unipolar. -/
theorem IsBipartite.isCoUnipolar (hG : G.IsBipartite) : G.IsCoUnipolar :=
  let ⟨_, _, hst⟩ := hG.exists_isBipartiteWith
  hst.isCoUnipolar

/-- Every split graph is co-unipolar. -/
theorem IsSplit.isCoUnipolar (hG : G.IsSplit) : G.IsCoUnipolar :=
  hG.compl.isUnipolar

/-- Every co-unipolar graph is polar (`SimpleGraph.IsPolar`). -/
theorem IsCoUnipolar.isPolar (hG : G.IsCoUnipolar) : G.IsPolar :=
  isPolar_compl.mp (IsUnipolar.isPolar hG)

/-- A simple graph `G` is a *generalized split graph* (GSP graph) if it is either unipolar or
co-unipolar. -/
def IsGeneralizedSplit (G : SimpleGraph V) : Prop := G.IsUnipolar ∨ G.IsCoUnipolar

/-- Definitional expansion of `SimpleGraph.IsGeneralizedSplit`. -/
lemma isGeneralizedSplit_def (G : SimpleGraph V) :
    G.IsGeneralizedSplit = (G.IsUnipolar ∨ G.IsCoUnipolar) := by rfl

-- `@[simp]` omitted on `isGeneralizedSplit_iff` so `isGeneralizedSplit_compl_iff`,
-- `isGeneralizedSplit_bot`, and `isGeneralizedSplit_top` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsGeneralizedSplit`. -/
@[grind =]
theorem isGeneralizedSplit_iff : G.IsGeneralizedSplit ↔ G.IsUnipolar ∨ G.IsCoUnipolar := Iff.rfl

/-- Complementation preserves generalized split graphs. -/
theorem IsGeneralizedSplit.compl (hG : G.IsGeneralizedSplit) : Gᶜ.IsGeneralizedSplit :=
  hG.elim (fun h ↦ .inr (isCoUnipolar_compl_iff.mpr h))
    (fun h ↦ .inl (isUnipolar_compl_iff.mpr h))

/-- `Gᶜ` is a generalized split graph if and only if `G` is a generalized split graph. -/
@[simp]
theorem isGeneralizedSplit_compl_iff : Gᶜ.IsGeneralizedSplit ↔ G.IsGeneralizedSplit :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsGeneralizedSplit.compl⟩

/-- Pulling back along an induced graph embedding `H ↪g G` preserves being a generalized split
graph. -/
theorem Embedding.isGeneralizedSplit (f : H ↪g G) (hG : G.IsGeneralizedSplit) :
    H.IsGeneralizedSplit :=
  hG.elim (fun h ↦ .inl (f.isUnipolar h)) (fun h ↦ .inr (f.isCoUnipolar h))

/-- Being a generalized split graph is hereditary. -/
theorem IsGeneralizedSplit.induce (hG : G.IsGeneralizedSplit) (S : Set V) :
    (G.induce S).IsGeneralizedSplit :=
  (Embedding.induce S).isGeneralizedSplit hG

/-- Being a generalized split graph is invariant under graph isomorphism. -/
theorem Iso.isGeneralizedSplit_iff (e : G ≃g H) :
    G.IsGeneralizedSplit ↔ H.IsGeneralizedSplit :=
  ⟨e.symm.toEmbedding.isGeneralizedSplit, e.toEmbedding.isGeneralizedSplit⟩

/-- Every unipolar graph is a generalized split graph. -/
theorem IsUnipolar.isGeneralizedSplit (hG : G.IsUnipolar) : G.IsGeneralizedSplit := .inl hG

/-- Every co-unipolar graph is a generalized split graph. -/
theorem IsCoUnipolar.isGeneralizedSplit (hG : G.IsCoUnipolar) : G.IsGeneralizedSplit := .inr hG

/-- Every split graph is a generalized split graph. -/
theorem IsSplit.isGeneralizedSplit (hG : G.IsSplit) : G.IsGeneralizedSplit :=
  hG.isUnipolar.isGeneralizedSplit

/-- Every bipartite graph is a generalized split graph. -/
theorem IsBipartite.isGeneralizedSplit (hG : G.IsBipartite) : G.IsGeneralizedSplit :=
  hG.isCoUnipolar.isGeneralizedSplit

/-- Every cluster graph is a generalized split graph. -/
theorem IsClusterGraph.isGeneralizedSplit (hG : G.IsClusterGraph) : G.IsGeneralizedSplit :=
  hG.isUnipolar.isGeneralizedSplit

/-- Every complete multipartite graph is a generalized split graph. -/
theorem IsCompleteMultipartite.isGeneralizedSplit (hG : G.IsCompleteMultipartite) :
    G.IsGeneralizedSplit :=
  hG.isCoUnipolar.isGeneralizedSplit

/-- The edgeless graph `⊥` on any vertex type is a generalized split graph. -/
@[simp]
theorem isGeneralizedSplit_bot : (⊥ : SimpleGraph V).IsGeneralizedSplit :=
  isUnipolar_bot.isGeneralizedSplit

/-- The complete graph `⊤` on any vertex type is a generalized split graph. -/
@[simp]
theorem isGeneralizedSplit_top : (⊤ : SimpleGraph V).IsGeneralizedSplit :=
  isUnipolar_top.isGeneralizedSplit

/-- Every disjoint union of cliques `disjCliques n l` is a generalized split graph. -/
theorem isGeneralizedSplit_disjCliques (n l : ℕ) : (disjCliques n l).IsGeneralizedSplit :=
  (isUnipolar_disjCliques n l).isGeneralizedSplit

/-- Every generalized split graph is polar (`SimpleGraph.IsPolar`). -/
theorem IsGeneralizedSplit.isPolar (hG : G.IsGeneralizedSplit) : G.IsPolar :=
  hG.elim IsUnipolar.isPolar IsCoUnipolar.isPolar

end UnipolarAndGSP

/-! ### 3. Elementary Perfection of Unipolar, Co-Unipolar, and GSP Graphs -/

section Perfection

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_cluster_coloring [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsUnipolarPartition A B) (φA : A ↪ Fin G.cliqueNum)
    (c : Quotient hAB.isClusterGraph_induce.sameClusterSetoid) :
    ∃ ψ : {b : B // Quotient.mk hAB.isClusterGraph_induce.sameClusterSetoid b = c} →
        Fin G.cliqueNum,
      Function.Injective ψ ∧
        ∀ (b : {b : B // Quotient.mk hAB.isClusterGraph_induce.sameClusterSetoid b = c})
          (a : A), G.Adj b.val.val a.val → ψ b ≠ φA a := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  let S := hAB.isClusterGraph_induce.sameClusterSetoid
  let C := {b : B // Quotient.mk S b = c}
  let t : C → Finset (Fin G.cliqueNum) :=
    fun b ↦ Finset.univ.filter fun k ↦ ∀ a : A, G.Adj b.val.val a.val → φA a ≠ k
  suffices hhall : ∀ s : Finset C, s.card ≤ (s.biUnion t).card by
    obtain ⟨ψ, hψ_inj, hψ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    exact ⟨ψ, hψ_inj, fun b a hba ↦ ((Finset.mem_filter.mp (hψ_mem b)).2 a hba).symm⟩
  intro s
  by_cases hs : s.Nonempty
  · obtain ⟨b₀, hb₀⟩ := hs
    let T : Finset A := Finset.univ.filter fun a : A ↦ ∀ b ∈ s, G.Adj b.val.val a.val
    have hsub : Finset.univ \ s.biUnion t ⊆ T.image φA := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_biUnion] at hk
      have hnot : ∀ b ∈ s, k ∉ t b := fun b hb hkb ↦ hk.2 ⟨b, hb, hkb⟩
      have hnt0 := hnot b₀ hb₀
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hnt0
      obtain ⟨a₀, _, ha₀k⟩ := hnt0
      refine Finset.mem_image.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb ↦ ?_⟩,
        ha₀k⟩
      have hnt := hnot b hb
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hnt
      obtain ⟨a, hba, hak⟩ := hnt
      exact (φA.injective (hak.trans ha₀k.symm)) ▸ hba
    have hcov : G.cliqueNum ≤ (s.biUnion t).card + T.card := by
      have hle1 : (Finset.univ \ s.biUnion t).card ≤ (T.image φA).card := Finset.card_le_card hsub
      have hle2 : (T.image φA).card ≤ T.card := Finset.card_image_le
      have hsum : (Finset.univ \ s.biUnion t).card + (s.biUnion t).card = G.cliqueNum := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
      omega
    let sV : Finset V := s.image fun b : C ↦ b.val.val
    let TV : Finset V := T.image fun a : A ↦ a.val
    have hsV_card : sV.card = s.card :=
      Finset.card_image_of_injective s fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hTV_card : TV.card = T.card :=
      Finset.card_image_of_injective T fun _ _ h ↦ Subtype.ext h
    have hdisj : Disjoint sV TV := by
      rw [Finset.disjoint_left]
      rintro v hv1 hv2
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv2
      exact hAB.disjoint.le_bot ⟨ha ▸ a.property, b.val.property⟩
    have hcl : G.IsClique ((sV ∪ TV : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, sV, TV,
        Finset.mem_image] at hx hy
      rcases hx with ⟨b₁, hb₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩ <;>
        rcases hy with ⟨b₂, hb₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩
      · have hrel : S.r b₁.val b₂.val := Quotient.exact (b₁.property.trans b₂.property.symm)
        exact hrel.resolve_left fun h ↦ hxy (congrArg Subtype.val h)
      · exact (Finset.mem_filter.mp ha₂).2 b₁ hb₁
      · exact ((Finset.mem_filter.mp ha₁).2 b₂ hb₂).symm
      · exact hAB.isClique a₁.property a₂.property hxy
    have hcl_le : s.card + T.card ≤ G.cliqueNum := by
      simpa [Finset.card_union_of_disjoint hdisj, hsV_card, hTV_card] using hcl.card_le_cliqueNum
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp

/-- On a finite vertex type, the chromatic number of any unipolar graph equals its clique number. -/
theorem IsUnipolar.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsUnipolar) :
    G.chromaticNumber = G.cliqueNum := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
  rw [chromaticNumber_le_iff_colorable]
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp hG
  have hA_card : Fintype.card A ≤ G.cliqueNum := by
    let Af : Finset V := Finset.univ.image fun a : A ↦ a.val
    have hcl : G.IsClique (Af : Set V) := fun x hx y hy hxy ↦ by
      simp only [Af, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨a₁, rfl⟩ := hx
      obtain ⟨a₂, rfl⟩ := hy
      exact hAB.isClique a₁.property a₂.property hxy
    have hcard : Af.card = Fintype.card A := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    exact hcard ▸ hcl.card_le_cliqueNum
  obtain ⟨φA⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hA_card :
      Fintype.card A ≤ Fintype.card (Fin G.cliqueNum))
  let S := hAB.isClusterGraph_induce.sameClusterSetoid
  let ψ : ∀ c : Quotient S, {b : B // Quotient.mk S b = c} → Fin G.cliqueNum :=
    fun c ↦ (exists_cluster_coloring hAB φA c).choose
  have hψ_inj : ∀ c, Function.Injective (ψ c) :=
    fun c ↦ (exists_cluster_coloring hAB φA c).choose_spec.1
  have hψ_adj : ∀ c (b : {b : B // Quotient.mk S b = c}) (a : A),
      G.Adj b.val.val a.val → ψ c b ≠ φA a :=
    fun c ↦ (exists_cluster_coloring hAB φA c).choose_spec.2
  have transport : ∀ {c₁ c₂ : Quotient S} (hc : c₁ = c₂) (b : B) (hb₁ : Quotient.mk S b = c₁),
      ψ c₁ ⟨b, hb₁⟩ = ψ c₂ ⟨b, hb₁.trans hc⟩ := fun hc _ _ ↦ by subst hc; rfl
  refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ A then φA ⟨v, hv⟩ else
    let b : B := ⟨v, (hAB.mem_or_mem v).resolve_left hv⟩
    ψ (Quotient.mk S b) ⟨b, rfl⟩) ?_⟩
  intro u v huv heq
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [hu, hv, ↓reduceDIte] at heq
    exact huv.ne (congrArg Subtype.val (φA.injective heq))
  · simp only [hu, hv, ↓reduceDIte] at heq
    let bv : B := ⟨v, (hAB.mem_or_mem v).resolve_left hv⟩
    exact hψ_adj (Quotient.mk S bv) ⟨bv, rfl⟩ ⟨u, hu⟩ huv.symm heq.symm
  · simp only [hu, hv, ↓reduceDIte] at heq
    let bu : B := ⟨u, (hAB.mem_or_mem u).resolve_left hu⟩
    exact hψ_adj (Quotient.mk S bu) ⟨bu, rfl⟩ ⟨v, hv⟩ huv heq
  · simp only [hu, hv, ↓reduceDIte] at heq
    let bu : B := ⟨u, (hAB.mem_or_mem u).resolve_left hu⟩
    let bv : B := ⟨v, (hAB.mem_or_mem v).resolve_left hv⟩
    have hmk : Quotient.mk S bv = Quotient.mk S bu := Quotient.sound (.inr huv.symm)
    rw [transport hmk bv rfl] at heq
    exact huv.ne (congrArg Subtype.val (Subtype.mk.inj (hψ_inj (Quotient.mk S bu) heq)))

/-- **Berge Perfection of Unipolar Graphs**: every unipolar graph on an arbitrary vertex type is
perfect. -/
theorem IsUnipolar.isPerfect (hG : G.IsUnipolar) : G.IsPerfect := fun S hS ↦ by
  have : Finite S := hS.to_subtype
  exact (hG.induce S).chromaticNumber_eq_cliqueNum

/-- On a finite vertex type, the chromatic number of any co-unipolar graph equals its clique
number. -/
theorem IsCoUnipolar.chromaticNumber_eq_cliqueNum [Finite V] (hG : G.IsCoUnipolar) :
    G.chromaticNumber = G.cliqueNum := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
  rw [chromaticNumber_le_iff_colorable]
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp (isCoUnipolar_iff.mp hG)
  have hA_indep : G.IsIndepSet A := G.isClique_compl.mp hAB.isClique
  have hB_cm : (G.induce B).IsCompleteMultipartite := by
    have hc := hAB.isClusterGraph_induce
    rwa [induce_compl, compl_isClusterGraph_iff] at hc
  let S := hB_cm.setoid
  let Q := Quotient S
  have hfinQ : Finite Q := Quotient.finite S
  have hftQ : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  have hmem_or : ∀ v : V, v ∈ A ∨ v ∈ B := hAB.mem_or_mem
  by_cases hex : ∃ a : A, ∀ q : Q, ∃ b : B, Quotient.mk S b = q ∧ G.Adj a.val b.val
  · obtain ⟨a, ha⟩ := hex
    let bq : Q → B := fun q ↦ (ha q).choose
    have hbq_mk : ∀ q : Q, Quotient.mk S (bq q) = q := fun q ↦ (ha q).choose_spec.1
    have hbq_adj : ∀ q : Q, G.Adj a.val (bq q).val := fun q ↦ (ha q).choose_spec.2
    let KB : Finset V := Finset.univ.image fun q : Q ↦ (bq q).val
    have hbq_inj : Function.Injective (fun q : Q ↦ (bq q).val) := fun q₁ q₂ h ↦ by
      have hb_eq : bq q₁ = bq q₂ := Subtype.ext h
      rw [← hbq_mk q₁, ← hbq_mk q₂, hb_eq]
    have ha_not : a.val ∉ KB := fun hmem ↦ by
      obtain ⟨q, _, hqa⟩ := Finset.mem_image.mp hmem
      exact hAB.disjoint.le_bot ⟨a.property, hqa ▸ (bq q).property⟩
    have hK_cl : G.IsClique ((insert a.val KB : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, KB,
        Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨q₁, _, rfl⟩ <;> rcases hy with rfl | ⟨q₂, _, rfl⟩
      · exact (hxy rfl).elim
      · exact hbq_adj q₂
      · exact (hbq_adj q₁).symm
      · have hqne : q₁ ≠ q₂ := fun h ↦ hxy (congrArg (fun q ↦ (bq q).val) h)
        have hnr : ¬ S.r (bq q₁) (bq q₂) := fun hr ↦ hqne
          ((hbq_mk q₁).symm.trans ((Quotient.sound hr).trans (hbq_mk q₂)))
        change ¬ ¬ (G.induce B).Adj (bq q₁) (bq q₂) at hnr
        rwa [not_not] at hnr
    have hK_card : (insert a.val KB).card = k + 1 := by
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ hbq_inj,
        Finset.card_univ]
    have hk1_le : k + 1 ≤ G.cliqueNum := hK_card ▸ hK_cl.card_le_cliqueNum
    let col : G.Coloring (Option Q) := Coloring.mk
      (fun v ↦ if hv : v ∈ A then none else
        some (Quotient.mk S ⟨v, (hmem_or v).resolve_left hv⟩))
      (fun {u v} huv heq ↦ by
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · exact hA_indep hu hv huv.ne huv
        · simp only [hu, hv, ↓reduceDIte] at heq
          cases heq
        · simp only [hu, hv, ↓reduceDIte] at heq
          cases heq
        · simp only [hu, hv, ↓reduceDIte, Option.some.injEq] at heq
          have hnr : ¬ S.r ⟨u, (hmem_or u).resolve_left hu⟩ ⟨v, (hmem_or v).resolve_left hv⟩ :=
            not_not.mpr huv
          exact hnr (Quotient.exact heq))
    have hcol : G.Colorable (k + 1) := by
      have hcard : Fintype.card (Option Q) = k + 1 := by simp [k]
      exact hcard ▸ col.colorable
    exact hcol.mono hk1_le
  · push Not at hex
    let qa : A → Q := fun a ↦ (hex a).choose
    have hqa : ∀ (a : A) (b : B), Quotient.mk S b = qa a → ¬ G.Adj a.val b.val :=
      fun a ↦ (hex a).choose_spec
    let KB : Finset V := Finset.univ.image fun q : Q ↦ (Quotient.out q).val
    have hout_inj : Function.Injective (fun q : Q ↦ (Quotient.out q).val) := fun q₁ q₂ h ↦ by
      have hout : Quotient.out q₁ = Quotient.out q₂ := Subtype.ext h
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hout]
    have hKB_cl : G.IsClique (KB : Set V) := by
      intro x hx y hy hxy
      simp only [KB, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨q₁, rfl⟩ := hx
      obtain ⟨q₂, rfl⟩ := hy
      have hqne : q₁ ≠ q₂ := fun h ↦ hxy (congrArg (fun q ↦ (Quotient.out q).val) h)
      have hnr : ¬ S.r (Quotient.out q₁) (Quotient.out q₂) := fun hr ↦ hqne
        ((Quotient.out_eq q₁).symm.trans ((Quotient.sound hr).trans (Quotient.out_eq q₂)))
      change ¬ ¬ (G.induce B).Adj (Quotient.out q₁) (Quotient.out q₂) at hnr
      rwa [not_not] at hnr
    have hk_le : k ≤ G.cliqueNum := by
      simpa [KB, Finset.card_image_of_injective _ hout_inj, k] using hKB_cl.card_le_cliqueNum
    let col : G.Coloring Q := Coloring.mk
      (fun v ↦ if hv : v ∈ A then qa ⟨v, hv⟩ else
        Quotient.mk S ⟨v, (hmem_or v).resolve_left hv⟩)
      (fun {u v} huv heq ↦ by
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · exact hA_indep hu hv huv.ne huv
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact hqa ⟨u, hu⟩ ⟨v, (hmem_or v).resolve_left hv⟩ heq.symm huv
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact hqa ⟨v, hv⟩ ⟨u, (hmem_or u).resolve_left hu⟩ heq huv.symm
        · simp only [hu, hv, ↓reduceDIte] at heq
          have hnr : ¬ S.r ⟨u, (hmem_or u).resolve_left hu⟩ ⟨v, (hmem_or v).resolve_left hv⟩ :=
            not_not.mpr huv
          exact hnr (Quotient.exact heq))
    have hcol : G.Colorable k := by
      have hcard : Fintype.card Q = k := rfl
      exact hcard ▸ col.colorable
    exact hcol.mono hk_le

/-- **Berge Perfection of Co-Unipolar Graphs**: every co-unipolar graph on an arbitrary vertex type
is perfect. -/
theorem IsCoUnipolar.isPerfect (hG : G.IsCoUnipolar) : G.IsPerfect := fun S hS ↦ by
  have : Finite S := hS.to_subtype
  exact (hG.induce S).chromaticNumber_eq_cliqueNum

/-- On a finite vertex type, the chromatic number of any generalized split graph equals its clique
number. -/
theorem IsGeneralizedSplit.chromaticNumber_eq_cliqueNum [Finite V]
    (hG : G.IsGeneralizedSplit) : G.chromaticNumber = G.cliqueNum :=
  hG.elim IsUnipolar.chromaticNumber_eq_cliqueNum IsCoUnipolar.chromaticNumber_eq_cliqueNum

/-- **Berge Perfection of Generalized Split Graphs**: every generalized split graph on an arbitrary
vertex type is perfect. -/
theorem IsGeneralizedSplit.isPerfect (hG : G.IsGeneralizedSplit) : G.IsPerfect :=
  hG.elim IsUnipolar.isPerfect IsCoUnipolar.isPerfect

end Perfection

/-! ### 4. Co-Unipolar Edge-Connectivity Dichotomy -/

section Dichotomy

variable {V : Type*} {G : SimpleGraph V}

/-- **Co-Unipolar Dichotomy**: every co-unipolar graph `G` on an arbitrary vertex type is either
bipartite, or has all of its edges in a single connected component (`G.Reachable u₁ u₂` whenever
`G.Adj u₁ v₁` and `G.Adj u₂ v₂`). -/
theorem IsCoUnipolar.isBipartite_or_forall_adj_reachable (hG : G.IsCoUnipolar) :
    G.IsBipartite ∨ ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ → G.Reachable u₁ u₂ := by
  obtain ⟨A, B, hAB⟩ := isUnipolar_iff.mp (isCoUnipolar_iff.mp hG)
  have hA_indep : G.IsIndepSet A := G.isClique_compl.mp hAB.isClique
  have hB_cm : (G.induce B).IsCompleteMultipartite := by
    have hc := hAB.isClusterGraph_induce
    rwa [induce_compl, compl_isClusterGraph_iff] at hc
  by_cases hB_edge : ∃ x₀ y₀ : B, (G.induce B).Adj x₀ y₀
  · right
    obtain ⟨x₀, y₀, hx₀y₀⟩ := hB_edge
    have hB_pre : (G.induce B).Preconnected := by
      have hreach_x₀ : ∀ z : B, (G.induce B).Reachable z x₀ := fun z ↦ by
        by_cases hzx : (G.induce B).Adj z x₀
        · exact hzx.reachable
        · have hzy : (G.induce B).Adj z y₀ := by
            by_contra hzy
            exact hB_cm.trans x₀ z y₀ (fun h ↦ hzx h.symm) hzy hx₀y₀
          exact hzy.reachable.trans hx₀y₀.symm.reachable
      intro x y
      exact (hreach_x₀ x).trans (hreach_x₀ y).symm
    have hB_reach : ∀ ⦃x y : V⦄, x ∈ B → y ∈ B → G.Reachable x y := fun {x y} hx hy ↦
      (hB_pre ⟨x, hx⟩ ⟨y, hy⟩).map (Embedding.induce B).toHom
    have endpoint_in_B : ∀ ⦃u v : V⦄, G.Adj u v → ∃ b ∈ B, G.Reachable u b := fun u v huv ↦ by
      by_cases huB : u ∈ B
      · exact ⟨u, huB, Reachable.rfl⟩
      · have huA : u ∈ A := (hAB.mem_or_mem u).resolve_right huB
        have hvA : v ∉ A := fun hvA ↦ hA_indep huA hvA huv.ne huv
        exact ⟨v, (hAB.mem_or_mem v).resolve_left hvA, huv.reachable⟩
    intro u₁ v₁ u₂ v₂ hadj₁ hadj₂
    obtain ⟨b₁, hb₁, hr₁⟩ := endpoint_in_B hadj₁
    obtain ⟨b₂, hb₂, hr₂⟩ := endpoint_in_B hadj₂
    exact hr₁.trans ((hB_reach hb₁ hb₂).trans hr₂.symm)
  · left
    push Not at hB_edge
    have hB_indep : G.IsIndepSet B := fun x hx y hy _ hadj ↦ hB_edge ⟨x, hx⟩ ⟨y, hy⟩ hadj
    refine IsBipartiteWith.isBipartite ⟨hAB.disjoint, fun v w hvw ↦ ?_⟩
    rcases hAB.mem_or_mem v with hvA | hvB <;> rcases hAB.mem_or_mem w with hwA | hwB
    · exact (hA_indep hvA hwA hvw.ne hvw).elim
    · exact .inl ⟨hvA, hwB⟩
    · exact .inr ⟨hvB, hwA⟩
    · exact (hB_indep hvB hwB hvw.ne hvw).elim

end Dichotomy

/-! ### 5. Concrete Nontrivial Separation Witnesses -/

section Witnesses

/-- Positive witness: `2K₃` (`disjCliques 2 3`) is unipolar. -/
theorem isUnipolar_disjCliques_two_three : (disjCliques 2 3).IsUnipolar :=
  isUnipolar_disjCliques 2 3

private lemma disjCliques_reachable_fst {n l : ℕ} {x y : Fin n × Fin l}
    (hr : (disjCliques n l).Reachable x y) : x.1 = y.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih => exact ((disjCliques_adj n l a b).mp hab).1.trans ih

/-- Negative witness: `2K₃` (`disjCliques 2 3`) is not co-unipolar (witnessing strictness of
unipolarity relative to generalized split graphs and co-unipolarity). -/
theorem not_isCoUnipolar_disjCliques_two_three : ¬ (disjCliques 2 3).IsCoUnipolar := by
  intro h
  rcases h.isBipartite_or_forall_adj_reachable with hb | hreach
  · obtain ⟨c⟩ := hb
    have hinj : Function.Injective (fun j : Fin 3 ↦ c (0, j)) := fun i j hij ↦ by
      by_contra hne
      exact c.valid ((disjCliques_adj 2 3 (0, i) (0, j)).mpr ⟨rfl, hne⟩) hij
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  · have hr := hreach (u₁ := (0, 0)) (v₁ := (0, 1)) (u₂ := (1, 0)) (v₂ := (1, 1))
      (by decide) (by decide)
    exact absurd (disjCliques_reachable_fst hr) (by decide)

/-- Negative witness: `2K₃` (`disjCliques 2 3`) is not a split graph (separating unipolar graphs
from split graphs). -/
theorem not_isSplit_disjCliques_two_three : ¬ (disjCliques 2 3).IsSplit := by
  intro h
  let f : twoK2Graph ↪g disjCliques 2 3 :=
    ⟨⟨fun | .inl i => (0, i.castSucc) | .inr i => (1, i.castSucc),
      by rintro (i | i) (j | j) heq <;> fin_cases i <;> fin_cases j <;> simp_all⟩,
      by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide⟩
  exact h.isEmpty_twoK2Graph_embedding.false f

/-- Positive witness: `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) is co-unipolar. -/
theorem isCoUnipolar_completeBipartite_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsCoUnipolar :=
  (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3)).isCoUnipolar

/-- Negative witness: `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)`) is not unipolar
(separating co-unipolar / bipartite graphs from unipolar graphs). -/
theorem not_isUnipolar_completeBipartite_three_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsUnipolar := by
  rintro ⟨A, B, hAB⟩
  have hleft_le : ∀ i₁ i₂ : Fin 3, Sum.inl i₁ ∈ A → Sum.inl i₂ ∈ A → i₁ = i₂ := by
    intro i₁ i₂ h₁ h₂
    by_contra hne
    have hadj := hAB.isClique h₁ h₂ (fun h ↦ hne (Sum.inl.inj h))
    simp at hadj
  have hright_le : ∀ j₁ j₂ : Fin 3, Sum.inr j₁ ∈ A → Sum.inr j₂ ∈ A → j₁ = j₂ := by
    intro j₁ j₂ h₁ h₂
    by_contra hne
    have hadj := hAB.isClique h₁ h₂ (fun h ↦ hne (Sum.inr.inj h))
    simp at hadj
  have hex_left : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ Sum.inl i₁ ∈ B ∧ Sum.inl i₂ ∈ B := by
    by_contra hno
    push Not at hno
    have h0 := hAB.mem_or_mem (Sum.inl (0 : Fin 3))
    have h1 := hAB.mem_or_mem (Sum.inl (1 : Fin 3))
    have h2 := hAB.mem_or_mem (Sum.inl (2 : Fin 3))
    rcases h0 with h0A | h0B <;> rcases h1 with h1A | h1B <;> rcases h2 with h2A | h2B
    · exact absurd (hleft_le 0 1 h0A h1A) (by decide)
    · exact absurd (hleft_le 0 1 h0A h1A) (by decide)
    · exact absurd (hleft_le 0 2 h0A h2A) (by decide)
    · exact hno 1 2 (by decide) h1B h2B
    · exact absurd (hleft_le 1 2 h1A h2A) (by decide)
    · exact hno 0 2 (by decide) h0B h2B
    · exact hno 0 1 (by decide) h0B h1B
    · exact hno 0 1 (by decide) h0B h1B
  have hex_right : ∃ j : Fin 3, Sum.inr j ∈ B := by
    by_contra hno
    push Not at hno
    have h0 : Sum.inr (0 : Fin 3) ∈ A := (hAB.mem_or_mem (Sum.inr 0)).resolve_right (hno 0)
    have h1 : Sum.inr (1 : Fin 3) ∈ A := (hAB.mem_or_mem (Sum.inr 1)).resolve_right (hno 1)
    exact absurd (hright_le 0 1 h0 h1) (by decide)
  obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := hex_left
  obtain ⟨j, hj⟩ := hex_right
  have h1 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce B).Adj
      ⟨Sum.inl i₁, hi₁⟩ ⟨Sum.inr j, hj⟩ := by simp
  have h2 : ((completeBipartiteGraph (Fin 3) (Fin 3)).induce B).Adj
      ⟨Sum.inr j, hj⟩ ⟨Sum.inl i₂, hi₂⟩ := by simp
  rcases (isClusterGraph_iff_adj_trans.mp hAB.isClusterGraph_induce) h1 h2 with heq | hadj
  · exact hne (Sum.inl.inj (Subtype.mk.inj heq))
  · simp at hadj

/-- Negative witness: `cycleGraph 5` (`C₅`) is not a generalized split graph. -/
theorem not_isGeneralizedSplit_cycleGraph_five : ¬ (cycleGraph 5).IsGeneralizedSplit :=
  fun h ↦ not_isPerfect_cycleGraph_five h.isPerfect

end Witnesses

end SimpleGraph
