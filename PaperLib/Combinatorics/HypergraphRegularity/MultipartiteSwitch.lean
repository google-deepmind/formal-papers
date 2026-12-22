module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteConcentration
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Subgraph Algebra, Star Transformers, and `K_{2, 2}` Switch Transformers

Elementary clique-decomposition closure lemmas, common-neighbor counting above the partite minimum
degree `1 - 1 / (r + 1) + η`, cyclic-shift `(r - 1)`-star transformers, and the `K_{2, 2}` switch
transformer built via Erdős's multipartite blowup lemma.

## Main declarations

* `SimpleGraph.cliqueGraph`, `SimpleGraph.edgeGraph`, `SimpleGraph.finsetStarGraph`,
  `SimpleGraph.finsetStarGraph_univ`: elementary subgraph building blocks.
* `SimpleGraph.HasPureCliqueDecomp`, `SimpleGraph.hasPureCliqueDecomp_iff`: decidability-free
  equivalent of `SimpleGraph.HasCliqueDecomposition`.
* `SimpleGraph.hasPureCliqueDecomp_bot`, `SimpleGraph.hasPureCliqueDecomp_sup_of_disjoint`,
  `SimpleGraph.hasPureCliqueDecomp_finsetSup`: closure under edge-disjoint unions.
* `SimpleGraph.isCliqueDivisibleMultipartite_sdiff`,
  `SimpleGraph.sum_crossDegree_eq_of_isCliqueDivisibleMultipartite`: `K_r`-divisibility helpers.
* `SimpleGraph.card_commonNeighbors_ge`, `SimpleGraph.exists_commonNeighbor_outside`,
  `SimpleGraph.exists_clique_outside`: common-neighbor and greedy clique selection above
  `1 - 1 / (r + 1) + η`.
* `SimpleGraph.exists_switch_transformer`: `K_{2, 2}` switch transformer avoiding a forbidden set.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Subgraph Algebra, Clique Decompositions, and Common Neighbors -/

section SubgraphAlgebra

variable {V : Type*}

/-- Complete graph on the vertex subset `K : Finset V`. -/
def cliqueGraph (K : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ K ∧ v ∈ K
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `cliqueGraph K`. -/
@[simp] lemma cliqueGraph_adj {K : Finset V} {u v : V} :
    (cliqueGraph K).Adj u v ↔ u ≠ v ∧ u ∈ K ∧ v ∈ K := Iff.rfl

/-- `cliqueGraph K ≤ G` iff `K` is a clique in `G`. -/
lemma cliqueGraph_le_iff {G : SimpleGraph V} {K : Finset V} :
    cliqueGraph K ≤ G ↔ G.IsClique (K : Set V) := by
  constructor
  · intro h u hu v hv huv
    exact h ⟨huv, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv⟩
  · intro h u v ⟨huv, hu, hv⟩
    exact h (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv

/-- Single-edge graph on `{u, v}` (empty if `u = v`). -/
def edgeGraph (u v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `edgeGraph u v`. -/
@[simp] lemma edgeGraph_adj {u v a b : V} :
    (edgeGraph u v).Adj a b ↔ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := Iff.rfl

/-- `edgeGraph u v ≤ G` when `G.Adj u v`. -/
lemma edgeGraph_le_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    edgeGraph u v ≤ G := by
  intro a b ⟨_, hab⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- Star graph from center `u` to leaves `S : Finset V`. -/
def finsetStarGraph (u : V) (S : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a = u ∧ b ∈ S) ∨ (b = u ∧ a ∈ S))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `finsetStarGraph u S`. -/
@[simp, grind =] lemma finsetStarGraph_adj {u a b : V} {S : Finset V} :
    (finsetStarGraph u S).Adj a b ↔ a ≠ b ∧ ((a = u ∧ b ∈ S) ∨ (b = u ∧ a ∈ S)) := Iff.rfl

/-- Over a finite vertex type, `finsetStarGraph u Finset.univ` coincides with `starGraph u`. -/
@[simp] lemma finsetStarGraph_univ [Fintype V] (u : V) :
    finsetStarGraph u Finset.univ = starGraph u := by
  ext a b
  simp

/-- `finsetStarGraph u S ≤ G` when `u` is adjacent to every vertex in `S`. -/
lemma finsetStarGraph_le_of_adj {G : SimpleGraph V} {u : V} {S : Finset V}
    (h : ∀ v ∈ S, G.Adj u v) : finsetStarGraph u S ≤ G := by
  intro a b ⟨_, hab⟩
  rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · exact h b hb
  · exact (h a ha).symm

/-- Adjacency characterization for a finite supremum of simple graphs. -/
lemma finsetSup_adj {ι : Type*} (s : Finset ι) (f : ι → SimpleGraph V) (u v : V) :
    (s.sup f).Adj u v ↔ ∃ a ∈ s, (f a).Adj u v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert, sup_adj, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Disjointness of two simple graphs expressed via adjacency. -/
lemma disjoint_iff_not_adj {G₁ G₂ : SimpleGraph V} :
    Disjoint G₁ G₂ ↔ ∀ u v, ¬ (G₁.Adj u v ∧ G₂.Adj u v) := by
  rw [disjoint_iff, SimpleGraph.ext_iff]
  constructor
  · intro h u v ⟨h1, h2⟩
    have := congrFun (congrFun h u) v
    simp only [inf_adj, bot_adj, eq_iff_iff, iff_false] at this
    exact this ⟨h1, h2⟩
  · intro h
    ext u v
    simp only [inf_adj, bot_adj, iff_false]
    exact h u v

/-- A graph `H₁` whose every edge touches `W` is disjoint from any graph `H₂` avoiding `W`. -/
lemma disjoint_of_edge_touch_disjoint {H₁ H₂ : SimpleGraph V} {W : Finset V}
    (h1 : ∀ u v, H₁.Adj u v → u ∈ W ∨ v ∈ W)
    (h2 : ∀ u v, H₂.Adj u v → u ∉ W ∧ v ∉ W) : Disjoint H₁ H₂ :=
  disjoint_iff_not_adj.mpr fun u v ⟨ha, hb⟩ ↦ by
    rcases h1 u v ha with hu | hv
    · exact (h2 u v hb).1 hu
    · exact (h2 u v hb).2 hv

/-- Cross-degree of a graph difference `G \ H` when `H ≤ G`. -/
lemma crossDegree_sdiff_of_le {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G \ H).Adj] (hHG : H ≤ G) (S : Finset V) (v : V) :
    (G \ H).crossDegree S v = G.crossDegree S v - H.crossDegree S v := by
  classical
  have hsub : H.crossNeighbors S v ⊆ G.crossNeighbors S v := fun u hu ↦ by
    rw [mem_crossNeighbors_iff] at hu ⊢
    exact ⟨hu.1, hHG hu.2⟩
  have heq : (G \ H).crossNeighbors S v = G.crossNeighbors S v \ H.crossNeighbors S v := by
    ext u
    simp only [mem_crossNeighbors_iff, Finset.mem_sdiff, sdiff_adj]
    tauto
  rw [crossDegree_def, crossDegree_def, crossDegree_def, heq,
    Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- Cross-degree of an edge-disjoint graph union `G₁ ⊔ G₂`. -/
lemma crossDegree_sup_of_disjoint {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊔ G₂).Adj] (hd : Disjoint G₁ G₂)
    (S : Finset V) (v : V) :
    (G₁ ⊔ G₂).crossDegree S v = G₁.crossDegree S v + G₂.crossDegree S v := by
  classical
  have hnot := disjoint_iff_not_adj.mp hd
  have hdisj : Disjoint (G₁.crossNeighbors S v) (G₂.crossNeighbors S v) :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦
      hnot v u ⟨(G₁.mem_crossNeighbors_iff S v u).mp h1 |>.2,
        (G₂.mem_crossNeighbors_iff S v u).mp h2 |>.2⟩
  have heq : (G₁ ⊔ G₂).crossNeighbors S v =
      G₁.crossNeighbors S v ∪ G₂.crossNeighbors S v := by
    ext u
    simp only [mem_crossNeighbors_iff, Finset.mem_union, sup_adj]
    tauto
  rw [crossDegree_def, crossDegree_def, crossDegree_def, heq, Finset.card_union_of_disjoint hdisj]

/-- Double-counting symmetry: `∑ v ∈ A, G.crossDegree B v = ∑ u ∈ B, G.crossDegree A u`. -/
lemma sum_crossDegree_symm (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ v ∈ A, G.crossDegree B v = ∑ u ∈ B, G.crossDegree A u := by
  have h1 : ∀ v ∈ A, G.crossDegree B v = ∑ u ∈ B, if G.Adj v u then 1 else 0 := fun v _ ↦ by
    rw [crossDegree_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext u; simp [mem_crossNeighbors_iff]) fun _ _ ↦ rfl
  have h2 : ∀ u ∈ B, G.crossDegree A u = ∑ v ∈ A, if G.Adj v u then 1 else 0 := fun u _ ↦ by
    rw [crossDegree_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [mem_crossNeighbors_iff, adj_comm]) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Decidability-free predicate for an integral `K_r`-decomposition of `G`. -/
def HasPureCliqueDecomp (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ 𝒯 : Finset (Finset V),
    (∀ K ∈ 𝒯, G.IsNClique r K) ∧
    (∀ u v, G.Adj u v → ∃! K, K ∈ 𝒯 ∧ u ∈ K ∧ v ∈ K)

/-- Definitional characterization of `G.HasPureCliqueDecomp r`. -/
lemma hasPureCliqueDecomp_iff {G : SimpleGraph V} {r : ℕ} :
    G.HasPureCliqueDecomp r ↔
      ∃ 𝒯 : Finset (Finset V),
        (∀ K ∈ 𝒯, G.IsNClique r K) ∧
        (∀ u v, G.Adj u v → ∃! K, K ∈ 𝒯 ∧ u ∈ K ∧ v ∈ K) := Iff.rfl

/-- Bridge between `HasPureCliqueDecomp` and `HasCliqueDecomposition`. -/
theorem hasPureCliqueDecomp_iff_hasCliqueDecomposition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} :
    G.HasPureCliqueDecomp r ↔ G.HasCliqueDecomposition r := by
  rw [hasPureCliqueDecomp_iff, hasCliqueDecomposition_iff]
  constructor
  · rintro ⟨𝒯, hcl, hcov⟩
    refine ⟨𝒯, fun K hK ↦ mem_cliqueFinset_iff.mpr (hcl K hK), fun e he ↦ ?_⟩
    induction e with | _ u v =>
    have hadj : G.Adj u v := by simpa using he
    rcases hcov u v hadj with ⟨K₀, ⟨hK₀, hu, hv⟩, huniq⟩
    exact ⟨K₀, ⟨hK₀, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hu) (· ▸ hv)⟩,
      fun K ⟨hK, heK⟩ ↦ huniq K ⟨hK, heK u (Sym2.mem_mk_left _ _),
        heK v (Sym2.mem_mk_right _ _)⟩⟩
  · rintro ⟨𝒯, hcl, hcov⟩
    refine ⟨𝒯, fun K hK ↦ mem_cliqueFinset_iff.mp (hcl K hK), fun u v hadj ↦ ?_⟩
    rcases hcov s(u, v) (mem_edgeFinset.mpr hadj) with ⟨K₀, ⟨hK₀, he₀⟩, huniq⟩
    exact ⟨K₀, ⟨hK₀, he₀ u (Sym2.mem_mk_left _ _), he₀ v (Sym2.mem_mk_right _ _)⟩,
      fun K ⟨hK, hu, hv⟩ ↦ huniq K ⟨hK, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ hu) (· ▸ hv)⟩⟩

/-- The empty graph `⊥` has a pure `K_r`-decomposition. -/
theorem hasPureCliqueDecomp_bot (r : ℕ) :
    (⊥ : SimpleGraph V).HasPureCliqueDecomp r :=
  ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ h ↦ h.elim⟩

/-- `cliqueGraph K` has a pure `K_r`-decomposition when `K.card = r`. -/
theorem hasPureCliqueDecomp_cliqueGraph {r : ℕ} {K : Finset V} (hK : K.card = r) :
    (cliqueGraph K).HasPureCliqueDecomp r :=
  ⟨{K}, fun K' hK' ↦ by
      rcases Finset.mem_singleton.mp hK' with rfl; exact ⟨cliqueGraph_le_iff.mp le_rfl, hK⟩,
    fun _ _ hadj ↦ ⟨K, ⟨Finset.mem_singleton_self K, hadj.2.1, hadj.2.2⟩,
      fun _ ⟨hK', _⟩ ↦ Finset.mem_singleton.mp hK'⟩⟩

/-- Edge-disjoint union of two `K_r`-decomposable graphs is `K_r`-decomposable. -/
theorem hasPureCliqueDecomp_sup_of_disjoint {r : ℕ} {G₁ G₂ : SimpleGraph V}
    (h₁ : G₁.HasPureCliqueDecomp r) (h₂ : G₂.HasPureCliqueDecomp r)
    (hd : Disjoint G₁ G₂) : (G₁ ⊔ G₂).HasPureCliqueDecomp r := by
  classical
  rcases h₁ with ⟨𝒯₁, hcl₁, hcov₁⟩
  rcases h₂ with ⟨𝒯₂, hcl₂, hcov₂⟩
  have hnot := disjoint_iff_not_adj.mp hd
  refine ⟨𝒯₁ ∪ 𝒯₂, fun K hK ↦ ?_, fun u v hadj ↦ ?_⟩
  · rcases Finset.mem_union.mp hK with hK1 | hK2
    · exact ⟨(hcl₁ K hK1).isClique.mono le_sup_left, (hcl₁ K hK1).card_eq⟩
    · exact ⟨(hcl₂ K hK2).isClique.mono le_sup_right, (hcl₂ K hK2).card_eq⟩
  · rcases hadj with h1 | h2
    · rcases hcov₁ u v h1 with ⟨K₀, ⟨hK₀, hu, hv⟩, huniq⟩
      refine ⟨K₀, ⟨Finset.mem_union_left _ hK₀, hu, hv⟩, fun K ⟨hK, huK, hvK⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp hK with hK1 | hK2
      · exact huniq K ⟨hK1, huK, hvK⟩
      · exact (hnot u v ⟨h1, (hcl₂ K hK2).isClique huK hvK h1.ne⟩).elim
    · rcases hcov₂ u v h2 with ⟨K₀, ⟨hK₀, hu, hv⟩, huniq⟩
      refine ⟨K₀, ⟨Finset.mem_union_right _ hK₀, hu, hv⟩, fun K ⟨hK, huK, hvK⟩ ↦ ?_⟩
      rcases Finset.mem_union.mp hK with hK1 | hK2
      · exact (hnot u v ⟨(hcl₁ K hK1).isClique huK hvK h2.ne, h2⟩).elim
      · exact huniq K ⟨hK2, huK, hvK⟩

/-- Pairwise edge-disjoint finite supremum of `K_r`-decomposable graphs is `K_r`-decomposable. -/
theorem hasPureCliqueDecomp_finsetSup {ι : Type*} {r : ℕ} (s : Finset ι)
    (f : ι → SimpleGraph V)
    (hdec : ∀ a ∈ s, (f a).HasPureCliqueDecomp r)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    (s.sup f).HasPureCliqueDecomp r := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasPureCliqueDecomp_bot (V := V) r
  | insert a t ha ih =>
    rw [Finset.sup_insert]
    have hdisj_at : Disjoint (f a) (t.sup f) :=
      Finset.disjoint_sup_right.mpr fun b hb ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
    exact hasPureCliqueDecomp_sup_of_disjoint
      (hdec a (Finset.mem_insert_self a t))
      (ih (fun b hb ↦ hdec b (Finset.mem_insert_of_mem hb))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))))
      hdisj_at

/-- Difference of two `K_r`-divisible `r`-partite graphs (`H ≤ G`) is `K_r`-divisible. -/
theorem isCliqueDivisibleMultipartite_sdiff [Fintype V] [DecidableEq V]
    {r : ℕ} {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G \ H).Adj] {P : Fin r → Finset V} (hHG : H ≤ G)
    (hG : G.IsCliqueDivisibleMultipartite P) (hH : H.IsCliqueDivisibleMultipartite P) :
    (G \ H).IsCliqueDivisibleMultipartite P := by
  rw [isCliqueDivisibleMultipartite_iff] at hG hH ⊢
  refine ⟨⟨hG.1.1, hG.1.2.1, fun i u hu v hv hadj ↦ hG.1.2.2 i u hu v hv hadj.1⟩,
    fun i j k hij hik v hv ↦ ?_⟩
  rw [crossDegree_sdiff_of_le hHG, crossDegree_sdiff_of_le hHG,
    hG.2 i j k hij hik v hv, hH.2 i j k hij hik v hv]

/-- In a `K_r`-divisible `r`-partite graph with `3 ≤ r`, every pair of distinct parts has the same
number of cross edges. -/
theorem sum_crossDegree_eq_of_isCliqueDivisibleMultipartite [Fintype V] [DecidableEq V]
    {r : ℕ} (_hr : 3 ≤ r) {G : SimpleGraph V} [DecidableRel G.Adj] {P : Fin r → Finset V}
    (hG : G.IsCliqueDivisibleMultipartite P) {i₁ j₁ i₂ j₂ : Fin r}
    (h1 : i₁ ≠ j₁) (h2 : i₂ ≠ j₂) :
    ∑ v ∈ P i₁, G.crossDegree (P j₁) v = ∑ v ∈ P i₂, G.crossDegree (P j₂) v := by
  have hsame : ∀ a b c : Fin r, a ≠ b → a ≠ c →
      ∑ v ∈ P a, G.crossDegree (P b) v = ∑ v ∈ P a, G.crossDegree (P c) v :=
    fun a b c hab hac ↦ Finset.sum_congr rfl fun v hv ↦ hG.2 a b c hab hac v hv
  by_cases hi : i₁ = i₂
  · subst hi; exact hsame i₁ j₁ j₂ h1 h2
  · by_cases hij : j₁ = i₂
    · subst hij
      rw [sum_crossDegree_symm G (P i₁) (P j₁)]
      exact hsame j₁ i₁ j₂ h1.symm h2
    · calc ∑ v ∈ P i₁, G.crossDegree (P j₁) v
          = ∑ v ∈ P i₁, G.crossDegree (P i₂) v := hsame i₁ j₁ i₂ h1 hi
        _ = ∑ v ∈ P i₂, G.crossDegree (P i₁) v := sum_crossDegree_symm G (P i₁) (P i₂)
        _ = ∑ v ∈ P i₂, G.crossDegree (P j₂) v := hsame i₂ i₁ j₂ (Ne.symm hi) h2

end SubgraphAlgebra

section CommonNeighbors

/-- At partite minimum degree `(1 - 1 / (r + 1) + η) * n`, any `≤ r + 1` vertices outside part `k`
have at least `(η / 2) * n` common neighbors in `multipartitePart r n k \ F` whenever
`#(F ∩ multipartitePart r n k) ≤ (η / 2) * n`. -/
theorem card_commonNeighbors_ge {r n : ℕ} (hr : 3 ≤ r) {η : ℝ} (_hη : 0 < η) (hn : 0 < n)
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    (hmin : (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (k : Fin r) (F S : Finset (Fin r × Fin n))
    (hF : ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ))
    (hScard : S.card ≤ r + 1) (hSout : ∀ u ∈ S, u.1 ≠ k) :
    (η / 2) * (n : ℝ) ≤
      (((multipartitePart r n k \ F).filter (fun w ↦ ∀ u ∈ S, G.Adj u w)).card : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle_n : (G.multipartiteMinDegree (multipartitePart r n) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast G.multipartiteMinDegree_le_of_card_eq (card_multipartitePart r n)
  have hη_le : η ≤ 1 / ((r : ℝ) + 1) := by
    have : (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤ 1 * (n : ℝ) := by linarith
    linarith [le_of_mul_le_mul_right this hnR]
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  let Pk := multipartitePart r n k
  let Good := (Pk \ F).filter (fun w ↦ ∀ u ∈ S, G.Adj u w)
  let Bad := (F ∩ Pk) ∪ S.biUnion (fun u ↦ Pk \ G.crossNeighbors Pk u)
  have hcov : Pk \ Good ⊆ Bad := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwG⟩
    by_cases hwF : w ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hwF, hwP⟩)
    · refine Finset.mem_union_right _ ?_
      have hnot : ¬ ∀ u ∈ S, G.Adj u w := fun hall ↦
        hwG (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwP, hwF⟩, hall⟩)
      push Not at hnot
      rcases hnot with ⟨u, huS, hnotadj⟩
      exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_sdiff.mpr
        ⟨hwP, fun hm ↦ hnotadj ((G.mem_crossNeighbors_iff Pk u w).mp hm).2⟩⟩
  have hGood_sub : Good ⊆ Pk := fun w hw ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
  have hcard_sdiff : Pk.card = Good.card + (Pk \ Good).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hGood_sub]
    have hle := Finset.card_le_card hGood_sub
    omega
  have hBad_card : (Bad.card : ℝ) ≤
      ((F ∩ Pk).card : ℝ) + ∑ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ) := by
    have h1 : Bad.card ≤ (F ∩ Pk).card + (S.biUnion (fun u ↦ Pk \ G.crossNeighbors Pk u)).card :=
      Finset.card_union_le _ _
    have h2 : (S.biUnion (fun u ↦ Pk \ G.crossNeighbors Pk u)).card ≤
        ∑ u ∈ S, (Pk \ G.crossNeighbors Pk u).card := Finset.card_biUnion_le
    have h3 : Bad.card ≤ (F ∩ Pk).card + ∑ u ∈ S, (Pk \ G.crossNeighbors Pk u).card :=
      le_trans h1 (Nat.add_le_add_left h2 _)
    exact_mod_cast h3
  have hdeg_ge : ∀ u ∈ S, (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤ (G.crossDegree Pk u : ℝ) := by
    intro u hu
    have hmind : G.multipartiteMinDegree (multipartitePart r n) ≤ G.crossDegree Pk u := by
      have hle := (G.le_multipartiteMinDegree_iff_of_card_eq (by omega)
        (card_multipartitePart r n)
        (G.multipartiteMinDegree_le_of_card_eq (card_multipartitePart r n))).mp le_rfl
      exact hle u.1 k (hSout u hu) u (mem_multipartitePart_iff.mpr rfl)
    exact hmin.trans (by exact_mod_cast hmind)
  have hnonnb_le : ∀ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ) ≤
      (1 / ((r : ℝ) + 1) - η) * (n : ℝ) := by
    intro u hu
    have hsub : G.crossNeighbors Pk u ⊆ Pk := fun w hw ↦ ((G.mem_crossNeighbors_iff Pk u w).mp hw).1
    have hcard_sub : (Pk \ G.crossNeighbors Pk u).card + G.crossDegree Pk u = n := by
      rw [crossDegree_def, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      have hle := Finset.card_le_card hsub
      have hPk : Pk.card = n := card_multipartitePart r n k
      omega
    have hcast : ((Pk \ G.crossNeighbors Pk u).card : ℝ) + (G.crossDegree Pk u : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard_sub
    linarith [hdeg_ge u hu]
  have hsum_le : ∑ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ) ≤
      ((r : ℝ) + 1) * ((1 / ((r : ℝ) + 1) - η) * (n : ℝ)) := by
    calc ∑ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ)
        ≤ ∑ _u ∈ S, ((1 / ((r : ℝ) + 1) - η) * (n : ℝ)) := Finset.sum_le_sum hnonnb_le
      _ = (S.card : ℝ) * ((1 / ((r : ℝ) + 1) - η) * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) * ((1 / ((r : ℝ) + 1) - η) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hScard)
            (mul_nonneg (sub_nonneg.mpr hη_le) hnR.le)
  have hcancel : ((r : ℝ) + 1) * (1 / ((r : ℝ) + 1) - η) = 1 - ((r : ℝ) + 1) * η := by
    field_simp
  have hsum_le' : ∑ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ) ≤
      (1 - ((r : ℝ) + 1) * η) * (n : ℝ) := by
    calc ∑ u ∈ S, ((Pk \ G.crossNeighbors Pk u).card : ℝ)
        ≤ ((r : ℝ) + 1) * ((1 / ((r : ℝ) + 1) - η) * (n : ℝ)) := hsum_le
      _ = (1 - ((r : ℝ) + 1) * η) * (n : ℝ) := by rw [← mul_assoc, hcancel]
  have hcov_card : ((Pk \ Good).card : ℝ) ≤ (Bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hcov
  have hPk_card : (Pk.card : ℝ) = (n : ℝ) := by exact_mod_cast card_multipartitePart r n k
  have hsplit : (n : ℝ) = (Good.card : ℝ) + ((Pk \ Good).card : ℝ) := by
    rw [← hPk_card]; exact_mod_cast hcard_sdiff
  have hr_ge : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

/-- Existence of a single common neighbor outside `F` when `(η / 2) * n ≥ 1`. -/
lemma exists_commonNeighbor_outside {r n : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η)
    (hn : 1 ≤ (η / 2) * (n : ℝ))
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    (hmin : (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (k : Fin r) (F S : Finset (Fin r × Fin n))
    (hF : ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ))
    (hScard : S.card ≤ r + 1) (hSout : ∀ u ∈ S, u.1 ≠ k) :
    ∃ w ∈ multipartitePart r n k \ F, ∀ u ∈ S, G.Adj u w := by
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h0
    simp at hn; linarith
  have hge := card_commonNeighbors_ge hr hη hn_pos hmin k F S hF hScard hSout
  have hpos : 0 < ((multipartitePart r n k \ F).filter (fun w ↦ ∀ u ∈ S, G.Adj u w)).card := by
    have : (0 : ℝ) <
        (((multipartitePart r n k \ F).filter (fun w ↦ ∀ u ∈ S, G.Adj u w)).card : ℝ) := by
      linarith
    exact_mod_cast this
  rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
  exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩

/-- Greedily picks a fresh clique on parts `I : Finset (Fin r)` outside `F` adjacent to all
vertices in `S`, provided `S.card + I.card ≤ r + 2` and `S` avoids `I`. -/
lemma exists_clique_outside {r n : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η)
    (hn : 1 ≤ (η / 2) * (n : ℝ))
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    (hmin : (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
      (G.multipartiteMinDegree (multipartitePart r n) : ℝ))
    (F : Finset (Fin r × Fin n))
    (hF : ∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ))
    (I : Finset (Fin r)) (S : Finset (Fin r × Fin n))
    (hSI : S.card + I.card ≤ r + 2) (hSout : ∀ u ∈ S, u.1 ∉ I) :
    ∃ f : Fin r → Fin r × Fin n,
      (∀ k ∈ I, f k ∈ multipartitePart r n k \ F) ∧
      (∀ k ∈ I, ∀ u ∈ S, G.Adj u (f k)) ∧
      (∀ k₁ ∈ I, ∀ k₂ ∈ I, k₁ ≠ k₂ → G.Adj (f k₁) (f k₂)) := by
  induction I using Finset.induction generalizing S with
  | empty =>
    refine ⟨fun k ↦ (k, ⟨0, by
      by_contra h0; push Not at h0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h0
      simp at hn; linarith⟩), by simp, by simp, by simp⟩
  | insert a t ha ih =>
    have hcard_ins : (insert a t).card = t.card + 1 := Finset.card_insert_of_notMem ha
    have hS_le : S.card ≤ r + 1 := by omega
    have hSa : ∀ u ∈ S, u.1 ≠ a := fun u hu h ↦ hSout u hu (h ▸ Finset.mem_insert_self a t)
    obtain ⟨wa, hwa_mem, hwa_adj⟩ :=
      exists_commonNeighbor_outside hr hη hn hmin a F S (hF a) hS_le hSa
    have hwa_part : wa.1 = a := mem_multipartitePart_iff.mp (Finset.mem_sdiff.mp hwa_mem).1
    have hS'_card : (insert wa S).card + t.card ≤ r + 2 := by
      have := Finset.card_insert_le wa S; omega
    have hS'_out : ∀ u ∈ insert wa S, u.1 ∉ t := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huS
      · rwa [hwa_part]
      · exact fun hut ↦ hSout u huS (Finset.mem_insert_of_mem hut)
    obtain ⟨f, hf_mem, hf_S, hf_cl⟩ := ih (insert wa S) hS'_card hS'_out
    refine ⟨Function.update f a wa, fun k hk ↦ ?_, fun k hk u hu ↦ ?_,
      fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hk with hka | hkt
      · subst hka; simpa using hwa_mem
      · have hka : k ≠ a := fun h ↦ ha (h ▸ hkt)
        simpa [Function.update, hka] using hf_mem k hkt
    · rcases Finset.mem_insert.mp hk with hka | hkt
      · subst hka; simpa using hwa_adj u hu
      · have hka : k ≠ a := fun h ↦ ha (h ▸ hkt)
        simpa [Function.update, hka] using hf_S k hkt u (Finset.mem_insert_of_mem hu)
    · rcases Finset.mem_insert.mp hk₁ with h1a | hk₁t <;>
        rcases Finset.mem_insert.mp hk₂ with h2a | hk₂t
      · exact (hne (h1a.trans h2a.symm)).elim
      · have hne2 : k₂ ≠ a := fun h ↦ ha (h ▸ hk₂t)
        rw [h1a]
        simpa [Function.update, hne2] using hf_S k₂ hk₂t wa (Finset.mem_insert_self wa S)
      · have hne1 : k₁ ≠ a := fun h ↦ ha (h ▸ hk₁t)
        rw [h2a]
        simpa [Function.update, hne1] using (hf_S k₁ hk₁t wa (Finset.mem_insert_self wa S)).symm
      · have hne1 : k₁ ≠ a := fun h ↦ ha (h ▸ hk₁t)
        have hne2 : k₂ ≠ a := fun h ↦ ha (h ▸ hk₂t)
        simpa [Function.update, hne1, hne2] using hf_cl k₁ hk₁t k₂ hk₂t hne

end CommonNeighbors

/-! ### Section 2: Cyclic-Shift Star Transformer and `K_{2, 2}` Switch Transformer -/

section StarAndSwitch

/-- Cyclic-shift star transformer for `r = m + 1` (`2 ≤ m`): given `u₁ ≠ u₂` and a grid
`g : Fin m → Fin m → V` of pairwise distinct vertices (with `g j 0 = x j`) having all required
edges in `G` (no internal edges of `X = {g j 0}` required), builds `T ≤ G` whose every edge
touches `W = {g j a | a ≠ 0}`, disjoint from `finsetStarGraph u₁ X` and `finsetStarGraph u₂ X`,
such that both `finsetStarGraph u₁ X ⊔ T` and `finsetStarGraph u₂ X ⊔ T` admit pure
`K_{m + 1}`-decompositions. -/
private theorem exists_star_transformer {V : Type*} [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {G : SimpleGraph V} {u₁ u₂ : V} (hu : u₁ ≠ u₂)
    (g : Fin m → Fin m → V)
    (hginj : ∀ j₁ a₁ j₂ a₂, g j₁ a₁ = g j₂ a₂ → j₁ = j₂ ∧ a₁ = a₂)
    (hgu₁ : ∀ j a, g j a ≠ u₁) (hgu₂ : ∀ j a, g j a ≠ u₂)
    (hadj_u₁ : ∀ j a, a.val ≠ 0 → G.Adj u₁ (g j a))
    (hadj_u₂ : ∀ j a, a.val ≠ 0 → G.Adj u₂ (g j a))
    (hadj_g : ∀ j₁ j₂ a₁ a₂, j₁ ≠ j₂ → (a₁.val ≠ 0 ∨ a₂.val ≠ 0) → G.Adj (g j₁ a₁) (g j₂ a₂)) :
    let X : Finset V := Finset.univ.image (fun j : Fin m ↦ g j ⟨0, by omega⟩)
    let W : Finset V :=
      ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.2.val ≠ 0)).image
        (fun p ↦ g p.1 p.2)
    ∃ T : SimpleGraph V,
      T ≤ G ∧
      (∀ a b, T.Adj a b → (a ∈ W ∨ b ∈ W) ∧ (a ∈ W ∨ a = u₁ ∨ a = u₂ ∨ a ∈ X) ∧
        (b ∈ W ∨ b = u₁ ∨ b = u₂ ∨ b ∈ X)) ∧
      Disjoint T (finsetStarGraph u₁ X) ∧
      Disjoint T (finsetStarGraph u₂ X) ∧
      (finsetStarGraph u₁ X ⊔ T).HasPureCliqueDecomp (m + 1) ∧
      (finsetStarGraph u₂ X ⊔ T).HasPureCliqueDecomp (m + 1) := by
  have hm_pos : 0 < m := by omega
  let z0 : Fin m := ⟨0, hm_pos⟩
  let X : Finset V := Finset.univ.image (fun j : Fin m ↦ g j z0)
  let W : Finset V :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.2.val ≠ 0)).image
      (fun p ↦ g p.1 p.2)
  let C1 (a : Fin m) : Finset V := Finset.univ.image (fun j : Fin m ↦ g j a)
  let C2 (b : Fin m) : Finset V :=
    Finset.univ.image (fun j : Fin m ↦ g j ⟨(b.val + j.val) % m, Nat.mod_lt _ hm_pos⟩)
  let K1 (u : V) (a : Fin m) : Finset V := insert u (C1 a)
  let K2 (u : V) (b : Fin m) : Finset V := insert u (C2 b)
  let A_nz : Finset (Fin m) := Finset.univ.filter (fun a : Fin m ↦ a.val ≠ 0)
  have hC1_card : ∀ a, (C1 a).card = m := fun a ↦ by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (hginj j₁ a j₂ a h).1),
      Finset.card_univ, Fintype.card_fin]
  have hC2_card : ∀ b, (C2 b).card = m := fun b ↦ by
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ (hginj _ _ _ _ h).1),
      Finset.card_univ, Fintype.card_fin]
  have hK1_card : ∀ u, (∀ j a, g j a ≠ u) → ∀ a, (K1 u a).card = m + 1 := fun u hgu a ↦ by
    rw [Finset.card_insert_of_notMem (by simp [C1, hgu]), hC1_card]
  have hK2_card : ∀ u, (∀ j a, g j a ≠ u) → ∀ b, (K2 u b).card = m + 1 := fun u hgu b ↦ by
    rw [Finset.card_insert_of_notMem (by simp [C2, hgu]), hC2_card]
  let G_int : SimpleGraph V :=
    (A_nz.sup fun a ↦ cliqueGraph (C1 a)) ⊔ (Finset.univ.sup fun b ↦ cliqueGraph (C2 b))
  let T : SimpleGraph V := finsetStarGraph u₁ W ⊔ finsetStarGraph u₂ W ⊔ G_int
  have hmemW : ∀ v, v ∈ W ↔ ∃ j a : Fin m, a.val ≠ 0 ∧ g j a = v := fun v ↦ by
    simp only [W, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists]
  have hmemX : ∀ v, v ∈ X ↔ ∃ j : Fin m, g j z0 = v := fun v ↦ by
    simp only [X, Finset.mem_image, Finset.mem_univ, true_and]
  have hmemWX : ∀ j a : Fin m, g j a ∈ W ∨ g j a ∈ X := fun j a ↦ by
    by_cases ha : a.val = 0
    · exact Or.inr ((hmemX _).mpr ⟨j, by congr 1; exact Fin.ext ha.symm⟩)
    · exact Or.inl ((hmemW _).mpr ⟨j, a, ha, rfl⟩)
  have hmod_cancel : ∀ (b j₁ j₂ : Fin m), (b.val + j₁.val) % m = (b.val + j₂.val) % m →
      j₁ = j₂ := by
    intro b j₁ j₂ h
    have hb := b.isLt; have h1 := j₁.isLt; have h2 := j₂.isLt
    by_cases c1 : b.val + j₁.val < m <;> by_cases c2 : b.val + j₂.val < m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h; exact Fin.ext (by omega)
    · have hlt2 : b.val + j₂.val - m < m := by omega
      have hm2 : (b.val + j₂.val) % m = b.val + j₂.val - m := by
        rw [← Nat.mod_eq_of_lt hlt2, ← Nat.add_mod_right (b.val + j₂.val - m) m]
        congr 1; omega
      rw [Nat.mod_eq_of_lt c1, hm2] at h; exact Fin.ext (by omega)
    · have hlt1 : b.val + j₁.val - m < m := by omega
      have hm1 : (b.val + j₁.val) % m = b.val + j₁.val - m := by
        rw [← Nat.mod_eq_of_lt hlt1, ← Nat.add_mod_right (b.val + j₁.val - m) m]
        congr 1; omega
      rw [hm1, Nat.mod_eq_of_lt c2] at h; exact Fin.ext (by omega)
    · have hlt1 : b.val + j₁.val - m < m := by omega
      have hlt2 : b.val + j₂.val - m < m := by omega
      have hm1 : (b.val + j₁.val) % m = b.val + j₁.val - m := by
        rw [← Nat.mod_eq_of_lt hlt1, ← Nat.add_mod_right (b.val + j₁.val - m) m]
        congr 1; omega
      have hm2 : (b.val + j₂.val) % m = b.val + j₂.val - m := by
        rw [← Nat.mod_eq_of_lt hlt2, ← Nat.add_mod_right (b.val + j₂.val - m) m]
        congr 1; omega
      rw [hm1, hm2] at h; exact Fin.ext (by omega)
  have hex_b : ∀ j a : Fin m, ∃! b : Fin m, (b.val + j.val) % m = a.val := by
    intro j a
    let b₀ : Fin m := ⟨(a.val + m - j.val) % m, Nat.mod_lt _ hm_pos⟩
    have hb₀ : (b₀.val + j.val) % m = a.val := by
      dsimp only [b₀]
      rw [Nat.mod_add_mod, show a.val + m - j.val + j.val = a.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    refine ⟨b₀, hb₀, fun b hb ↦ ?_⟩
    have hcomm : (j.val + b.val) % m = (j.val + b₀.val) % m := by
      rw [Nat.add_comm j.val b.val, Nat.add_comm j.val b₀.val, hb, hb₀]
    exact hmod_cancel j b b₀ hcomm
  have hdecomp_side : ∀ u v : V, u ≠ v → (∀ j a, g j a ≠ u) → (∀ j a, g j a ≠ v) →
      (finsetStarGraph u X ⊔
        (finsetStarGraph u W ⊔ finsetStarGraph v W ⊔ G_int)).HasPureCliqueDecomp (m + 1) := by
    intro u v huv hgu hgv
    have hdisj_C1 : Set.PairwiseDisjoint (A_nz : Set (Fin m)) (fun a ↦ cliqueGraph (K1 v a)) := by
      intro a₁ _ a₂ _ hne
      refine disjoint_iff_not_adj.mpr fun p q ⟨hp, hq⟩ ↦ ?_
      rcases Finset.mem_insert.mp hp.2.1 with rfl | hp1 <;>
        rcases Finset.mem_insert.mp hp.2.2 with rfl | hp2
      · exact hp.1 rfl
      · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.2 with hv' | hq2
        · exact hgv j a₁ hv'
        · rcases Finset.mem_image.mp hq2 with ⟨j', _, heq⟩
          exact hne (hginj j' a₂ j a₁ heq).2.symm
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.1 with hv' | hq1
        · exact hgv j a₁ hv'
        · rcases Finset.mem_image.mp hq1 with ⟨j', _, heq⟩
          exact hne (hginj j' a₂ j a₁ heq).2.symm
      · rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.1 with hv' | hq1
        · exact hgv j₁ a₁ hv'
        · rcases Finset.mem_image.mp hq1 with ⟨j', _, heq⟩
          exact hne (hginj j' a₂ j₁ a₁ heq).2.symm
    have hdisj_C2 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun b ↦ cliqueGraph (K2 u b)) := by
      intro b₁ _ b₂ _ hne
      refine disjoint_iff_not_adj.mpr fun p q ⟨hp, hq⟩ ↦ ?_
      have huniq_b : ∀ (j : Fin m) (heq : g j ⟨(b₁.val + j.val) % m, Nat.mod_lt _ hm_pos⟩ ∈ C2 b₂),
          False := fun j hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨j', _, heq⟩
        obtain ⟨rfl, ha⟩ := hginj _ _ _ _ heq
        rcases hex_b j' ⟨(b₁.val + j'.val) % m, Nat.mod_lt _ hm_pos⟩ with ⟨_, _, huniq⟩
        exact hne ((huniq b₁ rfl).trans (huniq b₂ (congrArg Fin.val ha)).symm)
      rcases Finset.mem_insert.mp hp.2.1 with rfl | hp1 <;>
        rcases Finset.mem_insert.mp hp.2.2 with rfl | hp2
      · exact hp.1 rfl
      · rcases Finset.mem_image.mp hp2 with ⟨j, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.2 with hu' | hq2
        · exact hgu j _ hu'
        · exact huniq_b j hq2
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.1 with hu' | hq1
        · exact hgu j _ hu'
        · exact huniq_b j hq1
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
        rcases Finset.mem_insert.mp hq.2.1 with hu' | hq1
        · exact hgu j _ hu'
        · exact huniq_b j hq1
    have hdisj_12 : Disjoint (A_nz.sup fun a ↦ cliqueGraph (K1 v a))
        (Finset.univ.sup fun b ↦ cliqueGraph (K2 u b)) := by
      refine Finset.disjoint_sup_left.mpr fun a _ ↦
        Finset.disjoint_sup_right.mpr fun b _ ↦ disjoint_iff_not_adj.mpr fun p q ⟨hp, hq⟩ ↦ ?_
      rcases Finset.mem_insert.mp hp.2.1 with rfl | hp1
      · rcases Finset.mem_insert.mp hq.2.1 with hvu | hq1
        · exact huv hvu.symm
        · rcases Finset.mem_image.mp hq1 with ⟨j, _, heq⟩; exact hgv j _ heq
      · rcases Finset.mem_insert.mp hp.2.2 with rfl | hp2
        · rcases Finset.mem_insert.mp hq.2.2 with hvu | hq2
          · exact huv hvu.symm
          · rcases Finset.mem_image.mp hq2 with ⟨j, _, heq⟩; exact hgv j _ heq
        · rcases Finset.mem_image.mp hp1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨j₂, _, rfl⟩
          have hjne : j₁ ≠ j₂ := fun h ↦ hp.1 (by rw [h])
          rcases Finset.mem_insert.mp hq.2.1 with hu1 | hq1
          · exact hgu j₁ a hu1
          · rcases Finset.mem_insert.mp hq.2.2 with hu2 | hq2
            · exact hgu j₂ a hu2
            · rcases Finset.mem_image.mp hq1 with ⟨j₁', _, heq1⟩
              rcases Finset.mem_image.mp hq2 with ⟨j₂', _, heq2⟩
              obtain ⟨rfl, ha1⟩ := hginj _ _ _ _ heq1
              obtain ⟨rfl, ha2⟩ := hginj _ _ _ _ heq2
              have hmod : (b.val + j₁'.val) % m = (b.val + j₂'.val) % m :=
                (congrArg Fin.val ha1).trans (congrArg Fin.val ha2).symm
              exact hjne (hmod_cancel b j₁' j₂' hmod)
    have hgraph_eq : finsetStarGraph u X ⊔ (finsetStarGraph u W ⊔ finsetStarGraph v W ⊔ G_int) =
        (A_nz.sup fun a ↦ cliqueGraph (K1 v a)) ⊔
          (Finset.univ.sup fun b ↦ cliqueGraph (K2 u b)) := by
      ext p q
      simp only [sup_adj, finsetSup_adj, finsetStarGraph_adj, cliqueGraph_adj, G_int, K1, K2]
      constructor
      · intro h
        have hpq : p ≠ q := by
          rcases h with ⟨h, _⟩ | ((⟨h, _⟩ | ⟨h, _⟩) | (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩)) <;> exact h
        rcases h with ⟨_, h⟩ | ((⟨_, h⟩ | ⟨_, h⟩) | (⟨a, ha, _, hp, hq⟩ | ⟨b, _, _, hp, hq⟩))
        · rcases h with ⟨rfl, hqX⟩ | ⟨rfl, hpX⟩
          · rcases (hmemX q).mp hqX with ⟨j, rfl⟩
            rcases hex_b j z0 with ⟨b, hb, _⟩
            refine Or.inr ⟨b, Finset.mem_univ b, hpq, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)⟩
            congr 1; exact Fin.ext hb
          · rcases (hmemX p).mp hpX with ⟨j, rfl⟩
            rcases hex_b j z0 with ⟨b, hb, _⟩
            refine Or.inr ⟨b, Finset.mem_univ b, hpq,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩),
              Finset.mem_insert_self _ _⟩
            congr 1; exact Fin.ext hb
        · rcases h with ⟨rfl, hqW⟩ | ⟨rfl, hpW⟩
          · rcases (hmemW q).mp hqW with ⟨j, a, _, rfl⟩
            rcases hex_b j a with ⟨b, hb, _⟩
            refine Or.inr ⟨b, Finset.mem_univ b, hpq, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)⟩
            congr 1; exact Fin.ext hb
          · rcases (hmemW p).mp hpW with ⟨j, a, _, rfl⟩
            rcases hex_b j a with ⟨b, hb, _⟩
            refine Or.inr ⟨b, Finset.mem_univ b, hpq,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩),
              Finset.mem_insert_self _ _⟩
            congr 1; exact Fin.ext hb
        · rcases h with ⟨rfl, hqW⟩ | ⟨rfl, hpW⟩
          · rcases (hmemW q).mp hqW with ⟨j, a, ha, rfl⟩
            exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, hpq,
              Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
          · rcases (hmemW p).mp hpW with ⟨j, a, ha, rfl⟩
            exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, hpq,
              Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩),
              Finset.mem_insert_self _ _⟩
        · exact Or.inl ⟨a, ha, hpq, Finset.mem_insert_of_mem hp, Finset.mem_insert_of_mem hq⟩
        · exact Or.inr ⟨b, Finset.mem_univ b, hpq, Finset.mem_insert_of_mem hp,
            Finset.mem_insert_of_mem hq⟩
      · rintro (⟨a, ha, hpq, hp, hq⟩ | ⟨b, _, hpq, hp, hq⟩)
        · have hanz : a.val ≠ 0 := (Finset.mem_filter.mp ha).2
          rcases Finset.mem_insert.mp hp with rfl | hp1 <;>
            rcases Finset.mem_insert.mp hq with rfl | hq1
          · exact (hpq rfl).elim
          · rcases Finset.mem_image.mp hq1 with ⟨j, _, rfl⟩
            exact Or.inr (Or.inl (Or.inr ⟨hpq, Or.inl ⟨rfl, (hmemW _).mpr ⟨j, a, hanz, rfl⟩⟩⟩))
          · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
            exact Or.inr (Or.inl (Or.inr ⟨hpq, Or.inr ⟨rfl, (hmemW _).mpr ⟨j, a, hanz, rfl⟩⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨a, ha, hpq, hp1, hq1⟩))
        · rcases Finset.mem_insert.mp hp with rfl | hp1 <;>
            rcases Finset.mem_insert.mp hq with rfl | hq1
          · exact (hpq rfl).elim
          · rcases Finset.mem_image.mp hq1 with ⟨j, _, rfl⟩
            rcases hmemWX j ⟨(b.val + j.val) % m, Nat.mod_lt _ hm_pos⟩ with hW | hX
            · exact Or.inr (Or.inl (Or.inl ⟨hpq, Or.inl ⟨rfl, hW⟩⟩))
            · exact Or.inl ⟨hpq, Or.inl ⟨rfl, hX⟩⟩
          · rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
            rcases hmemWX j ⟨(b.val + j.val) % m, Nat.mod_lt _ hm_pos⟩ with hW | hX
            · exact Or.inr (Or.inl (Or.inl ⟨hpq, Or.inr ⟨rfl, hW⟩⟩))
            · exact Or.inl ⟨hpq, Or.inr ⟨rfl, hX⟩⟩
          · exact Or.inr (Or.inr (Or.inr ⟨b, Finset.mem_univ b, hpq, hp1, hq1⟩))
    rw [hgraph_eq]
    exact hasPureCliqueDecomp_sup_of_disjoint
      (hasPureCliqueDecomp_finsetSup A_nz (fun a ↦ cliqueGraph (K1 v a))
        (fun a _ ↦ hasPureCliqueDecomp_cliqueGraph (hK1_card v hgv a)) hdisj_C1)
      (hasPureCliqueDecomp_finsetSup Finset.univ (fun b ↦ cliqueGraph (K2 u b))
        (fun b _ ↦ hasPureCliqueDecomp_cliqueGraph (hK2_card u hgu b)) hdisj_C2)
      hdisj_12
  have hT_le : T ≤ G := by
    refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact finsetStarGraph_le_of_adj fun w hw ↦ by
        rcases (hmemW w).mp hw with ⟨j, a, ha, rfl⟩; exact hadj_u₁ j a ha
    · exact finsetStarGraph_le_of_adj fun w hw ↦ by
        rcases (hmemW w).mp hw with ⟨j, a, ha, rfl⟩; exact hadj_u₂ j a ha
    · refine Finset.sup_le fun a ha ↦ cliqueGraph_le_iff.mpr fun p hp q hq hpq ↦ ?_
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨j₂, _, rfl⟩
      exact hadj_g j₁ j₂ a a (fun h ↦ hpq (by rw [h])) (Or.inl (Finset.mem_filter.mp ha).2)
    · refine Finset.sup_le fun b _ ↦ cliqueGraph_le_iff.mpr fun p hp q hq hpq ↦ ?_
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hq) with ⟨j₂, _, rfl⟩
      have hjne : j₁ ≠ j₂ := fun h ↦ hpq (by rw [h])
      have hnz : (b.val + j₁.val) % m ≠ 0 ∨ (b.val + j₂.val) % m ≠ 0 := by
        by_contra h; push Not at h
        exact hjne (hmod_cancel b j₁ j₂ (h.1.trans h.2.symm))
      exact hadj_g j₁ j₂ _ _ hjne hnz
  have hT_supp : ∀ p q, T.Adj p q → (p ∈ W ∨ q ∈ W) ∧
      (p ∈ W ∨ p = u₁ ∨ p = u₂ ∨ p ∈ X) ∧ (q ∈ W ∨ q = u₁ ∨ q = u₂ ∨ q ∈ X) := by
    intro p q h
    simp only [T, G_int, sup_adj, finsetSup_adj, finsetStarGraph_adj, cliqueGraph_adj] at h
    rcases h with (⟨_, h1⟩ | ⟨_, h2⟩) | (⟨a, ha, _, hp, hq⟩ | ⟨b, _, hpq, hp, hq⟩)
    · rcases h1 with ⟨rfl, hqW⟩ | ⟨rfl, hpW⟩
      · exact ⟨Or.inr hqW, Or.inr (Or.inl rfl), Or.inl hqW⟩
      · exact ⟨Or.inl hpW, Or.inl hpW, Or.inr (Or.inl rfl)⟩
    · rcases h2 with ⟨rfl, hqW⟩ | ⟨rfl, hpW⟩
      · exact ⟨Or.inr hqW, Or.inr (Or.inr (Or.inl rfl)), Or.inl hqW⟩
      · exact ⟨Or.inl hpW, Or.inl hpW, Or.inr (Or.inr (Or.inl rfl))⟩
    · rcases Finset.mem_image.mp hp with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j₂, _, rfl⟩
      have hanz := (Finset.mem_filter.mp ha).2
      have h1W : g j₁ a ∈ W := (hmemW _).mpr ⟨j₁, a, hanz, rfl⟩
      have h2W : g j₂ a ∈ W := (hmemW _).mpr ⟨j₂, a, hanz, rfl⟩
      exact ⟨Or.inl h1W, Or.inl h1W, Or.inl h2W⟩
    · rcases Finset.mem_image.mp hp with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j₂, _, rfl⟩
      have hjne : j₁ ≠ j₂ := fun h ↦ hpq (by rw [h])
      have hnz : (b.val + j₁.val) % m ≠ 0 ∨ (b.val + j₂.val) % m ≠ 0 := by
        by_contra h; push Not at h
        exact hjne (hmod_cancel b j₁ j₂ (h.1.trans h.2.symm))
      have hW_or : g j₁ ⟨(b.val + j₁.val) % m, Nat.mod_lt _ hm_pos⟩ ∈ W ∨
          g j₂ ⟨(b.val + j₂.val) % m, Nat.mod_lt _ hm_pos⟩ ∈ W :=
        hnz.elim (fun h1 ↦ Or.inl ((hmemW _).mpr ⟨j₁, _, h1, rfl⟩))
          (fun h2 ↦ Or.inr ((hmemW _).mpr ⟨j₂, _, h2, rfl⟩))
      have hpWX := hmemWX j₁ ⟨(b.val + j₁.val) % m, Nat.mod_lt _ hm_pos⟩
      have hqWX := hmemWX j₂ ⟨(b.val + j₂.val) % m, Nat.mod_lt _ hm_pos⟩
      exact ⟨hW_or, hpWX.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr h))),
        hqWX.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr h)))⟩
  have hWX_disj : ∀ w ∈ W, w ∉ X ∧ w ≠ u₁ ∧ w ≠ u₂ := fun w hw ↦ by
    rcases (hmemW w).mp hw with ⟨j, a, ha, rfl⟩
    refine ⟨fun hX ↦ ?_, hgu₁ j a, hgu₂ j a⟩
    rcases (hmemX _).mp hX with ⟨j', heq⟩
    exact ha (congrArg Fin.val (hginj j' z0 j a heq).2.symm)
  have hdisj_u₁ : Disjoint T (finsetStarGraph u₁ X) :=
    disjoint_of_edge_touch_disjoint (fun p q h ↦ (hT_supp p q h).1)
      (fun p q h ↦ by
        rcases h.2 with ⟨hp, hqX⟩ | ⟨hq, hpX⟩
        · exact ⟨fun hw ↦ (hWX_disj p hw).2.1 hp, fun hw ↦ (hWX_disj q hw).1 hqX⟩
        · exact ⟨fun hw ↦ (hWX_disj p hw).1 hpX, fun hw ↦ (hWX_disj q hw).2.1 hq⟩)
  have hdisj_u₂ : Disjoint T (finsetStarGraph u₂ X) :=
    disjoint_of_edge_touch_disjoint (fun p q h ↦ (hT_supp p q h).1)
      (fun p q h ↦ by
        rcases h.2 with ⟨hp, hqX⟩ | ⟨hq, hpX⟩
        · exact ⟨fun hw ↦ (hWX_disj p hw).2.2 hp, fun hw ↦ (hWX_disj q hw).1 hqX⟩
        · exact ⟨fun hw ↦ (hWX_disj p hw).1 hpX, fun hw ↦ (hWX_disj q hw).2.2 hq⟩)
  have hdec1 : (finsetStarGraph u₁ X ⊔ T).HasPureCliqueDecomp (m + 1) :=
    hdecomp_side u₁ u₂ hu hgu₁ hgu₂
  have hdec2 : (finsetStarGraph u₂ X ⊔ T).HasPureCliqueDecomp (m + 1) := by
    have hcomm : T = finsetStarGraph u₂ W ⊔ finsetStarGraph u₁ W ⊔ G_int := by
      simp only [T, sup_comm (finsetStarGraph u₁ W) (finsetStarGraph u₂ W)]
    rw [hcomm]
    exact hdecomp_side u₂ u₁ hu.symm hgu₂ hgu₁
  exact ⟨T, hT_le, hT_supp, hdisj_u₁, hdisj_u₂, hdec1, hdec2⟩

/-- Extracts the complete `(r - 1)`-partite blowup of size `2 * r` per part (avoiding `F` and
`{v₁, v₂}`) used to assemble a `K_{2, 2}` switch transformer. -/
private lemma exists_switch_blowup {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        ∀ (F : Finset (Fin r × Fin n)),
          (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ)) →
        ∀ {i j : Fin r}, i ≠ j →
        ∀ {u₁ u₂ v₁ v₂ : Fin r × Fin n},
          u₁ ∈ multipartitePart r n i → u₂ ∈ multipartitePart r n i →
          v₁ ∈ multipartitePart r n j → v₂ ∈ multipartitePart r n j →
        ∃ (part : Fin (r - 1) → Fin r) (embT : Fin (r - 1) → Fin (2 * r) ↪ Fin n),
          Function.Injective part ∧
          (∀ a, part a ≠ i) ∧
          (∀ a : Fin (r - 1), a.val < r - 2 → part a ≠ j) ∧
          part ⟨r - 2, by omega⟩ = j ∧
          (∀ a c, (part a, embT a c) ∉ F ∧ embT a c ≠ v₁.2 ∧ embT a c ≠ v₂.2 ∧
            G.Adj u₁ (part a, embT a c) ∧ G.Adj u₂ (part a, embT a c) ∧
            (a.val < r - 2 → G.Adj v₁ (part a, embT a c) ∧ G.Adj v₂ (part a, embT a c))) ∧
          (∀ a₁ a₂, a₁ ≠ a₂ → ∀ c₁ c₂,
            G.Adj (part a₁, embT a₁ c₁) (part a₂, embT a₂ c₂)) := by
  classical
  let m : ℕ := r - 1
  have hc_pos : 0 < (η / 2) ^ m := by positivity
  obtain ⟨N_bl, hN_bl⟩ := exists_complete_multipartite_blowup m (2 * r + 2) hc_pos
  refine ⟨max N_bl 1, fun {n} hn G _ hmin F hF {i j} hij {u₁ u₂ v₁ v₂}
      hu₁ hu₂ hv₁ hv₂ ↦ ?_⟩
  have hn_bl : N_bl ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : 0 < n := le_trans (le_max_right _ _) hn
  have hui₁ : u₁.1 = i := mem_multipartitePart_iff.mp hu₁
  have hui₂ : u₂.1 = i := mem_multipartitePart_iff.mp hu₂
  have hvj₁ : v₁.1 = j := mem_multipartitePart_iff.mp hv₁
  have hvj₂ : v₂.1 = j := mem_multipartitePart_iff.mp hv₂
  let others : Finset (Fin r) := (Finset.univ.erase i).erase j
  have hothers_card : others.card = r - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  let embO : Fin (r - 2) ↪o Fin r := others.orderEmbOfFin hothers_card
  let part : Fin m → Fin r := fun a ↦ if h : a.val < r - 2 then embO ⟨a.val, h⟩ else j
  have hpart_lt_mem : ∀ (a : Fin m) (h : a.val < r - 2), part a ∈ others := fun a h ↦ by
    simp only [part, h, dite_true]; exact Finset.orderEmbOfFin_mem others hothers_card ⟨a.val, h⟩
  have hpart_last : part ⟨r - 2, by omega⟩ = j := by simp [part]
  have hpart_ne_i : ∀ a : Fin m, part a ≠ i := fun a ↦ by
    by_cases h : a.val < r - 2
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hpart_lt_mem a h)).2).1
    · simp only [part, h, dite_false]; exact hij.symm
  have hpart_lt_ne_j : ∀ a : Fin m, a.val < r - 2 → part a ≠ j := fun a h ↦
    (Finset.mem_erase.mp (hpart_lt_mem a h)).1
  have hpart_inj : Function.Injective part := by
    intro a₁ a₂ heq
    by_cases h1 : a₁.val < r - 2 <;> by_cases h2 : a₂.val < r - 2
    · simp only [part, h1, h2, dite_true] at heq
      have hfin : (⟨a₁.val, h1⟩ : Fin (r - 2)) = ⟨a₂.val, h2⟩ := embO.injective heq
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    · exfalso; simp only [part, h2, dite_false] at heq; exact hpart_lt_ne_j a₁ h1 heq
    · exfalso; simp only [part, h1, dite_false] at heq; exact hpart_lt_ne_j a₂ h2 heq.symm
    · have ha1 := a₁.isLt; have ha2 := a₂.isLt; exact Fin.ext (by omega)
  let ValidStep (t : ℕ) (f : Fin t → Fin n) : Prop :=
    (∀ (a : Fin t) (ha : a.val < m), (part ⟨a.val, ha⟩, f a) ∉ F) ∧
    (∀ (a : Fin t) (ha : a.val < m),
      G.Adj u₁ (part ⟨a.val, ha⟩, f a) ∧ G.Adj u₂ (part ⟨a.val, ha⟩, f a)) ∧
    (∀ (a : Fin t) (ha : a.val < m), a.val < r - 2 →
      G.Adj v₁ (part ⟨a.val, ha⟩, f a) ∧ G.Adj v₂ (part ⟨a.val, ha⟩, f a)) ∧
    (∀ (a₁ a₂ : Fin t) (h1 : a₁.val < m) (h2 : a₂.val < m), a₁ ≠ a₂ →
      G.Adj (part ⟨a₁.val, h1⟩, f a₁) (part ⟨a₂.val, h2⟩, f a₂))
  have hcount : ∀ t : ℕ, t ≤ m →
      (η / 2) ^ t * (n : ℝ) ^ t ≤ ((Finset.univ.filter (ValidStep t)).card : ℝ) := by
    intro t ht
    induction t with
    | zero =>
      have hcard1 : (Finset.univ.filter (ValidStep 0)).card = 1 := by
        have : Finset.univ.filter (ValidStep 0) = Finset.univ := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, ValidStep]
          exact ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a,
            fun a ↦ Fin.elim0 a⟩
        rw [this, Finset.card_univ, Fintype.card_unique]
      rw [hcard1]; simp
    | succ t ih =>
      have ht_lt : t < m := by omega
      have hih := ih (by omega)
      let Prev := Finset.univ.filter (ValidStep t)
      let Ext (f : Fin t → Fin n) : Finset (Fin n) :=
        Finset.univ.filter (fun x : Fin n ↦ ValidStep (t + 1) (Fin.snoc f x))
      have hext_ge : ∀ f ∈ Prev, (η / 2) * (n : ℝ) ≤ ((Ext f).card : ℝ) := by
        intro f hf
        have hvf := (Finset.mem_filter.mp hf).2
        let k : Fin r := part ⟨t, ht_lt⟩
        let prevVerts : Finset (Fin r × Fin n) :=
          Finset.univ.image (fun a : Fin t ↦ (part ⟨a.val, by omega⟩, f a))
        let S_req : Finset (Fin r × Fin n) :=
          if t < r - 2 then ({u₁, u₂, v₁, v₂} : Finset _) ∪ prevVerts
          else ({u₁, u₂} : Finset _) ∪ prevVerts
        have hS_card : S_req.card ≤ r + 1 := by
          have hp_le : prevVerts.card ≤ t := (Finset.card_image_le).trans (by simp)
          dsimp only [S_req]
          split_ifs with hlt
          · have h1 : ({u₁, u₂, v₁, v₂} : Finset _).card ≤ 4 := by
              have ha := Finset.card_insert_le u₁ {u₂, v₁, v₂}
              have hb := Finset.card_insert_le u₂ {v₁, v₂}
              have hc := Finset.card_insert_le v₁ {v₂}
              simp only [Finset.card_singleton] at hc; omega
            have h2 := Finset.card_union_le ({u₁, u₂, v₁, v₂} : Finset _) prevVerts
            omega
          · have h1 : ({u₁, u₂} : Finset _).card ≤ 2 := by
              have ha := Finset.card_insert_le u₁ {u₂}
              simp only [Finset.card_singleton] at ha; omega
            have h2 := Finset.card_union_le ({u₁, u₂} : Finset _) prevVerts
            omega
        have hS_out : ∀ u ∈ S_req, u.1 ≠ k := by
          intro u hu
          have hprev_ne : ∀ u ∈ prevVerts, u.1 ≠ k := fun u hu' ↦ by
            rcases Finset.mem_image.mp hu' with ⟨a, _, rfl⟩
            intro heq
            have ha : a.val = t := by simpa using congrArg Fin.val (hpart_inj heq)
            exact (ne_of_lt a.isLt) ha
          dsimp only [S_req] at hu
          split_ifs at hu with hlt
          · rcases Finset.mem_union.mp hu with h4 | hp
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
              rcases h4 with rfl | rfl | rfl | rfl
              · rw [hui₁]; exact (hpart_ne_i _).symm
              · rw [hui₂]; exact (hpart_ne_i _).symm
              · rw [hvj₁]; exact (hpart_lt_ne_j ⟨t, ht_lt⟩ hlt).symm
              · rw [hvj₂]; exact (hpart_lt_ne_j ⟨t, ht_lt⟩ hlt).symm
            · exact hprev_ne u hp
          · rcases Finset.mem_union.mp hu with h2 | hp
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl
              · rw [hui₁]; exact (hpart_ne_i _).symm
              · rw [hui₂]; exact (hpart_ne_i _).symm
            · exact hprev_ne u hp
        have hcn := card_commonNeighbors_ge hr hη hn_pos hmin k F S_req (hF k) hS_card hS_out
        let Good := (multipartitePart r n k \ F).filter (fun w ↦ ∀ u ∈ S_req, G.Adj u w)
        have hcard_le : Good.card ≤ (Ext f).card := by
          refine Finset.card_le_card_of_injOn (fun w ↦ w.2)
            (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
          · rcases Finset.mem_filter.mp hw with ⟨hw_sdiff, hw_adj⟩
            rcases Finset.mem_sdiff.mp hw_sdiff with ⟨hwP, hwF⟩
            have hw1 : w.1 = k := mem_multipartitePart_iff.mp hwP
            have hw_eq : (k, w.2) = w := Prod.ext hw1.symm rfl
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
            · intro a; refine Fin.lastCases (fun ha ↦ ?_) (fun b ha ↦ ?_) a
              · simp only [Fin.snoc_last, Fin.val_last]
                change (k, w.2) ∉ F; exact hw_eq.symm ▸ hwF
              · simpa [Fin.snoc_castSucc] using hvf.1 b (by omega)
            · intro a; refine Fin.lastCases (fun ha ↦ ?_) (fun b ha ↦ ?_) a
              · simp only [Fin.snoc_last, Fin.val_last]
                change G.Adj u₁ (k, w.2) ∧ G.Adj u₂ (k, w.2); rw [hw_eq]
                refine ⟨hw_adj u₁ ?_, hw_adj u₂ ?_⟩ <;> (dsimp [S_req]; split_ifs <;> simp)
              · simpa [Fin.snoc_castSucc] using hvf.2.1 b (by omega)
            · intro a; refine Fin.lastCases (fun ha halt ↦ ?_) (fun b ha halt ↦ ?_) a
              · simp only [Fin.snoc_last, Fin.val_last] at halt ⊢
                change G.Adj v₁ (k, w.2) ∧ G.Adj v₂ (k, w.2); rw [hw_eq]
                refine ⟨hw_adj v₁ ?_, hw_adj v₂ ?_⟩ <;> (dsimp [S_req]; simp [halt])
              · simpa [Fin.snoc_castSucc] using hvf.2.2.1 b (by omega) halt
            · intro a₁ a₂; refine Fin.lastCases (fun h1 ↦ ?_) (fun b₁ h1 ↦ ?_) a₁
              · refine Fin.lastCases (fun h2 hne ↦ (hne rfl).elim) (fun b₂ h2 _ ↦ ?_) a₂
                simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
                change G.Adj (k, w.2) (part ⟨b₂.val, h2⟩, f b₂); rw [hw_eq]
                exact (hw_adj (part ⟨b₂.val, by omega⟩, f b₂) (by
                  dsimp [S_req]; split_ifs <;>
                    exact Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨b₂, Finset.mem_univ _, rfl⟩))).symm
              · refine Fin.lastCases (fun h2 _ ↦ ?_) (fun b₂ h2 hne ↦ ?_) a₂
                · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last]
                  change G.Adj (part ⟨b₁.val, h1⟩, f b₁) (k, w.2); rw [hw_eq]
                  exact hw_adj (part ⟨b₁.val, by omega⟩, f b₁) (by
                    dsimp [S_req]; split_ifs <;>
                      exact Finset.mem_union_right _
                        (Finset.mem_image.mpr ⟨b₁, Finset.mem_univ _, rfl⟩))
                · simp only [Fin.snoc_castSucc]
                  exact hvf.2.2.2 b₁ b₂ (by omega) (by omega)
                    (fun h ↦ hne (congrArg Fin.castSucc h))
          · have h1 := mem_multipartitePart_iff.mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₁).1).1
            have h2 := mem_multipartitePart_iff.mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw₂).1).1
            exact Prod.ext (h1.trans h2.symm) heq
        exact hcn.trans (by exact_mod_cast hcard_le)
      have hcard_eq : (Finset.univ.filter (ValidStep (t + 1))).card =
          ∑ f ∈ Prev, (Ext f).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij
          (fun g _ ↦ (⟨fun a : Fin t ↦ g a.castSucc, g (Fin.last t)⟩ : Σ _ : Fin t → Fin n, Fin n))
          (fun g hg ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
        · have hvg := (Finset.mem_filter.mp hg).2
          have hsnoc : Fin.snoc (fun a : Fin t ↦ g a.castSucc) (g (Fin.last t)) = g := by
            funext a; exact Fin.lastCases (by simp) (fun b ↦ by simp) a
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun a ha ↦ hvg.1 a.castSucc (by omega), fun a ha ↦ hvg.2.1 a.castSucc (by omega),
            fun a ha halt ↦ hvg.2.2.1 a.castSucc (by omega) halt,
            fun a₁ a₂ h1 h2 hne ↦ hvg.2.2.2 a₁.castSucc a₂.castSucc (by omega) (by omega)
              (fun h ↦ hne (Fin.castSucc_inj.mp h))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnoc.symm ▸ hvg⟩⟩
        · have hf := congrArg Sigma.fst heq
          have hx : g₁ (Fin.last t) = g₂ (Fin.last t) := eq_of_heq (Sigma.mk.inj heq).2
          funext a; exact Fin.lastCases hx (fun b ↦ congrFun hf b) a
        · rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
          refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hp2).2⟩, Sigma.ext (funext fun b ↦ by simp) (heq_of_eq (by simp))⟩
      calc (η / 2) ^ (t + 1) * (n : ℝ) ^ (t + 1)
          = ((η / 2) ^ t * (n : ℝ) ^ t) * ((η / 2) * (n : ℝ)) := by ring
        _ ≤ (Prev.card : ℝ) * ((η / 2) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hih (by positivity)
        _ = ∑ _f ∈ Prev, ((η / 2) * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ Prev, ((Ext f).card : ℝ) := Finset.sum_le_sum hext_ge
        _ = ((Finset.univ.filter (ValidStep (t + 1))).card : ℝ) := by rw [hcard_eq, Nat.cast_sum]
  let H := Finset.univ.filter (ValidStep m)
  obtain ⟨S, hScard, hSsub⟩ := hN_bl n hn_bl H (hcount m le_rfl)
  let Tset (a : Fin m) : Finset (Fin n) := ((S a).erase v₁.2).erase v₂.2
  have hTcard : ∀ a : Fin m, 2 * r ≤ (Tset a).card := fun a ↦ by
    have h2 : (S a).card - 1 ≤ ((S a).erase v₁.2).card := by
      by_cases hv : v₁.2 ∈ S a
      · rw [Finset.card_erase_of_mem hv]
      · rw [Finset.erase_eq_of_notMem hv]; omega
    have h3 : ((S a).erase v₁.2).card - 1 ≤ (Tset a).card := by
      dsimp only [Tset]
      by_cases hv : v₂.2 ∈ (S a).erase v₁.2
      · rw [Finset.card_erase_of_mem hv]
      · rw [Finset.erase_eq_of_notMem hv]; omega
    have h4 := hScard a; omega
  have hT_sub_S : ∀ a, Tset a ⊆ S a := fun a x hx ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  have hS_nonempty : ∀ a : Fin m, (S a).Nonempty := fun a ↦
    Finset.card_pos.mp (by rw [hScard a]; omega)
  let pickS (a : Fin m) : Fin n := (hS_nonempty a).choose
  have hpickS : ∀ a : Fin m, pickS a ∈ S a := fun a ↦ (hS_nonempty a).choose_spec
  let embT (a : Fin m) : Fin (2 * r) ↪ Fin n :=
    (Fin.castLEOrderEmb (hTcard a)).toEmbedding.trans ((Tset a).orderEmbOfFin rfl).toEmbedding
  have hembT_mem : ∀ (a : Fin m) (c : Fin (2 * r)), embT a c ∈ Tset a := fun a c ↦
    Finset.orderEmbOfFin_mem (Tset a) rfl _
  refine ⟨part, embT, hpart_inj, hpart_ne_i, hpart_lt_ne_j, hpart_last, fun a c ↦ ?_,
    fun a₁ a₂ hne c₁ c₂ ↦ ?_⟩
  · have hmT := hembT_mem a c
    have hxS := hT_sub_S a hmT
    let f := Function.update pickS a (embT a c)
    have hf : f ∈ H := hSsub f fun b ↦ by
      by_cases hb : b = a
      · subst hb; simpa [f] using hxS
      · simpa [f, hb] using hpickS b
    have hvf := (Finset.mem_filter.mp hf).2
    have hfa : f a = embT a c := by simp [f]
    exact ⟨hfa ▸ hvf.1 a a.isLt, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmT)).1,
      (Finset.mem_erase.mp hmT).1, hfa ▸ (hvf.2.1 a a.isLt).1, hfa ▸ (hvf.2.1 a a.isLt).2,
      fun hlt ↦ hfa ▸ hvf.2.2.1 a a.isLt hlt⟩
  · let f := Function.update (Function.update pickS a₁ (embT a₁ c₁)) a₂ (embT a₂ c₂)
    have hf : f ∈ H := hSsub f fun b ↦ by
      by_cases h2 : b = a₂
      · rw [h2]; simpa [f] using hT_sub_S a₂ (hembT_mem a₂ c₂)
      · by_cases h1 : b = a₁
        · rw [h1]; simpa [f, hne] using hT_sub_S a₁ (hembT_mem a₁ c₁)
        · simpa [f, h1, h2] using hpickS b
    have hvf := (Finset.mem_filter.mp hf).2
    have hf1 : f a₁ = embT a₁ c₁ := by simp [f, hne]
    have hf2 : f a₂ = embT a₂ c₂ := by simp [f]
    simpa [hf1, hf2] using hvf.2.2.2 a₁ a₂ a₁.isLt a₂.isLt hne

/-- Combines two vertex-disjoint star transformers `T₁, T₂` on `insert v₁ A_set` and
`insert v₂ A_set` into a `K_{2, 2}` switch transformer on `(u₁, u₂; v₁, v₂)`. -/
private lemma switch_combine_stars {V : Type*} [DecidableEq V] {r : ℕ}
    {G T₁ T₂ : SimpleGraph V} {u₁ u₂ v₁ v₂ : V} (hu_ne : u₁ ≠ u₂)
    (huv1 : v₁ ≠ u₁) (huv2 : v₁ ≠ u₂)
    {A_set W₁ W₂ : Finset V}
    (hstar1_le : finsetStarGraph u₁ A_set ≤ G) (hstar2_le : finsetStarGraph u₂ A_set ≤ G)
    (hT₁_le : T₁ ≤ G) (hT₂_le : T₂ ≤ G)
    (hT₁_supp : ∀ a b, T₁.Adj a b → (a ∈ W₁ ∨ b ∈ W₁) ∧
      (a ∈ W₁ ∨ a = u₁ ∨ a = u₂ ∨ a ∈ insert v₁ A_set) ∧
      (b ∈ W₁ ∨ b = u₁ ∨ b = u₂ ∨ b ∈ insert v₁ A_set))
    (hT₂_supp : ∀ a b, T₂.Adj a b → (a ∈ W₂ ∨ b ∈ W₂) ∧
      (a ∈ W₂ ∨ a = u₁ ∨ a = u₂ ∨ a ∈ insert v₂ A_set) ∧
      (b ∈ W₂ ∨ b = u₁ ∨ b = u₂ ∨ b ∈ insert v₂ A_set))
    (hT₁_dec1 : (finsetStarGraph u₁ (insert v₁ A_set) ⊔ T₁).HasPureCliqueDecomp r)
    (hT₁_dec2 : (finsetStarGraph u₂ (insert v₁ A_set) ⊔ T₁).HasPureCliqueDecomp r)
    (hT₂_dec1 : (finsetStarGraph u₁ (insert v₂ A_set) ⊔ T₂).HasPureCliqueDecomp r)
    (hT₂_dec2 : (finsetStarGraph u₂ (insert v₂ A_set) ⊔ T₂).HasPureCliqueDecomp r)
    (hW₁_out : ∀ w ∈ W₁, w ∉ W₂ ∧ w ∉ A_set ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂)
    (hW₂_out : ∀ w ∈ W₂, w ∉ A_set ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂)
    (hA_out : ∀ w ∈ A_set, w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂) :
    let W := A_set ∪ W₁ ∪ W₂
    let S_sw := finsetStarGraph u₁ A_set ⊔ finsetStarGraph u₂ A_set ⊔ T₁ ⊔ T₂
    S_sw ≤ G ∧
    (∀ a b, S_sw.Adj a b → (a ∈ W ∨ b ∈ W) ∧
      (a ∈ W ∨ a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂) ∧
      (b ∈ W ∨ b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂)) ∧
    Disjoint S_sw (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂) ∧
    Disjoint S_sw (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁) ∧
    (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂ ⊔ S_sw).HasPureCliqueDecomp r ∧
    (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁ ⊔ S_sw).HasPureCliqueDecomp r := by
  intro W S_sw
  have hA_W : ∀ x, x ∈ A_set → x ∈ W := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hW1_W : ∀ x, x ∈ W₁ → x ∈ W := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hW2_W : ∀ x, x ∈ W₂ → x ∈ W := fun x hx ↦ Finset.mem_union_right _ hx
  have hS_le : S_sw ≤ G := sup_le (sup_le (sup_le hstar1_le hstar2_le) hT₁_le) hT₂_le
  have hS_supp : ∀ p q, S_sw.Adj p q → (p ∈ W ∨ q ∈ W) ∧
      (p ∈ W ∨ p = u₁ ∨ p = u₂ ∨ p = v₁ ∨ p = v₂) ∧
      (q ∈ W ∨ q = u₁ ∨ q = u₂ ∨ q = v₁ ∨ q = v₂) := by
    intro p q h
    simp only [S_sw, sup_adj] at h
    rcases h with ((h1 | h2) | h3) | h4
    · rcases h1.2 with ⟨rfl, hqA⟩ | ⟨rfl, hpA⟩
      · exact ⟨Or.inr (hA_W q hqA), Or.inr (Or.inl rfl), Or.inl (hA_W q hqA)⟩
      · exact ⟨Or.inl (hA_W p hpA), Or.inl (hA_W p hpA), Or.inr (Or.inl rfl)⟩
    · rcases h2.2 with ⟨rfl, hqA⟩ | ⟨rfl, hpA⟩
      · exact ⟨Or.inr (hA_W q hqA), Or.inr (Or.inr (Or.inl rfl)), Or.inl (hA_W q hqA)⟩
      · exact ⟨Or.inl (hA_W p hpA), Or.inl (hA_W p hpA), Or.inr (Or.inr (Or.inl rfl))⟩
    · have ht := hT₁_supp p q h3
      have hX1 : ∀ x, x ∈ insert v₁ A_set → x ∈ W ∨ x = v₁ := fun x hx ↦
        (Finset.mem_insert.mp hx).elim Or.inr (fun hA ↦ Or.inl (hA_W x hA))
      refine ⟨ht.1.elim (fun hp ↦ Or.inl (hW1_W p hp)) (fun hq ↦ Or.inr (hW1_W q hq)), ?_, ?_⟩
      · rcases ht.2.1 with hp | rfl | rfl | hpX
        · exact Or.inl (hW1_W p hp)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hX1 p hpX).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rcases ht.2.2 with hq | rfl | rfl | hqX
        · exact Or.inl (hW1_W q hq)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hX1 q hqX).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inl h))))
    · have ht := hT₂_supp p q h4
      have hX2 : ∀ x, x ∈ insert v₂ A_set → x ∈ W ∨ x = v₂ := fun x hx ↦
        (Finset.mem_insert.mp hx).elim Or.inr (fun hA ↦ Or.inl (hA_W x hA))
      refine ⟨ht.1.elim (fun hp ↦ Or.inl (hW2_W p hp)) (fun hq ↦ Or.inr (hW2_W q hq)), ?_, ?_⟩
      · rcases ht.2.1 with hp | rfl | rfl | hpX
        · exact Or.inl (hW2_W p hp)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hX2 p hpX).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rcases ht.2.2 with hq | rfl | rfl | hqX
        · exact Or.inl (hW2_W q hq)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact (hX2 q hqX).elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hW_ne_base : ∀ w ∈ W, w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂ := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_union.mp hw1 with hwA | hwW1
      · exact hA_out w hwA
      · exact (hW₁_out w hwW1).2.2
    · exact (hW₂_out w hw2).2
  have hS_disj_base : ∀ e_g : SimpleGraph V,
      (∀ p q, e_g.Adj p q → (p = u₁ ∨ p = u₂ ∨ p = v₁ ∨ p = v₂) ∧
        (q = u₁ ∨ q = u₂ ∨ q = v₁ ∨ q = v₂)) → Disjoint S_sw e_g := fun e_g he ↦
    disjoint_of_edge_touch_disjoint (fun p q h ↦ (hS_supp p q h).1) (fun p q h ↦ by
      rcases he p q h with ⟨hp, hq⟩
      exact ⟨fun hw ↦ by rcases hW_ne_base p hw with ⟨h1, h2, h3, h4⟩; tauto,
        fun hw ↦ by rcases hW_ne_base q hw with ⟨h1, h2, h3, h4⟩; tauto⟩)
  have hdisj_left : Disjoint S_sw (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂) :=
    hS_disj_base _ fun p q h ↦ by
      simp only [sup_adj, edgeGraph_adj] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have hdisj_right : Disjoint S_sw (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁) :=
    hS_disj_base _ fun p q h ↦ by
      simp only [sup_adj, edgeGraph_adj] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
  have hstar_ins : ∀ u v : V, finsetStarGraph u (insert v A_set) =
      edgeGraph u v ⊔ finsetStarGraph u A_set := fun u v ↦ by
    ext p q; simp only [sup_adj, finsetStarGraph_adj, edgeGraph_adj, Finset.mem_insert]; tauto
  have hdisj_halves : ∀ ua ub : V, ua ≠ ub →
      (ua = u₁ ∧ ub = u₂ ∨ ua = u₂ ∧ ub = u₁) →
      Disjoint (finsetStarGraph ua (insert v₁ A_set) ⊔ T₁)
        (finsetStarGraph ub (insert v₂ A_set) ⊔ T₂) := by
    intro ua ub hub hpair
    refine disjoint_sup_left.mpr ⟨disjoint_sup_right.mpr ⟨?_, ?_⟩,
      disjoint_sup_right.mpr ⟨?_, ?_⟩⟩
    · refine disjoint_iff_not_adj.mpr fun p q ⟨hp, hq⟩ ↦ ?_
      have hua_X : ∀ x ∈ insert v₁ A_set, x ≠ u₁ ∧ x ≠ u₂ := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ ⟨huv1, huv2⟩)
          (fun hxA ↦ ⟨(hA_out x hxA).1, (hA_out x hxA).2.1⟩)
      rcases hp.2 with ⟨rfl, hq1⟩ | ⟨rfl, hp1⟩ <;> rcases hq.2 with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact hub heq
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hua_X q hq1).2 heq
        · exact (hua_X q hq1).1 heq
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hua_X p hp1).2 heq
        · exact (hua_X p hp1).1 heq
      · exact hub heq
    · have hx : ∀ x ∈ insert v₁ A_set, x ∉ W₂ := fun x hx hw2 ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ (hW₂_out x hw2).2.2.2.1 h)
          (fun hxA ↦ (hW₂_out x hw2).1 hxA)
      exact (disjoint_of_edge_touch_disjoint (fun p q h ↦ (hT₂_supp p q h).1) (fun p q h ↦ by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.2 with ⟨hp, hq1⟩ | ⟨hq, hp1⟩
        · exact ⟨fun hw2 ↦ (hW₂_out p hw2).2.1 hp, hx q hq1⟩
        · exact ⟨hx p hp1, fun hw2 ↦ (hW₂_out q hw2).2.1 hq⟩
        · exact ⟨fun hw2 ↦ (hW₂_out p hw2).2.2.1 hp, hx q hq1⟩
        · exact ⟨hx p hp1, fun hw2 ↦ (hW₂_out q hw2).2.2.1 hq⟩)).symm
    · refine disjoint_of_edge_touch_disjoint (fun p q h ↦ (hT₁_supp p q h).1) (fun p q h ↦ ?_)
      have hx : ∀ x ∈ insert v₂ A_set, x ∉ W₁ := fun x hx hw1 ↦
        (Finset.mem_insert.mp hx).elim (fun h ↦ (hW₁_out x hw1).2.2.2.2.2 h)
          (fun hxA ↦ (hW₁_out x hw1).2.1 hxA)
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h.2 with ⟨hp, hq2⟩ | ⟨hq, hp2⟩
      · exact ⟨fun hw1 ↦ (hW₁_out p hw1).2.2.2.1 hp, hx q hq2⟩
      · exact ⟨hx p hp2, fun hw1 ↦ (hW₁_out q hw1).2.2.2.1 hq⟩
      · exact ⟨fun hw1 ↦ (hW₁_out p hw1).2.2.1 hp, hx q hq2⟩
      · exact ⟨hx p hp2, fun hw1 ↦ (hW₁_out q hw1).2.2.1 hq⟩
    · refine disjoint_of_edge_touch_disjoint (fun p q h ↦ (hT₁_supp p q h).1) (fun p q h ↦ ?_)
      have hnotW1 : ∀ x, (x ∈ W₂ ∨ x = u₁ ∨ x = u₂ ∨ x ∈ insert v₂ A_set) → x ∉ W₁ :=
        fun x hx hw1 ↦ by
          rcases hx with h2 | h1 | h2' | hx2
          · exact (hW₁_out x hw1).1 h2
          · exact (hW₁_out x hw1).2.2.1 h1
          · exact (hW₁_out x hw1).2.2.2.1 h2'
          · exact (Finset.mem_insert.mp hx2).elim
              (fun h ↦ (hW₁_out x hw1).2.2.2.2.2 h)
              (fun hxA ↦ (hW₁_out x hw1).2.1 hxA)
      have ht2 := hT₂_supp p q h
      exact ⟨hnotW1 p ht2.2.1, hnotW1 q ht2.2.2⟩
  have hleft_eq : edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂ ⊔ S_sw =
      (finsetStarGraph u₁ (insert v₁ A_set) ⊔ T₁) ⊔
        (finsetStarGraph u₂ (insert v₂ A_set) ⊔ T₂) := by
    rw [hstar_ins u₁ v₁, hstar_ins u₂ v₂]; dsimp only [S_sw]; ac_rfl
  have hright_eq : edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁ ⊔ S_sw =
      (finsetStarGraph u₂ (insert v₁ A_set) ⊔ T₁) ⊔
        (finsetStarGraph u₁ (insert v₂ A_set) ⊔ T₂) := by
    rw [hstar_ins u₂ v₁, hstar_ins u₁ v₂]; dsimp only [S_sw]; ac_rfl
  refine ⟨hS_le, hS_supp, hdisj_left, hdisj_right, ?_, ?_⟩
  · rw [hleft_eq]
    exact hasPureCliqueDecomp_sup_of_disjoint hT₁_dec1 hT₂_dec2
      (hdisj_halves u₁ u₂ hu_ne (Or.inl ⟨rfl, rfl⟩))
  · rw [hright_eq]
    exact hasPureCliqueDecomp_sup_of_disjoint hT₁_dec2 hT₂_dec1
      (hdisj_halves u₂ u₁ hu_ne.symm (Or.inr ⟨rfl, rfl⟩))

/-- **`K_{2, 2}` switch transformer**: for any `3 ≤ r` and `0 < η`, there is `N₀` such that in any
`r`-partite graph `G` on `Fin r × Fin n` (`n ≥ N₀`) with `δ̂(G) ≥ (1 - 1 / (r + 1) + η) * n`,
given any forbidden set `F` with `#(F ∩ P k) ≤ (η / 2) * n` and any `K_{2, 2}` on `u₁ ≠ u₂ ∈ P i`,
`v₁ ≠ v₂ ∈ P j` (`i ≠ j`), there exists a fresh vertex set `W ⊆ univ \ F` (`#(W ∩ P k) ≤ 2 * r`)
and a transformer `S ≤ G` whose every edge touches `W` and stays in `W ∪ {u₁, u₂, v₁, v₂}`,
transforming `{u₁v₁, u₂v₂} ⊔ S` ↔ `{u₁v₂, u₂v₁} ⊔ S`. -/
theorem exists_switch_transformer {r : ℕ} (hr : 3 ≤ r) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
        (1 - 1 / ((r : ℝ) + 1) + η) * (n : ℝ) ≤
          (G.multipartiteMinDegree (multipartitePart r n) : ℝ) →
        ∀ (F : Finset (Fin r × Fin n)),
          (∀ k : Fin r, ((F ∩ multipartitePart r n k).card : ℝ) ≤ (η / 2) * (n : ℝ)) →
        ∀ {i j : Fin r}, i ≠ j →
        ∀ {u₁ u₂ v₁ v₂ : Fin r × Fin n},
          u₁ ∈ multipartitePart r n i → u₂ ∈ multipartitePart r n i → u₁ ≠ u₂ →
          v₁ ∈ multipartitePart r n j → v₂ ∈ multipartitePart r n j → v₁ ≠ v₂ →
          G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ →
        ∃ (S : SimpleGraph (Fin r × Fin n)) (W : Finset (Fin r × Fin n)),
          S ≤ G ∧
          Disjoint W F ∧
          (∀ k : Fin r, (W ∩ multipartitePart r n k).card ≤ 2 * r) ∧
          (∀ a b, S.Adj a b → (a ∈ W ∨ b ∈ W) ∧
            (a ∈ W ∨ a = u₁ ∨ a = u₂ ∨ a = v₁ ∨ a = v₂) ∧
            (b ∈ W ∨ b = u₁ ∨ b = u₂ ∨ b = v₁ ∨ b = v₂)) ∧
          Disjoint S (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂) ∧
          Disjoint S (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁) ∧
          (edgeGraph u₁ v₁ ⊔ edgeGraph u₂ v₂ ⊔ S).HasPureCliqueDecomp r ∧
          (edgeGraph u₁ v₂ ⊔ edgeGraph u₂ v₁ ⊔ S).HasPureCliqueDecomp r := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_switch_blowup hr hη
  refine ⟨N₀, fun {n} hn G _ hmin F hF {i j} hij {u₁ u₂ v₁ v₂}
      hu₁ hu₂ hu_ne hv₁ hv₂ _ _ _ _ _ ↦ ?_⟩
  let m : ℕ := r - 1
  have hm_ge : 2 ≤ m := by omega
  have hrm : m + 1 = r := by omega
  have hm_pos : 0 < m := by omega
  have hui₁ : u₁.1 = i := mem_multipartitePart_iff.mp hu₁
  have hui₂ : u₂.1 = i := mem_multipartitePart_iff.mp hu₂
  have hvj₁ : v₁.1 = j := mem_multipartitePart_iff.mp hv₁
  have hvj₂ : v₂.1 = j := mem_multipartitePart_iff.mp hv₂
  obtain ⟨part, embT, hpart_inj, hpart_ne_i, hpart_lt_ne_j, hpart_last, hprop, hadj⟩ :=
    hN₀ hn G hmin F hF hij hu₁ hu₂ hv₁ hv₂
  let A_set : Finset (Fin r × Fin n) :=
    (Finset.univ.filter (fun a : Fin m ↦ a.val < r - 2)).image
      (fun a ↦ (part a, embT a ⟨0, by omega⟩))
  let g₁ (a c : Fin m) : Fin r × Fin n :=
    if c.val = 0 then
      if a.val < r - 2 then (part a, embT a ⟨0, by omega⟩) else v₁
    else (part a, embT a ⟨c.val, by omega⟩)
  let g₂ (a c : Fin m) : Fin r × Fin n :=
    if c.val = 0 then
      if a.val < r - 2 then (part a, embT a ⟨0, by omega⟩) else v₂
    else (part a, embT a ⟨m + c.val, by omega⟩)
  have hg₁_part : ∀ a c, (g₁ a c).1 = part a := fun a c ↦ by
    dsimp only [g₁]; split_ifs with hc hlt
    · rfl
    · have ha_lt : a.val < r - 1 := a.isLt
      have ha : a = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hpart_last, hvj₁]
    · rfl
  have hg₂_part : ∀ a c, (g₂ a c).1 = part a := fun a c ↦ by
    dsimp only [g₂]; split_ifs with hc hlt
    · rfl
    · have ha_lt : a.val < r - 1 := a.isLt
      have ha : a = ⟨r - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ha, hpart_last, hvj₂]
    · rfl
  have hg₁_inj : ∀ a₁ c₁ a₂ c₂, g₁ a₁ c₁ = g₁ a₂ c₂ → a₁ = a₂ ∧ c₁ = c₂ := by
    intro a₁ c₁ a₂ c₂ heq
    have ha : a₁ = a₂ := hpart_inj ((hg₁_part a₁ c₁).symm.trans
      ((congrArg Prod.fst heq).trans (hg₁_part a₂ c₂)))
    subst ha; refine ⟨rfl, ?_⟩
    dsimp only [g₁] at heq
    split_ifs at heq with h1 hlt h2 h2'
    · exact Fin.ext (h1.trans h2.symm)
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq)); dsimp at hc; omega
    · exact Fin.ext (h1.trans h2'.symm)
    · exact ((hprop a₁ ⟨c₂.val, by omega⟩).2.1 (congrArg Prod.snd heq).symm).elim
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq)); dsimp at hc; omega
    · exact ((hprop a₁ ⟨c₁.val, by omega⟩).2.1 (congrArg Prod.snd heq)).elim
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq))
      exact Fin.ext (by dsimp at hc; exact hc)
  have hg₂_inj : ∀ a₁ c₁ a₂ c₂, g₂ a₁ c₁ = g₂ a₂ c₂ → a₁ = a₂ ∧ c₁ = c₂ := by
    intro a₁ c₁ a₂ c₂ heq
    have ha : a₁ = a₂ := hpart_inj ((hg₂_part a₁ c₁).symm.trans
      ((congrArg Prod.fst heq).trans (hg₂_part a₂ c₂)))
    subst ha; refine ⟨rfl, ?_⟩
    dsimp only [g₂] at heq
    split_ifs at heq with h1 hlt h2 h2'
    · exact Fin.ext (h1.trans h2.symm)
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq)); dsimp at hc; omega
    · exact Fin.ext (h1.trans h2'.symm)
    · exact ((hprop a₁ ⟨m + c₂.val, by omega⟩).2.2.1 (congrArg Prod.snd heq).symm).elim
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq)); dsimp at hc; omega
    · exact ((hprop a₁ ⟨m + c₁.val, by omega⟩).2.2.1 (congrArg Prod.snd heq)).elim
    · have hc := congrArg Fin.val ((embT a₁).injective (congrArg Prod.snd heq))
      exact Fin.ext (by dsimp at hc; omega)
  have hg₁_ne_u : ∀ u, u.1 = i → ∀ a c, g₁ a c ≠ u := fun u hui a c heq ↦
    hpart_ne_i a ((hg₁_part a c).symm.trans ((congrArg Prod.fst heq).trans hui))
  have hg₂_ne_u : ∀ u, u.1 = i → ∀ a c, g₂ a c ≠ u := fun u hui a c heq ↦
    hpart_ne_i a ((hg₂_part a c).symm.trans ((congrArg Prod.fst heq).trans hui))
  obtain ⟨T₁, hT₁_le, hT₁_supp, _, _, hT₁_dec1, hT₁_dec2⟩ :=
    exists_star_transformer hm_ge hu_ne g₁ hg₁_inj (hg₁_ne_u u₁ hui₁) (hg₁_ne_u u₂ hui₂)
      (fun a c hc ↦ by simp only [g₁, hc, ite_false]; exact (hprop a _).2.2.2.1)
      (fun a c hc ↦ by simp only [g₁, hc, ite_false]; exact (hprop a _).2.2.2.2.1)
      (fun a₁ a₂ c₁ c₂ hne hor ↦ by
        dsimp only [g₁]; split_ifs with h1 hlt1 h2 hlt2 h2' hlt2'
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2)).elim
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2)).elim
        · exact hadj a₁ a₂ hne _ _
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2')).elim
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2')).elim
        · have ha1 : a₁.val < r - 1 := a₁.isLt; have ha2 : a₂.val < r - 1 := a₂.isLt
          have hlt2'' : a₂.val < r - 2 := by by_contra hge; exact hne (Fin.ext (by omega))
          exact ((hprop a₂ _).2.2.2.2.2 hlt2'').1
        · exact hadj a₁ a₂ hne _ _
        · have ha1 : a₁.val < r - 1 := a₁.isLt; have ha2 : a₂.val < r - 1 := a₂.isLt
          have hlt1'' : a₁.val < r - 2 := by by_contra hge; exact hne (Fin.ext (by omega))
          exact (((hprop a₁ _).2.2.2.2.2 hlt1'').1).symm
        · exact hadj a₁ a₂ hne _ _)
  obtain ⟨T₂, hT₂_le, hT₂_supp, _, _, hT₂_dec1, hT₂_dec2⟩ :=
    exists_star_transformer hm_ge hu_ne g₂ hg₂_inj (hg₂_ne_u u₁ hui₁) (hg₂_ne_u u₂ hui₂)
      (fun a c hc ↦ by simp only [g₂, hc, ite_false]; exact (hprop a _).2.2.2.1)
      (fun a c hc ↦ by simp only [g₂, hc, ite_false]; exact (hprop a _).2.2.2.2.1)
      (fun a₁ a₂ c₁ c₂ hne hor ↦ by
        dsimp only [g₂]; split_ifs with h1 hlt1 h2 hlt2 h2' hlt2'
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2)).elim
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2)).elim
        · exact hadj a₁ a₂ hne _ _
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2')).elim
        · exact (hor.elim (fun h ↦ h h1) (fun h ↦ h h2')).elim
        · have ha1 : a₁.val < r - 1 := a₁.isLt; have ha2 : a₂.val < r - 1 := a₂.isLt
          have hlt2'' : a₂.val < r - 2 := by by_contra hge; exact hne (Fin.ext (by omega))
          exact ((hprop a₂ _).2.2.2.2.2 hlt2'').2
        · exact hadj a₁ a₂ hne _ _
        · have ha1 : a₁.val < r - 1 := a₁.isLt; have ha2 : a₂.val < r - 1 := a₂.isLt
          have hlt1'' : a₁.val < r - 2 := by by_contra hge; exact hne (Fin.ext (by omega))
          exact (((hprop a₁ _).2.2.2.2.2 hlt1'').2).symm
        · exact hadj a₁ a₂ hne _ _)
  let W₁ : Finset (Fin r × Fin n) :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.2.val ≠ 0)).image
      (fun p ↦ g₁ p.1 p.2)
  let W₂ : Finset (Fin r × Fin n) :=
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin m × Fin m ↦ p.2.val ≠ 0)).image
      (fun p ↦ g₂ p.1 p.2)
  have hX₁_eq : Finset.univ.image (fun a : Fin m ↦ g₁ a ⟨0, hm_pos⟩) = insert v₁ A_set := by
    ext w; simp only [A_set, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; simp only [g₁, ite_true]; split_ifs with hlt
      · exact Or.inr ⟨a, hlt, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, hlt, rfl⟩)
      · exact ⟨⟨r - 2, by omega⟩, by simp [g₁]⟩
      · exact ⟨a, by simp [g₁, hlt]⟩
  have hX₂_eq : Finset.univ.image (fun a : Fin m ↦ g₂ a ⟨0, hm_pos⟩) = insert v₂ A_set := by
    ext w; simp only [A_set, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; simp only [g₂, ite_true]; split_ifs with hlt
      · exact Or.inr ⟨a, hlt, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, hlt, rfl⟩)
      · exact ⟨⟨r - 2, by omega⟩, by simp [g₂]⟩
      · exact ⟨a, by simp [g₂, hlt]⟩
  rw [hX₁_eq] at hT₁_supp hT₁_dec1 hT₁_dec2
  rw [hX₂_eq] at hT₂_supp hT₂_dec1 hT₂_dec2
  rw [hrm] at hT₁_dec1 hT₁_dec2 hT₂_dec1 hT₂_dec2
  have hW_form : ∀ w ∈ A_set ∪ W₁ ∪ W₂,
      ∃ (a : Fin m) (idx : Fin (2 * r)), w = (part a, embT a idx) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · rcases Finset.mem_union.mp hw1 with hwA | hwW1
      · rcases Finset.mem_image.mp hwA with ⟨a, _, rfl⟩; exact ⟨a, ⟨0, by omega⟩, rfl⟩
      · rcases Finset.mem_image.mp hwW1 with ⟨⟨a, c⟩, hc, rfl⟩
        have hcnz : c.val ≠ 0 := (Finset.mem_filter.mp hc).2
        exact ⟨a, ⟨c.val, by omega⟩, by simp [g₁, hcnz]⟩
    · rcases Finset.mem_image.mp hw2 with ⟨⟨a, c⟩, hc, rfl⟩
      have hcnz : c.val ≠ 0 := (Finset.mem_filter.mp hc).2
      exact ⟨a, ⟨m + c.val, by omega⟩, by simp [g₂, hcnz]⟩
  have hW_disjF : Disjoint (A_set ∪ W₁ ∪ W₂) F := Finset.disjoint_left.mpr fun w hw hF_w ↦ by
    rcases hW_form w hw with ⟨a, idx, rfl⟩; exact (hprop a idx).1 hF_w
  have hW_card : ∀ k : Fin r, ((A_set ∪ W₁ ∪ W₂) ∩ multipartitePart r n k).card ≤ 2 * r := by
    intro k; by_cases hk : ∃ a : Fin m, part a = k
    · rcases hk with ⟨a₀, rfl⟩
      have hsub : (A_set ∪ W₁ ∪ W₂) ∩ multipartitePart r n (part a₀) ⊆
          Finset.univ.image (fun idx : Fin (2 * r) ↦ (part a₀, embT a₀ idx)) := fun w hw ↦ by
        rcases hW_form w (Finset.mem_inter.mp hw).1 with ⟨a, idx, rfl⟩
        have ha : a = a₀ := hpart_inj (mem_multipartitePart_iff.mp (Finset.mem_inter.mp hw).2)
        subst ha; exact Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
    · have hempty : (A_set ∪ W₁ ∪ W₂) ∩ multipartitePart r n k = ∅ := by
        ext w; simp only [Finset.mem_inter, mem_multipartitePart_iff, Finset.notMem_empty,
          iff_false, not_and]
        intro hw hwk; rcases hW_form w hw with ⟨a, _, rfl⟩; exact hk ⟨a, hwk⟩
      rw [hempty, Finset.card_empty]; omega
  have hW₁_out : ∀ w ∈ W₁, w ∉ W₂ ∧ w ∉ A_set ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂ := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨⟨a, c⟩, hc, rfl⟩
    have hcnz : c.val ≠ 0 := (Finset.mem_filter.mp hc).2
    have hgw : g₁ a c = (part a, embT a ⟨c.val, by omega⟩) := by simp [g₁, hcnz]
    rw [hgw]
    refine ⟨fun hw2 ↦ ?_, fun hwA ↦ ?_, fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₁),
      fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₂),
      fun h ↦ (hprop a _).2.1 (congrArg Prod.snd h),
      fun h ↦ (hprop a _).2.2.1 (congrArg Prod.snd h)⟩
    · rcases Finset.mem_image.mp hw2 with ⟨⟨a', c'⟩, hc', heq⟩
      have hcnz' : c'.val ≠ 0 := (Finset.mem_filter.mp hc').2
      simp only [g₂, hcnz', ite_false] at heq
      have ha : a' = a := hpart_inj (congrArg Prod.fst heq); subst ha
      have hidx := congrArg Fin.val ((embT a').injective (congrArg Prod.snd heq))
      dsimp at hidx; omega
    · rcases Finset.mem_image.mp hwA with ⟨a', _, heq⟩
      have ha : a' = a := hpart_inj (congrArg Prod.fst heq); subst ha
      have hidx := congrArg Fin.val ((embT a').injective (congrArg Prod.snd heq))
      dsimp at hidx; omega
  have hW₂_out : ∀ w ∈ W₂, w ∉ A_set ∧ w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂ := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨⟨a, c⟩, hc, rfl⟩
    have hcnz : c.val ≠ 0 := (Finset.mem_filter.mp hc).2
    have hgw : g₂ a c = (part a, embT a ⟨m + c.val, by omega⟩) := by simp [g₂, hcnz]
    rw [hgw]
    refine ⟨fun hwA ↦ ?_, fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₁),
      fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₂),
      fun h ↦ (hprop a _).2.1 (congrArg Prod.snd h),
      fun h ↦ (hprop a _).2.2.1 (congrArg Prod.snd h)⟩
    rcases Finset.mem_image.mp hwA with ⟨a', _, heq⟩
    have ha : a' = a := hpart_inj (congrArg Prod.fst heq); subst ha
    have hidx := congrArg Fin.val ((embT a').injective (congrArg Prod.snd heq))
    dsimp at hidx; omega
  have hA_out : ∀ w ∈ A_set, w ≠ u₁ ∧ w ≠ u₂ ∧ w ≠ v₁ ∧ w ≠ v₂ := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    have hlt := (Finset.mem_filter.mp ha).2
    exact ⟨fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₁),
      fun h ↦ hpart_ne_i a ((congrArg Prod.fst h).trans hui₂),
      fun h ↦ hpart_lt_ne_j a hlt ((congrArg Prod.fst h).trans hvj₁),
      fun h ↦ hpart_lt_ne_j a hlt ((congrArg Prod.fst h).trans hvj₂)⟩
  have hcomb := switch_combine_stars hu_ne
    (fun h ↦ hij (hvj₁.symm.trans ((congrArg Prod.fst h).trans hui₁)).symm)
    (fun h ↦ hij (hvj₁.symm.trans ((congrArg Prod.fst h).trans hui₂)).symm)
    (finsetStarGraph_le_of_adj fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; exact (hprop a _).2.2.2.1)
    (finsetStarGraph_le_of_adj fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; exact (hprop a _).2.2.2.2.1)
    hT₁_le hT₂_le hT₁_supp hT₂_supp hT₁_dec1 hT₁_dec2 hT₂_dec1 hT₂_dec2
    hW₁_out hW₂_out hA_out
  exact ⟨_, _, hcomb.1, hW_disjF, hW_card, hcomb.2.1, hcomb.2.2.1, hcomb.2.2.2.1,
    hcomb.2.2.2.2.1, hcomb.2.2.2.2.2⟩

end StarAndSwitch

end SimpleGraph
