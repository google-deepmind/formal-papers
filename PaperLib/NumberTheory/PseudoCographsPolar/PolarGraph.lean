module

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph

/-!
# Cluster, Split, Monopolar, and Polar Graphs and the Eight-Vertex Cograph Threshold

This module develops the partition-defined hierarchy of cluster, split, monopolar, and polar simple
graphs on arbitrary vertex types, establishes their complement dualities, hereditary closure,
bipartite and complete-multipartite inclusions, additive threshold weight criteria, and small-order
automaticity, proves the exact disjoint-sum and complete-join polarity dichotomies, and establishes
the sharp seven-vertex threshold below which every finite cograph is polar together with the
eight-vertex non-polar cograph obstruction `wheelFour ⊕g pathGraph 3`.

## Main declarations

* `SimpleGraph.IsClusterGraph`, `SimpleGraph.IsSplitGraph`, `SimpleGraph.IsMonopolar`,
  `SimpleGraph.IsPolar`: cluster, split, monopolar, and polar graph predicates.
* `SimpleGraph.isClusterGraph_iff_compl_isCompleteMultipartite`,
  `SimpleGraph.isClusterGraph_iff_isEmpty_pathGraphThreeEmbedding`,
  `SimpleGraph.IsClusterGraph.isCograph`, `SimpleGraph.sum_isClusterGraph_iff`,
  `SimpleGraph.join_isCompleteMultipartite_iff`: cluster/multipartite duality and `P₃`-freeness.
* `SimpleGraph.IsSplitGraph.isMonopolar`, `SimpleGraph.IsBipartite.isMonopolar`,
  `SimpleGraph.IsMonopolar.isPolar`, `SimpleGraph.IsCompleteMultipartite.isPolar`,
  `SimpleGraph.isSplitGraph_compl`, `SimpleGraph.isPolar_compl`: inclusions and self-duality.
* `SimpleGraph.isSplitGraph_of_adj_iff_le_add`, `SimpleGraph.isCograph_of_adj_iff_le_add`,
  `SimpleGraph.isMonopolar_of_card_le_four`, `SimpleGraph.cycleGraph_five_isMonopolar`:
  additive threshold graphs, small-order bounds, and `C₅`.
* `SimpleGraph.sum_isMonopolar_iff`, `SimpleGraph.sum_isPolar_iff`, `SimpleGraph.join_isPolar_iff`,
  `SimpleGraph.IsCograph.isPolar_of_card_le_seven`, `SimpleGraph.wheelFour`,
  `SimpleGraph.not_wheelFour_sum_pathGraph_three_isPolar`: sum/join dichotomies and `|V| ≤ 7`.

## References

* Stacie Baumann, Joseph Briggs, *A Proof of the $(n,k,t)$-Conjectures*, arXiv:2210.08370 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cluster, Split, Monopolar, and Polar Graph Hierarchy -/

section Defs

variable {V : Type*} {G : SimpleGraph V}

/-- A simple graph `G` is a *cluster graph* if adjacency is transitive on distinct vertices:
whenever `G.Adj u v`, `G.Adj v w`, and `u ≠ w`, one has `G.Adj u w`. -/
def IsClusterGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

/-- Definitional equality for `SimpleGraph.IsClusterGraph`. -/
theorem isClusterGraph_def (G : SimpleGraph V) :
    G.IsClusterGraph = ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := rfl

/-- Logical characterization of `SimpleGraph.IsClusterGraph`. -/
@[grind =] theorem isClusterGraph_iff :
    G.IsClusterGraph ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w := Iff.rfl

/-- Decidability of `IsClusterGraph` on a finite vertex type with decidable adjacency. -/
instance instDecidableIsClusterGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Decidable G.IsClusterGraph := Fintype.decidableForallFintype

/-- The edgeless graph `⊥` on any vertex type is a cluster graph. -/
@[simp] theorem isClusterGraph_bot : (⊥ : SimpleGraph V).IsClusterGraph := by
  simp [isClusterGraph_iff]

/-- The complete graph `⊤` on any vertex type is a cluster graph. -/
@[simp]
theorem isClusterGraph_top : (⊤ : SimpleGraph V).IsClusterGraph := fun _ _ _ _ _ huw ↦ huw

/-- A simple graph `G` is a *split graph* if its vertex set admits a clique `K : Set V` whose
complement `Kᶜ` is an independent set in `G`. -/
def IsSplitGraph (G : SimpleGraph V) : Prop := ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ

/-- Definitional equality for `SimpleGraph.IsSplitGraph`. -/
theorem isSplitGraph_def (G : SimpleGraph V) :
    G.IsSplitGraph = ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ := rfl

/-- Logical characterization of `SimpleGraph.IsSplitGraph`. -/
@[grind =]
theorem isSplitGraph_iff : G.IsSplitGraph ↔ ∃ K : Set V, G.IsClique K ∧ G.IsIndepSet Kᶜ := Iff.rfl

/-- The edgeless graph `⊥` on any vertex type is a split graph. -/
@[simp] theorem isSplitGraph_bot : (⊥ : SimpleGraph V).IsSplitGraph :=
  ⟨∅, isClique_empty, fun _ _ _ _ _ h ↦ h⟩

/-- The complete graph `⊤` on any vertex type is a split graph. -/
@[simp] theorem isSplitGraph_top : (⊤ : SimpleGraph V).IsSplitGraph :=
  ⟨Set.univ, fun _ _ _ _ h ↦ h, by simp⟩

/-- A simple graph `G` is *monopolar* if there exists an independent set `A : Set V` whose
complement `Aᶜ` induces a cluster graph. -/
def IsMonopolar (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, G.IsIndepSet A ∧ (G.induce Aᶜ).IsClusterGraph

/-- Definitional equality for `SimpleGraph.IsMonopolar`. -/
theorem isMonopolar_def (G : SimpleGraph V) :
    G.IsMonopolar = ∃ A : Set V, G.IsIndepSet A ∧ (G.induce Aᶜ).IsClusterGraph := rfl

/-- Logical characterization of `SimpleGraph.IsMonopolar`. -/
@[grind =] theorem isMonopolar_iff :
    G.IsMonopolar ↔ ∃ A : Set V, G.IsIndepSet A ∧ (G.induce Aᶜ).IsClusterGraph := Iff.rfl

/-- The edgeless graph `⊥` on any vertex type is monopolar. -/
@[simp] theorem isMonopolar_bot : (⊥ : SimpleGraph V).IsMonopolar :=
  ⟨∅, by simp, fun _ _ _ huv _ _ ↦ False.elim huv⟩

/-- The complete graph `⊤` on any vertex type is monopolar. -/
@[simp] theorem isMonopolar_top : (⊤ : SimpleGraph V).IsMonopolar :=
  ⟨∅, by simp, fun _ _ _ _ _ huw ↦ Subtype.coe_ne_coe.mpr huw⟩

/-- A simple graph `G` is *polar* if there exists a subset `A : Set V` such that `G.induce A` is
complete multipartite and `G.induce Aᶜ` is a cluster graph. -/
def IsPolar (G : SimpleGraph V) : Prop :=
  ∃ A : Set V, (G.induce A).IsCompleteMultipartite ∧ (G.induce Aᶜ).IsClusterGraph

/-- Definitional equality for `SimpleGraph.IsPolar`. -/
theorem isPolar_def (G : SimpleGraph V) :
    G.IsPolar = ∃ A : Set V, (G.induce A).IsCompleteMultipartite ∧ (G.induce Aᶜ).IsClusterGraph :=
  rfl

/-- Logical characterization of `SimpleGraph.IsPolar`. -/
@[grind =] theorem isPolar_iff :
    G.IsPolar ↔ ∃ A : Set V, (G.induce A).IsCompleteMultipartite ∧ (G.induce Aᶜ).IsClusterGraph :=
  Iff.rfl

/-- The edgeless graph `⊥` on any vertex type is polar. -/
@[simp] theorem isPolar_bot : (⊥ : SimpleGraph V).IsPolar :=
  ⟨∅, IsCompleteMultipartite.bot.induce, fun _ _ _ huv _ _ ↦ False.elim huv⟩

/-- The complete graph `⊤` on any vertex type is polar. -/
@[simp] theorem isPolar_top : (⊤ : SimpleGraph V).IsPolar :=
  ⟨∅, IsCompleteMultipartite.top.induce, fun _ _ _ _ _ huw ↦ Subtype.coe_ne_coe.mpr huw⟩

end Defs

/-! ### 2. Complement Dualities, Hereditary Closure, Inclusions, and Threshold Graphs -/

section DualityAndClosure

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `G` is a cluster graph if and only if its complement `Gᶜ` is complete multipartite. -/
theorem isClusterGraph_iff_compl_isCompleteMultipartite :
    G.IsClusterGraph ↔ Gᶜ.IsCompleteMultipartite := by
  constructor
  · intro hG
    refine ⟨fun u v w huv hvw huw ↦ ?_⟩
    by_cases huv_eq : u = v
    · subst huv_eq; exact hvw huw
    · by_cases hvw_eq : v = w
      · subst hvw_eq; exact huv huw
      · have hadj_uv : G.Adj u v := by by_contra h; exact huv ⟨huv_eq, h⟩
        have hadj_vw : G.Adj v w := by by_contra h; exact hvw ⟨hvw_eq, h⟩
        exact huw.2 (hG hadj_uv hadj_vw huw.1)
  · intro hG u v w huv hvw huw
    by_contra hnot
    exact hG.trans u v w (fun hc ↦ hc.2 huv) (fun hc ↦ hc.2 hvw) ⟨huw, hnot⟩

/-- The complement `Gᶜ` is a cluster graph if and only if `G` is complete multipartite. -/
@[simp] theorem compl_isClusterGraph_iff : Gᶜ.IsClusterGraph ↔ G.IsCompleteMultipartite := by
  rw [isClusterGraph_iff_compl_isCompleteMultipartite, compl_compl]

/-- The complement `Gᶜ` is complete multipartite if and only if `G` is a cluster graph. -/
@[simp]
theorem compl_isCompleteMultipartite_iff : Gᶜ.IsCompleteMultipartite ↔ G.IsClusterGraph :=
  isClusterGraph_iff_compl_isCompleteMultipartite.symm

/-- `G` is a cluster graph iff `pathGraph 3` does not embed into `G` as an induced subgraph. -/
theorem isClusterGraph_iff_isEmpty_pathGraphThreeEmbedding :
    G.IsClusterGraph ↔ IsEmpty (pathGraph 3 ↪g G) := by
  constructor
  · intro hG
    refine ⟨fun e ↦ ?_⟩
    have h01 : G.Adj (e 0) (e 1) := e.map_rel_iff.mpr (by simp [pathGraph_adj])
    have h12 : G.Adj (e 1) (e 2) := e.map_rel_iff.mpr (by simp [pathGraph_adj])
    have h02 : ¬ G.Adj (e 0) (e 2) := mt e.map_rel_iff.mp (by simp [pathGraph_adj])
    exact h02 (hG h01 h12 (e.injective.ne (by decide)))
  · rintro ⟨hem⟩ u v w hab hbc huw
    by_contra hnot
    have hba := hab.symm; have hcb := hbc.symm
    have hnwu : ¬ G.Adj w u := fun h ↦ hnot h.symm
    have huv : u ≠ v := hab.ne; have hvw : v ≠ w := hbc.ne
    let e : pathGraph 3 ↪g G :=
      { toFun := ![u, v, w]
        inj' := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
        map_rel_iff' := fun {i j} ↦ by
          change G.Adj (![u, v, w] i) (![u, v, w] j) ↔ (pathGraph 3).Adj i j
          fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, *] }
    exact hem e

/-- Every cluster graph is a cograph. -/
theorem IsClusterGraph.isCograph (hG : G.IsClusterGraph) : G.IsCograph :=
  isCograph_compl.mp (isClusterGraph_iff_compl_isCompleteMultipartite.mp hG).isCograph

/-- Being a cluster graph is hereditary along graph embeddings. -/
theorem IsClusterGraph.comap (f : H ↪g G) (hG : G.IsClusterGraph) : H.IsClusterGraph :=
  fun _ _ _ huv hvw huw ↦
    f.map_rel_iff.mp (hG (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr hvw) (f.injective.ne huw))

/-- Every induced subgraph of a cluster graph is a cluster graph. -/
theorem IsClusterGraph.induce (hG : G.IsClusterGraph) (s : Set V) : (G.induce s).IsClusterGraph :=
  hG.comap (Embedding.induce s)

/-- Graph isomorphisms preserve the cluster-graph property. -/
theorem Iso.isClusterGraph_iff (e : G ≃g H) : G.IsClusterGraph ↔ H.IsClusterGraph :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

/-- A binary disjoint sum `G ⊕g H` is a cluster graph iff both `G` and `H` are cluster graphs. -/
@[simp] theorem sum_isClusterGraph_iff :
    (G ⊕g H).IsClusterGraph ↔ G.IsClusterGraph ∧ H.IsClusterGraph := by
  refine ⟨fun h ↦ ⟨h.comap Embedding.sumInl, h.comap Embedding.sumInr⟩, ?_⟩
  rintro ⟨hG, hH⟩ (u | u) (v | v) (w | w) huv hvw huw <;> simp only [sum_adj] at huv hvw ⊢
  · exact hG huv hvw (Sum.inl.inj_iff.not.mp huw)
  · exact hH huv hvw (Sum.inr.inj_iff.not.mp huw)

/-- A binary join `G.join H` is complete multipartite iff both `G` and `H` are. -/
@[simp] theorem join_isCompleteMultipartite_iff :
    (G.join H).IsCompleteMultipartite ↔ G.IsCompleteMultipartite ∧ H.IsCompleteMultipartite := by
  rw [← compl_isClusterGraph_iff, compl_join_eq_sum_compl, sum_isClusterGraph_iff,
    compl_isClusterGraph_iff, compl_isClusterGraph_iff]

/-- Any clique in `G` induces a cluster graph. -/
theorem IsClique.isClusterGraph_induce {s : Set V} (hs : G.IsClique s) :
    (G.induce s).IsClusterGraph :=
  fun u _ w _ _ huw ↦ hs u.property w.property (Subtype.coe_ne_coe.mpr huw)

/-- Any independent set in `G` induces an edgeless (hence cluster) graph. -/
theorem IsIndepSet.isClusterGraph_induce {s : Set V} (hs : G.IsIndepSet s) :
    (G.induce s).IsClusterGraph :=
  fun u v _ huv _ _ ↦ False.elim (hs u.property v.property (G.ne_of_adj huv) huv)

/-- Every split graph is monopolar. -/
theorem IsSplitGraph.isMonopolar (hG : G.IsSplitGraph) : G.IsMonopolar := by
  obtain ⟨K, hK, hKc⟩ := hG
  exact ⟨Kᶜ, hKc, (by rwa [compl_compl] : G.IsClique Kᶜᶜ).isClusterGraph_induce⟩

/-- Every bipartite graph is monopolar. -/
theorem IsBipartite.isMonopolar (hG : G.IsBipartite) : G.IsMonopolar := by
  obtain ⟨c⟩ := hG
  refine ⟨{v | c v = 0}, fun u hu v hv _ hadj ↦ c.valid hadj (hu.trans hv.symm),
    IsIndepSet.isClusterGraph_induce fun u hu v hv _ hadj ↦ ?_⟩
  have hcu : (c u).val ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
  have hcv : (c v).val ≠ 0 := fun h0 ↦ hv (Fin.ext h0)
  exact c.valid hadj (Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega))

/-- Every cluster graph is monopolar. -/
theorem IsClusterGraph.isMonopolar (hG : G.IsClusterGraph) : G.IsMonopolar :=
  ⟨∅, by simp, hG.induce ∅ᶜ⟩

/-- Every monopolar graph is polar. -/
theorem IsMonopolar.isPolar (hG : G.IsMonopolar) : G.IsPolar := by
  obtain ⟨A, hA, hAc⟩ := hG
  exact ⟨A, ⟨fun u _ w _ _ hadj ↦ hA u.property w.property (G.ne_of_adj hadj) hadj⟩, hAc⟩

/-- Every complete multipartite graph is polar. -/
theorem IsCompleteMultipartite.isPolar (hG : G.IsCompleteMultipartite) : G.IsPolar :=
  ⟨Set.univ, hG.induce, fun u ↦ False.elim (u.property (Set.mem_univ u.val))⟩

/-- Every split graph is polar. -/
theorem IsSplitGraph.isPolar (hG : G.IsSplitGraph) : G.IsPolar := hG.isMonopolar.isPolar

/-- Every bipartite graph is polar. -/
theorem IsBipartite.isPolar (hG : G.IsBipartite) : G.IsPolar := hG.isMonopolar.isPolar

/-- Every cluster graph is polar. -/
theorem IsClusterGraph.isPolar (hG : G.IsClusterGraph) : G.IsPolar := hG.isMonopolar.isPolar

private def inducePreimageEmbedding (f : H ↪g G) (s : Set V) :
    H.induce (f ⁻¹' s) ↪g G.induce s where
  toFun x := ⟨f x.val, x.property⟩
  inj' _ _ h := Subtype.ext (f.injective (congrArg Subtype.val h))
  map_rel_iff' := f.map_rel_iff

/-- Being a split graph is hereditary along graph embeddings. -/
theorem IsSplitGraph.comap (f : H ↪g G) (hG : G.IsSplitGraph) : H.IsSplitGraph := by
  obtain ⟨K, hK, hKc⟩ := hG
  exact ⟨f ⁻¹' K,
    fun x hx y hy hxy ↦ f.map_rel_iff.mp (hK hx hy (f.injective.ne hxy)),
    fun x hx y hy hxy ↦ mt f.map_rel_iff.mpr (hKc hx hy (f.injective.ne hxy))⟩

/-- Every induced subgraph of a split graph is a split graph. -/
theorem IsSplitGraph.induce (hG : G.IsSplitGraph) (s : Set V) : (G.induce s).IsSplitGraph :=
  hG.comap (Embedding.induce s)

/-- Graph isomorphisms preserve the split-graph property. -/
theorem Iso.isSplitGraph_iff (e : G ≃g H) : G.IsSplitGraph ↔ H.IsSplitGraph :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

/-- Being monopolar is hereditary along graph embeddings. -/
theorem IsMonopolar.comap (f : H ↪g G) (hG : G.IsMonopolar) : H.IsMonopolar := by
  obtain ⟨A, hA, hAc⟩ := hG
  exact ⟨f ⁻¹' A,
    fun x hx y hy hxy ↦ mt f.map_rel_iff.mpr (hA hx hy (f.injective.ne hxy)),
    hAc.comap (inducePreimageEmbedding f Aᶜ)⟩

/-- Every induced subgraph of a monopolar graph is monopolar. -/
theorem IsMonopolar.induce (hG : G.IsMonopolar) (s : Set V) : (G.induce s).IsMonopolar :=
  hG.comap (Embedding.induce s)

/-- Graph isomorphisms preserve monopolarity. -/
theorem Iso.isMonopolar_iff (e : G ≃g H) : G.IsMonopolar ↔ H.IsMonopolar :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

/-- Being polar is hereditary along graph embeddings. -/
theorem IsPolar.comap (f : H ↪g G) (hG : G.IsPolar) : H.IsPolar := by
  obtain ⟨A, hA, hAc⟩ := hG
  exact ⟨f ⁻¹' A, hA.comap (inducePreimageEmbedding f A),
    hAc.comap (inducePreimageEmbedding f Aᶜ)⟩

/-- Every induced subgraph of a polar graph is polar. -/
theorem IsPolar.induce (hG : G.IsPolar) (s : Set V) : (G.induce s).IsPolar :=
  hG.comap (Embedding.induce s)

/-- Graph isomorphisms preserve polarity. -/
theorem Iso.isPolar_iff (e : G ≃g H) : G.IsPolar ↔ H.IsPolar :=
  ⟨fun hG ↦ hG.comap e.symm.toEmbedding, fun hH ↦ hH.comap e.toEmbedding⟩

private lemma isSplitGraph_compl_of (hG : G.IsSplitGraph) : Gᶜ.IsSplitGraph := by
  obtain ⟨K, hK, hKc⟩ := hG
  exact ⟨Kᶜ, fun u hu v hv huv ↦ ⟨huv, hKc hu hv huv⟩,
    fun u hu v hv huv hc ↦ hc.2 (hK (not_not.mp hu) (not_not.mp hv) huv)⟩

/-- The complement of a graph is a split graph if and only if the graph itself is a split graph. -/
@[simp] theorem isSplitGraph_compl : Gᶜ.IsSplitGraph ↔ G.IsSplitGraph :=
  ⟨fun h ↦ by simpa only [compl_compl] using isSplitGraph_compl_of h, isSplitGraph_compl_of⟩

private lemma isPolar_compl_of (hG : G.IsPolar) : Gᶜ.IsPolar := by
  obtain ⟨A, hA, hAc⟩ := hG
  refine ⟨Aᶜ, ?_, ?_⟩
  · rw [induce_compl, compl_isCompleteMultipartite_iff]; exact hAc
  · rw [compl_compl, induce_compl, compl_isClusterGraph_iff]; exact hA

/-- The complement of a graph is polar if and only if the graph itself is polar. -/
@[simp] theorem isPolar_compl : Gᶜ.IsPolar ↔ G.IsPolar :=
  ⟨fun h ↦ by simpa only [compl_compl] using isPolar_compl_of h, isPolar_compl_of⟩

end DualityAndClosure

section ThresholdAndSmallOrders

variable {V : Type*} {G : SimpleGraph V}

/-- In an additive threshold graph with weight `w : V → ℕ` and threshold `T : ℕ` where distinct
vertices `x ≠ y` are adjacent iff `T ≤ w x + w y`, the heavy set `{x | T ≤ 2 * w x}` is a clique. -/
theorem isClique_setOf_le_two_mul (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) :
    G.IsClique {x : V | T ≤ 2 * w x} := by
  intro x hx y hy hxy; rw [Set.mem_ofPred_eq] at hx hy; rw [hadj hxy]; omega

/-- In an additive threshold graph with weight `w : V → ℕ` and threshold `T : ℕ` where distinct
vertices `x ≠ y` are adjacent iff `T ≤ w x + w y`, `{x | T ≤ 2 * w x}ᶜ` is an independent set. -/
theorem isIndepSet_compl_setOf_le_two_mul (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) :
    G.IsIndepSet {x : V | T ≤ 2 * w x}ᶜ := by
  intro x hx y hy hxy; rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx hy; rw [hadj hxy]; omega

/-- Every additive threshold graph with `w : V → ℕ` and threshold `T : ℕ` is a split graph. -/
theorem isSplitGraph_of_adj_iff_le_add (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) : G.IsSplitGraph :=
  ⟨{x | T ≤ 2 * w x}, isClique_setOf_le_two_mul w T hadj,
    isIndepSet_compl_setOf_le_two_mul w T hadj⟩

/-- Every additive threshold graph with weight `w : V → ℕ` and threshold `T : ℕ` is monopolar. -/
theorem isMonopolar_of_adj_iff_le_add (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) : G.IsMonopolar :=
  (isSplitGraph_of_adj_iff_le_add w T hadj).isMonopolar

/-- Every additive threshold graph with weight `w : V → ℕ` and threshold `T : ℕ` is polar. -/
theorem isPolar_of_adj_iff_le_add (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) : G.IsPolar :=
  (isSplitGraph_of_adj_iff_le_add w T hadj).isPolar

/-- Every additive threshold graph with weight `w : V → ℕ` and threshold `T : ℕ` is a cograph. -/
theorem isCograph_of_adj_iff_le_add (w : V → ℕ) (T : ℕ)
    (hadj : ∀ ⦃x y : V⦄, x ≠ y → (G.Adj x y ↔ T ≤ w x + w y)) : G.IsCograph := by
  rw [isCograph_iff_forall_not_isInducedP4]
  intro a b c d hp
  have h12 := (hadj hp.ne_12).mp (isInducedP4_iff.mp hp).1
  have h34 := (hadj hp.ne_34).mp (isInducedP4_iff.mp hp).2.2.1
  have h13 := mt (hadj hp.ne_13).mpr (isInducedP4_iff.mp hp).2.2.2.1
  have h24 := mt (hadj hp.ne_24).mpr (isInducedP4_iff.mp hp).2.2.2.2.1
  omega

/-- Every simple graph on at most one vertex is a cluster graph. -/
theorem isClusterGraph_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.IsClusterGraph :=
  fun u _ w _ _ huw ↦ False.elim (huw (Subsingleton.elim u w))

/-- Every simple graph on a finite vertex type of cardinality at most `2` is a cluster graph. -/
theorem isClusterGraph_of_card_le_two [Fintype V] (h : Fintype.card V ≤ 2) (G : SimpleGraph V) :
    G.IsClusterGraph := by
  rw [isClusterGraph_iff_isEmpty_pathGraphThreeEmbedding]
  refine ⟨fun e ↦ ?_⟩
  have hle := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_fin] at hle; omega

/-- Every simple graph on a finite vertex type of cardinality at most `4` is monopolar. -/
theorem isMonopolar_of_card_le_four [Fintype V] (h : Fintype.card V ≤ 4) (G : SimpleGraph V) :
    G.IsMonopolar := by
  classical
  by_cases htop : G = ⊤
  · subst htop; exact isMonopolar_top
  · have ⟨x, y, hxy, hnadj⟩ : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! hall; apply htop; ext u v; simp only [top_adj]; exact ⟨G.ne_of_adj, hall u v⟩
    let A : Set V := {x, y}
    have hA_indep : G.IsIndepSet A := by
      rintro u (rfl | rfl) v (rfl | rfl) huv
      · exact False.elim (huv rfl)
      · exact hnadj
      · exact fun hadj ↦ hnadj hadj.symm
      · exact False.elim (huv rfl)
    have hnt : Nontrivial A :=
      ⟨⟨x, Or.inl rfl⟩, ⟨y, Or.inr rfl⟩, fun heq ↦ hxy (congrArg Subtype.val heq)⟩
    have hA_gt : 1 < Fintype.card A := Fintype.one_lt_card
    have hsum : Fintype.card A + Fintype.card (↑Aᶜ) = Fintype.card V := by
      simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl A)
    exact ⟨A, hA_indep, isClusterGraph_of_card_le_two (by omega) (G.induce Aᶜ)⟩

/-- Every simple graph on a finite vertex type of cardinality at most `4` is polar. -/
theorem isPolar_of_card_le_four [Fintype V] (h : Fintype.card V ≤ 4) (G : SimpleGraph V) :
    G.IsPolar := (isMonopolar_of_card_le_four h G).isPolar

/-- The five-cycle `cycleGraph 5` is monopolar, witnessed by `{0, 2}`. -/
theorem cycleGraph_five_isMonopolar : (cycleGraph 5).IsMonopolar := by
  refine ⟨{x : Fin 5 | x = 0 ∨ x = 2}, ?_, ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl) huv <;> revert huv <;> decide
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw huw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] at hu hv hw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [Subtype.ext_iff, cycleGraph_adj]

/-- The five-cycle `cycleGraph 5` is polar. -/
theorem cycleGraph_five_isPolar : (cycleGraph 5).IsPolar := cycleGraph_five_isMonopolar.isPolar

end ThresholdAndSmallOrders

/-! ### 3. Disjoint-Sum and Complete-Join Polarity Dichotomies -/

section SumJoinDichotomy

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def sumSet (A₁ : Set V) (A₂ : Set W) : Set (V ⊕ W) :=
  {x | Sum.elim (· ∈ A₁) (· ∈ A₂) x}

private def sumInduceComplIso (G : SimpleGraph V) (H : SimpleGraph W) (A₁ : Set V) (A₂ : Set W) :
    (G ⊕g H).induce (sumSet A₁ A₂)ᶜ ≃g G.induce A₁ᶜ ⊕g H.induce A₂ᶜ where
  toFun
    | ⟨Sum.inl u, hu⟩ => Sum.inl ⟨u, hu⟩
    | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, hw⟩
  invFun
    | Sum.inl ⟨u, hu⟩ => ⟨Sum.inl u, hu⟩
    | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, hw⟩
  left_inv := by rintro ⟨u | w, h⟩ <;> rfl
  right_inv := by rintro (⟨u, h⟩ | ⟨w, h⟩) <;> rfl
  map_rel_iff' := by rintro ⟨u | u, hu⟩ ⟨v | v, hv⟩ <;> simp

/-- A binary disjoint sum `G ⊕g H` is monopolar if and only if both `G` and `H` are monopolar. -/
@[simp]
theorem sum_isMonopolar_iff : (G ⊕g H).IsMonopolar ↔ G.IsMonopolar ∧ H.IsMonopolar := by
  refine ⟨fun h ↦ ⟨h.comap Embedding.sumInl, h.comap Embedding.sumInr⟩, ?_⟩
  rintro ⟨⟨A₁, hA₁, hA₁c⟩, ⟨A₂, hA₂, hA₂c⟩⟩
  refine ⟨sumSet A₁ A₂, ?_, (sumInduceComplIso G H A₁ A₂).isClusterGraph_iff.mpr
    (sum_isClusterGraph_iff.mpr ⟨hA₁c, hA₂c⟩)⟩
  rintro (u | u) hu (v | v) hv huv <;> simp only [sum_adj, not_false_eq_true]
  · exact hA₁ hu hv (Sum.inl.inj_iff.not.mp huv)
  · exact hA₂ hu hv (Sum.inr.inj_iff.not.mp huv)

private lemma sum_isPolar_of_left_isPolar_right_isClusterGraph
    (hG : G.IsPolar) (hH : H.IsClusterGraph) : (G ⊕g H).IsPolar := by
  obtain ⟨A₁, hA₁, hA₁c⟩ := hG
  let emb : (G ⊕g H).induce (sumSet A₁ ∅) ↪g G.induce A₁ :=
    { toFun
        | ⟨Sum.inl u, hu⟩ => ⟨u, hu⟩
        | ⟨Sum.inr _, hw⟩ => False.elim hw
      inj' := by
        rintro ⟨u | _, hu⟩ ⟨v | _, hv⟩ h
        · exact Subtype.ext (congrArg Sum.inl (congrArg Subtype.val h))
        all_goals exact False.elim (by assumption)
      map_rel_iff' := by
        rintro ⟨u | _, hu⟩ ⟨v | _, hv⟩
        · exact Iff.rfl
        all_goals exact False.elim (by assumption) }
  exact ⟨sumSet A₁ ∅, hA₁.comap emb,
    (sumInduceComplIso G H A₁ ∅).isClusterGraph_iff.mpr
      (sum_isClusterGraph_iff.mpr ⟨hA₁c, hH.induce ∅ᶜ⟩)⟩

/-- Disjoint-sum polarity dichotomy: `G ⊕g H` is polar iff both summands are monopolar, or one
summand is polar and the other is a cluster graph. -/
theorem sum_isPolar_iff :
    (G ⊕g H).IsPolar ↔
      (G.IsMonopolar ∧ H.IsMonopolar) ∨
      (G.IsPolar ∧ H.IsClusterGraph) ∨
      (G.IsClusterGraph ∧ H.IsPolar) := by
  constructor
  · intro h
    have hGP : G.IsPolar := h.comap Embedding.sumInl
    have hHP : H.IsPolar := h.comap Embedding.sumInr
    obtain ⟨A, hA, hAc⟩ := h
    let A₁ : Set V := Sum.inl ⁻¹' A
    let A₂ : Set W := Sum.inr ⁻¹' A
    have hA₁c : (G.induce A₁ᶜ).IsClusterGraph :=
      hAc.comap (inducePreimageEmbedding Embedding.sumInl Aᶜ)
    have hA₂c : (H.induce A₂ᶜ).IsClusterGraph :=
      hAc.comap (inducePreimageEmbedding Embedding.sumInr Aᶜ)
    by_cases h1 : A₁.Nonempty
    · by_cases h2 : A₂.Nonempty
      · obtain ⟨u₀, hu₀⟩ := h1; obtain ⟨w₀, hw₀⟩ := h2
        have hA₁_ind : G.IsIndepSet A₁ := fun u hu u' hu' _ ↦
          hA.trans ⟨Sum.inl u, hu⟩ ⟨Sum.inr w₀, hw₀⟩ ⟨Sum.inl u', hu'⟩ (by simp) (by simp)
        have hA₂_ind : H.IsIndepSet A₂ := fun w hw w' hw' _ ↦
          hA.trans ⟨Sum.inr w, hw⟩ ⟨Sum.inl u₀, hu₀⟩ ⟨Sum.inr w', hw'⟩ (by simp) (by simp)
        exact Or.inl ⟨⟨A₁, hA₁_ind, hA₁c⟩, ⟨A₂, hA₂_ind, hA₂c⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        let embH : H ↪g H.induce A₂ᶜ :=
          { toFun := fun w ↦ ⟨w, fun hw ↦ by rw [h2] at hw; exact hw⟩
            inj' := fun _ _ heq ↦ congrArg Subtype.val heq
            map_rel_iff' := Iff.rfl }
        exact Or.inr (Or.inl ⟨hGP, hA₂c.comap embH⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      let embG : G ↪g G.induce A₁ᶜ :=
        { toFun := fun u ↦ ⟨u, fun hu ↦ by rw [h1] at hu; exact hu⟩
          inj' := fun _ _ heq ↦ congrArg Subtype.val heq
          map_rel_iff' := Iff.rfl }
      exact Or.inr (Or.inr ⟨hA₁c.comap embG, hHP⟩)
  · rintro (⟨hG, hH⟩ | ⟨hG, hH⟩ | ⟨hG, hH⟩)
    · exact (sum_isMonopolar_iff.mpr ⟨hG, hH⟩).isPolar
    · exact sum_isPolar_of_left_isPolar_right_isClusterGraph hG hH
    · exact Iso.sumComm.isPolar_iff.mpr (sum_isPolar_of_left_isPolar_right_isClusterGraph hH hG)

/-- Complete-join polarity dichotomy: `G.join H` is polar iff both `Gᶜ` and `Hᶜ` are monopolar,
or one summand is polar and the other is complete multipartite. -/
theorem join_isPolar_iff :
    (G.join H).IsPolar ↔
      (Gᶜ.IsMonopolar ∧ Hᶜ.IsMonopolar) ∨
      (G.IsPolar ∧ H.IsCompleteMultipartite) ∨
      (G.IsCompleteMultipartite ∧ H.IsPolar) := by
  rw [← isPolar_compl, compl_join_eq_sum_compl, sum_isPolar_iff, isPolar_compl, isPolar_compl,
    compl_isClusterGraph_iff, compl_isClusterGraph_iff]

end SumJoinDichotomy

/-! ### 4. Sharp Seven-Vertex Cograph Polarity Threshold and `W₄ ⊕ P₃` Counterexample -/

section ThresholdAndWheel

private lemma isPolar_of_disconnected_cograph_le_seven.{u} {n : ℕ} (hn : n ≤ 7)
    (ih : ∀ m < n, m ≤ 7 → ∀ {U : Type u} [Fintype U], Fintype.card U = m →
      ∀ {K : SimpleGraph U}, K.IsCograph → K.IsPolar)
    {W : Type u} [Fintype W] (hcard : Fintype.card W = n) {G : SimpleGraph W}
    (hG : G.IsCograph) (hdisc : ¬ G.Preconnected) :
    G.IsPolar := by
  classical
  obtain ⟨s, hs, hsc, hno⟩ := exists_clopen_split_of_not_preconnected hdisc
  rw [(clopenSumIso G s hno).isPolar_iff, sum_isPolar_iff]
  have hs_ne : Nonempty s := hs.to_subtype
  have hsc_ne : Nonempty (↑sᶜ) := hsc.to_subtype
  have ha_pos : 0 < Fintype.card s := Fintype.card_pos
  have hb_pos : 0 < Fintype.card (↑sᶜ) := Fintype.card_pos
  have hsum : Fintype.card s + Fintype.card (↑sᶜ) = n := by
    rw [← hcard]; simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl s)
  by_cases ha2 : Fintype.card s ≤ 2
  · exact Or.inr (Or.inr ⟨isClusterGraph_of_card_le_two ha2 _,
      ih (Fintype.card (↑sᶜ)) (by omega) (by omega) rfl (hG.induce sᶜ)⟩)
  · by_cases hb2 : Fintype.card (↑sᶜ) ≤ 2
    · exact Or.inr (Or.inl ⟨ih (Fintype.card s) (by omega) (by omega) rfl (hG.induce s),
        isClusterGraph_of_card_le_two hb2 _⟩)
    · exact Or.inl ⟨isMonopolar_of_card_le_four (by omega) _,
        isMonopolar_of_card_le_four (by omega) _⟩

private lemma isPolar_of_cograph_card_aux.{u} :
    ∀ n : ℕ, n ≤ 7 → ∀ {W : Type u} [Fintype W], Fintype.card W = n →
      ∀ {G : SimpleGraph W}, G.IsCograph → G.IsPolar := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn W _ hcard G hG
    by_cases hn4 : n ≤ 4
    · exact isPolar_of_card_le_four (by omega) G
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      rcases hG.not_preconnected_or_not_preconnected_compl with h1 | h2
      · exact isPolar_of_disconnected_cograph_le_seven hn ih hcard hG h1
      · exact isPolar_compl.mp (isPolar_of_disconnected_cograph_le_seven hn ih hcard
          (isCograph_compl.mpr hG) h2)

/-- Every cograph on a finite vertex type of cardinality at most `7` is polar. -/
theorem IsCograph.isPolar_of_card_le_seven {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcard : Fintype.card V ≤ 7) (hG : G.IsCograph) : G.IsPolar :=
  isPolar_of_cograph_card_aux (Fintype.card V) hcard rfl hG

/-- The five-vertex wheel graph `W₄ = K₁ ∇ C₄` on `Fin 1 ⊕ Fin 4`, defined as the binary complete
join `(⊤ : SimpleGraph (Fin 1)).join (cycleGraph 4)`. -/
def wheelFour : SimpleGraph (Fin 1 ⊕ Fin 4) := (⊤ : SimpleGraph (Fin 1)).join (cycleGraph 4)

/-- Definitional equality for `SimpleGraph.wheelFour`. -/
theorem wheelFour_def : wheelFour = (⊤ : SimpleGraph (Fin 1)).join (cycleGraph 4) := rfl

/-- Decidability of adjacency in `wheelFour`. -/
instance instDecidableRelWheelFourAdj : DecidableRel wheelFour.Adj :=
  inferInstanceAs <| DecidableRel ((⊤ : SimpleGraph (Fin 1)).join (cycleGraph 4)).Adj

/-- Apex vertices in `wheelFour` are not adjacent to each other. -/
@[simp] theorem wheelFour_adj_inl (u v : Fin 1) : ¬ wheelFour.Adj (.inl u) (.inl v) := by
  simp [wheelFour, Subsingleton.elim u v]

/-- Rim vertices in `wheelFour` are adjacent iff they are adjacent in `cycleGraph 4`. -/
@[simp] theorem wheelFour_adj_inr {u v : Fin 4} :
    wheelFour.Adj (.inr u) (.inr v) ↔ (cycleGraph 4).Adj u v := by simp [wheelFour]

/-- The apex of `wheelFour` is adjacent to every rim vertex. -/
@[simp]
theorem wheelFour_adj_inl_inr (u : Fin 1) (v : Fin 4) : wheelFour.Adj (.inl u) (.inr v) := by
  simp [wheelFour]

/-- Every rim vertex of `wheelFour` is adjacent to the apex. -/
@[simp]
theorem wheelFour_adj_inr_inl (v : Fin 4) (u : Fin 1) : wheelFour.Adj (.inr v) (.inl u) := by
  simp [wheelFour]

/-- Adjacency in `wheelFour` splits by cases on the apex `Fin 1` and rim `Fin 4`. -/
@[grind =] theorem wheelFour_adj {x y : Fin 1 ⊕ Fin 4} :
    wheelFour.Adj x y ↔
      match x, y with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr u, Sum.inr v => (cycleGraph 4).Adj u v
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True := by
  cases x <;> cases y <;> simp

/-- Tripartite fiber family `(Fin 1, Fin 2, Fin 2)` of `K_{1,2,2}` indexed by `Fin 3`. -/
abbrev wheelFourPart (i : Fin 3) : Type := Fin (if i = 0 then 1 else 2)

/-- Explicit graph isomorphism `W₄ ≃g K_{1,2,2}` identifying the apex with part `0` and the two
antipodal rim pairs `{0, 2}` and `{1, 3}` of `C₄` with parts `1` and `2`. -/
@[simps!] def wheelFourTripartiteIso : wheelFour ≃g completeMultipartiteGraph wheelFourPart where
  toFun
    | .inl 0 => ⟨0, 0⟩
    | .inr 0 => ⟨1, 0⟩
    | .inr 1 => ⟨2, 0⟩
    | .inr 2 => ⟨1, 1⟩
    | .inr 3 => ⟨2, 1⟩
  invFun
    | ⟨0, 0⟩ => .inl 0
    | ⟨1, 0⟩ => .inr 0
    | ⟨1, 1⟩ => .inr 2
    | ⟨2, 0⟩ => .inr 1
    | ⟨2, 1⟩ => .inr 3
  left_inv
    | .inl 0 => rfl
    | .inr v => by fin_cases v <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> fin_cases x <;> rfl
  map_rel_iff' {x y} := by
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> decide

/-- The five-vertex wheel `wheelFour` (`W₄ ≅ K_{1,2,2}`) is complete multipartite. -/
theorem wheelFour_isCompleteMultipartite : wheelFour.IsCompleteMultipartite :=
  (completeMultipartiteGraph.isCompleteMultipartite wheelFourPart).comap
    wheelFourTripartiteIso.toEmbedding

/-- The five-vertex wheel `wheelFour` is a cograph. -/
theorem wheelFour_isCograph : wheelFour.IsCograph := wheelFour_isCompleteMultipartite.isCograph

/-- The five-vertex wheel `wheelFour` is polar. -/
theorem wheelFour_isPolar : wheelFour.IsPolar := wheelFour_isCompleteMultipartite.isPolar

private lemma false_of_cluster_induce {V : Type*} {G : SimpleGraph V} {s : Set V}
    (hs : (G.induce s).IsClusterGraph) {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hne : x ≠ z) (hxz : ¬ G.Adj x z) : False :=
  hxz (hs (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) (w := ⟨z, hz⟩) hxy hyz fun h ↦ hne (congrArg Subtype.val h))

/-- The five-vertex wheel `wheelFour` is not monopolar: any independent set meets at most one of
the three parts of `K_{1,2,2}`, leaving an induced `P₃` in its complement. -/
theorem not_wheelFour_isMonopolar : ¬ wheelFour.IsMonopolar := by
  rintro ⟨A, hA, hAc⟩
  by_cases hv₀ : (Sum.inl 0 : Fin 1 ⊕ Fin 4) ∈ A
  · exact false_of_cluster_induce hAc (x := .inr 0) (y := .inr 1) (z := .inr 2)
      (fun h ↦ hA hv₀ h (by decide) (by decide))
      (fun h ↦ hA hv₀ h (by decide) (by decide))
      (fun h ↦ hA hv₀ h (by decide) (by decide))
      (by decide) (by decide) (by decide) (by decide)
  · by_cases hu : (Sum.inr 0 : Fin 1 ⊕ Fin 4) ∈ A ∨ (Sum.inr 2 : Fin 1 ⊕ Fin 4) ∈ A
    · have hw₁ : (Sum.inr 1 : Fin 1 ⊕ Fin 4) ∈ Aᶜ := fun hw ↦
        hu.elim (fun h ↦ hA h hw (by decide) (by decide)) (fun h ↦ hA h hw (by decide) (by decide))
      have hw₂ : (Sum.inr 3 : Fin 1 ⊕ Fin 4) ∈ Aᶜ := fun hw ↦
        hu.elim (fun h ↦ hA h hw (by decide) (by decide)) (fun h ↦ hA h hw (by decide) (by decide))
      exact false_of_cluster_induce hAc hw₁ hv₀ hw₂ (by decide) (by decide) (by decide) (by decide)
    · rw [not_or] at hu
      exact false_of_cluster_induce hAc hu.1 hv₀ hu.2
        (by decide) (by decide) (by decide) (by decide)

/-- The five-vertex wheel `wheelFour` is not a cluster graph. -/
theorem not_wheelFour_isClusterGraph : ¬ wheelFour.IsClusterGraph :=
  fun h ↦ not_wheelFour_isMonopolar h.isMonopolar

/-- The three-vertex path `pathGraph 3` is not a cluster graph. -/
theorem not_pathGraph_three_isClusterGraph : ¬ (pathGraph 3).IsClusterGraph := by
  rw [isClusterGraph_iff_isEmpty_pathGraphThreeEmbedding]; exact fun ⟨hem⟩ ↦ hem Embedding.refl

/-- The eight-vertex disjoint sum `wheelFour ⊕g pathGraph 3` is a cograph. -/
theorem wheelFour_sum_pathGraph_three_isCograph : (wheelFour ⊕g pathGraph 3).IsCograph :=
  isCograph_sum_iff.mpr ⟨wheelFour_isCograph, isCograph_of_ncard_le_three (by simp)⟩

/-- The eight-vertex cograph `wheelFour ⊕g pathGraph 3` is not polar, demonstrating sharpness of
the seven-vertex bound in `IsCograph.isPolar_of_card_le_seven`. -/
theorem not_wheelFour_sum_pathGraph_three_isPolar : ¬ (wheelFour ⊕g pathGraph 3).IsPolar := by
  rw [sum_isPolar_iff]
  rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩)
  · exact not_wheelFour_isMonopolar h1
  · exact not_pathGraph_three_isClusterGraph h2
  · exact not_wheelFour_isClusterGraph h3

end ThresholdAndWheel

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Nontrivial positive witness on `Fin 3`: `(pathGraph 3)ᶜ` (`K₂ ⊕ K₁`) has both edges and
non-edges and is a cluster graph. -/
theorem exists_isClusterGraph_fin_three :
    ∃ G : SimpleGraph (Fin 3), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsClusterGraph := by
  refine ⟨(pathGraph 3)ᶜ, ?_, ?_, by decide⟩
  · intro h; exact (h ▸ (by decide : (pathGraph 3)ᶜ.Adj 0 2) : (⊥ : SimpleGraph (Fin 3)).Adj 0 2)
  · intro h
    exact (by decide : ¬ (pathGraph 3)ᶜ.Adj 0 1)
      (h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1))

/-- Nontrivial negative witness on `Fin 3`: `pathGraph 3` is not a cluster graph. -/
theorem exists_not_isClusterGraph_fin_three : ∃ G : SimpleGraph (Fin 3), ¬ G.IsClusterGraph :=
  ⟨pathGraph 3, not_pathGraph_three_isClusterGraph⟩

/-- The four-cycle `cycleGraph 4` is not a split graph (witnessing `IsBipartite ⊈ IsSplitGraph`
and `IsMonopolar ⊈ IsSplitGraph`). -/
theorem not_cycleGraph_four_isSplitGraph : ¬ (cycleGraph 4).IsSplitGraph := by
  rintro ⟨K, hK, hKc⟩
  have hn13 : ¬ ((1 : Fin 4) ∈ K ∧ (3 : Fin 4) ∈ K) :=
    fun ⟨h1, h3⟩ ↦ absurd (hK h1 h3 (by decide)) (by decide)
  by_cases h0 : (0 : Fin 4) ∈ K
  · have h2 : (2 : Fin 4) ∈ Kᶜ := fun h2K ↦ absurd (hK h0 h2K (by decide)) (by decide)
    exact hn13 ⟨by by_contra h1c; exact hKc h1c h2 (by decide) (by decide),
      by by_contra h3c; exact hKc h2 h3c (by decide) (by decide)⟩
  · exact hn13 ⟨by by_contra h1c; exact hKc h0 h1c (by decide) (by decide),
      by by_contra h3c; exact hKc h3c h0 (by decide) (by decide)⟩

/-- Nontrivial positive witness on `Fin 4`: the additive threshold graph with `w = Fin.val` and
`T = 3` has both edges and non-edges and is a split graph. -/
theorem exists_isSplitGraph_fin_four :
    ∃ G : SimpleGraph (Fin 4), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsSplitGraph := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun x y ↦ x ≠ y ∧ 3 ≤ x.val + y.val
      symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, by omega⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  refine ⟨G, ?_, ?_,
    isSplitGraph_of_adj_iff_le_add Fin.val 3 fun x y hxy ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hxy, h⟩⟩⟩
  · intro h; exact (h ▸ (⟨by decide, by decide⟩ : G.Adj 1 2) : (⊥ : SimpleGraph (Fin 4)).Adj 1 2)
  · intro h
    have hnadj : ¬ G.Adj 0 1 := fun ⟨_, hle⟩ ↦ absurd hle (by decide)
    exact hnadj (h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1))

/-- Nontrivial negative witness on `Fin 4`: `cycleGraph 4` is not a split graph. -/
theorem exists_not_isSplitGraph_fin_four : ∃ G : SimpleGraph (Fin 4), ¬ G.IsSplitGraph :=
  ⟨cycleGraph 4, not_cycleGraph_four_isSplitGraph⟩

/-- The complement `wheelFourᶜ` (`K₁ ⊕ 2K₂`) is a cluster graph, hence monopolar (showing that
monopolarity is not invariant under complementation, as `¬ wheelFour.IsMonopolar`). -/
theorem wheelFour_compl_isClusterGraph : wheelFourᶜ.IsClusterGraph :=
  compl_isClusterGraph_iff.mpr wheelFour_isCompleteMultipartite

/-- Nontrivial positive witness on `Fin 5`: `cycleGraph 5` has both edges and non-edges and is
monopolar. -/
theorem exists_isMonopolar_fin_five :
    ∃ G : SimpleGraph (Fin 5), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsMonopolar := by
  refine ⟨cycleGraph 5, ?_, ?_, cycleGraph_five_isMonopolar⟩
  · intro h; exact (h ▸ (by decide : (cycleGraph 5).Adj 0 1) : (⊥ : SimpleGraph (Fin 5)).Adj 0 1)
  · intro h
    exact (by decide : ¬ (cycleGraph 5).Adj 0 2)
      (h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2))

/-- Nontrivial negative witness on `Fin 1 ⊕ Fin 4`: `wheelFour` is not monopolar while its
complement `wheelFourᶜ` is monopolar. -/
theorem exists_not_isMonopolar_wheel :
    ∃ G : SimpleGraph (Fin 1 ⊕ Fin 4), Gᶜ.IsMonopolar ∧ ¬ G.IsMonopolar :=
  ⟨wheelFour, wheelFour_compl_isClusterGraph.isMonopolar, not_wheelFour_isMonopolar⟩

/-- Nontrivial positive witness on `(Fin 1 ⊕ Fin 4) ⊕ Fin 3`: `wheelFourᶜ ⊕g pathGraph 3` has
both edges and non-edges and is polar. -/
theorem exists_isPolar_sum_eight :
    ∃ G : SimpleGraph ((Fin 1 ⊕ Fin 4) ⊕ Fin 3), G ≠ ⊥ ∧ G ≠ ⊤ ∧ G.IsPolar := by
  refine ⟨wheelFourᶜ ⊕g pathGraph 3, ?_, ?_,
    sum_isPolar_iff.mpr (Or.inr (Or.inr
      ⟨wheelFour_compl_isClusterGraph, isPolar_of_card_le_four (by decide) (pathGraph 3)⟩))⟩
  · intro h
    have hadj : (wheelFourᶜ ⊕g pathGraph 3).Adj (.inr 0) (.inr 1) := sum_adj_inr.mpr (by decide)
    rw [h] at hadj; exact hadj
  · intro h; have hnadj : ¬ (wheelFourᶜ ⊕g pathGraph 3).Adj (.inl (.inl 0)) (.inr 0) := by simp
    rw [h] at hnadj; exact hnadj (by decide)

/-- Negative witness on `(Fin 1 ⊕ Fin 4) ⊕ Fin 3`: `wheelFour ⊕g pathGraph 3` is not polar. -/
theorem exists_not_isPolar_sum_eight :
    ∃ G : SimpleGraph ((Fin 1 ⊕ Fin 4) ⊕ Fin 3), G.IsCograph ∧ ¬ G.IsPolar :=
  ⟨wheelFour ⊕g pathGraph 3, wheelFour_sum_pathGraph_three_isCograph,
    not_wheelFour_sum_pathGraph_three_isPolar⟩

end Witnesses

end SimpleGraph
