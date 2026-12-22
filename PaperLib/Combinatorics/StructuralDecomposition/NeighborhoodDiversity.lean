module

public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Neighborhood Diversity of Simple Graphs

This module introduces twin classes, twin partitions, bounded neighborhood diversity, and the
neighborhood diversity invariant `SimpleGraph.neighborhoodDiversity` on `SimpleGraph V` over
universe-polymorphic vertex types `V : Type u`, following Lampis (2012)
(*Algorithmic meta-theorems for restrictions of treewidth*, Algorithmica 64(1):19–37, 2012):

1. **Twin classes (`def:sd_nd_twin_class`, `prop:sd_nd_twin_class_api`)**:
   - `SimpleGraph.IsTwinClass`, equivalence with clique-or-independent modules
     (`SimpleGraph.isTwinClass_iff_isModule_and_isClique_or_isIndepSet`), complement invariance,
     hereditary pullback (`SimpleGraph.IsTwinClass.of_embedding`,
     `SimpleGraph.IsTwinClass.induce`), and uniform complete-or-empty adjacency between disjoint
     twin classes (`SimpleGraph.IsTwinClass.adj_between_disjoint`).
2. **Twin partitions (`def:sd_nd_twin_partition`, `prop:sd_nd_twin_partition_api`)**:
   - `SimpleGraph.IsTwinPartition`, equivalence with `SimpleGraph.IsModularPartition` when all
     parts are nonempty (`SimpleGraph.IsTwinPartition.isModularPartition`), cardinality summation
     (`SimpleGraph.IsTwinPartition.sum_card_eq`), complement invariance, and hereditary pullback.
3. **Bounded neighborhood diversity (`def:sd_nd_diversity`)**:
   - `SimpleGraph.HasNeighborhoodDiversity`, monotonicity in `d`, finite vertex bound
     (`SimpleGraph.hasNeighborhoodDiversity_card`), hereditary pullback, complement/isomorphism
     invariance, `d = 0` and `d = 1` characterizations, and sum/join subadditivity.
4. **Neighborhood diversity invariant (`thm:sd_nd_diversity_properties`)**:
   - `SimpleGraph.neighborhoodDiversity`, realization by an all-nonempty twin partition on finite
     graphs (`SimpleGraph.exists_isTwinPartition_neighborhoodDiversity`), bounds, complement and
     isomorphism invariance, induced monotonicity, characterization
     `G.neighborhoodDiversity = 1 ↔ G = ⊤ ∨ G = ⊥` on nonempty graphs, and equality with
     `Fintype.card V` for twin-free finite graphs.
5. **Concrete non-trivial witnesses (`prop:sd_nd_witnesses`)**:
   - Exact values for `⊤`, `⊥` (`1 ≤ n`), `cycleGraph 4` (`2`), `pathGraph 4` (`4`), and
     `cycleGraph 5` (`5`).

## Main declarations

* `SimpleGraph.IsTwinClass`, `SimpleGraph.IsTwinClass.isModule`,
  `SimpleGraph.IsTwinClass.isClique_or_isIndepSet`,
  `SimpleGraph.isTwinClass_iff_isModule_and_isClique_or_isIndepSet`,
  `SimpleGraph.IsTwinClass.adj_between_disjoint`
* `SimpleGraph.IsTwinPartition`, `SimpleGraph.IsTwinPartition.sum_card_eq`,
  `SimpleGraph.IsTwinPartition.isModularPartition`
* `SimpleGraph.HasNeighborhoodDiversity`, `SimpleGraph.HasNeighborhoodDiversity.mono`,
  `SimpleGraph.hasNeighborhoodDiversity_card`, `SimpleGraph.HasNeighborhoodDiversity.induce`,
  `SimpleGraph.hasNeighborhoodDiversity_compl`
* `SimpleGraph.neighborhoodDiversity`, `SimpleGraph.exists_isTwinPartition_neighborhoodDiversity`,
  `SimpleGraph.neighborhoodDiversity_le_card`, `SimpleGraph.one_le_neighborhoodDiversity`,
  `SimpleGraph.neighborhoodDiversity_eq_zero_iff`, `SimpleGraph.neighborhoodDiversity_compl`,
  `SimpleGraph.Iso.neighborhoodDiversity_eq`, `SimpleGraph.neighborhoodDiversity_induce_le`,
  `SimpleGraph.neighborhoodDiversity_eq_card_of_not_hasTwinPair`
* `SimpleGraph.neighborhoodDiversity_top_fin`, `SimpleGraph.neighborhoodDiversity_bot_fin`,
  `SimpleGraph.neighborhoodDiversity_cycleGraph_four`,
  `SimpleGraph.neighborhoodDiversity_pathGraph_four`,
  `SimpleGraph.neighborhoodDiversity_cycleGraph_five`

## References

* Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, et al., *Density of
  Traceable Graphs*, arXiv:2506.22269 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function

namespace SimpleGraph

universe u

/-! ### Twin classes of simple graphs -/

section TwinClasses

variable {V : Type u} {G : SimpleGraph V} {S S₁ S₂ : Set V} {u v : V}

/-- A subset `S : Set V` is a *twin class* (or *neighborhood-diversity type*) of
`G : SimpleGraph V` if every pair of distinct vertices `u ≠ v` in `S` are twins in `G`. -/
def IsTwinClass (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → G.AreTwins u v

/-- Definitional expansion of `SimpleGraph.IsTwinClass`. -/
theorem isTwinClass_def (G : SimpleGraph V) (S : Set V) :
    G.IsTwinClass S = ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → G.AreTwins u v := by
  unfold IsTwinClass
  rfl

-- `@[simp]` omitted so `@[simp]` lemmas on `∅`, `{v}`, `ᶜ`, `⊥`, `⊤` remain in `simpNF`.
/-- Equivalence unfolding `SimpleGraph.IsTwinClass`. -/
@[grind =]
theorem isTwinClass_iff :
    G.IsTwinClass S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → G.AreTwins u v := by
  rw [isTwinClass_def]

/-- A subset `S` is a twin class in `G` if and only if any two vertices in `S` are either equal
or twins in `G`. -/
theorem isTwinClass_iff_eq_or_areTwins :
    G.IsTwinClass S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u = v ∨ G.AreTwins u v := by
  rw [isTwinClass_iff]
  exact ⟨fun h _ _ hu hv ↦ (eq_or_ne _ _).imp_right (h hu hv),
    fun h _ _ hu hv hne ↦ (h hu hv).resolve_left hne⟩

/-- Any subsingleton vertex subset is vacuously a twin class. -/
theorem isTwinClass_of_subsingleton (hS : S.Subsingleton) : G.IsTwinClass S := by
  rw [isTwinClass_iff]
  exact fun _ _ hu hv hne ↦ (hne (hS hu hv)).elim

/-- The empty set is a twin class of any simple graph. -/
@[simp]
theorem isTwinClass_empty : G.IsTwinClass ∅ :=
  isTwinClass_of_subsingleton Set.subsingleton_empty

/-- Every singleton `{v}` is a twin class of any simple graph. -/
@[simp]
theorem isTwinClass_singleton : G.IsTwinClass {v} :=
  isTwinClass_of_subsingleton Set.subsingleton_singleton

/-- Hereditary monotonicity of twin classes under subset inclusion. -/
theorem IsTwinClass.mono (hS : G.IsTwinClass S₂) (hsub : S₁ ⊆ S₂) : G.IsTwinClass S₁ := by
  rw [isTwinClass_iff] at hS ⊢
  exact fun _ _ hu hv hne ↦ hS (hsub hu) (hsub hv) hne

/-- Every twin class of `G` is a module of `G`. -/
theorem IsTwinClass.isModule (hS : G.IsTwinClass S) : G.IsModule S := by
  rw [isTwinClass_iff] at hS
  intro x hx u v hu hv
  rcases eq_or_ne u v with rfl | huv
  · rfl
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    exact (G.adj_comm x u).trans (((hS hu hv huv).adj_iff hxu hxv).trans (G.adj_comm v x))

/-- Within a twin class `S` of `G`, either every pair of distinct vertices is adjacent or no pair
of vertices is adjacent. -/
theorem IsTwinClass.adj_all_or_none (hS : G.IsTwinClass S) :
    (∀ ⦃u v : V⦄, u ∈ S → v ∈ S → u ≠ v → G.Adj u v) ∨
      (∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ¬ G.Adj u v) := by
  rw [isTwinClass_iff] at hS
  by_cases hadj : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v
  · left
    obtain ⟨u₀, hu₀, v₀, hv₀, h0⟩ := hadj
    intro u v hu hv huv
    have huv₀_adj : ∀ x ∈ S, x ≠ v₀ → G.Adj x v₀ := fun x hx hxv₀ ↦ by
      rcases eq_or_ne x u₀ with rfl | hxu₀
      · exact h0
      · have hne0 : v₀ ≠ u₀ := (G.ne_of_adj h0).symm
        exact ((hS hu₀ hx hxu₀.symm).adj_iff hne0 hxv₀.symm).mp h0
    rcases eq_or_ne u v₀ with rfl | huv₀
    · exact (huv₀_adj v hv huv.symm).symm
    · have h1 := huv₀_adj u hu huv₀
      rcases eq_or_ne v v₀ with rfl | hvv₀
      · exact h1
      · exact ((hS hv₀ hv hvv₀.symm).adj_iff huv₀ huv).mp h1.symm |>.symm
  · right
    push Not at hadj
    exact fun u v hu hv ↦ hadj u hu v hv

/-- Every twin class of `G` is either a clique or an independent set of `G`. -/
theorem IsTwinClass.isClique_or_isIndepSet (hS : G.IsTwinClass S) :
    G.IsClique S ∨ G.IsIndepSet S := by
  rcases hS.adj_all_or_none with h | h
  · left
    rw [SimpleGraph.isClique_iff]
    exact fun _ hu _ hv hne ↦ h hu hv hne
  · right
    rw [SimpleGraph.isIndepSet_iff]
    exact fun _ hu _ hv _ ↦ h hu hv

/-- A vertex subset `S` is a twin class of `G` if and only if `S` is a module of `G` that is
either a clique or an independent set. -/
theorem isTwinClass_iff_isModule_and_isClique_or_isIndepSet :
    G.IsTwinClass S ↔ G.IsModule S ∧ (G.IsClique S ∨ G.IsIndepSet S) := by
  refine ⟨fun hS ↦ ⟨hS.isModule, hS.isClique_or_isIndepSet⟩, fun ⟨hM, hCI⟩ ↦ ?_⟩
  rw [isTwinClass_iff]
  intro u v hu hv huv
  refine ⟨huv, fun w hwu hwv ↦ ?_⟩
  by_cases hw : w ∈ S
  · rcases hCI with hc | hi
    · rw [SimpleGraph.isClique_iff] at hc
      exact iff_of_true (hc hu hw hwu.symm) (hc hv hw hwv.symm)
    · rw [SimpleGraph.isIndepSet_iff] at hi
      exact iff_of_false (hi hu hw hwu.symm) (hi hv hw hwv.symm)
  · exact (G.adj_comm u w).trans ((hM hw hu hv).trans (G.adj_comm w v))

/-- Twin classes are invariant under graph complementation. -/
@[simp]
theorem isTwinClass_compl : Gᶜ.IsTwinClass S ↔ G.IsTwinClass S := by
  simp only [isTwinClass_iff, areTwins_compl]

/-- Every subset of vertices is a twin class of the edgeless graph `⊥`. -/
@[simp]
theorem isTwinClass_bot : (⊥ : SimpleGraph V).IsTwinClass S := by
  rw [isTwinClass_iff]
  exact fun _ _ _ _ h ↦ areTwins_bot_iff.mpr h

/-- Every subset of vertices is a twin class of the complete graph `⊤`. -/
@[simp]
theorem isTwinClass_top : (⊤ : SimpleGraph V).IsTwinClass S := by
  rw [isTwinClass_iff]
  exact fun _ _ _ _ h ↦ areTwins_top_iff.mpr h

/-- The entire vertex set `Set.univ` is a twin class of `G` if and only if `G = ⊤` or `G = ⊥`. -/
theorem isTwinClass_univ_iff : G.IsTwinClass Set.univ ↔ G = ⊤ ∨ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rcases h.adj_all_or_none with hadj | hnadj
  · left
    ext u v
    simp only [top_adj]
    exact ⟨G.ne_of_adj, fun huv ↦ hadj (Set.mem_univ u) (Set.mem_univ v) huv⟩
  · right
    ext u v
    simp only [bot_adj, iff_false]
    exact hnadj (Set.mem_univ u) (Set.mem_univ v)

/-- Twin classes pull back along induced graph embeddings. -/
theorem IsTwinClass.of_embedding {W : Type*} {H : SimpleGraph W} {S : Set W}
    (hS : H.IsTwinClass S) (f : G ↪g H) : G.IsTwinClass (f ⁻¹' S) := by
  rw [isTwinClass_iff] at hS ⊢
  intro u v hu hv huv
  have hf := hS hu hv (f.injective.ne huv)
  refine ⟨huv, fun w hwu hwv ↦ ?_⟩
  simpa only [f.map_adj_iff] using hf.adj_iff (f.injective.ne hwu) (f.injective.ne hwv)

/-- Twin classes restrict along induced subgraphs `G.induce T`. -/
theorem IsTwinClass.induce (hS : G.IsTwinClass S) (T : Set V) :
    (G.induce T).IsTwinClass (Subtype.val ⁻¹' S) :=
  hS.of_embedding (Embedding.induce T)

/-- Graph isomorphisms preserve twin classes via direct image. -/
theorem Iso.isTwinClass_image_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) {S : Set V} :
    H.IsTwinClass (e '' S) ↔ G.IsTwinClass S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpre : e.toEmbedding ⁻¹' (e '' S) = S := Set.preimage_image_eq S e.injective
    rw [← hpre]
    exact h.of_embedding e.toEmbedding
  · have himg : e '' S = e.symm.toEmbedding ⁻¹' S := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [himg]
    exact h.of_embedding e.symm.toEmbedding

/-- Graph isomorphisms preserve and reflect twin classes via preimage. -/
theorem Iso.isTwinClass_preimage_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) {S : Set W} :
    G.IsTwinClass (e ⁻¹' S) ↔ H.IsTwinClass S := by
  have himg : e '' (e ⁻¹' S) = S := e.toEquiv.image_preimage S
  have hiff := (e.isTwinClass_image_iff (S := e ⁻¹' S)).symm
  rwa [himg] at hiff

/-- Between two disjoint twin classes `S₁` and `S₂`, either every vertex in `S₁` is adjacent to
every vertex in `S₂` or no vertex in `S₁` is adjacent to any vertex in `S₂`. -/
theorem IsTwinClass.adj_between_disjoint (h₁ : G.IsTwinClass S₁) (h₂ : G.IsTwinClass S₂)
    (hdisj : Disjoint S₁ S₂) :
    (∀ ⦃u⦄, u ∈ S₁ → ∀ ⦃v⦄, v ∈ S₂ → G.Adj u v) ∨
      (∀ ⦃u⦄, u ∈ S₁ → ∀ ⦃v⦄, v ∈ S₂ → ¬ G.Adj u v) := by
  by_cases h : ∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v
  · left
    obtain ⟨u₀, hu₀, v₀, hv₀, h0⟩ := h
    intro u hu v hv
    have hv₀₁ : v₀ ∉ S₁ := Set.disjoint_right.mp hdisj hv₀
    have hu₂ : u ∉ S₂ := Set.disjoint_left.mp hdisj hu
    exact ((h₂.isModule).adj_iff hu₂ hv₀ hv).mp
      (((h₁.isModule).adj_iff_left hv₀₁ hu₀ hu).mp h0)
  · right
    push Not at h
    exact fun u hu v hv ↦ h u hu v hv

end TwinClasses

/-! ### Twin partitions of simple graphs -/

section TwinPartitions

variable {V : Type u} {G : SimpleGraph V}

/-- An indexed family `P : I → Set V` is a *twin partition* of `G : SimpleGraph V` if its parts
are pairwise disjoint, cover `Set.univ`, and each part `P i` is a twin class of `G` (empty parts
are permitted). -/
def IsTwinPartition (G : SimpleGraph V) {I : Type*} (P : I → Set V) : Prop :=
  Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧ ∀ i, G.IsTwinClass (P i)

/-- Definitional expansion of `SimpleGraph.IsTwinPartition`. -/
theorem isTwinPartition_def (G : SimpleGraph V) {I : Type*} (P : I → Set V) :
    G.IsTwinPartition P =
      (Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
        ∀ i, G.IsTwinClass (P i)) := by
  unfold IsTwinPartition
  rfl

-- `@[simp]` omitted so `@[simp]` lemmas such as `isTwinPartition_compl` remain in `simpNF`.
/-- Equivalence unfolding `SimpleGraph.IsTwinPartition`. -/
@[grind =]
theorem isTwinPartition_iff {I : Type*} {P : I → Set V} :
    G.IsTwinPartition P ↔
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
        ∀ i, G.IsTwinClass (P i) := by
  rw [isTwinPartition_def]

/-- The parts of a twin partition are pairwise disjoint. -/
theorem IsTwinPartition.pairwise_disjoint {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) : Pairwise (fun i j ↦ Disjoint (P i) (P j)) :=
  (isTwinPartition_iff.mp hP).1

/-- Distinct indices `i ≠ j` in a twin partition have disjoint parts. -/
theorem IsTwinPartition.disjoint {I : Type*} {P : I → Set V} (hP : G.IsTwinPartition P)
    {i j : I} (hij : i ≠ j) : Disjoint (P i) (P j) :=
  hP.pairwise_disjoint hij

/-- The parts of a twin partition cover the entire vertex set `Set.univ`. -/
theorem IsTwinPartition.iUnion_eq_univ {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) : (⋃ i, P i) = Set.univ :=
  (isTwinPartition_iff.mp hP).2.1

/-- Every part `P i` of a twin partition is a twin class of `G`. -/
theorem IsTwinPartition.isTwinClass {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) (i : I) : G.IsTwinClass (P i) :=
  (isTwinPartition_iff.mp hP).2.2 i

/-- If a vertex belongs to both `P i` and `P j` in a twin partition, then `i = j`. -/
theorem IsTwinPartition.eq_of_mem {I : Type*} {P : I → Set V} (hP : G.IsTwinPartition P)
    {i j : I} {v : V} (hi : v ∈ P i) (hj : v ∈ P j) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (hP.disjoint hij) hi hj

/-- Every vertex `v : V` belongs to a unique part `P i` of a twin partition. -/
theorem IsTwinPartition.exists_unique_mem {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) (v : V) : ∃! i : I, v ∈ P i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
  exact ⟨i, hi, fun j hj ↦ hP.eq_of_mem hj hi⟩

/-- Vertices belonging to distinct parts `i ≠ j` of a twin partition are distinct. -/
theorem IsTwinPartition.ne_of_mem_of_ne {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) {i j : I} {u v : V} (hij : i ≠ j)
    (hu : u ∈ P i) (hv : v ∈ P j) : u ≠ v :=
  fun huv ↦ hij (hP.eq_of_mem hu (huv ▸ hv))

/-- In a finite twin partition, the cardinalities of the parts sum to `Fintype.card V`. -/
theorem IsTwinPartition.sum_card_eq {I : Type*} [Fintype V] [Fintype I] {P : I → Set V}
    (hP : G.IsTwinPartition P) : ∑ i : I, (P i).ncard = Fintype.card V := by
  classical
  let e : (Σ i : I, P i) ≃ V :=
    { toFun := fun x ↦ x.2.val
      invFun := fun v ↦
        ⟨(hP.exists_unique_mem v).exists.choose,
          ⟨v, (hP.exists_unique_mem v).exists.choose_spec⟩⟩
      left_inv := fun ⟨_, ⟨v, hv⟩⟩ ↦
        Sigma.subtype_ext (hP.eq_of_mem (hP.exists_unique_mem v).exists.choose_spec hv) rfl
      right_inv := fun _ ↦ rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sigma] at hcard
  simpa only [Set.fintypeCard_eq_ncard] using hcard

/-- Any twin partition whose parts are all nonempty is a modular partition of `G`. -/
theorem IsTwinPartition.isModularPartition {I : Type*} {P : I → Set V}
    (hP : G.IsTwinPartition P) (hne : ∀ i, (P i).Nonempty) : G.IsModularPartition P :=
  ⟨hne, hP.pairwise_disjoint, hP.iUnion_eq_univ, fun i ↦ (hP.isTwinClass i).isModule⟩

/-- Twin partitions are invariant under graph complementation. -/
@[simp]
theorem isTwinPartition_compl {I : Type*} {P : I → Set V} :
    Gᶜ.IsTwinPartition P ↔ G.IsTwinPartition P := by
  simp only [isTwinPartition_iff, isTwinClass_compl]

/-- Twin partitions pull back along induced graph embeddings. -/
theorem IsTwinPartition.of_embedding {W : Type*} {H : SimpleGraph W} {I : Type*}
    {P : I → Set W} (hP : H.IsTwinPartition P) (f : G ↪g H) :
    G.IsTwinPartition (fun i ↦ f ⁻¹' P i) := by
  rw [isTwinPartition_iff]
  exact ⟨fun _ _ hij ↦ (hP.disjoint hij).preimage f,
    by rw [← Set.preimage_iUnion, hP.iUnion_eq_univ, Set.preimage_univ],
    fun i ↦ (hP.isTwinClass i).of_embedding f⟩

/-- Twin partitions restrict to induced subgraphs `G.induce S`. -/
theorem IsTwinPartition.induce {I : Type*} {P : I → Set V} (hP : G.IsTwinPartition P)
    (S : Set V) : (G.induce S).IsTwinPartition (fun i ↦ Subtype.val ⁻¹' P i) :=
  hP.of_embedding (Embedding.induce S)

/-- Graph isomorphisms preserve and reflect twin partitions via preimage. -/
theorem Iso.isTwinPartition_preimage_iff {W : Type*} {H : SimpleGraph W} {I : Type*}
    (e : G ≃g H) {P : I → Set W} :
    G.IsTwinPartition (fun i ↦ e ⁻¹' P i) ↔ H.IsTwinPartition P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_embedding e.toEmbedding⟩
  have hP' : (fun i ↦ e.symm.toEmbedding ⁻¹' (e ⁻¹' P i)) = P := by
    ext i y
    simp
  simpa only [hP'] using h.of_embedding e.symm.toEmbedding

/-- Reindexing a twin partition along an equivalence preserves the twin partition property. -/
theorem IsTwinPartition.of_equiv {I J : Type*} {P : I → Set V} (hP : G.IsTwinPartition P)
    (e : J ≃ I) : G.IsTwinPartition (P ∘ e) := by
  rw [isTwinPartition_iff]
  refine ⟨fun _ _ hij ↦ hP.disjoint (e.injective.ne hij), ?_, fun j ↦ hP.isTwinClass (e j)⟩
  ext v
  simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
  exact ⟨e.symm i, by simpa using hi⟩

/-- The partition of `V` into singletons is a twin partition of any simple graph `G`. -/
theorem isTwinPartition_singletons (G : SimpleGraph V) :
    G.IsTwinPartition (fun v : V ↦ ({v} : Set V)) := by
  rw [isTwinPartition_iff]
  exact ⟨fun _ _ huv ↦ Set.disjoint_singleton.mpr huv,
    by ext v; simp,
    fun _ ↦ isTwinClass_singleton⟩

end TwinPartitions

/-! ### Bounded neighborhood diversity -/

section HasNeighborhoodDiversity

variable {V : Type u} {G : SimpleGraph V} {d d₁ d₂ : ℕ}

/-- A simple graph `G : SimpleGraph V` *has neighborhood diversity at most `d`*
(`G.HasNeighborhoodDiversity d`) if `V` admits a `Fin d`-indexed twin partition of `G`. -/
def HasNeighborhoodDiversity (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ P : Fin d → Set V, G.IsTwinPartition P

/-- Definitional expansion of `SimpleGraph.HasNeighborhoodDiversity`. -/
theorem hasNeighborhoodDiversity_def (G : SimpleGraph V) (d : ℕ) :
    G.HasNeighborhoodDiversity d = ∃ P : Fin d → Set V, G.IsTwinPartition P := by
  unfold HasNeighborhoodDiversity
  rfl

-- `@[simp]` omitted so `@[simp]` lemmas on `ᶜ`, `⊥`, `⊤` remain in `simpNF`.
/-- Equivalence unfolding `SimpleGraph.HasNeighborhoodDiversity`. -/
@[grind =]
theorem hasNeighborhoodDiversity_iff :
    G.HasNeighborhoodDiversity d ↔ ∃ P : Fin d → Set V, G.IsTwinPartition P := by
  rw [hasNeighborhoodDiversity_def]

/-- Bounded neighborhood diversity is monotone in the upper bound `d`. -/
theorem HasNeighborhoodDiversity.mono (hd : G.HasNeighborhoodDiversity d₁) (hle : d₁ ≤ d₂) :
    G.HasNeighborhoodDiversity d₂ := by
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp hd
  let P' : Fin d₂ → Set V := fun j ↦ if h : j.val < d₁ then P ⟨j.val, h⟩ else ∅
  rw [hasNeighborhoodDiversity_iff]
  refine ⟨P', isTwinPartition_iff.mpr ⟨?_, ?_, fun j ↦ ?_⟩⟩
  · intro i j hij
    by_cases hi : i.val < d₁ <;> by_cases hj : j.val < d₁
    · simp only [P', hi, ↓reduceDIte, hj]
      have hne : (⟨i.val, hi⟩ : Fin d₁) ≠ ⟨j.val, hj⟩ := fun heq ↦
        hij (Fin.ext (Fin.mk.inj heq))
      exact hP.disjoint hne
    · simp [P', hj]
    · simp [P', hi]
    · simp [P', hi]
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
    refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, ?_⟩
    simp only [P', i.isLt, ↓reduceDIte]
    exact hi
  · by_cases hj : j.val < d₁
    · simp only [P', hj, ↓reduceDIte]
      exact hP.isTwinClass _
    · simp [P', hj]

/-- Every finite graph `G` has neighborhood diversity at most `Fintype.card V`. -/
theorem hasNeighborhoodDiversity_card [Fintype V] (G : SimpleGraph V) :
    G.HasNeighborhoodDiversity (Fintype.card V) := by
  rw [hasNeighborhoodDiversity_iff]
  exact ⟨_, (isTwinPartition_singletons G).of_equiv (Fintype.equivFin V).symm⟩

/-- Bounded neighborhood diversity pulls back along induced graph embeddings. -/
theorem HasNeighborhoodDiversity.of_embedding {W : Type*} {H : SimpleGraph W}
    (hd : H.HasNeighborhoodDiversity d) (f : G ↪g H) : G.HasNeighborhoodDiversity d := by
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp hd
  exact hasNeighborhoodDiversity_iff.mpr ⟨_, hP.of_embedding f⟩

/-- Bounded neighborhood diversity is hereditary on induced subgraphs `G.induce S`. -/
theorem HasNeighborhoodDiversity.induce (hd : G.HasNeighborhoodDiversity d) (S : Set V) :
    (G.induce S).HasNeighborhoodDiversity d := by
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp hd
  exact hasNeighborhoodDiversity_iff.mpr ⟨_, hP.induce S⟩

/-- Bounded neighborhood diversity is invariant under graph complementation. -/
@[simp]
theorem hasNeighborhoodDiversity_compl :
    Gᶜ.HasNeighborhoodDiversity d ↔ G.HasNeighborhoodDiversity d := by
  simp only [hasNeighborhoodDiversity_iff, isTwinPartition_compl]

/-- Graph isomorphisms preserve bounded neighborhood diversity. -/
theorem Iso.hasNeighborhoodDiversity_iff {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    H.HasNeighborhoodDiversity d ↔ G.HasNeighborhoodDiversity d :=
  ⟨fun h ↦ h.of_embedding e.toEmbedding, fun h ↦ h.of_embedding e.symm.toEmbedding⟩

/-- A graph has neighborhood diversity `0` if and only if its vertex type is empty. -/
theorem hasNeighborhoodDiversity_zero_iff : G.HasNeighborhoodDiversity 0 ↔ IsEmpty V := by
  rw [hasNeighborhoodDiversity_iff]
  refine ⟨fun ⟨P, hP⟩ ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ ⟨Fin.elim0, ?_⟩⟩
  · obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
    exact Fin.elim0 i
  · rw [isTwinPartition_iff]
    exact ⟨fun i ↦ Fin.elim0 i, by ext v; exact isEmptyElim v, fun i ↦ Fin.elim0 i⟩

/-- Every edgeless graph has neighborhood diversity at most `1`. -/
@[simp]
theorem hasNeighborhoodDiversity_one_bot : (⊥ : SimpleGraph V).HasNeighborhoodDiversity 1 := by
  rw [hasNeighborhoodDiversity_iff]
  exact ⟨fun _ ↦ Set.univ, isTwinPartition_iff.mpr
    ⟨fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim, by ext v; simp, fun _ ↦ isTwinClass_bot⟩⟩

/-- Every complete graph has neighborhood diversity at most `1`. -/
@[simp]
theorem hasNeighborhoodDiversity_one_top : (⊤ : SimpleGraph V).HasNeighborhoodDiversity 1 :=
  hasNeighborhoodDiversity_compl.mp (by rw [compl_top]; exact hasNeighborhoodDiversity_one_bot)

/-- A graph has neighborhood diversity at most `1` if and only if it is complete or edgeless. -/
theorem hasNeighborhoodDiversity_one_iff : G.HasNeighborhoodDiversity 1 ↔ G = ⊤ ∨ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp h
    have huniv : P 0 = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
      rwa [Subsingleton.elim i 0] at hi
    exact isTwinClass_univ_iff.mp (huniv ▸ hP.isTwinClass 0)
  · rcases h with rfl | rfl <;> simp

/-- Bounded neighborhood diversity is subadditive under disjoint graph union `G ⊕g H`. -/
theorem HasNeighborhoodDiversity.sum {W : Type*} {H : SimpleGraph W}
    (hG : G.HasNeighborhoodDiversity d₁) (hH : H.HasNeighborhoodDiversity d₂) :
    (G ⊕g H).HasNeighborhoodDiversity (d₁ + d₂) := by
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp hG
  obtain ⟨Q, hQ⟩ := hasNeighborhoodDiversity_iff.mp hH
  let R : Fin (d₁ + d₂) → Set (V ⊕ W) := fun k ↦
    match finSumFinEquiv.symm k with
    | .inl i => Sum.inl '' P i
    | .inr j => Sum.inr '' Q j
  rw [hasNeighborhoodDiversity_iff]
  refine ⟨R, isTwinPartition_iff.mpr ⟨fun k₁ k₂ hne ↦ ?_, ?_, fun k ↦ ?_⟩⟩
  · have hne' : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      finSumFinEquiv.symm.injective.ne hne
    rcases h1 : finSumFinEquiv.symm k₁ with i₁ | j₁ <;>
      rcases h2 : finSumFinEquiv.symm k₂ with i₂ | j₂
    · simp only [R, h1, h2]
      have hij : i₁ ≠ i₂ := fun heq ↦ hne' (by simp [h1, h2, heq])
      exact Set.disjoint_image_of_injective Sum.inl_injective (hP.disjoint hij)
    · simp only [R, h1, h2]
      exact Set.disjoint_left.mpr fun _ ⟨_, _, hz⟩ ⟨_, _, hz'⟩ ↦
        Sum.inl_ne_inr (hz.trans hz'.symm)
    · simp only [R, h1, h2]
      exact Set.disjoint_left.mpr fun _ ⟨_, _, hz⟩ ⟨_, _, hz'⟩ ↦
        Sum.inr_ne_inl (hz.trans hz'.symm)
    · simp only [R, h1, h2]
      have hij : j₁ ≠ j₂ := fun heq ↦ hne' (by simp [h1, h2, heq])
      exact Set.disjoint_image_of_injective Sum.inr_injective (hQ.disjoint hij)
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases z with v | w
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
      exact ⟨finSumFinEquiv (.inl i), by simp [R, Set.mem_image, hi]⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hQ.iUnion_eq_univ.symm ▸ Set.mem_univ w)
      exact ⟨finSumFinEquiv (.inr j), by simp [R, Set.mem_image, hj]⟩
  · rcases hk : finSumFinEquiv.symm k with i | j
    · simp only [R, hk]
      rw [isTwinClass_iff]
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv
      have hc := (isTwinClass_iff.mp (hP.isTwinClass i)) hu hv
        (fun heq ↦ huv (congrArg Sum.inl heq))
      exact hc.sum_inl
    · simp only [R, hk]
      rw [isTwinClass_iff]
      rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ huv
      have hc := (isTwinClass_iff.mp (hQ.isTwinClass j)) hu hv
        (fun heq ↦ huv (congrArg Sum.inr heq))
      exact hc.sum_inr

/-- Bounded neighborhood diversity is subadditive under complete graph join `G.join H`. -/
theorem HasNeighborhoodDiversity.join {W : Type*} {H : SimpleGraph W}
    (hG : G.HasNeighborhoodDiversity d₁) (hH : H.HasNeighborhoodDiversity d₂) :
    (G.join H).HasNeighborhoodDiversity (d₁ + d₂) := by
  rw [← hasNeighborhoodDiversity_compl, compl_join_eq_sum_compl]
  exact (hasNeighborhoodDiversity_compl.mpr hG).sum (hasNeighborhoodDiversity_compl.mpr hH)

end HasNeighborhoodDiversity

/-! ### The neighborhood diversity invariant -/

section NeighborhoodDiversity

variable {V : Type u} {G : SimpleGraph V}

/-- The *neighborhood diversity* `G.neighborhoodDiversity` of a simple graph `G : SimpleGraph V`
is the minimum number `d : ℕ` of twin classes partitioning `V` (defaulting via `sInf ∅ = 0` when
`G` admits no finite twin partition). -/
noncomputable def neighborhoodDiversity (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | G.HasNeighborhoodDiversity d}

/-- Definitional expansion of `SimpleGraph.neighborhoodDiversity`. -/
theorem neighborhoodDiversity_def (G : SimpleGraph V) :
    G.neighborhoodDiversity = sInf {d : ℕ | G.HasNeighborhoodDiversity d} := by
  unfold neighborhoodDiversity
  rfl

/-- Any twin-partition size bound `G.HasNeighborhoodDiversity d` gives
`G.neighborhoodDiversity ≤ d`. -/
theorem HasNeighborhoodDiversity.neighborhoodDiversity_le {d : ℕ}
    (hd : G.HasNeighborhoodDiversity d) : G.neighborhoodDiversity ≤ d := by
  rw [neighborhoodDiversity_def]
  exact Nat.sInf_le hd

/-- Every finite simple graph attains its neighborhood diversity `G.neighborhoodDiversity`. -/
theorem hasNeighborhoodDiversity_neighborhoodDiversity [Finite V] (G : SimpleGraph V) :
    G.HasNeighborhoodDiversity G.neighborhoodDiversity := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [neighborhoodDiversity_def]
  exact Nat.sInf_mem (s := {d : ℕ | G.HasNeighborhoodDiversity d})
    ⟨Fintype.card V, G.hasNeighborhoodDiversity_card⟩

private theorem IsTwinPartition.nonempty_of_card_eq_aux {d : ℕ} (hd : d = G.neighborhoodDiversity)
    {P : Fin d → Set V} (hP : G.IsTwinPartition P) (i : Fin d) : (P i).Nonempty := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    let Q : Fin m → Set V := fun k ↦ P (i.succAbove k)
    have hQ : G.IsTwinPartition Q := by
      rw [isTwinPartition_iff]
      refine ⟨fun a b hab ↦ hP.disjoint (Fin.succAbove_right_injective.ne hab), ?_,
        fun k ↦ hP.isTwinClass _⟩
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q]
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP.iUnion_eq_univ.symm ▸ Set.mem_univ v)
      have hji : j ≠ i := fun h ↦ by simp [h, hempty] at hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k, hj⟩
    have hle : G.neighborhoodDiversity ≤ m :=
      (hasNeighborhoodDiversity_iff.mpr ⟨Q, hQ⟩).neighborhoodDiversity_le
    omega

/-- In any twin partition of size `G.neighborhoodDiversity`, every part `P i` is nonempty. -/
theorem IsTwinPartition.nonempty_of_card_eq_neighborhoodDiversity
    {P : Fin G.neighborhoodDiversity → Set V} (hP : G.IsTwinPartition P)
    (i : Fin G.neighborhoodDiversity) : (P i).Nonempty :=
  hP.nonempty_of_card_eq_aux rfl i

/-- Every finite simple graph `G` admits a twin partition into `G.neighborhoodDiversity` nonempty
twin classes. -/
theorem exists_isTwinPartition_neighborhoodDiversity [Finite V] (G : SimpleGraph V) :
    ∃ P : Fin G.neighborhoodDiversity → Set V, G.IsTwinPartition P ∧ ∀ i, (P i).Nonempty :=
  let ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp G.hasNeighborhoodDiversity_neighborhoodDiversity
  ⟨P, hP, fun i ↦ hP.nonempty_of_card_eq_neighborhoodDiversity i⟩

/-- For any `Fintype V`, `G.neighborhoodDiversity ≤ Fintype.card V`. -/
theorem neighborhoodDiversity_le_card [Fintype V] (G : SimpleGraph V) :
    G.neighborhoodDiversity ≤ Fintype.card V :=
  G.hasNeighborhoodDiversity_card.neighborhoodDiversity_le

/-- A finite graph has neighborhood diversity `0` if and only if its vertex type is empty. -/
theorem neighborhoodDiversity_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.neighborhoodDiversity = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · have hhas : G.HasNeighborhoodDiversity 0 :=
      h ▸ G.hasNeighborhoodDiversity_neighborhoodDiversity
    exact hasNeighborhoodDiversity_zero_iff.mp hhas
  · exact Nat.eq_zero_of_le_zero
      ((hasNeighborhoodDiversity_zero_iff.mpr ‹IsEmpty V›).neighborhoodDiversity_le)

/-- Every finite graph on a nonempty vertex type has neighborhood diversity at least `1`. -/
theorem one_le_neighborhoodDiversity [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.neighborhoodDiversity := by
  by_contra hlt
  have h0 : G.neighborhoodDiversity = 0 := by omega
  exact not_isEmpty_of_nonempty V ((G.neighborhoodDiversity_eq_zero_iff).mp h0)

/-- Neighborhood diversity is invariant under graph complementation. -/
@[simp]
theorem neighborhoodDiversity_compl (G : SimpleGraph V) :
    Gᶜ.neighborhoodDiversity = G.neighborhoodDiversity := by
  simp only [neighborhoodDiversity_def, hasNeighborhoodDiversity_compl]

/-- Isomorphic graphs have equal neighborhood diversity. -/
theorem Iso.neighborhoodDiversity_eq {W : Type*} {H : SimpleGraph W} (e : G ≃g H) :
    G.neighborhoodDiversity = H.neighborhoodDiversity := by
  simp only [neighborhoodDiversity_def, e.hasNeighborhoodDiversity_iff]

/-- Induced embeddings into finite graphs cannot increase neighborhood diversity. -/
theorem Embedding.neighborhoodDiversity_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (f : G ↪g H) : G.neighborhoodDiversity ≤ H.neighborhoodDiversity :=
  (H.hasNeighborhoodDiversity_neighborhoodDiversity.of_embedding f).neighborhoodDiversity_le

/-- Induced subgraphs of finite graphs cannot have larger neighborhood diversity. -/
theorem neighborhoodDiversity_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).neighborhoodDiversity ≤ G.neighborhoodDiversity :=
  (G.hasNeighborhoodDiversity_neighborhoodDiversity.induce S).neighborhoodDiversity_le

/-- The complete graph `⊤` has neighborhood diversity at most `1`. -/
theorem neighborhoodDiversity_top_le_one : (⊤ : SimpleGraph V).neighborhoodDiversity ≤ 1 :=
  hasNeighborhoodDiversity_one_top.neighborhoodDiversity_le

/-- The edgeless graph `⊥` has neighborhood diversity at most `1`. -/
theorem neighborhoodDiversity_bot_le_one : (⊥ : SimpleGraph V).neighborhoodDiversity ≤ 1 :=
  hasNeighborhoodDiversity_one_bot.neighborhoodDiversity_le

/-- Every nonempty complete graph has neighborhood diversity `1`. -/
@[simp]
theorem neighborhoodDiversity_top [Nonempty V] :
    (⊤ : SimpleGraph V).neighborhoodDiversity = 1 := by
  have hmem : (⊤ : SimpleGraph V).HasNeighborhoodDiversity
      (⊤ : SimpleGraph V).neighborhoodDiversity := by
    rw [neighborhoodDiversity_def]
    exact Nat.sInf_mem (s := {d : ℕ | (⊤ : SimpleGraph V).HasNeighborhoodDiversity d})
      ⟨1, hasNeighborhoodDiversity_one_top⟩
  have hne0 : (⊤ : SimpleGraph V).neighborhoodDiversity ≠ 0 := fun h0 ↦
    not_isEmpty_of_nonempty V (hasNeighborhoodDiversity_zero_iff.mp (h0 ▸ hmem))
  have hle : (⊤ : SimpleGraph V).neighborhoodDiversity ≤ 1 := neighborhoodDiversity_top_le_one
  omega

/-- Every nonempty edgeless graph has neighborhood diversity `1`. -/
@[simp]
theorem neighborhoodDiversity_bot [Nonempty V] :
    (⊥ : SimpleGraph V).neighborhoodDiversity = 1 := by
  rw [← neighborhoodDiversity_compl, compl_bot, neighborhoodDiversity_top]

/-- A simple graph on a nonempty vertex type has neighborhood diversity `1` if and only if it is
complete or edgeless. -/
theorem neighborhoodDiversity_eq_one_iff [Nonempty V] (G : SimpleGraph V) :
    G.neighborhoodDiversity = 1 ↔ G = ⊤ ∨ G = ⊥ := by
  refine ⟨fun h1 ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have hne : {d : ℕ | G.HasNeighborhoodDiversity d}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : G.neighborhoodDiversity = 0 := by
      rw [neighborhoodDiversity_def, hempty, Nat.sInf_empty]
    omega
  have hhas1 : G.HasNeighborhoodDiversity 1 := by
    have hs := Nat.sInf_mem hne
    rw [← neighborhoodDiversity_def, h1] at hs
    exact hs
  exact hasNeighborhoodDiversity_one_iff.mp hhas1

/-- Every finite twin-free graph has neighborhood diversity equal to its number of vertices. -/
theorem neighborhoodDiversity_eq_card_of_not_hasTwinPair [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.HasTwinPair) : G.neighborhoodDiversity = Fintype.card V := by
  refine le_antisymm G.neighborhoodDiversity_le_card ?_
  have hnd : G.HasNeighborhoodDiversity G.neighborhoodDiversity :=
    G.hasNeighborhoodDiversity_neighborhoodDiversity
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp hnd
  have hsub : ∀ i, (P i).Subsingleton := by
    intro i u hu v hv
    by_contra huv
    exact hG ⟨u, v, (isTwinClass_iff.mp (hP.isTwinClass i)) hu hv huv⟩
  have hsum := hP.sum_card_eq
  have hle1 : ∀ i, (P i).ncard ≤ 1 := fun i ↦ Set.ncard_le_one_iff_subsingleton.mpr (hsub i)
  calc
    Fintype.card V = ∑ i : Fin G.neighborhoodDiversity, (P i).ncard := hsum.symm
    _ ≤ ∑ _ : Fin G.neighborhoodDiversity, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
    _ = G.neighborhoodDiversity := by simp

/-- Neighborhood diversity of finite graphs is subadditive under disjoint union `G ⊕g H`. -/
theorem neighborhoodDiversity_sum_le {W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).neighborhoodDiversity ≤ G.neighborhoodDiversity + H.neighborhoodDiversity :=
  (G.hasNeighborhoodDiversity_neighborhoodDiversity.sum
    H.hasNeighborhoodDiversity_neighborhoodDiversity).neighborhoodDiversity_le

/-- Neighborhood diversity of finite graphs is subadditive under complete join `G.join H`. -/
theorem neighborhoodDiversity_join_le {W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).neighborhoodDiversity ≤ G.neighborhoodDiversity + H.neighborhoodDiversity :=
  (G.hasNeighborhoodDiversity_neighborhoodDiversity.join
    H.hasNeighborhoodDiversity_neighborhoodDiversity).neighborhoodDiversity_le

end NeighborhoodDiversity

/-! ### Concrete non-trivial witnesses -/

section Witnesses

/-- For every `1 ≤ n`, the complete graph `⊤` on `Fin n` has neighborhood diversity `1`. -/
theorem neighborhoodDiversity_top_fin {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).neighborhoodDiversity = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact neighborhoodDiversity_top

/-- For every `1 ≤ n`, the edgeless graph `⊥` on `Fin n` has neighborhood diversity `1`. -/
theorem neighborhoodDiversity_bot_fin {n : ℕ} (hn : 1 ≤ n) :
    (⊥ : SimpleGraph (Fin n)).neighborhoodDiversity = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact neighborhoodDiversity_bot

/-- The `4`-cycle `cycleGraph 4` has neighborhood diversity `2`, realized by the false-twin
classes `{0, 2}` and `{1, 3}`. -/
theorem neighborhoodDiversity_cycleGraph_four : (cycleGraph 4).neighborhoodDiversity = 2 := by
  have h13 : (cycleGraph 4).IsFalseTwin 1 3 := by decide
  let P : Fin 2 → Set (Fin 4) := fun i ↦ if i.val = 0 then {0, 2} else {1, 3}
  have hP : (cycleGraph 4).IsTwinPartition P := by
    rw [isTwinPartition_iff]
    refine ⟨fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp [P]
      · simp [P]
      · exact (hij rfl).elim
    · ext v
      fin_cases v <;> simp [P]
    · fin_cases i
      · rw [isTwinClass_iff]
        intro u v hu hv huv
        have hu' : u = 0 ∨ u = 2 := by simpa [P] using hu
        have hv' : v = 0 ∨ v = 2 := by simpa [P] using hv
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact (huv rfl).elim
        · exact isFalseTwin_cycleGraph_four_zero_two.areTwins
        · exact isFalseTwin_cycleGraph_four_zero_two.symm.areTwins
        · exact (huv rfl).elim
      · rw [isTwinClass_iff]
        intro u v hu hv huv
        have hu' : u = 1 ∨ u = 3 := by simpa [P] using hu
        have hv' : v = 1 ∨ v = 3 := by simpa [P] using hv
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact (huv rfl).elim
        · exact h13.areTwins
        · exact h13.symm.areTwins
        · exact (huv rfl).elim
  have hle : (cycleGraph 4).neighborhoodDiversity ≤ 2 :=
    (hasNeighborhoodDiversity_iff.mpr ⟨P, hP⟩).neighborhoodDiversity_le
  have hge1 : 1 ≤ (cycleGraph 4).neighborhoodDiversity := one_le_neighborhoodDiversity _
  have hne1 : (cycleGraph 4).neighborhoodDiversity ≠ 1 := by
    intro h1
    rcases (neighborhoodDiversity_eq_one_iff (cycleGraph 4)).mp h1 with htop | hbot
    · have hadj : (cycleGraph 4).Adj 0 2 := htop ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
      exact absurd hadj (by decide)
    · have hadj : (cycleGraph 4).Adj 0 1 := by decide
      rw [hbot] at hadj
      exact absurd hadj (by decide)
  omega

/-- The `4`-vertex path graph `pathGraph 4` has neighborhood diversity `4` because it is
twin-free. -/
theorem neighborhoodDiversity_pathGraph_four : (pathGraph 4).neighborhoodDiversity = 4 := by
  simpa using neighborhoodDiversity_eq_card_of_not_hasTwinPair not_hasTwinPair_pathGraph_four

/-- The `5`-cycle `cycleGraph 5` has neighborhood diversity `5` because it is twin-free. -/
theorem neighborhoodDiversity_cycleGraph_five : (cycleGraph 5).neighborhoodDiversity = 5 := by
  simpa using neighborhoodDiversity_eq_card_of_not_hasTwinPair not_hasTwinPair_cycleGraph_five

end Witnesses

end SimpleGraph
