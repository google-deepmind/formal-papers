module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.GraphTransport
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Maximum-Weight Independent Sets: Exterior Neighborhoods and Weighted Duality

General theory for vertex-weighted independent sets and maximum-weight independent sets (MWIS) on
canonical Mathlib `SimpleGraph` carriers, proved under standard Lean axioms: supplementary lemmas
for `SimpleGraph.externalNeighborSet` and `SimpleGraph.externalNeighborFinset`, vertex-set deletion
$G - S = G[V \setminus S]$, `SimpleGraph.vertexSetWeight`, `SimpleGraph.IsMaxWeightIndepSet`,
`SimpleGraph.maxIndepWeight`, free vertices, weighted vertex-cover duality
$\alpha_\omega(G) + \tau_\omega(G) = \sum_v \omega(v)$, and non-uniform real-weighted witnesses on
`pathGraph 3` and `cycleGraph 4`.

## Main declarations

- **External neighborhoods & vertex deletion**: `SimpleGraph.externalNeighborSet_singleton_eq`,
  `SimpleGraph.externalNeighborSet_eq_setNeighborSet_of_isIndepSet`,
  `SimpleGraph.externalNeighborSet_union_self_eq_setClosedNeighborSet`,
  `SimpleGraph.Iso.image_externalNeighborSet`, `SimpleGraph.externalNeighborFinset_singleton_eq`,
  `SimpleGraph.externalNeighborFinset_eq_finsetNeighborFinset_of_isIndepSet`,
  `SimpleGraph.externalNeighborFinset_union_self_eq_finsetClosedNeighborFinset`,
  `SimpleGraph.induceCompl`, `SimpleGraph.induceComplSingleIso`,
  `SimpleGraph.induceComplClosedNeighborIso`.
- **Vertex weights & MWIS**: `SimpleGraph.vertexSetWeight`, `SimpleGraph.IsMaxWeightIndepSet`,
  `SimpleGraph.isMaxWeightIndepSet_iff_isMaximumIndepSet`,
  `SimpleGraph.Iso.isMaxWeightIndepSet_image_iff`, `SimpleGraph.maxIndepWeight`,
  `SimpleGraph.vertexSetWeight_le_maxIndepWeight`, `SimpleGraph.exists_isMaxWeightIndepSet`,
  `SimpleGraph.IsMaxWeightIndepSet.vertexSetWeight_eq_maxIndepWeight`,
  `SimpleGraph.isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq`,
  `SimpleGraph.nonneg_maxIndepWeight`, `SimpleGraph.maxIndepWeight_eq_indepNum`,
  `SimpleGraph.Iso.maxIndepWeight_eq`, `SimpleGraph.maxIndepWeight_induce_le`.
- **Free vertices & duality**: `SimpleGraph.IsFreeVertex`,
  `SimpleGraph.isFreeVertex_iff_not_mem_and_not_adj`,
  `SimpleGraph.isMaximalIndepSet_iff_no_freeVertex`,
  `SimpleGraph.IsMaxWeightIndepSet.isMaximalIndepSet`, `SimpleGraph.vertexCoverFinsets`,
  `SimpleGraph.IsMinWeightFinsetVertexCover`, `SimpleGraph.minVertexCoverWeight`,
  `SimpleGraph.exists_isMinWeightFinsetVertexCover`,
  `SimpleGraph.isMinWeightFinsetVertexCover_iff_isVertexCover_and_vertexSetWeight_eq`,
  `SimpleGraph.isMinWeightFinsetVertexCover_compl_iff_isMaxWeightIndepSet`,
  `SimpleGraph.maxIndepWeight_add_minVertexCoverWeight_eq_sum`.
- **Witnesses**: `SimpleGraph.isMaxWeightIndepSet_pathGraph_three`,
  `SimpleGraph.maxIndepWeight_pathGraph_three`,
  `SimpleGraph.not_isMaxWeightIndepSet_pathGraph_three_pair`,
  `SimpleGraph.minVertexCoverWeight_pathGraph_three`,
  `SimpleGraph.isMaxWeightIndepSet_cycleGraph_four`,
  `SimpleGraph.maxIndepWeight_cycleGraph_four`,
  `SimpleGraph.not_isMaxWeightIndepSet_cycleGraph_four_odd`.

## References

* Ernestine Großmann, Kenneth Langedal, Christian Schulz, *Accelerating Reductions Using Graph
  Neural Networks and a New Concurrent Local Search for the Maximum Weight Independent Set
  Problem*, arXiv:2412.14198 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. External Set Neighborhoods and Vertex-Set Deletion -/

section ExternalNeighborhoods

variable {V W : Type*}

@[simp]
lemma externalNeighborSet_singleton_eq (G : SimpleGraph V) (v : V) :
    G.externalNeighborSet {v} = G.neighborSet v := by
  ext u
  simp only [mem_externalNeighborSet_iff, Set.mem_singleton_iff, exists_eq_left, mem_neighborSet]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨(G.ne_of_adj hadj).symm, hadj⟩⟩

/-- On an independent set `S`, `G.externalNeighborSet S` coincides with `G.setNeighborSet S`. -/
theorem externalNeighborSet_eq_setNeighborSet_of_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) : G.externalNeighborSet S = G.setNeighborSet S := by
  ext u
  simp only [mem_externalNeighborSet_iff, mem_setNeighborSet, and_iff_right_iff_imp]
  rintro ⟨v, hv, hadj⟩ hu
  exact hS hv hu (G.ne_of_adj hadj) hadj

/-- Taking the union of `G.externalNeighborSet S` with `S` recovers `G.setClosedNeighborSet S`. -/
theorem externalNeighborSet_union_self_eq_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) :
    G.externalNeighborSet S ∪ S = G.setClosedNeighborSet S := by
  ext u
  simp only [Set.mem_union, mem_externalNeighborSet_iff, mem_setClosedNeighborSet]
  by_cases hu : u ∈ S <;> simp [hu]

/-- Graph isomorphisms preserve external set neighborhoods. -/
theorem Iso.image_externalNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : e '' G.externalNeighborSet S = H.externalNeighborSet (e '' S) := by
  ext w
  simp only [Set.mem_image, mem_externalNeighborSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, ⟨v, hv, hadj⟩⟩, rfl⟩
    exact ⟨fun ⟨y, hy, hey⟩ ↦ hx (e.injective hey ▸ hy),
      ⟨e v, ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hadj⟩⟩
  · rintro ⟨hw, ⟨y, ⟨v, hv, rfl⟩, hadj⟩⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩,
      ⟨v, hv, ?_⟩⟩, e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using hadj)

@[simp]
lemma externalNeighborFinset_singleton_eq [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] : G.externalNeighborFinset {v} = G.neighborFinset v := by
  ext u
  simp only [mem_externalNeighborFinset_iff, Finset.mem_singleton, exists_eq_left,
    mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨(G.ne_of_adj hadj).symm, hadj⟩⟩

/-- On an independent finset `S`, `G.externalNeighborFinset S` equals
`G.finsetNeighborFinset S`. -/
theorem externalNeighborFinset_eq_finsetNeighborFinset_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.externalNeighborFinset S = G.finsetNeighborFinset S := by
  rw [← Finset.coe_inj, coe_externalNeighborFinset, coe_finsetNeighborFinset]
  exact externalNeighborSet_eq_setNeighborSet_of_isIndepSet hS

/-- Taking the union of `G.externalNeighborFinset S` with `S` recovers
`G.finsetClosedNeighborFinset S`. -/
theorem externalNeighborFinset_union_self_eq_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.externalNeighborFinset S ∪ S = G.finsetClosedNeighborFinset S := by
  rw [← Finset.coe_inj, Finset.coe_union, coe_externalNeighborFinset,
    coe_finsetClosedNeighborFinset]
  exact G.externalNeighborSet_union_self_eq_setClosedNeighborSet S

end ExternalNeighborhoods

section VertexDeletion

variable {V : Type*}

/-- Deleting a vertex set `S` from `G` via `SimpleGraph.deleteVertices`, yielding the induced
subgraph $G - S = G[V \setminus S]$ on `{v : V // v ∉ S}`. -/
@[expose]
def induceCompl (G : SimpleGraph V) (S : Set V) : SimpleGraph {v : V // v ∉ S} :=
  G.deleteVertices S

lemma induceCompl_def (G : SimpleGraph V) (S : Set V) :
    G.induceCompl S = G.induce Sᶜ := rfl

@[simp]
lemma induceCompl_adj (G : SimpleGraph V) (S : Set V) (x y : {v : V // v ∉ S}) :
    (G.induceCompl S).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- Decidability of adjacency in `G.induceCompl S`. -/
instance instDecidableRelInduceComplAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) : DecidableRel (G.induceCompl S).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.val y.val))

/-- Deleting a singleton `{v}` via `SimpleGraph.induceCompl` is isomorphic to
`SimpleGraph.deleteVertex`. -/
@[expose, simps!]
def induceComplSingleIso (G : SimpleGraph V) (v : V) :
    G.induceCompl {v} ≃g G.deleteVertex v where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val, fun h ↦ x.property (Set.mem_singleton_iff.mpr h)⟩
      invFun := fun x ↦ ⟨x.val, fun h ↦ x.property (Set.mem_singleton_iff.mp h)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  map_rel_iff' := by simp

/-- Deleting a closed neighborhood `G.closedNeighborSet v` via `SimpleGraph.induceCompl` is
isomorphic to `SimpleGraph.deleteClosedNeighborhood`. -/
@[expose, simps!]
def induceComplClosedNeighborIso (G : SimpleGraph V) (v : V) :
    G.induceCompl (G.closedNeighborSet v) ≃g G.deleteClosedNeighborhood v where
  toEquiv :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by simp

end VertexDeletion

/-! ### 2. Vertex Weights and Maximum-Weight Independent Sets -/

section VertexWeights

variable {V W M : Type*}

/-- The total vertex weight $\sum_{v \in S} \omega(v)$ of a finite vertex subset `S`. -/
@[expose]
def vertexSetWeight [AddCommMonoid M] (ω : V → M) (S : Finset V) : M :=
  ∑ v ∈ S, ω v

lemma vertexSetWeight_def [AddCommMonoid M] (ω : V → M) (S : Finset V) :
    vertexSetWeight ω S = ∑ v ∈ S, ω v := rfl

@[simp]
lemma vertexSetWeight_empty [AddCommMonoid M] (ω : V → M) : vertexSetWeight ω ∅ = 0 := by
  simp [vertexSetWeight_def]

@[simp]
lemma vertexSetWeight_singleton [AddCommMonoid M] (ω : V → M) (v : V) :
    vertexSetWeight ω {v} = ω v := by simp [vertexSetWeight_def]

@[simp]
lemma vertexSetWeight_insert [DecidableEq V] [AddCommMonoid M] (ω : V → M) {v : V} {S : Finset V}
    (hv : v ∉ S) : vertexSetWeight ω (insert v S) = ω v + vertexSetWeight ω S := by
  simp [vertexSetWeight_def, Finset.sum_insert hv]

lemma add_vertexSetWeight_erase [DecidableEq V] [AddCommMonoid M] (ω : V → M) {v : V} {S : Finset V}
    (hv : v ∈ S) : ω v + vertexSetWeight ω (S.erase v) = vertexSetWeight ω S := by
  simpa [vertexSetWeight_def] using Finset.add_sum_erase S ω hv

@[simp]
lemma vertexSetWeight_erase [DecidableEq V] [AddCommGroup M] (ω : V → M) {v : V} {S : Finset V}
    (hv : v ∈ S) : vertexSetWeight ω (S.erase v) = vertexSetWeight ω S - ω v := by
  simp [vertexSetWeight_def, Finset.sum_erase_eq_sub hv]

@[simp]
lemma vertexSetWeight_union_disjoint [DecidableEq V] [AddCommMonoid M] (ω : V → M)
    {S T : Finset V} (hST : Disjoint S T) :
    vertexSetWeight ω (S ∪ T) = vertexSetWeight ω S + vertexSetWeight ω T := by
  simp [vertexSetWeight_def, Finset.sum_union hST]

@[simp]
lemma vertexSetWeight_sdiff [DecidableEq V] [AddCommGroup M] (ω : V → M) {S T : Finset V}
    (hTS : T ⊆ S) : vertexSetWeight ω (S \ T) = vertexSetWeight ω S - vertexSetWeight ω T := by
  simp [vertexSetWeight_def, Finset.sum_sdiff_eq_sub hTS]

@[simp]
lemma vertexSetWeight_map [AddCommMonoid M] (ω : W → M) (S : Finset V) (f : V ↪ W) :
    vertexSetWeight ω (S.map f) = vertexSetWeight (ω ∘ f) S := by simp [vertexSetWeight_def]

lemma vertexSetWeight_add_vertexSetWeight_compl [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (ω : V → M) (S : Finset V) :
    vertexSetWeight ω S + vertexSetWeight ω Sᶜ = ∑ v : V, ω v := by
  simpa [vertexSetWeight_def] using Finset.sum_add_sum_compl S ω

lemma vertexSetWeight_const_one (S : Finset V) :
    vertexSetWeight (fun _ : V ↦ (1 : ℕ)) S = S.card := by simp [vertexSetWeight_def]

/-- Monotonicity of `vertexSetWeight` under subset inclusion for nonnegative weights. -/
@[gcongr]
theorem vertexSetWeight_mono [AddCommMonoid M] [Preorder M] [AddLeftMono M] {ω : V → M}
    (hω : ∀ v, 0 ≤ ω v) {S T : Finset V} (hST : S ⊆ T) :
    vertexSetWeight ω S ≤ vertexSetWeight ω T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ hω v

end VertexWeights

section MaxWeightIndepSet

variable {V W M : Type*}

/-- A finite vertex subset `I` is a **maximum-weight independent set** (MWIS) of `G` with
respect to vertex weights `ω : V → M` if `I` is an independent set and no independent finset in `G`
has strictly greater total weight. -/
@[mk_iff]
structure IsMaxWeightIndepSet [AddCommMonoid M] [Preorder M] (G : SimpleGraph V) (ω : V → M)
    (I : Finset V) : Prop where
  /-- `I` is an independent set in `G`. -/
  isIndepSet : G.IsIndepSet (I : Set V)
  /-- Every independent finset in `G` has weight at most that of `I`. -/
  maximum : ∀ J : Finset V, G.IsIndepSet (J : Set V) → vertexSetWeight ω J ≤ vertexSetWeight ω I

/-- For constant unit `ℕ`-weights, `IsMaxWeightIndepSet` reduces to Mathlib's
`SimpleGraph.IsMaximumIndepSet`. -/
theorem isMaxWeightIndepSet_iff_isMaximumIndepSet [Finite V] {G : SimpleGraph V} {I : Finset V} :
    G.IsMaxWeightIndepSet (fun _ ↦ (1 : ℕ)) I ↔ G.IsMaximumIndepSet I := by
  simp [isMaxWeightIndepSet_iff, isMaximumIndepSet_iff, vertexSetWeight_const_one]

/-- Graph isomorphisms preserve maximum-weight independent sets when weights pull back along
the isomorphism. -/
theorem Iso.isMaxWeightIndepSet_image_iff [AddCommMonoid M] [Preorder M]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : W → M) (I : Finset V) :
    H.IsMaxWeightIndepSet ω (I.map e.toEquiv.toEmbedding) ↔ G.IsMaxWeightIndepSet (ω ∘ e) I := by
  rw [isMaxWeightIndepSet_iff, isMaxWeightIndepSet_iff, Finset.coe_map]
  refine and_congr ?_ ?_
  · constructor
    · intro hInd a ha b hb hab hadj
      exact hInd (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
        (e.injective.ne hab) (e.map_adj_iff.mpr hadj)
    · rintro hInd _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
      exact hInd ha hb (fun h ↦ hab (congrArg e h)) (e.map_adj_iff.mp hadj)
  · simp only [vertexSetWeight_map]
    refine ⟨fun h J hJ ↦ ?_, fun h K hK ↦ ?_⟩
    · have hJ' : H.IsIndepSet ((J.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
        exact hJ ha hb (fun h' ↦ hab (congrArg e h')) (e.map_adj_iff.mp hadj)
      simpa [vertexSetWeight_map] using h (J.map e.toEquiv.toEmbedding) hJ'
    · have hK' : G.IsIndepSet ((K.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
        rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
        exact hK ha hb (fun h' ↦ hab (congrArg e.symm h'))
          (by simpa using e.map_adj_iff.mpr hadj)
      have hle := h (K.map e.symm.toEquiv.toEmbedding) hK'
      rwa [vertexSetWeight_map, show (ω ∘ e) ∘ e.symm.toEquiv.toEmbedding = ω by
        ext x; simp] at hle

/-- The **maximum independent set weight** $\alpha_\omega(G)$ of a finite graph `G`, defined as the
maximum of `vertexSetWeight ω I` over the nonempty finset `G.indepFinsets`. -/
@[expose]
noncomputable def maxIndepWeight [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) : M :=
  G.indepFinsets.sup' ⟨∅, G.empty_mem_indepFinsets⟩ (vertexSetWeight ω)

lemma maxIndepWeight_def [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) :
    G.maxIndepWeight ω = G.indepFinsets.sup' ⟨∅, G.empty_mem_indepFinsets⟩ (vertexSetWeight ω) :=
  rfl

/-- Every independent finset of `G` has weight at most `G.maxIndepWeight ω`. -/
theorem vertexSetWeight_le_maxIndepWeight [Fintype V] [AddCommMonoid M] [LinearOrder M]
    {G : SimpleGraph V} {ω : V → M} {J : Finset V} (hJ : G.IsIndepSet (J : Set V)) :
    vertexSetWeight ω J ≤ G.maxIndepWeight ω := by
  rw [maxIndepWeight_def]
  exact Finset.le_sup' (vertexSetWeight ω) ((G.mem_indepFinsets J).mpr hJ)

/-- Every finite graph admits a maximum-weight independent set achieving `G.maxIndepWeight ω`. -/
theorem exists_isMaxWeightIndepSet [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) :
    ∃ I : Finset V, G.IsMaxWeightIndepSet ω I ∧ vertexSetWeight ω I = G.maxIndepWeight ω := by
  obtain ⟨I, hI, hmax⟩ := G.indepFinsets.exists_mem_eq_sup' ⟨∅, G.empty_mem_indepFinsets⟩
    (vertexSetWeight ω)
  have hI_ind : G.IsIndepSet (I : Set V) := (G.mem_indepFinsets I).mp hI
  refine ⟨I, ⟨hI_ind, fun J hJ ↦ ?_⟩, hmax.symm⟩
  rw [← maxIndepWeight_def] at hmax
  exact (vertexSetWeight_le_maxIndepWeight hJ).trans hmax.le

/-- Any maximum-weight independent set achieves `G.maxIndepWeight ω`. -/
theorem IsMaxWeightIndepSet.vertexSetWeight_eq_maxIndepWeight [Fintype V] [AddCommMonoid M]
    [LinearOrder M] {G : SimpleGraph V} {ω : V → M} {I : Finset V}
    (hI : G.IsMaxWeightIndepSet ω I) : vertexSetWeight ω I = G.maxIndepWeight ω := by
  obtain ⟨J, hJ, hmax⟩ := G.exists_isMaxWeightIndepSet ω
  exact le_antisymm (vertexSetWeight_le_maxIndepWeight hI.isIndepSet)
    (hmax.symm.trans_le (hI.maximum J hJ.isIndepSet))

/-- Characterization of maximum-weight independent sets on finite graphs via `maxIndepWeight`. -/
theorem isMaxWeightIndepSet_iff_isIndepSet_and_vertexSetWeight_eq [Fintype V] [AddCommMonoid M]
    [LinearOrder M] (G : SimpleGraph V) (ω : V → M) (I : Finset V) :
    G.IsMaxWeightIndepSet ω I ↔
      G.IsIndepSet (I : Set V) ∧ vertexSetWeight ω I = G.maxIndepWeight ω :=
  ⟨fun hI ↦ ⟨hI.isIndepSet, hI.vertexSetWeight_eq_maxIndepWeight⟩,
    fun ⟨hI, heq⟩ ↦ ⟨hI, fun _ hJ ↦ (vertexSetWeight_le_maxIndepWeight hJ).trans_eq heq.symm⟩⟩

/-- Because the empty set is independent of weight `0`, `G.maxIndepWeight ω` is always
nonnegative. -/
theorem nonneg_maxIndepWeight [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) : 0 ≤ G.maxIndepWeight ω := by
  simpa using vertexSetWeight_le_maxIndepWeight (G := G) (ω := ω) (J := ∅) (by simp [IsIndepSet])

/-- Under constant unit `ℕ`-weights, `maxIndepWeight` coincides with `SimpleGraph.indepNum`. -/
theorem maxIndepWeight_eq_indepNum [Fintype V] (G : SimpleGraph V) :
    G.maxIndepWeight (fun _ ↦ (1 : ℕ)) = G.indepNum := by
  obtain ⟨I, hI, hmax⟩ := G.exists_isMaxWeightIndepSet (fun _ ↦ (1 : ℕ))
  rw [← hmax, vertexSetWeight_const_one]
  exact G.maximumIndepSet_card_eq_indepNum I (isMaxWeightIndepSet_iff_isMaximumIndepSet.mp hI)

/-- Graph isomorphisms preserve `maxIndepWeight` when weights pull back along the isomorphism. -/
theorem Iso.maxIndepWeight_eq [Fintype V] [Fintype W] [AddCommMonoid M] [LinearOrder M]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ω : W → M) :
    H.maxIndepWeight ω = G.maxIndepWeight (ω ∘ e) := by
  obtain ⟨I, hI, hmaxI⟩ := G.exists_isMaxWeightIndepSet (ω ∘ e)
  have hI' : H.IsMaxWeightIndepSet ω (I.map e.toEquiv.toEmbedding) :=
    (e.isMaxWeightIndepSet_image_iff ω I).mpr hI
  rw [← hmaxI, ← hI'.vertexSetWeight_eq_maxIndepWeight, vertexSetWeight_map]
  rfl

/-- Passing to an induced subgraph cannot increase `maxIndepWeight`. -/
theorem maxIndepWeight_induce_le [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) (S : Set V) [Fintype S] :
    (G.induce S).maxIndepWeight (ω ∘ Subtype.val) ≤ G.maxIndepWeight ω := by
  obtain ⟨I, hI, hmax⟩ := (G.induce S).exists_isMaxWeightIndepSet (ω ∘ Subtype.val)
  have hmap : G.IsIndepSet ((I.map (Function.Embedding.subtype _) : Finset V) : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact hI.isIndepSet ha hb (fun h ↦ hab (congrArg Subtype.val h)) hadj
  have hwt : vertexSetWeight (ω ∘ Subtype.val) I =
      vertexSetWeight ω (I.map (Function.Embedding.subtype _)) := by
    rw [vertexSetWeight_map]; rfl
  rw [← hmax, hwt]
  exact vertexSetWeight_le_maxIndepWeight hmap

end MaxWeightIndepSet

/-! ### 3. Free Vertices, Maximality, and Vertex Cover Duality -/

section FreeVerticesAndDuality

variable {V M : Type*}

/-- A vertex `v` is **free** with respect to a vertex set `I` in `G` if `v ∉ I` and `insert v I`
remains an independent set in `G`. -/
@[expose]
def IsFreeVertex (G : SimpleGraph V) (I : Set V) (v : V) : Prop :=
  v ∉ I ∧ G.IsIndepSet (insert v I)

lemma isFreeVertex_def (G : SimpleGraph V) (I : Set V) (v : V) :
    G.IsFreeVertex I v = (v ∉ I ∧ G.IsIndepSet (insert v I)) := rfl

@[simp, grind =]
lemma isFreeVertex_iff (G : SimpleGraph V) (I : Set V) (v : V) :
    G.IsFreeVertex I v ↔ v ∉ I ∧ G.IsIndepSet (insert v I) := Iff.rfl

/-- For an independent set `I`, a vertex `v` is free iff `v ∉ I` and `v` has no neighbor in `I`. -/
theorem isFreeVertex_iff_not_mem_and_not_adj {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) (v : V) : G.IsFreeVertex I v ↔ v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u := by
  rw [isFreeVertex_iff]
  refine and_congr_right fun hv ↦ ⟨fun h u hu hadj ↦ ?_, fun h ↦ ?_⟩
  · exact h (Set.mem_insert v I) (Set.mem_insert_of_mem v hu) (fun hvu ↦ hv (hvu ▸ hu)) hadj
  · intro a ha b hb hab hadj
    rcases Set.mem_insert_iff.mp ha with rfl | haI <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbI
    · exact hab rfl
    · exact h b hbI hadj
    · exact h a haI hadj.symm
    · exact hI haI hbI hab hadj

/-- An independent set `I` is inclusion-maximal in `G` if and only if `I` is independent and
admits no free vertex. -/
theorem isMaximalIndepSet_iff_no_freeVertex (G : SimpleGraph V) (I : Set V) :
    Maximal G.IsIndepSet I ↔ G.IsIndepSet I ∧ ∀ v, ¬ G.IsFreeVertex I v := by
  rw [Set.maximal_iff_forall_insert fun _ _ ht hst ↦ ht.mono hst]
  simp only [isFreeVertex_iff, not_and]

/-- Under strictly positive vertex weights, every maximum-weight independent finset is an
inclusion-maximal independent set. -/
theorem IsMaxWeightIndepSet.isMaximalIndepSet [AddCommGroup M] [PartialOrder M]
    [IsOrderedAddMonoid M] {G : SimpleGraph V} {ω : V → M} (hω : ∀ v, 0 < ω v)
    {I : Finset V} (hI : G.IsMaxWeightIndepSet ω I) :
    Maximal G.IsIndepSet (I : Set V) := by
  classical
  rw [isMaximalIndepSet_iff_no_freeVertex]
  refine ⟨hI.isIndepSet, fun v ⟨hv, hins⟩ ↦ ?_⟩
  have hle : vertexSetWeight ω (insert v I) ≤ vertexSetWeight ω I :=
    hI.maximum (insert v I) (by simpa [Finset.coe_insert] using hins)
  rw [vertexSetWeight_insert ω hv] at hle
  have hlt : vertexSetWeight ω I < ω v + vertexSetWeight ω I := lt_add_of_pos_left _ (hω v)
  exact hlt.not_ge hle

/-- The finset of all vertex covers of a finite graph `G`. -/
@[expose]
noncomputable def vertexCoverFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun C : Finset V ↦ G.IsVertexCover (C : Set V)

@[simp, grind =]
lemma mem_vertexCoverFinsets [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    C ∈ G.vertexCoverFinsets ↔ G.IsVertexCover (C : Set V) := by
  classical simp [vertexCoverFinsets]

lemma univ_mem_vertexCoverFinsets [Fintype V] (G : SimpleGraph V) :
    Finset.univ ∈ G.vertexCoverFinsets := by
  simp

/-- A finite vertex subset `C` is a **minimum-weight vertex cover** of `G` with respect to
vertex weights `ω : V → M` if `C` is a vertex cover of `G` and every vertex cover finset in `G` has
weight at least that of `C`. -/
@[mk_iff]
structure IsMinWeightFinsetVertexCover [AddCommMonoid M] [Preorder M] (G : SimpleGraph V) (ω : V →
  M)
    (C : Finset V) : Prop where
  /-- `C` is a vertex cover of `G`. -/
  isVertexCover : G.IsVertexCover (C : Set V)
  /-- Every vertex cover finset in `G` has weight at least that of `C`. -/
  minimum : ∀ D : Finset V, G.IsVertexCover (D : Set V) → vertexSetWeight ω C ≤ vertexSetWeight ω D

/-- The **minimum vertex cover weight** $\tau_\omega(G)$ of a finite graph `G`, defined as the
minimum of `vertexSetWeight ω C` over the nonempty finset `G.vertexCoverFinsets`. -/
@[expose]
noncomputable def minVertexCoverWeight [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) : M :=
  G.vertexCoverFinsets.inf' ⟨Finset.univ, G.univ_mem_vertexCoverFinsets⟩ (vertexSetWeight ω)

lemma minVertexCoverWeight_def [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) :
    G.minVertexCoverWeight ω =
      G.vertexCoverFinsets.inf' ⟨Finset.univ, G.univ_mem_vertexCoverFinsets⟩ (vertexSetWeight ω) :=
  rfl

/-- Every vertex cover finset of `G` has weight at least `G.minVertexCoverWeight ω`. -/
theorem minVertexCoverWeight_le_vertexSetWeight [Fintype V] [AddCommMonoid M] [LinearOrder M]
    {G : SimpleGraph V} {ω : V → M} {D : Finset V} (hD : G.IsVertexCover (D : Set V)) :
    G.minVertexCoverWeight ω ≤ vertexSetWeight ω D := by
  rw [minVertexCoverWeight_def]
  exact Finset.inf'_le (vertexSetWeight ω) ((G.mem_vertexCoverFinsets D).mpr hD)

/-- Every finite graph admits a minimum-weight vertex cover achieving `G.minVertexCoverWeight ω`. -/
theorem exists_isMinWeightFinsetVertexCover [Fintype V] [AddCommMonoid M] [LinearOrder M]
    (G : SimpleGraph V) (ω : V → M) :
    ∃ C : Finset V, G.IsMinWeightFinsetVertexCover ω C ∧
      vertexSetWeight ω C = G.minVertexCoverWeight ω := by
  obtain ⟨C, hC, hmin⟩ := G.vertexCoverFinsets.exists_mem_eq_inf'
    ⟨Finset.univ, G.univ_mem_vertexCoverFinsets⟩ (vertexSetWeight ω)
  have hC_cov : G.IsVertexCover (C : Set V) := (G.mem_vertexCoverFinsets C).mp hC
  refine ⟨C, ⟨hC_cov, fun D hD ↦ ?_⟩, hmin.symm⟩
  rw [← minVertexCoverWeight_def] at hmin
  exact hmin.symm.le.trans (minVertexCoverWeight_le_vertexSetWeight hD)

/-- Any minimum-weight vertex cover achieves `G.minVertexCoverWeight ω`. -/
theorem IsMinWeightFinsetVertexCover.vertexSetWeight_eq_minVertexCoverWeight [Fintype V]
    [AddCommMonoid M]
    [LinearOrder M] {G : SimpleGraph V} {ω : V → M} {C : Finset V}
    (hC : G.IsMinWeightFinsetVertexCover ω C) : vertexSetWeight ω C = G.minVertexCoverWeight ω := by
  obtain ⟨D, hD, hmin⟩ := G.exists_isMinWeightFinsetVertexCover ω
  exact le_antisymm (hmin.symm ▸ hC.minimum D hD.isVertexCover)
    (minVertexCoverWeight_le_vertexSetWeight hC.isVertexCover)

/-- Characterization of minimum-weight vertex covers on finite graphs via `minVertexCoverWeight`. -/
theorem isMinWeightFinsetVertexCover_iff_isVertexCover_and_vertexSetWeight_eq [Fintype V]
    [AddCommMonoid M]
    [LinearOrder M] (G : SimpleGraph V) (ω : V → M) (C : Finset V) :
    G.IsMinWeightFinsetVertexCover ω C ↔
      G.IsVertexCover (C : Set V) ∧ vertexSetWeight ω C = G.minVertexCoverWeight ω :=
  ⟨fun hC ↦ ⟨hC.isVertexCover, hC.vertexSetWeight_eq_minVertexCoverWeight⟩,
    fun ⟨hC, heq⟩ ↦ ⟨hC, fun _ hD ↦ heq.symm ▸ minVertexCoverWeight_le_vertexSetWeight hD⟩⟩

/-- Complement duality for weighted optimization: `Iᶜ` is a minimum-weight vertex cover of `G`
if and only if `I` is a maximum-weight independent set of `G`. -/
theorem isMinWeightFinsetVertexCover_compl_iff_isMaxWeightIndepSet [Fintype V] [DecidableEq V]
    [AddCommGroup M] [PartialOrder M] [IsOrderedAddMonoid M] {G : SimpleGraph V}
    {ω : V → M} {I : Finset V} :
    G.IsMinWeightFinsetVertexCover ω Iᶜ ↔ G.IsMaxWeightIndepSet ω I := by
  rw [isMinWeightFinsetVertexCover_iff, isMaxWeightIndepSet_iff, Finset.coe_compl,
    isVertexCover_compl]
  refine and_congr_right fun _ ↦ ⟨fun h J hJ ↦ ?_, fun h D hD ↦ ?_⟩
  · have hJc : G.IsVertexCover ((Jᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, isVertexCover_compl]; exact hJ
    have hle := h Jᶜ hJc
    have hineq : vertexSetWeight ω J + vertexSetWeight ω Jᶜ ≤
        vertexSetWeight ω I + vertexSetWeight ω Jᶜ := by
      calc vertexSetWeight ω J + vertexSetWeight ω Jᶜ
          = vertexSetWeight ω I + vertexSetWeight ω Iᶜ := by
            rw [vertexSetWeight_add_vertexSetWeight_compl,
              vertexSetWeight_add_vertexSetWeight_compl]
        _ ≤ vertexSetWeight ω I + vertexSetWeight ω Jᶜ := by gcongr
    exact le_of_add_le_add_right hineq
  · have hDc : G.IsIndepSet ((Dᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl, isIndepSet_compl_iff_isVertexCover]; exact hD
    have hle := h Dᶜ hDc
    have hineq : vertexSetWeight ω Dᶜ + vertexSetWeight ω Iᶜ ≤
        vertexSetWeight ω Dᶜ + vertexSetWeight ω D := by
      calc vertexSetWeight ω Dᶜ + vertexSetWeight ω Iᶜ
          ≤ vertexSetWeight ω I + vertexSetWeight ω Iᶜ := by gcongr
        _ = vertexSetWeight ω Dᶜ + vertexSetWeight ω D := by
            rw [vertexSetWeight_add_vertexSetWeight_compl, add_comm,
              vertexSetWeight_add_vertexSetWeight_compl]
    exact le_of_add_le_add_left hineq

/-- Weighted Gallai identity: $\alpha_\omega(G) + \tau_\omega(G) = \sum_{v \in V} \omega(v)$ for
any finite graph `G` and weights valued in an ordered commutative additive group. -/
theorem maxIndepWeight_add_minVertexCoverWeight_eq_sum [Fintype V] [AddCommGroup M]
    [LinearOrder M] [IsOrderedAddMonoid M] (G : SimpleGraph V) (ω : V → M) :
    G.maxIndepWeight ω + G.minVertexCoverWeight ω = ∑ v : V, ω v := by
  classical
  obtain ⟨I, hI, hmax⟩ := G.exists_isMaxWeightIndepSet ω
  have hC : G.IsMinWeightFinsetVertexCover ω Iᶜ :=
    isMinWeightFinsetVertexCover_compl_iff_isMaxWeightIndepSet.mpr hI
  rw [← hmax, ← hC.vertexSetWeight_eq_minVertexCoverWeight,
    vertexSetWeight_add_vertexSetWeight_compl]

end FreeVerticesAndDuality

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma vertexWeight_pair {V : Type*} [DecidableEq V] (ω : V → ℝ) {a b : V} (hab : a ≠ b) :
    vertexSetWeight ω {a, b} = ω a + ω b := by
  rw [vertexSetWeight_insert _ (Finset.notMem_singleton.mpr hab), vertexSetWeight_singleton]

private lemma isIndepSet_pathGraph_three_le (J : Finset (Fin 3))
    (hJ : (pathGraph 3).IsIndepSet (J : Set (Fin 3))) :
    vertexSetWeight (![2, 5, 2] : Fin 3 → ℝ) J ≤ 5 := by
  have hnonneg : ∀ v : Fin 3, (0 : ℝ) ≤ ![2, 5, 2] v := fun v ↦ by fin_cases v <;> norm_num
  have hadj01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  by_cases h1 : (1 : Fin 3) ∈ J
  · have hsub : J ⊆ {1} := fun x hx ↦ by
      fin_cases x
      · exact absurd hadj01 (hJ hx h1 (by decide))
      · simp
      · exact absurd hadj12 (hJ h1 hx (by decide))
    exact (vertexSetWeight_mono hnonneg hsub).trans (by simp)
  · have hsub : J ⊆ {0, 2} := fun x hx ↦ by fin_cases x <;> simp [h1] at hx ⊢
    have hle := vertexSetWeight_mono hnonneg hsub
    rw [vertexWeight_pair _ (by decide)] at hle; norm_num at hle; linarith

/-- Positive MWIS witness on $P_3$ with weights `![2, 5, 2]`: the central singleton `{1}` is a
maximum-weight independent set of weight `5`. -/
theorem isMaxWeightIndepSet_pathGraph_three :
    (pathGraph 3).IsMaxWeightIndepSet (![2, 5, 2] : Fin 3 → ℝ) {1} := by
  refine ⟨by simp [IsIndepSet], fun J hJ ↦ ?_⟩
  simpa using isIndepSet_pathGraph_three_le J hJ

/-- Exact evaluation $\alpha_\omega(P_3) = 5$ for weights `![2, 5, 2]`. -/
theorem maxIndepWeight_pathGraph_three :
    (pathGraph 3).maxIndepWeight (![2, 5, 2] : Fin 3 → ℝ) = 5 := by
  simpa using isMaxWeightIndepSet_pathGraph_three.vertexSetWeight_eq_maxIndepWeight.symm

/-- Negative MWIS witness on $P_3$: although `{0, 2}` is an unweighted maximum independent set of
$P_3$ (size `2`), it is not a maximum-weight independent set for weights `![2, 5, 2]` since
`2 + 2 < 5`. -/
theorem not_isMaxWeightIndepSet_pathGraph_three_pair :
    ¬ (pathGraph 3).IsMaxWeightIndepSet (![2, 5, 2] : Fin 3 → ℝ) {0, 2} := by
  intro h
  have hle := h.maximum {1} (by simp [IsIndepSet])
  rw [vertexSetWeight_singleton, vertexWeight_pair _ (by decide)] at hle; norm_num at hle

/-- Exact minimum vertex-cover weight $\tau_\omega(P_3) = 4$ for weights `![2, 5, 2]`, obtained via
weighted Gallai duality $\alpha_\omega + \tau_\omega = 9$. -/
theorem minVertexCoverWeight_pathGraph_three :
    (pathGraph 3).minVertexCoverWeight (![2, 5, 2] : Fin 3 → ℝ) = 4 := by
  have hduality := (pathGraph 3).maxIndepWeight_add_minVertexCoverWeight_eq_sum
    (![2, 5, 2] : Fin 3 → ℝ)
  rw [maxIndepWeight_pathGraph_three, Fin.sum_univ_three] at hduality
  norm_num at hduality
  linarith

private lemma isIndepSet_cycleGraph_four_le (J : Finset (Fin 4))
    (hJ : (cycleGraph 4).IsIndepSet (J : Set (Fin 4))) :
    vertexSetWeight (![3, 1, 4, 2] : Fin 4 → ℝ) J ≤ 7 := by
  have hnonneg : ∀ v : Fin 4, (0 : ℝ) ≤ ![3, 1, 4, 2] v := by
    intro v; fin_cases v <;> norm_num
  have hsub02 : ∀ u : Fin 4, u ∈ J → u = 0 ∨ u = 2 → J ⊆ {0, 2} := by
    intro u hu hu02 x hx
    fin_cases x
    · simp
    · rcases hu02 with rfl | rfl
      · exact absurd (by decide : (cycleGraph 4).Adj 0 1) (hJ hu hx (by decide))
      · exact absurd (by decide : (cycleGraph 4).Adj 1 2) (hJ hx hu (by decide))
    · simp
    · rcases hu02 with rfl | rfl
      · exact absurd (by decide : (cycleGraph 4).Adj 3 0) (hJ hx hu (by decide))
      · exact absurd (by decide : (cycleGraph 4).Adj 2 3) (hJ hu hx (by decide))
  have h7 : vertexSetWeight (![3, 1, 4, 2] : Fin 4 → ℝ) {0, 2} = 7 := by
    rw [vertexWeight_pair _ (by decide)]; norm_num
  by_cases h0 : (0 : Fin 4) ∈ J
  · exact (vertexSetWeight_mono hnonneg (hsub02 0 h0 (Or.inl rfl))).trans_eq h7
  · by_cases h2 : (2 : Fin 4) ∈ J
    · exact (vertexSetWeight_mono hnonneg (hsub02 2 h2 (Or.inr rfl))).trans_eq h7
    · have hsub : J ⊆ {1, 3} := fun x hx ↦ by fin_cases x <;> simp [h0, h2] at hx ⊢
      have hle := vertexSetWeight_mono hnonneg hsub
      rw [vertexWeight_pair _ (by decide)] at hle; norm_num at hle; linarith

/-- Positive MWIS witness on $C_4$ with weights `![3, 1, 4, 2]`: `{0, 2}` is a maximum-weight
independent set of weight `7`. -/
theorem isMaxWeightIndepSet_cycleGraph_four :
    (cycleGraph 4).IsMaxWeightIndepSet (![3, 1, 4, 2] : Fin 4 → ℝ) {0, 2} := by
  refine ⟨?_, fun J hJ ↦ ?_⟩
  · intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact absurd hadj (by decide)
    · exact absurd hadj (by decide)
    · exact hxy rfl
  · have hle := isIndepSet_cycleGraph_four_le J hJ
    rw [vertexWeight_pair _ (by decide)]; norm_num at hle ⊢; exact hle

/-- Exact evaluation $\alpha_\omega(C_4) = 7$ for weights `![3, 1, 4, 2]`. -/
theorem maxIndepWeight_cycleGraph_four :
    (cycleGraph 4).maxIndepWeight (![3, 1, 4, 2] : Fin 4 → ℝ) = 7 := by
  have hw := isMaxWeightIndepSet_cycleGraph_four.vertexSetWeight_eq_maxIndepWeight
  rw [vertexWeight_pair _ (by decide)] at hw; norm_num at hw; exact hw.symm

/-- Negative MWIS witness on $C_4$: `{1, 3}` is a maximal independent set of size `2` in $C_4$,
but fails to be a maximum-weight independent set for weights `![3, 1, 4, 2]` since `1 + 2 < 7`. -/
theorem not_isMaxWeightIndepSet_cycleGraph_four_odd :
    ¬ (cycleGraph 4).IsMaxWeightIndepSet (![3, 1, 4, 2] : Fin 4 → ℝ) {1, 3} := by
  intro h
  have hle := h.maximum {0, 2} isMaxWeightIndepSet_cycleGraph_four.isIndepSet
  rw [vertexWeight_pair _ (by decide), vertexWeight_pair _ (by decide)] at hle; norm_num at hle

end Witnesses

end SimpleGraph
