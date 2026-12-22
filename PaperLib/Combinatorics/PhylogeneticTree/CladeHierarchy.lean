module

public import PaperLib.Combinatorics.PhylogeneticTree.UltrametricSpace
public import Mathlib.Order.Partition.Finpartition

/-!
# Ultrametric Clade Hierarchies, Rooted-Triple Uniqueness, and Equidistant Tree Bijection

This module establishes the correspondence between projective/tropical three-point ultrametrics on
a finite taxon type `ι` and equidistant rooted phylogenetic `ι`-trees with strictly positive
internal branch lengths and arbitrary real pendant leaf lengths under standard Lean axioms:

1. **Off-diagonal ultrametric balls (`PhylogeneticTree.ultraBall`)**: center invariance and the
   laminar inclusion-or-disjointness hierarchy for arbitrary real radii `r ∈ ℝ`.
2. **Clade and rooted-triple reconstruction (`PhylogeneticTreeGraph.isoOfCladeRangeEq`,
   `EquidistantTree.nonempty_iso_of_hasRootedTriple_iff`,
   `EquidistantTree.iso_and_height_eq_of_treeDist_eq`)**: topological and metric uniqueness.
3. **Laminar clade construction and bijection (`PhylogeneticTreeGraph.ofLaminarClades`,
   `PhylogeneticTree.isThreePointUltrametric_iff_exists_equidistantTree`,
   `PhylogeneticTree.isUltrametricDissimilarity_iff_exists_equidistantTree`)**: laminar clade
   construction, classical nonnegative characterization, and a negative-distance `Fin 3` witness.
4. **Binary trees, internal depth extrema, and coarse types (`PhylogeneticTreeGraph.IsBinary`,
   `PhylogeneticTreeGraph.coarseType`, `EquidistantTree.minInnerDepth`,
   `EquidistantTree.maxInnerDepth`, `EquidistantTree.coarseType`,
   `EquidistantTree.parts_eq_coarseType_iff`)**: shift-invariant internal depths and the
   coarsest-partition / split characterization of the coarse type.

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PhylogeneticTree

universe u v w

/-! ### 1. Off-Diagonal Ultrametric Balls and Laminar Hierarchy -/

variable {ι : Type u}

/-- The closed off-diagonal ultrametric ball `{j | j = i ∨ d i j ≤ r}` around `i` at radius `r`. -/
noncomputable def ultraBall [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ j = i ∨ d i j ≤ r

theorem ultraBall_def [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ)
    [DecidablePred fun j ↦ j = i ∨ d i j ≤ r] :
    ultraBall d i r = Finset.univ.filter (fun j ↦ j = i ∨ d i j ≤ r) := by
  classical ext j; simp [ultraBall]

@[simp, grind =] theorem mem_ultraBall_iff [Fintype ι] {d : ι → ι → ℝ} {i j : ι} {r : ℝ} :
    j ∈ ultraBall d i r ↔ j = i ∨ d i j ≤ r := by classical simp [ultraBall]

theorem self_mem_ultraBall [Fintype ι] (d : ι → ι → ℝ) (i : ι) (r : ℝ) :
    i ∈ ultraBall d i r := by simp

private lemma ultraBall_mono [Fintype ι] {d : ι → ι → ℝ} {i : ι} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ultraBall d i r₁ ⊆ ultraBall d i r₂ := fun _ hj ↦ by
  rw [mem_ultraBall_iff] at hj ⊢; exact hj.imp id fun h ↦ h.trans hr

private lemma ultraBall_subset_of_mem [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i k : ι} {r : ℝ} (hk : k ∈ ultraBall d i r) : ultraBall d k r ⊆ ultraBall d i r := by
  rcases mem_ultraBall_iff.mp hk with rfl | hdik; · exact Finset.Subset.refl _
  intro j hj; rw [mem_ultraBall_iff] at hj ⊢
  rcases eq_or_ne j i with rfl | hji; · exact Or.inl rfl
  rcases eq_or_ne j k with rfl | hjk; · exact Or.inr hdik
  rcases eq_or_ne i k with rfl | hik; · exact Or.inr (hj.resolve_left hjk)
  exact Or.inr ((hd.triangle_max_of_ne hik hji.symm hjk.symm).trans
    (max_le hdik (hj.resolve_left hjk)))

/-- Every member of an off-diagonal ultrametric ball is a center of that ball (`r ∈ ℝ`). -/
theorem ultraBall_eq_of_mem [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i k : ι} {r : ℝ} (hk : k ∈ ultraBall d i r) : ultraBall d k r = ultraBall d i r := by
  have hi : i ∈ ultraBall d k r := by
    rw [mem_ultraBall_iff] at hk ⊢; exact hk.imp Eq.symm fun h ↦ by rwa [hd.symm k i]
  exact Finset.Subset.antisymm (ultraBall_subset_of_mem hd hk) (ultraBall_subset_of_mem hd hi)

/-- Laminar hierarchy: for `r₁ ≤ r₂`, any two off-diagonal balls are disjoint or nested. -/
theorem ultraBall_subset_or_disjoint [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {i₁ i₂ : ι} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    Disjoint (ultraBall d i₁ r₁) (ultraBall d i₂ r₂) ∨
      ultraBall d i₁ r₁ ⊆ ultraBall d i₂ r₂ := by
  refine or_iff_not_imp_left.mpr fun hdisj ↦ ?_
  obtain ⟨k, hk₁, hk₂⟩ := Finset.not_disjoint_iff.mp hdisj
  rw [← ultraBall_eq_of_mem hd hk₁, ← ultraBall_eq_of_mem hd hk₂]; exact ultraBall_mono hr

/-! ### 2. Clade Reconstruction, Rooted-Triple Topology Determination, and Metric Uniqueness -/

namespace PhylogeneticTreeGraph
variable {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- Every internal vertex `v` on a nontrivial taxon set equals `T.lca i j` for some `i ≠ j`. -/
theorem exists_ne_lca_eq_of_notMem_range_leaf [Nontrivial ι]
    (T : PhylogeneticTreeGraph ι V) {v : V} (hv : v ∉ Set.range T.leaf) :
    ∃ i j : ι, i ≠ j ∧ T.lca i j = v := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hc_ne⟩ := T.exists_two_children_of_nonleaf hv
  obtain ⟨i, hi⟩ := T.exists_leaf_isAncestor c₁; obtain ⟨j, hj⟩ := T.exists_leaf_isAncestor c₂
  have hij : i ≠ j := fun h ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne) hi (h ▸ hj)
  have hv_anc : T.isTree.IsAncestor T.root v (T.lca i j) := (T.isAncestor_lca_iff_isAncestor).mpr
    ⟨T.isTree.isAncestor_trans hc₁.isAncestor hi, T.isTree.isAncestor_trans hc₂.isAncestor hj⟩
  refine ⟨i, j, hij, by_contra fun hne ↦ ?_⟩
  obtain ⟨c, hc, hcl⟩ := exists_child_of_isAncestor_ne T.isTree hv_anc (Ne.symm hne)
  have hc1 : c = c₁ := by_contra fun h1 ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc hc₁ h1)
    (T.isTree.isAncestor_trans hcl (T.lca_isAncestor_left i j)) hi
  have hc2 : c = c₂ := by_contra fun h2 ↦ Set.disjoint_left.mp
    (T.isTree.disjoint_sector_of_isChild_ne hc hc₂ h2)
    (T.isTree.isAncestor_trans hcl (T.lca_isAncestor_right i j)) hj
  exact hc_ne (hc1.symm.trans hc2)

private lemma isChild_iff_covBy_isAncestor {G : SimpleGraph V} (hG : G.IsTree) {o u v : V} :
    hG.IsChild o u v ↔ u ≠ v ∧ hG.IsAncestor o u v ∧
      ∀ w, hG.IsAncestor o u w → hG.IsAncestor o w v → w = u ∨ w = v := by
  refine ⟨fun hc ↦ ⟨hc.ne, hc.isAncestor, fun w huw hwv ↦ or_iff_not_imp_left.mpr fun hwu ↦
    by_contra fun hwv_ne ↦ ?_⟩, fun ⟨hne, huv, hcov⟩ ↦ ?_⟩
  · have := hG.vertexLength_lt_of_isAncestor_ne huw (Ne.symm hwu)
    have := hG.vertexLength_lt_of_isAncestor_ne hwv hwv_ne; have := hc.vertexLength_eq; omega
  · obtain ⟨c, huc, hcv⟩ := exists_child_of_isAncestor_ne hG huv hne
    exact (hcov c huc.isAncestor hcv).elim (fun h ↦ absurd h.symm huc.ne) (fun h ↦ h ▸ huc)

private lemma iso_isAncestor_iff {T₁ : PhylogeneticTreeGraph ι V₁}
    {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) {u v : V₁} :
    T₂.isTree.IsAncestor T₂.root (e.graphIso u) (e.graphIso v) ↔
      T₁.isTree.IsAncestor T₁.root u v := by
  rw [T₂.isTree.isAncestor_iff_dist_add_dist_eq, T₁.isTree.isAncestor_iff_dist_add_dist_eq,
    ← e.map_root, e.graphIso.dist_eq, e.graphIso.dist_eq, e.graphIso.dist_eq]

/-- Any phylogenetic tree isomorphism preserves vertex clades. -/
theorem Iso.cladeOf_graphIso [Fintype ι] {T₁ : PhylogeneticTreeGraph ι V₁}
    {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) (v : V₁) :
    T₂.cladeOf (e.graphIso v) = T₁.cladeOf v := by
  ext i; rw [T₂.mem_cladeOf_iff_isAncestor, T₁.mem_cladeOf_iff_isAncestor, ← e.map_leaf i,
    iso_isAncestor_iff e]

/-- Any phylogenetic tree isomorphism preserves pairwise least common ancestors. -/
theorem Iso.lca_graphIso {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) (i j : ι) : e.graphIso (T₁.lca i j) = T₂.lca i j := by
  refine T₂.isTree.isAncestor_antisymm (o := T₂.root) ?_ ?_
  · rw [T₂.isAncestor_lca_iff_isAncestor, ← e.map_leaf i, ← e.map_leaf j,
      iso_isAncestor_iff e, iso_isAncestor_iff e]
    exact ⟨T₁.lca_isAncestor_left i j, T₁.lca_isAncestor_right i j⟩
  · obtain ⟨u, hu⟩ := e.graphIso.surjective (T₂.lca i j)
    rw [← hu, iso_isAncestor_iff e, T₁.isAncestor_lca_iff_isAncestor,
      ← iso_isAncestor_iff e, ← iso_isAncestor_iff e, e.map_leaf i, e.map_leaf j, hu]
    exact ⟨T₂.lca_isAncestor_left i j, T₂.lca_isAncestor_right i j⟩

/-- Canonical isomorphism between two phylogenetic tree graphs on a nonempty finite taxon set
whose vertex clade maps have the same range. -/
noncomputable def isoOfCladeRangeEq [Fintype ι] [Nonempty ι]
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (hrange : Set.range T₁.cladeOf = Set.range T₂.cladeOf) : T₁.Iso T₂ := by
  have hmem : ∀ v : V₁, T₁.cladeOf v ∈ Set.range T₂.cladeOf := fun v ↦ hrange ▸ ⟨v, rfl⟩
  let e₂ := Equiv.ofInjective T₂.cladeOf T₂.cladeOf_injective
  let f : V₁ → V₂ := fun v ↦ e₂.symm ⟨T₁.cladeOf v, hmem v⟩
  have hf : ∀ v : V₁, T₂.cladeOf (f v) = T₁.cladeOf v := fun v ↦
    congrArg Subtype.val (e₂.apply_symm_apply ⟨T₁.cladeOf v, hmem v⟩)
  let φ : V₁ ≃ V₂ := Equiv.ofBijective f ⟨fun u v h ↦ T₁.cladeOf_injective
    ((hf u).symm.trans ((congrArg T₂.cladeOf h).trans (hf v))), fun w ↦
      let ⟨v, hv⟩ : T₂.cladeOf w ∈ Set.range T₁.cladeOf := hrange.symm ▸ ⟨w, rfl⟩
      ⟨v, T₂.cladeOf_injective ((hf v).trans hv)⟩⟩
  have hclade : ∀ v : V₁, T₂.cladeOf (φ v) = T₁.cladeOf v := hf
  have hanc : ∀ u v : V₁,
      T₂.isTree.IsAncestor T₂.root (φ u) (φ v) ↔ T₁.isTree.IsAncestor T₁.root u v := fun u v ↦ by
    rw [← T₂.cladeOf_subset_iff_isAncestor, ← T₁.cladeOf_subset_iff_isAncestor, hclade, hclade]
  have hchild : ∀ u v : V₁,
      T₂.isTree.IsChild T₂.root (φ u) (φ v) ↔ T₁.isTree.IsChild T₁.root u v := fun u v ↦ by
    rw [isChild_iff_covBy_isAncestor T₂.isTree, isChild_iff_covBy_isAncestor T₁.isTree,
      φ.injective.ne_iff, hanc u v]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h w huw hwv ↦ (h (φ w) ((hanc u w).mpr huw) ((hanc w v).mpr hwv)).imp
        (fun h1 ↦ φ.injective h1) (fun h2 ↦ φ.injective h2), fun h w' huw' hwv' ↦ ?_⟩
    obtain ⟨w, rfl⟩ := φ.surjective w'
    exact (h w ((hanc u w).mp huw') ((hanc w v).mp hwv')).imp (congrArg φ) (congrArg φ)
  refine ⟨⟨φ, fun {u v} ↦ by
      rw [T₂.isTree.adj_iff_isChild_or_isChild (o := T₂.root),
        T₁.isTree.adj_iff_isChild_or_isChild (o := T₁.root), hchild u v, hchild v u]⟩,
    T₂.cladeOf_injective (by
      change T₂.cladeOf (φ T₁.root) = T₂.cladeOf T₂.root
      rw [hclade, T₁.cladeOf_root, T₂.cladeOf_root]),
    fun i ↦ T₂.cladeOf_injective (by
      change T₂.cladeOf (φ (T₁.leaf i)) = T₂.cladeOf (T₂.leaf i)
      rw [hclade, T₁.cladeOf_leaf, T₂.cladeOf_leaf])⟩

@[simp] theorem cladeOf_isoOfCladeRangeEq [Fintype ι] [Nonempty ι]
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (hrange : Set.range T₁.cladeOf = Set.range T₂.cladeOf) (v : V₁) :
    T₂.cladeOf ((isoOfCladeRangeEq hrange).graphIso v) = T₁.cladeOf v :=
  (isoOfCladeRangeEq hrange).cladeOf_graphIso v

/-- Two phylogenetic tree graphs on a nonempty finite taxon set are isomorphic iff they have the
exact same set of vertex clades. -/
theorem nonempty_iso_iff_range_cladeOf_eq [Fintype ι] [Nonempty ι]
    (T₁ : PhylogeneticTreeGraph ι V₁) (T₂ : PhylogeneticTreeGraph ι V₂) :
    Nonempty (T₁.Iso T₂) ↔ Set.range T₁.cladeOf = Set.range T₂.cladeOf := by
  refine ⟨fun ⟨e⟩ ↦ Set.ext fun C ↦ ⟨fun ⟨v, hv⟩ ↦ ⟨e.graphIso v, (e.cladeOf_graphIso v).trans hv⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩, fun h ↦ ⟨isoOfCladeRangeEq h⟩⟩
  obtain ⟨v, rfl⟩ := e.graphIso.surjective w; exact ⟨v, (e.cladeOf_graphIso v).symm.trans hw⟩

end PhylogeneticTreeGraph

namespace EquidistantTree

variable {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- For distinct taxa `i ≠ j` in an equidistant tree `T`, a taxon `x` belongs to the clade of
`T.toGraph.lca i j` iff `T.treeDist` does not display the rooted triple `ij|x`. -/
theorem mem_cladeOf_lca_iff_not_hasRootedTriple [Fintype ι] (T : EquidistantTree ι V)
    {i j : ι} (hij : i ≠ j) (x : ι) :
    x ∈ T.toGraph.cladeOf (T.toGraph.lca i j) ↔ ¬ HasRootedTriple T.treeDist i j x := by
  rw [T.toGraph.mem_cladeOf_iff_isAncestor, T.hasRootedTriple_treeDist_iff]
  rcases eq_or_ne i x with rfl | hix; · simp [T.toGraph.lca_isAncestor_left]
  rcases eq_or_ne j x with rfl | hjx; · simp [T.toGraph.lca_isAncestor_right]
  simp only [hij, hix, hjx, ne_eq, not_false_eq_true, true_and, not_lt]
  rcases PhylogeneticTreeGraph.isAncestor_linear_of_isAncestor T.toGraph.isTree
      (T.toGraph.lca_isAncestor_left i j) (T.toGraph.lca_isAncestor_left i x) with h1 | h2
  · refine ⟨fun _ ↦ ?_, fun _ ↦ T.toGraph.isTree.isAncestor_trans h1
        (T.toGraph.lca_isAncestor_right i x)⟩
    simpa [SimpleGraph.vertexLength_def] using T.toGraph.isTree.vertexLength_le_of_isAncestor h1
  · refine ⟨fun hx ↦ ?_, fun hle ↦ ?_⟩
    · rw [T.toGraph.isTree.isAncestor_antisymm
        ((T.toGraph.isAncestor_lca_iff_isAncestor).mpr ⟨T.toGraph.lca_isAncestor_left i j, hx⟩) h2]
    · have heq : T.toGraph.lca i x = T.toGraph.lca i j := by_contra fun hne ↦ by
        have hlt := T.toGraph.isTree.vertexLength_lt_of_isAncestor_ne h2 hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlt; omega
      exact heq ▸ T.toGraph.lca_isAncestor_right i x

private lemma cladeOf_range_subset_of_hasRootedTriple_iff [Fintype ι] [Nontrivial ι]
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂)
    (h : ∀ i j k : ι, HasRootedTriple T₁.treeDist i j k ↔ HasRootedTriple T₂.treeDist i j k) :
    Set.range T₁.toGraph.cladeOf ⊆ Set.range T₂.toGraph.cladeOf := by
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ∈ Set.range T₁.toGraph.leaf
  · obtain ⟨i, rfl⟩ := hv
    exact ⟨T₂.toGraph.leaf i, by rw [T₁.toGraph.cladeOf_leaf, T₂.toGraph.cladeOf_leaf]⟩
  · obtain ⟨i, j, hij, rfl⟩ := T₁.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
    exact ⟨T₂.toGraph.lca i j, Finset.ext fun x ↦ by
      rw [T₂.mem_cladeOf_lca_iff_not_hasRootedTriple hij,
        T₁.mem_cladeOf_lca_iff_not_hasRootedTriple hij, h i j x]⟩

/-- Two equidistant phylogenetic trees on a taxon set `ι` that induce the same rooted triples have
isomorphic underlying rooted phylogenetic tree graphs. -/
theorem nonempty_iso_of_hasRootedTriple_iff
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂)
    (h : ∀ i j k : ι, HasRootedTriple T₁.treeDist i j k ↔ HasRootedTriple T₂.treeDist i j k) :
    Nonempty (T₁.toGraph.Iso T₂.toGraph) := by
  by_cases hsub : Subsingleton ι
  · have := T₁.toGraph.subsingleton_of_subsingleton_taxa
    have := T₂.toGraph.subsingleton_of_subsingleton_taxa
    exact ⟨⟨⟨⟨fun _ ↦ T₂.toGraph.root, fun _ ↦ T₁.toGraph.root,
      fun v ↦ Subsingleton.elim _ v, fun w ↦ Subsingleton.elim _ w⟩,
      fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩,
      Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩⟩
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    have := T₁.toGraph.finite_taxa; have := Fintype.ofFinite ι
    exact (PhylogeneticTreeGraph.nonempty_iso_iff_range_cladeOf_eq T₁.toGraph T₂.toGraph).mpr
      (Set.Subset.antisymm (cladeOf_range_subset_of_hasRootedTriple_iff T₁ T₂ h)
        (cladeOf_range_subset_of_hasRootedTriple_iff T₂ T₁ fun i j k ↦ (h i j k).symm))

/-- **Metric Uniqueness of Equidistant Phylogenetic Trees**: on any nonempty taxon set `ι`, equal
pairwise leaf distances `T₁.treeDist = T₂.treeDist` induce an isomorphism preserving all vertex
heights and all signed branch lengths. -/
theorem iso_and_height_eq_of_treeDist_eq [Nonempty ι]
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂) (hd : T₁.treeDist = T₂.treeDist) :
    ∃ e : T₁.toGraph.Iso T₂.toGraph,
      (∀ v : V₁, T₂.height (e.graphIso v) = T₁.height v) ∧
      (∀ s : Sym2 V₁, T₂.branchLength (Sym2.map e.graphIso s) = T₁.branchLength s) := by
  obtain ⟨e⟩ := nonempty_iso_of_hasRootedTriple_iff T₁ T₂ fun i j k ↦ by rw [hd]
  have hheight : ∀ v : V₁, T₂.height (e.graphIso v) = T₁.height v := fun v ↦ by
    by_cases hv : v ∈ Set.range T₁.toGraph.leaf
    · obtain ⟨i, rfl⟩ := hv; rw [e.map_leaf i, T₁.height_leaf, T₂.height_leaf]
    · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp fun _ ↦
        have := T₁.toGraph.subsingleton_of_subsingleton_taxa
        hv ⟨Classical.arbitrary ι, Subsingleton.elim _ _⟩
      obtain ⟨i, j, hij, rfl⟩ := T₁.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
      rw [e.lca_graphIso i j]
      have hdist : T₁.treeDist i j = T₂.treeDist i j := congrFun (congrFun hd i) j
      rw [T₁.treeDist_of_ne hij, T₂.treeDist_of_ne hij] at hdist; linarith
  refine ⟨e, hheight, Sym2.ind fun u v ↦ ?_⟩
  change T₂.branchLength s(e.graphIso u, e.graphIso v) = T₁.branchLength s(u, v)
  simp only [branchLength_mk, ← e.map_root, e.graphIso.dist_eq, hheight]

/-- **Intrinsic-Interior Constancy of Equidistant Tree Topology**: on any convex set `C`, an affine
family of three-point ultrametrics induces a constant rooted tree topology across
`intrinsicInterior ℝ C` up to arbitrary off-diagonal additive shifts. -/
theorem nonempty_iso_of_mem_intrinsicInterior_affine {E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} (hC : Convex ℝ C)
    (D : E →ᵃ[ℝ] (ι → ι → ℝ))
    (hultra : ∀ z ∈ C, IsThreePointUltrametric (fun a b ↦ if a = b then 0 else D z a b))
    {x y : E} (hx : x ∈ intrinsicInterior ℝ C) (hy : y ∈ intrinsicInterior ℝ C)
    (T₁ : EquidistantTree ι V₁) (T₂ : EquidistantTree ι V₂) {c₁ c₂ : ℝ}
    (hT₁ : ∀ a b, a ≠ b → T₁.treeDist a b = D x a b + c₁)
    (hT₂ : ∀ a b, a ≠ b → T₂.treeDist a b = D y a b + c₂) :
    Nonempty (T₁.toGraph.Iso T₂.toGraph) :=
  nonempty_iso_of_hasRootedTriple_iff T₁ T₂ fun i j k ↦
    (hasRootedTriple_iff_of_offDiag_eq_add c₁ hT₁ i j k).trans <|
      (hasRootedTriple_iff_of_mem_intrinsicInterior_affine hC D hultra hx hy i j k).trans
        (hasRootedTriple_iff_of_offDiag_eq_add c₂ hT₂ i j k).symm

end EquidistantTree

/-! ### 3. Laminar Clade Construction of Equidistant Trees from Three-Point Ultrametrics -/

namespace PhylogeneticTreeGraph

/-- Vertex type of the clade tree built from a laminar clade family `S`. -/
abbrev CladeVert (S : Finset (Finset ι)) : Type u := {C : Finset ι // C ∈ S}

section LaminarClades

private noncomputable def laminarLeaf (S : Finset (Finset ι))
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) : ι ↪ CladeVert S :=
  ⟨fun i ↦ ⟨{i}, hsing i⟩, fun _ _ h ↦ Finset.singleton_injective (Subtype.mk.inj h)⟩

private lemma one_lt_card_of_notMem_laminarLeaf {S : Finset (Finset ι)}
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    {v : CladeVert S} (hv : v ∉ Set.range (laminarLeaf S hsing)) : 1 < v.val.card := by
  have := (hne v.val v.property).card_pos
  by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
  exact hv ⟨i, Subtype.ext hi.symm⟩

variable [Fintype ι] [DecidableEq ι]

private noncomputable def laminarSupersets (S : Finset (Finset ι)) (v : CladeVert S) :
    Finset (CladeVert S) :=
  Finset.univ.filter fun u : CladeVert S ↦ v.val ⊂ u.val

private lemma laminarSupersets_nonempty {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    {v : CladeVert S} (hv : v ≠ ⟨Finset.univ, huniv⟩) :
    (laminarSupersets S v).Nonempty :=
  ⟨⟨Finset.univ, huniv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ v.val, fun h ↦ hv (Subtype.ext h)⟩⟩⟩

private noncomputable def laminarPar (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (v : CladeVert S) : CladeVert S :=
  if hv : v = ⟨Finset.univ, huniv⟩ then ⟨Finset.univ, huniv⟩
  else Classical.choose (Finset.exists_min_image
    (laminarSupersets S v) (fun u ↦ u.val.card) (laminarSupersets_nonempty huniv hv))

private lemma ssubset_laminarPar {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    {v : CladeVert S} (hv : v ≠ ⟨Finset.univ, huniv⟩) :
    v.val ⊂ (laminarPar S huniv v).val := by
  have hm : laminarPar S huniv v ∈ laminarSupersets S v := by
    simpa only [laminarPar, hv, ↓reduceDIte] using (Classical.choose_spec
      (Finset.exists_min_image (laminarSupersets S v) (fun u ↦ u.val.card)
        (laminarSupersets_nonempty huniv hv))).1
  exact (Finset.mem_filter.mp hm).2

private lemma ssubset_iff_laminarPar_subset {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {v : CladeVert S} (hv : v ≠ ⟨Finset.univ, huniv⟩) (u : CladeVert S) :
    v.val ⊂ u.val ↔ (laminarPar S huniv v).val ⊆ u.val := by
  refine ⟨fun hvu ↦ ?_, fun hpu ↦ (ssubset_laminarPar huniv hv).trans_subset hpu⟩
  have hcard : (laminarPar S huniv v).val.card ≤ u.val.card := by
    simpa only [laminarPar, hv, ↓reduceDIte] using (Classical.choose_spec
      (Finset.exists_min_image (laminarSupersets S v) (fun w ↦ w.val.card)
        (laminarSupersets_nonempty huniv hv))).2 u
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩)
  obtain ⟨x, hx⟩ := hne v.val v.property
  have hndisj := Finset.not_disjoint_iff.mpr
    ⟨x, (ssubset_laminarPar huniv hv).subset hx, hvu.subset hx⟩
  exact ((hlaminar (laminarPar S huniv v).val
      (laminarPar S huniv v).property u.val u.property).resolve_left
    hndisj).elim id fun hsup ↦ (Finset.eq_of_subset_of_card_le hsup hcard).symm.subset

private noncomputable def laminarGraph (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S) :
    SimpleGraph (CladeVert S) where
  Adj u v := (u ≠ ⟨Finset.univ, huniv⟩ ∧ v = laminarPar S huniv u) ∨
    (v ≠ ⟨Finset.univ, huniv⟩ ∧ u = laminarPar S huniv v)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h ↦ h.elim
    (fun ⟨hu, heq⟩ ↦ (ssubset_laminarPar huniv hu).ne (congrArg Subtype.val heq))
    (fun ⟨hu, heq⟩ ↦ (ssubset_laminarPar huniv hu).ne (congrArg Subtype.val heq))⟩

private noncomputable def laminarEdgeEquiv (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S) :
    {v : CladeVert S // v ≠ ⟨Finset.univ, huniv⟩} ≃ (laminarGraph S huniv).edgeSet :=
  Equiv.ofBijective (fun v ↦ ⟨s(v.val, laminarPar S huniv v.val), Or.inl ⟨v.property, rfl⟩⟩)
    ⟨fun v₁ v₂ heq ↦ by
      rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, _⟩ | ⟨h1, h2⟩; · exact Subtype.ext h1
      have := Finset.card_lt_card (ssubset_laminarPar huniv v₁.property)
      have := Finset.card_lt_card (ssubset_laminarPar huniv v₂.property)
      have := congrArg (fun x ↦ x.val.card) h1; have := congrArg (fun x ↦ x.val.card) h2; omega,
     fun ⟨s, hs⟩ ↦ Sym2.ind (fun u w hs ↦ by
      have hs' : (laminarGraph S huniv).Adj u w := hs
      rcases hs' with ⟨hu, hpar⟩ | ⟨hw, hpar⟩
      · subst hpar; exact ⟨⟨u, hu⟩, rfl⟩
      · subst hpar; exact ⟨⟨w, hw⟩, Subtype.ext Sym2.eq_swap⟩) s hs⟩

private lemma laminarGraph_isTree (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S) :
    (laminarGraph S huniv).IsTree := by
  let r : CladeVert S := ⟨Finset.univ, huniv⟩
  have hreach : ∀ v : CladeVert S, (laminarGraph S huniv).Reachable v r := fun v ↦ by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι - v.val.card = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      rcases eq_or_ne v r with rfl | hv; · rfl
      have := Finset.card_lt_card (ssubset_laminarPar huniv hv)
      have : (laminarPar S huniv v).val.card ≤ Fintype.card ι := Finset.card_le_univ _
      exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv, rfl⟩)).trans
        (ih (Fintype.card ι - (laminarPar S huniv v).val.card) (by omega) _ rfl)
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨{ preconnected := fun u v ↦ (hreach u).trans (hreach v).symm, nonempty := ⟨r⟩ }, ?_⟩
  rw [← Nat.card_congr (laminarEdgeEquiv S huniv), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have heq : Fintype.card {v : CladeVert S // v ≠ r} =
      ((Finset.univ : Finset (CladeVert S)).erase r).card :=
    (Fintype.card_coe _).symm ▸ Fintype.card_congr
      ⟨fun v ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩⟩,
       fun v ↦ ⟨v.val, (Finset.mem_erase.mp v.property).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card (CladeVert S) := Fintype.card_pos_iff.mpr ⟨r⟩; omega

private lemma laminarGraph_child_and_isAncestor {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) (v : CladeVert S) :
    (v ≠ ⟨Finset.univ, huniv⟩ →
      (laminarGraph_isTree S huniv).IsChild ⟨Finset.univ, huniv⟩ (laminarPar S huniv v) v) ∧
    (∀ u : CladeVert S,
      (laminarGraph_isTree S huniv).IsAncestor ⟨Finset.univ, huniv⟩ u v ↔ v.val ⊆ u.val) := by
  let r : CladeVert S := ⟨Finset.univ, huniv⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι - v.val.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases eq_or_ne v r with rfl | hv
    · refine ⟨fun h ↦ absurd rfl h, fun u ↦ ?_⟩
      rw [(laminarGraph_isTree S huniv).isAncestor_root_iff]
      exact ⟨fun h ↦ h ▸ Finset.Subset.refl _,
        fun h ↦ Subtype.ext (Finset.eq_univ_of_forall fun x ↦ h (Finset.mem_univ x))⟩
    · have := Finset.card_lt_card (ssubset_laminarPar huniv hv)
      have : (laminarPar S huniv v).val.card ≤ Fintype.card ι := Finset.card_le_univ _
      have ih_par := ih (Fintype.card ι - (laminarPar S huniv v).val.card) (by omega)
        (laminarPar S huniv v) rfl
      have hchild : (laminarGraph_isTree S huniv).IsChild r (laminarPar S huniv v) v :=
        (((laminarGraph_isTree S huniv).adj_iff_isChild_or_isChild (o := r)).mp
          (Or.inr ⟨hv, rfl⟩)).resolve_right fun hvp ↦
          (ssubset_laminarPar huniv hv).not_subset ((ih_par.2 v).mp hvp.isAncestor)
      refine ⟨fun _ ↦ hchild, fun u ↦ ?_⟩
      rw [(laminarGraph_isTree S huniv).isAncestor_iff_eq_or_isAncestor_treeParent hv,
        (laminarGraph_isTree S huniv).isAncestor_treeParent_of_isChild hchild, ih_par.2 u,
        ← ssubset_iff_laminarPar_subset huniv hne hlaminar hv u, ssubset_iff_subset_ne]
      exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ Finset.Subset.refl _) And.left,
        fun hsub ↦ if huv : u = v then Or.inl huv
          else Or.inr ⟨hsub, fun hval ↦ huv (Subtype.ext hval.symm)⟩⟩

private lemma exists_max_laminar_child {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {u : CladeVert S} {a : ι} (ha : a ∈ u.val) (hcard : 1 < u.val.card) :
    ∃ w : CladeVert S, w ≠ ⟨Finset.univ, huniv⟩ ∧ laminarPar S huniv w = u ∧ a ∈ w.val := by
  let T : Finset (CladeVert S) := Finset.univ.filter fun w ↦ a ∈ w.val ∧ w.val ⊂ u.val
  have hTne : T.Nonempty := ⟨laminarLeaf S hsing a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_singleton_self a, ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr ha,
      fun heq ↦ by
        have hc : ({a} : Finset ι).card = u.val.card := congrArg Finset.card heq
        rw [Finset.card_singleton] at hc; omega⟩⟩⟩
  obtain ⟨w, hwT, hwmax⟩ := Finset.exists_max_image T (fun x ↦ x.val.card) hTne
  obtain ⟨-, haw, hwu⟩ := Finset.mem_filter.mp hwT
  have hw_root : w ≠ ⟨Finset.univ, huniv⟩ := fun hr ↦
    hwu.not_subset (by rw [hr]; exact Finset.subset_univ u.val)
  have hpu := (ssubset_iff_laminarPar_subset huniv hne hlaminar hw_root u).mp hwu
  refine ⟨w, hw_root, by_contra fun hne' ↦ ?_, haw⟩
  have := Finset.card_lt_card (ssubset_laminarPar huniv hw_root)
  have := hwmax (laminarPar S huniv w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (ssubset_laminarPar huniv hw_root).subset haw,
    ssubset_iff_subset_ne.mpr ⟨hpu, fun hval ↦ hne' (Subtype.ext hval)⟩⟩); omega

private lemma exists_two_children_laminarPar {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {u : CladeVert S} (hu_int : u ∉ Set.range (laminarLeaf S hsing)) :
    ∃ w₁ w₂ : CladeVert S, w₁ ≠ w₂ ∧
      w₁ ≠ ⟨Finset.univ, huniv⟩ ∧ laminarPar S huniv w₁ = u ∧
      w₂ ≠ ⟨Finset.univ, huniv⟩ ∧ laminarPar S huniv w₂ = u := by
  have hcard := one_lt_card_of_notMem_laminarLeaf hsing hne hu_int
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < u.val.card)
  obtain ⟨w₁, hw₁r, hw₁p, _⟩ := exists_max_laminar_child huniv hsing hne hlaminar ha hcard
  obtain ⟨b, hbu, hbw₁⟩ := Finset.exists_of_ssubset (by
    have hss := ssubset_laminarPar huniv hw₁r; rwa [hw₁p] at hss)
  obtain ⟨w₂, hw₂r, hw₂p, hbw₂⟩ := exists_max_laminar_child huniv hsing hne hlaminar hbu hcard
  exact ⟨w₁, w₂, fun h12 ↦ hbw₁ (h12 ▸ hbw₂), hw₁r, hw₁p, hw₂r, hw₂p⟩

private lemma card_le_ncard_laminarNeighborSet (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    {u : CladeVert S} {T : Finset (CladeVert S)} (h : ∀ x ∈ T, (laminarGraph S huniv).Adj u x) :
    T.card ≤ ((laminarGraph S huniv).neighborSet u).ncard := by
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard (s := (T : Set _))
    (t := (laminarGraph S huniv).neighborSet u) (fun x hx ↦ h x (Finset.mem_coe.mp hx))
    (Set.toFinite _)

private lemma laminarLeaf_ncard_le_one (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty) (i : ι) :
    ((laminarGraph S huniv).neighborSet (laminarLeaf S hsing i)).ncard ≤ 1 := by
  refine (Set.ncard_le_ncard (t := {laminarPar S huniv (laminarLeaf S hsing i)}) (fun w hw ↦ ?_)
    (Set.finite_singleton _)).trans (by simp)
  rcases hw with ⟨_, rfl⟩ | ⟨hw_root, hpar⟩; · rfl
  have hss := ssubset_laminarPar huniv hw_root; rw [← hpar] at hss
  have hcard : w.val.card < ({i} : Finset ι).card := Finset.card_lt_card hss
  have := (hne w.val w.property).card_pos; rw [Finset.card_singleton] at hcard; omega

private lemma three_le_ncard_of_laminarInternal {S : Finset (Finset ι)} (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {u : CladeVert S} (hu_root : u ≠ ⟨Finset.univ, huniv⟩)
    (hu_int : u ∉ Set.range (laminarLeaf S hsing)) :
    3 ≤ ((laminarGraph S huniv).neighborSet u).ncard := by
  obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ :=
    exists_two_children_laminarPar huniv hsing hne hlaminar hu_int
  have hpu_lt := Finset.card_lt_card (ssubset_laminarPar huniv hu_root)
  have := hw₁p ▸ Finset.card_lt_card (ssubset_laminarPar huniv hw₁r)
  have := hw₂p ▸ Finset.card_lt_card (ssubset_laminarPar huniv hw₂r)
  have hp1 : laminarPar S huniv u ≠ w₁ := fun h ↦ by rw [h] at hpu_lt; omega
  have hp2 : laminarPar S huniv u ≠ w₂ := fun h ↦ by rw [h] at hpu_lt; omega
  have hle := card_le_ncard_laminarNeighborSet S huniv (u := u)
    (T := {laminarPar S huniv u, w₁, w₂}) fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inl ⟨hu_root, rfl⟩
    rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
    rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
  rwa [Finset.card_insert_of_notMem (by simp [hp1, hp2]), Finset.card_pair h12] at hle

variable [Nontrivial ι]

/-- Canonical rooted phylogenetic tree graph induced by a laminar family of clades containing
`Finset.univ` and all singletons on a nontrivial finite taxon type `ι`. -/
noncomputable def ofLaminarClades (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    PhylogeneticTreeGraph ι (CladeVert S) where
  graph := laminarGraph S huniv
  isTree := laminarGraph_isTree S huniv
  finite_verts := inferInstance
  root := ⟨Finset.univ, huniv⟩
  leaf := laminarLeaf S hsing
  leaf_ncard_le_one := laminarLeaf_ncard_le_one S huniv hsing hne
  no_nonroot_ncard_two u hu_root := by
    rcases em (u ∈ Set.range (laminarLeaf S hsing)) with ⟨i, rfl⟩ | hu_leaf
    · have := laminarLeaf_ncard_le_one S huniv hsing hne i; omega
    · have := three_le_ncard_of_laminarInternal huniv hsing hne hlaminar hu_root hu_leaf; omega
  leaves_cover_ncard_le_one u hu_root hle1 := by
    by_contra hu_int
    have := three_le_ncard_of_laminarInternal huniv hsing hne hlaminar hu_root hu_int; omega
  root_ncard_ne_one := by
    have hroot_int : (⟨Finset.univ, huniv⟩ : CladeVert S) ∉ Set.range (laminarLeaf S hsing) :=
      fun ⟨i, hi⟩ ↦ by
        have hcard : Finset.univ.card = ({i} : Finset ι).card :=
            congrArg (fun x ↦ x.val.card) hi.symm
        rw [Finset.card_univ, Finset.card_singleton] at hcard
        have := Fintype.one_lt_card (α := ι); omega
    obtain ⟨w₁, w₂, h12, hw₁r, hw₁p, hw₂r, hw₂p⟩ :=
      exists_two_children_laminarPar huniv hsing hne hlaminar hroot_int
    have hle := card_le_ncard_laminarNeighborSet S huniv (u := ⟨Finset.univ, huniv⟩)
      (T := {w₁, w₂}) fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx; · exact Or.inr ⟨hw₁r, hw₁p.symm⟩
      rw [Finset.mem_singleton.mp hx]; exact Or.inr ⟨hw₂r, hw₂p.symm⟩
    rw [Finset.card_pair h12] at hle; omega

@[simp] theorem ofLaminarClades_root (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    (ofLaminarClades S huniv hsing hne hlaminar).root = ⟨Finset.univ, huniv⟩ := by rfl

@[simp] theorem ofLaminarClades_leaf (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) (i : ι) :
    (ofLaminarClades S huniv hsing hne hlaminar).leaf i = ⟨{i}, hsing i⟩ := by rfl

theorem ofLaminarClades_isAncestor_iff (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {u v : CladeVert S} :
    (ofLaminarClades S huniv hsing hne hlaminar).isTree.IsAncestor
        (ofLaminarClades S huniv hsing hne hlaminar).root u v ↔ v.val ⊆ u.val :=
  (laminarGraph_child_and_isAncestor huniv hne hlaminar v).2 u

@[simp] theorem ofLaminarClades_cladeOf (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) (v : CladeVert S) :
    (ofLaminarClades S huniv hsing hne hlaminar).cladeOf v = v.val := by
  ext i
  rw [mem_cladeOf_iff_isAncestor, ofLaminarClades_isAncestor_iff, ofLaminarClades_leaf]
  exact Finset.singleton_subset_iff

theorem ofLaminarClades_isChild_iff (S : Finset (Finset ι)) (huniv : Finset.univ ∈ S)
    (hsing : ∀ i : ι, ({i} : Finset ι) ∈ S) (hne : ∀ C ∈ S, C.Nonempty)
    (hlaminar : ∀ A ∈ S, ∀ B ∈ S, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)
    {u v : CladeVert S} :
    (ofLaminarClades S huniv hsing hne hlaminar).isTree.IsChild
        (ofLaminarClades S huniv hsing hne hlaminar).root u v ↔
      v.val ⊂ u.val ∧ ∀ w ∈ S, v.val ⊂ w → u.val ⊆ w := by
  let T := ofLaminarClades S huniv hsing hne hlaminar
  refine ⟨fun hc ↦ ⟨?_, fun w hw hvw ↦ ?_⟩, fun ⟨hvu, hmin⟩ ↦ ?_⟩
  · have hpar := hc.unique_parent ((laminarGraph_child_and_isAncestor huniv hne hlaminar v).1
      hc.ne_root)
    exact hpar ▸ ssubset_laminarPar huniv hc.ne_root
  · have hpar := hc.unique_parent ((laminarGraph_child_and_isAncestor huniv hne hlaminar v).1
      hc.ne_root)
    rw [hpar]
    exact (ssubset_iff_laminarPar_subset huniv hne hlaminar hc.ne_root ⟨w, hw⟩).mp hvw
  · have hv_root : v ≠ ⟨Finset.univ, huniv⟩ := fun hr ↦
      hvu.not_subset (by rw [hr]; exact Finset.subset_univ u.val)
    have h1 : (laminarPar S huniv v).val ⊆ u.val :=
      (ssubset_iff_laminarPar_subset huniv hne hlaminar hv_root u).mp hvu
    have h2 : u.val ⊆ (laminarPar S huniv v).val :=
      hmin _ (laminarPar S huniv v).property (ssubset_laminarPar huniv hv_root)
    have heq : u = laminarPar S huniv v := Subtype.ext (Finset.Subset.antisymm h2 h1)
    exact heq ▸ (laminarGraph_child_and_isAncestor huniv hne hlaminar v).1 hv_root

end LaminarClades

end PhylogeneticTreeGraph

private noncomputable def subsingletonEquidistantTree [Subsingleton ι] :
    EquidistantTree ι (ULift.{u} PUnit) :=
  ⟨⟨⊥, ⟨{ preconnected := fun u v ↦ by rw [Subsingleton.elim u v]
          nonempty := ⟨ULift.up PUnit.unit⟩ }, SimpleGraph.isAcyclic_bot⟩,
    inferInstance, ULift.up PUnit.unit,
    ⟨fun _ ↦ ULift.up PUnit.unit, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ by simp,
    fun v hv ↦ absurd (Subsingleton.elim v _) hv, fun v hv _ ↦ absurd (Subsingleton.elim v _) hv,
    by simp⟩, fun _ ↦ 0, fun _ ↦ rfl, fun _ _ hadj _ _ ↦ False.elim hadj⟩

section NontrivialConstruction

private lemma sup_offDiag_ultraBall_eq [Fintype ι] {d : ι → ι → ℝ} (hd : IsThreePointUltrametric d)
    {a b : ι} (hab : a ≠ b) (hS : (ultraBall d a (d a b)).offDiag.Nonempty) :
    (ultraBall d a (d a b)).offDiag.sup' hS (fun p ↦ d p.1 p.2) = d a b := by
  refine le_antisymm (Finset.sup'_le hS _ fun ⟨x, y⟩ hxy ↦ ?_) ?_
  · obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    rw [← ultraBall_eq_of_mem hd hx, mem_ultraBall_iff] at hy; exact hy.resolve_left (Ne.symm hne)
  · have hab_mem : (a, b) ∈ (ultraBall d a (d a b)).offDiag :=
      Finset.mem_offDiag.mpr ⟨self_mem_ultraBall d a _, mem_ultraBall_iff.mpr (Or.inr le_rfl), hab⟩
    exact Finset.le_sup' (f := fun p : ι × ι ↦ d p.1 p.2) hab_mem

variable [Fintype ι] [DecidableEq ι] {d : ι → ι → ℝ}

private noncomputable def cladeFamily (d : ι → ι → ℝ) : Finset (Finset ι) :=
  (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) ∪
    (Finset.univ : Finset ι).offDiag.image fun p ↦ ultraBall d p.1 (d p.1 p.2)

private lemma singleton_mem_cladeFamily (d : ι → ι → ℝ) (i : ι) :
    ({i} : Finset ι) ∈ cladeFamily d :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private lemma ultraBall_mem_cladeFamily (d : ι → ι → ℝ) {a b : ι} (hab : a ≠ b) :
    ultraBall d a (d a b) ∈ cladeFamily d := Finset.mem_union_right _ (Finset.mem_image.mpr
  ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩, rfl⟩)

private lemma nonempty_of_mem_cladeFamily {C : Finset ι} (hC : C ∈ cladeFamily d) : C.Nonempty := by
  rcases Finset.mem_union.mp hC with hsing | hint
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsing; exact ⟨i, Finset.mem_singleton_self i⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hint; exact ⟨p.1, self_mem_ultraBall d p.1 _⟩

private lemma eq_ultraBall_of_mem_cladeFamily_of_one_lt_card {C : Finset ι}
    (hC : C ∈ cladeFamily d) (hcard : 1 < C.card) :
    ∃ a b : ι, a ≠ b ∧ C = ultraBall d a (d a b) := by
  rcases Finset.mem_union.mp hC with hsing | hint
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsing; rw [Finset.card_singleton] at hcard; omega
  · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hint
    exact ⟨a, b, (Finset.mem_offDiag.mp hp).2.2, rfl⟩

private lemma cladeFamily_laminar (hd : IsThreePointUltrametric d) {A B : Finset ι}
    (hA : A ∈ cladeFamily d) (hB : B ∈ cladeFamily d) : Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  rcases Finset.mem_union.mp hA with hAs | hAi
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hAs
    exact if hi : i ∈ B then Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hi))
      else Or.inl (Finset.disjoint_singleton_left.mpr hi)
  · rcases Finset.mem_union.mp hB with hBs | hBi
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hBs
      exact if hj : j ∈ A then Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hj))
        else Or.inl (Finset.disjoint_singleton_right.mpr hj)
    · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp hAi; obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp hBi
      exact (le_total (d p₁.1 p₁.2) (d p₂.1 p₂.2)).elim
        (fun hr ↦ (ultraBall_subset_or_disjoint hd hr).imp id Or.inl)
        (fun hr ↦ (ultraBall_subset_or_disjoint hd hr).imp (fun h ↦ h.symm) Or.inr)

private lemma sup_offDiag_lt_of_ssubset (hd : IsThreePointUltrametric d) {A B : Finset ι}
    (hA : A ∈ cladeFamily d) (hB : B ∈ cladeFamily d) (hAB : A ⊂ B)
    (hSA : A.offDiag.Nonempty) (hSB : B.offDiag.Nonempty) :
    A.offDiag.sup' hSA (fun p ↦ d p.1 p.2) < B.offDiag.sup' hSB (fun p ↦ d p.1 p.2) := by
  have ⟨⟨x₀, y₀⟩, hxy₀⟩ := hSA; obtain ⟨hx₀, hy₀, hne₀⟩ := Finset.mem_offDiag.mp hxy₀
  have hcardA : 1 < A.card := Finset.one_lt_card.mpr ⟨x₀, hx₀, y₀, hy₀, hne₀⟩
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := eq_ultraBall_of_mem_cladeFamily_of_one_lt_card hA hcardA
  obtain ⟨a₂, b₂, hab₂, rfl⟩ :=
    eq_ultraBall_of_mem_cladeFamily_of_one_lt_card hB (hcardA.trans (Finset.card_lt_card hAB))
  rw [sup_offDiag_ultraBall_eq hd hab₁ hSA, sup_offDiag_ultraBall_eq hd hab₂ hSB]
  have ha₁B := hAB.subset (self_mem_ultraBall d a₁ _)
  have hb₁B := hAB.subset (mem_ultraBall_iff.mpr (Or.inr le_rfl))
  rw [← ultraBall_eq_of_mem hd ha₁B] at hb₁B hAB
  exact lt_of_le_of_ne ((mem_ultraBall_iff.mp hb₁B).resolve_left (Ne.symm hab₁))
    fun heq ↦ hAB.ne (by rw [heq])

variable [Nontrivial ι]

private lemma univ_mem_cladeFamily (d : ι → ι → ℝ) : (Finset.univ : Finset ι) ∈ cladeFamily d := by
  obtain ⟨a₀, b₀, hab₀⟩ := exists_pair_ne ι
  obtain ⟨⟨a, b⟩, hp, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι).offDiag
    (fun p ↦ d p.1 p.2) ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      hab₀⟩⟩
  have heq : ultraBall d a (d a b) = Finset.univ := Finset.eq_univ_of_forall fun j ↦
    if hja : j = a then mem_ultraBall_iff.mpr (Or.inl hja) else mem_ultraBall_iff.mpr (Or.inr
      (hmax (a, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Ne.symm hja⟩)))
  exact heq ▸ ultraBall_mem_cladeFamily d (Finset.mem_offDiag.mp hp).2.2

private noncomputable def cladeTreeGraph (d : ι → ι → ℝ) (hd : IsThreePointUltrametric d) :
    PhylogeneticTreeGraph ι (PhylogeneticTreeGraph.CladeVert (cladeFamily d)) :=
  PhylogeneticTreeGraph.ofLaminarClades (cladeFamily d) (univ_mem_cladeFamily d)
    (singleton_mem_cladeFamily d) (fun _ ↦ nonempty_of_mem_cladeFamily)
    (fun _ hA _ hB ↦ cladeFamily_laminar hd hA hB)

private noncomputable def cladeHeight (d : ι → ι → ℝ)
    (v : PhylogeneticTreeGraph.CladeVert (cladeFamily d)) : ℝ :=
  if h : v.val.offDiag.Nonempty then (1 / 2 : ℝ) * v.val.offDiag.sup' h (fun p ↦ d p.1 p.2) else 0

private noncomputable def cladeEquidistantTree (hd : IsThreePointUltrametric d) :
    EquidistantTree ι (PhylogeneticTreeGraph.CladeVert (cladeFamily d)) where
  toGraph := cladeTreeGraph d hd; height := cladeHeight d
  height_leaf i := dite_eq_right_iff.mpr fun h ↦
    absurd h (by change ¬ ({i} : Finset ι).offDiag.Nonempty; simp)
  height_lt_of_internal_child u v hadj hlt hv_int := by
    let T := cladeTreeGraph d hd
    have hchild : T.isTree.IsChild T.root u v :=
      ((T.isTree.adj_iff_isChild_or_isChild (o := T.root)).mp hadj).resolve_right fun hvu ↦ by
        have hd_eq := hvu.vertexLength_eq; simp only [T, SimpleGraph.vertexLength_def] at hd_eq
        omega
    have hv_ssub : v.val ⊂ u.val :=
      ((PhylogeneticTreeGraph.ofLaminarClades_isChild_iff _ _ _ _ _).mp hchild).1
    have hcard_v : 1 < v.val.card := by
      have := (nonempty_of_mem_cladeFamily v.property).card_pos
      by_contra hle; obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (by omega : v.val.card = 1)
      exact hv_int ⟨i, Subtype.ext hi.symm⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_v
    have hSv : v.val.offDiag.Nonempty := ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    have hSu : u.val.offDiag.Nonempty :=
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hv_ssub.subset hx, hv_ssub.subset hy, hxy⟩⟩
    have := sup_offDiag_lt_of_ssubset hd v.property u.property hv_ssub hSv hSu
    simp only [cladeHeight, hSv, hSu, ↓reduceDIte]; linarith

private lemma cladeTreeGraph_lca_eq (hd : IsThreePointUltrametric d) {i j : ι} (hij : i ≠ j) :
    (cladeTreeGraph d hd).lca i j = ⟨ultraBall d i (d i j), ultraBall_mem_cladeFamily d hij⟩ := by
  let T := cladeTreeGraph d hd
  let b : PhylogeneticTreeGraph.CladeVert (cladeFamily d) :=
    ⟨ultraBall d i (d i j), ultraBall_mem_cladeFamily d hij⟩
  have hchar : ∀ u : PhylogeneticTreeGraph.CladeVert (cladeFamily d),
      T.isTree.IsAncestor T.root u b ↔
        T.isTree.IsAncestor T.root u (T.leaf i) ∧ T.isTree.IsAncestor T.root u (T.leaf j) := by
    intro u
    dsimp only [T, cladeTreeGraph]
    rw [PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_isAncestor_iff,
      PhylogeneticTreeGraph.ofLaminarClades_leaf, PhylogeneticTreeGraph.ofLaminarClades_leaf]
    change ultraBall d i (d i j) ⊆ u.val ↔ ({i} : Finset ι) ⊆ u.val ∧ ({j} : Finset ι) ⊆ u.val
    rw [Finset.singleton_subset_iff, Finset.singleton_subset_iff]
    refine ⟨fun h ↦ ⟨h (self_mem_ultraBall d i _), h (mem_ultraBall_iff.mpr (Or.inr le_rfl))⟩,
      fun ⟨hi, hj⟩ ↦ ?_⟩
    obtain ⟨a₁, b₁, -, hu_eq⟩ := eq_ultraBall_of_mem_cladeFamily_of_one_lt_card u.property
      (Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩)
    rw [hu_eq] at hi hj ⊢; rw [← ultraBall_eq_of_mem hd hi] at hj ⊢
    exact ultraBall_mono ((mem_ultraBall_iff.mp hj).resolve_left (Ne.symm hij))
  exact T.isTree.isAncestor_antisymm
    ((hchar _).mpr ⟨T.lca_isAncestor_left i j, T.lca_isAncestor_right i j⟩)
    ((T.isAncestor_lca_iff_isAncestor).mpr ((hchar b).mp (T.isTree.isAncestor_refl _ b)))

end NontrivialConstruction

/-- **Equidistant Tree Representation of Three-Point Ultrametrics**: every three-point ultrametric
`d` on a finite type `ι : Type u` equals `T.treeDist` for a finite equidistant `ι`-tree `T`. -/
theorem exists_equidistantTree_of_isThreePointUltrametric [Finite ι] {d : ι → ι → ℝ}
    (hd : IsThreePointUltrametric d) :
    ∃ (V : Type u) (_ : Fintype V) (T : EquidistantTree ι V), T.treeDist = d := by
  classical
  have := Fintype.ofFinite ι; by_cases hsub : Subsingleton ι
  · refine ⟨ULift.{u} PUnit, inferInstance, subsingletonEquidistantTree, ?_⟩
    ext i j; rw [Subsingleton.elim i j, EquidistantTree.treeDist_self, hd.diag]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    refine ⟨PhylogeneticTreeGraph.CladeVert (cladeFamily d), inferInstance,
      cladeEquidistantTree hd, ?_⟩
    ext i j; rcases eq_or_ne i j with rfl | hij; · rw [EquidistantTree.treeDist_self, hd.diag]
    rw [(cladeEquidistantTree hd).treeDist_of_ne hij]; dsimp only [cladeEquidistantTree]
    rw [cladeTreeGraph_lca_eq hd hij]
    have hS : (ultraBall d i (d i j)).offDiag.Nonempty := ⟨(i, j), Finset.mem_offDiag.mpr
      ⟨self_mem_ultraBall d i _, mem_ultraBall_iff.mpr (Or.inr le_rfl), hij⟩⟩
    simp only [cladeHeight, hS, ↓reduceDIte, sup_offDiag_ultraBall_eq hd hij hS]; ring

/-- A function `d` on a finite taxon type `ι : Type u` is a three-point ultrametric iff
`d = T.treeDist` for some equidistant phylogenetic `ι`-tree `T` on a vertex type in `Type u`. -/
theorem isThreePointUltrametric_iff_exists_equidistantTree [Finite ι] (d : ι → ι → ℝ) :
    IsThreePointUltrametric d ↔ ∃ (V : Type u) (T : EquidistantTree ι V), T.treeDist = d :=
  ⟨fun hd ↦ let ⟨V, _, T, hT⟩ := exists_equidistantTree_of_isThreePointUltrametric hd; ⟨V, T, hT⟩,
   fun ⟨_, T, hT⟩ ↦ hT ▸ T.isThreePointUltrametric_treeDist⟩

/-- Every classical ultrametric dissimilarity `d` on a finite taxon type `ι : Type u` is realized
by a finite equidistant phylogenetic `ι`-tree with everywhere nonnegative vertex heights. -/
theorem exists_equidistantTree_nonneg_of_isUltrametricDissimilarity [Finite ι] {d : ι → ι → ℝ}
    (hd : IsUltrametricDissimilarity d) :
    ∃ (V : Type u) (_ : Fintype V) (T : EquidistantTree ι V),
      (∀ v : V, 0 ≤ T.height v) ∧ T.treeDist = d := by
  classical
  by_cases hsub : Subsingleton ι
  · refine ⟨ULift.{u} PUnit, inferInstance, subsingletonEquidistantTree, fun _ ↦ le_rfl, ?_⟩
    ext i j; rw [Subsingleton.elim i j, EquidistantTree.treeDist_self, hd.diag]
  · have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨V, hV, T, hT⟩ :=
      exists_equidistantTree_of_isThreePointUltrametric hd.isThreePointUltrametric
    refine ⟨V, hV, T, fun v ↦ ?_, hT⟩
    by_cases hv : v ∈ Set.range T.toGraph.leaf
    · obtain ⟨i, rfl⟩ := hv; rw [T.height_leaf]
    · obtain ⟨i, j, hij, rfl⟩ := T.toGraph.exists_ne_lca_eq_of_notMem_range_leaf hv
      have hdist : T.treeDist i j = d i j := congrFun (congrFun hT i) j
      rw [T.treeDist_of_ne hij] at hdist; linarith [hd.nonneg i j]

/-- A function `d` on a finite taxon type `ι : Type u` is a classical ultrametric dissimilarity iff
`d = T.treeDist` for some equidistant phylogenetic `ι`-tree `T` with nonnegative vertex heights. -/
theorem isUltrametricDissimilarity_iff_exists_equidistantTree [Finite ι] (d : ι → ι → ℝ) :
    IsUltrametricDissimilarity d ↔
      ∃ (V : Type u) (T : EquidistantTree ι V), (∀ v : V, 0 ≤ T.height v) ∧ T.treeDist = d :=
  ⟨fun hd ↦ let ⟨V, _, T, hnn, hT⟩ := exists_equidistantTree_nonneg_of_isUltrametricDissimilarity hd
    ⟨V, T, hnn, hT⟩,
   fun ⟨_, T, hnn, hT⟩ ↦ hT ▸ T.isUltrametricDissimilarity_treeDist_of_height_nonneg hnn⟩

/-- Concrete non-classical witness on `Fin 3`: a finite equidistant `Fin 3`-tree with `d 0 1 = -2`
and `d 0 2 = d 1 2 = -1` displaying `01|2` that is not a classical nonnegative ultrametric. -/
theorem exists_nonclassical_threePointUltrametric_equidistantTree_fin_three :
    ∃ (V : Type) (_ : Fintype V) (T : EquidistantTree (Fin 3) V),
      T.treeDist 0 1 = -2 ∧ T.treeDist 0 2 = -1 ∧ T.treeDist 1 2 = -1 ∧
      HasRootedTriple T.treeDist 0 1 2 ∧
      IsThreePointUltrametric T.treeDist ∧ ¬ IsUltrametricDissimilarity T.treeDist := by
  let d : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if i = j then 0 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -2 else -1
  have hd : IsThreePointUltrametric d := by
    rw [isThreePointUltrametric_iff, isDissimilarityMap_iff]
    refine ⟨⟨fun i ↦ by simp [d], fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [d]⟩,
      fun i j k hij hik hjk ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [d]⟩
  obtain ⟨V, hV, T, hT⟩ := exists_equidistantTree_of_isThreePointUltrametric hd
  refine ⟨V, hV, T, ?_⟩; rw [hT]
  refine ⟨by norm_num [d], by norm_num [d], by norm_num [d], ?_, hd, fun hcl ↦ ?_⟩
  · rw [hasRootedTriple_iff]; norm_num [d]
  · have := hcl.nonneg 0 1; norm_num [d] at this

/-! ### 4. Binary Trees, Internal Depths, and Coarse Types -/

namespace PhylogeneticTreeGraph

variable {V : Type v} {V₁ : Type v} {V₂ : Type w}

/-- A rooted phylogenetic tree graph is *binary* if every internal (non-leaf) vertex has exactly
two children. -/
@[expose] def IsBinary (T : PhylogeneticTreeGraph ι V) : Prop :=
  ∀ v : V, v ∉ Set.range T.leaf →
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ ∀ c : V, T.isTree.IsChild T.root v c ↔ c = c₁ ∨ c = c₂

theorem isBinary_def (T : PhylogeneticTreeGraph ι V) :
    T.IsBinary = (∀ v : V, v ∉ Set.range T.leaf →
      ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ ∀ c : V, T.isTree.IsChild T.root v c ↔ c = c₁ ∨ c = c₂) := rfl

theorem isBinary_iff (T : PhylogeneticTreeGraph ι V) :
    T.IsBinary ↔ ∀ v : V, v ∉ Set.range T.leaf →
      ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ ∀ c : V, T.isTree.IsChild T.root v c ↔ c = c₁ ∨ c = c₂ := Iff.rfl

private lemma iso_isChild_iff {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) {u v : V₁} :
    T₂.isTree.IsChild T₂.root (e.graphIso u) (e.graphIso v) ↔
      T₁.isTree.IsChild T₁.root u v := by
  rw [SimpleGraph.IsTree.isChild_def, SimpleGraph.IsTree.isChild_def,
    e.graphIso.map_rel_iff, iso_isAncestor_iff e]

private lemma iso_isChild_root_iff
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) {v : V₁} :
    T₂.isTree.IsChild T₂.root T₂.root (e.graphIso v) ↔
      T₁.isTree.IsChild T₁.root T₁.root v := by
  have h := iso_isChild_iff e (u := T₁.root) (v := v)
  rwa [e.map_root] at h

/-- Binary tree structure is invariant under phylogenetic tree graph isomorphism. -/
theorem Iso.isBinary_iff {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂}
    (e : T₁.Iso T₂) : T₁.IsBinary ↔ T₂.IsBinary := by
  constructor
  · intro hb w hw
    obtain ⟨v, rfl⟩ := e.graphIso.surjective w
    have hv : v ∉ Set.range T₁.leaf := fun ⟨i, hi⟩ ↦ hw ⟨i, by rw [← e.map_leaf i, hi]⟩
    obtain ⟨c₁, c₂, hne, hc⟩ := hb v hv
    refine ⟨e.graphIso c₁, e.graphIso c₂, e.graphIso.injective.ne hne, fun c' ↦ ?_⟩
    obtain ⟨c, rfl⟩ := e.graphIso.surjective c'
    rw [iso_isChild_iff e, hc c, e.graphIso.injective.eq_iff, e.graphIso.injective.eq_iff]
  · intro hb v hv
    have hw : e.graphIso v ∉ Set.range T₂.leaf := fun ⟨i, hi⟩ ↦ by
      rw [← e.map_leaf i] at hi
      exact hv ⟨i, e.graphIso.injective hi⟩
    obtain ⟨c₁', c₂', hne, hc⟩ := hb (e.graphIso v) hw
    obtain ⟨c₁, rfl⟩ := e.graphIso.surjective c₁'
    obtain ⟨c₂, rfl⟩ := e.graphIso.surjective c₂'
    refine ⟨c₁, c₂, fun h ↦ hne (congrArg e.graphIso h), fun c ↦ ?_⟩
    rw [← iso_isChild_iff e, hc (e.graphIso c),
      e.graphIso.injective.eq_iff, e.graphIso.injective.eq_iff]

/-- The finite set of all vertex clades of a rooted phylogenetic tree graph. -/
noncomputable def clades [Fintype ι] [DecidableEq ι] (T : PhylogeneticTreeGraph ι V) :
    Finset (Finset ι) := by
  classical have := T.finite_verts; have := Fintype.ofFinite V
  exact Finset.univ.image T.cladeOf

@[simp, grind =] theorem mem_clades_iff [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) {C : Finset ι} :
    C ∈ T.clades ↔ C ∈ Set.range T.cladeOf := by
  classical simp [clades]

/-- The *coarse type* of a rooted phylogenetic tree graph `T`: the clades of the children of
`T.root` (equivalently, the maximal proper subclades of `Finset.univ` in `T.clades`). -/
noncomputable def coarseType [Fintype ι] [DecidableEq ι] (T : PhylogeneticTreeGraph ι V) :
    Finset (Finset ι) := by
  have := T.finite_verts; have := Fintype.ofFinite V
  exact open scoped Classical in
    (Finset.univ.filter fun c : V ↦ T.isTree.IsChild T.root T.root c).image T.cladeOf

theorem mem_coarseType_iff [Fintype ι] [DecidableEq ι] (T : PhylogeneticTreeGraph ι V)
    {P : Finset ι} :
    P ∈ T.coarseType ↔ ∃ c : V, T.isTree.IsChild T.root T.root c ∧ T.cladeOf c = P := by
  classical simp [coarseType]

theorem mem_coarseType_iff_maxProper [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) {P : Finset ι} :
    P ∈ T.coarseType ↔
      P ∈ T.clades ∧ P ⊂ Finset.univ ∧ ∀ E ∈ T.clades, E ⊂ Finset.univ → P ⊆ E → E = P := by
  rw [mem_coarseType_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hne : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      have := T.finite_verts; have : Finite T.graph.edgeSet := Subtype.finite
      classical have : T.graph.LocallyFinite := fun _ ↦ Fintype.ofFinite _
      have hnt : Nontrivial V := ⟨⟨T.root, c, hc.ne⟩⟩
      obtain ⟨u, v, huv, hdu, hdv⟩ := T.isTree.exists_ne_and_degree_eq_one
      have hex : ∃ w : V, w ≠ T.root ∧ (T.graph.neighborSet w).ncard ≤ 1 := by
        by_cases hu : u = T.root
        · exact ⟨v, fun hv ↦ huv (hu.trans hv.symm), by rw [SimpleGraph.ncard_neighborSet, hdv]⟩
        · exact ⟨u, hu, by rw [SimpleGraph.ncard_neighborSet, hdu]⟩
      obtain ⟨w, hw, hcard⟩ := hex
      obtain ⟨i, _⟩ := T.leaves_cover_ncard_le_one w hw hcard
      exact IsEmpty.false i
    have hss : T.cladeOf c ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
      rw [← T.cladeOf_root] at heq
      exact hc.ne_root (T.cladeOf_injective heq)
    refine ⟨T.mem_clades_iff.mpr ⟨c, rfl⟩, hss, fun E hE hEuniv hsub ↦ ?_⟩
    obtain ⟨u, rfl⟩ := T.mem_clades_iff.mp hE
    have hanc : T.isTree.IsAncestor T.root u c := (T.cladeOf_subset_iff_isAncestor).mp hsub
    have hu_root : u ≠ T.root := fun hr ↦ hEuniv.ne (hr ▸ T.cladeOf_root)
    rcases (isChild_iff_covBy_isAncestor T.isTree).mp hc |>.2.2 u
      (T.isTree.isAncestor_root T.root u) hanc with rfl | rfl
    · exact absurd rfl hu_root
    · rfl
  · rintro ⟨hP, hPuniv, hmax⟩
    obtain ⟨u, rfl⟩ := T.mem_clades_iff.mp hP
    have hu_root : u ≠ T.root := fun hr ↦ hPuniv.ne (hr ▸ T.cladeOf_root)
    obtain ⟨c, hc, hcu⟩ := exists_child_of_isAncestor_ne T.isTree
      (T.isTree.isAncestor_root T.root u) hu_root.symm
    have : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      exact hPuniv.ne (Subsingleton.elim (T.cladeOf u) Finset.univ)
    have hc_ss : T.cladeOf c ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,
        fun heq ↦ hc.ne_root (T.cladeOf_injective (heq.trans T.cladeOf_root.symm))⟩
    have hsub : T.cladeOf u ⊆ T.cladeOf c := (T.cladeOf_subset_iff_isAncestor).mpr hcu
    exact ⟨c, hc, hmax (T.cladeOf c) (T.mem_clades_iff.mpr ⟨c, rfl⟩) hc_ss hsub⟩

theorem mem_coarseType_nonempty [Fintype ι] [DecidableEq ι] (T : PhylogeneticTreeGraph ι V)
    {P : Finset ι} (hP : P ∈ T.coarseType) : P.Nonempty := by
  obtain ⟨c, hc, rfl⟩ := (T.mem_coarseType_iff).mp hP
  have hss := ((T.mem_coarseType_iff_maxProper).mp hP).2.1
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hne : Nonempty ι := by
    by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
    exact hss.ne (Subsingleton.elim (T.cladeOf c) Finset.univ)
  exact Finset.not_nonempty_empty (hempty ▸ T.cladeOf_nonempty c)

theorem pairwiseDisjoint_coarseType [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) : (T.coarseType : Set (Finset ι)).PairwiseDisjoint id := by
  intro P hP Q hQ hPQ
  obtain ⟨c₁, hc₁, rfl⟩ := (T.mem_coarseType_iff).mp (Finset.mem_coe.mp hP)
  obtain ⟨c₂, hc₂, rfl⟩ := (T.mem_coarseType_iff).mp (Finset.mem_coe.mp hQ)
  have hne : c₁ ≠ c₂ := fun heq ↦ hPQ (congrArg T.cladeOf heq)
  dsimp only [Function.onFun, id]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [T.mem_cladeOf_iff_isAncestor] at hi₁ hi₂
  exact Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) hi₁ hi₂

theorem biUnion_coarseType [Fintype ι] [DecidableEq ι] (T : PhylogeneticTreeGraph ι V)
    (hcard : 2 ≤ Fintype.card ι) : T.coarseType.biUnion id = Finset.univ := by
  refine Finset.Subset.antisymm (fun _ _ ↦ Finset.mem_univ _) fun i _ ↦ ?_
  have hne := T.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i
  obtain ⟨c, hc, hci⟩ := exists_child_of_isAncestor_ne T.isTree
    (T.isTree.isAncestor_root T.root (T.leaf i)) hne.symm
  exact Finset.mem_biUnion.mpr ⟨T.cladeOf c, (T.mem_coarseType_iff).mpr ⟨c, hc, rfl⟩,
    (T.mem_cladeOf_iff_isAncestor).mpr hci⟩

/-- The coarse type of a phylogenetic tree graph with at least two taxa as a `Finpartition`. -/
noncomputable def coarseTypePartition [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) (hcard : 2 ≤ Fintype.card ι) :
    Finpartition (Finset.univ : Finset ι) where
  parts := T.coarseType
  supIndep := T.pairwiseDisjoint_coarseType.supIndep
  sup_parts := by
    ext x
    have hx := congrArg (x ∈ ·) (T.biUnion_coarseType hcard)
    simpa [Finset.mem_sup, Finset.mem_biUnion] using hx
  bot_notMem h := Finset.not_nonempty_empty (T.mem_coarseType_nonempty h)

@[simp] theorem parts_coarseTypePartition [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) (hcard : 2 ≤ Fintype.card ι) :
    (T.coarseTypePartition hcard).parts = T.coarseType := by rfl

theorem card_coarseType_of_isBinary [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) (hb : T.IsBinary) (hcard : 2 ≤ Fintype.card ι) :
    T.coarseType.card = 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hroot_leaf : T.root ∉ Set.range T.leaf := fun ⟨i, hi⟩ ↦
    T.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i hi
  obtain ⟨c₁, c₂, hne, hc⟩ := hb T.root hroot_leaf
  have hparts : T.coarseType = {T.cladeOf c₁, T.cladeOf c₂} := by
    ext P; rw [T.mem_coarseType_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, hcc, rfl⟩
      rcases (hc c).mp hcc with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨c₁, (hc c₁).mpr (Or.inl rfl), rfl⟩
      · exact ⟨c₂, (hc c₂).mpr (Or.inr rfl), rfl⟩
  rw [hparts, Finset.card_pair (T.cladeOf_injective.ne hne)]

theorem lca_eq_root_of_mem_coarseType_ne [Fintype ι] [DecidableEq ι]
    (T : PhylogeneticTreeGraph ι V) {P Q : Finset ι}
    (hP : P ∈ T.coarseType) (hQ : Q ∈ T.coarseType) (hPQ : P ≠ Q)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ Q) : T.lca a b = T.root := by
  obtain ⟨c₁, hc₁, rfl⟩ := (T.mem_coarseType_iff).mp hP
  obtain ⟨c₂, hc₂, rfl⟩ := (T.mem_coarseType_iff).mp hQ
  have hne : c₁ ≠ c₂ := fun heq ↦ hPQ (congrArg T.cladeOf heq)
  by_contra hlca
  obtain ⟨c, hc, hcl⟩ := exists_child_of_isAncestor_ne T.isTree
    (T.isTree.isAncestor_root T.root (T.lca a b)) (Ne.symm hlca)
  have hca := T.isTree.isAncestor_trans hcl (T.lca_isAncestor_left a b)
  have hcb := T.isTree.isAncestor_trans hcl (T.lca_isAncestor_right a b)
  have ha_c₁ : T.isTree.IsAncestor T.root c₁ (T.leaf a) := (T.mem_cladeOf_iff_isAncestor).mp ha
  have hb_c₂ : T.isTree.IsAncestor T.root c₂ (T.leaf b) := (T.mem_cladeOf_iff_isAncestor).mp hb
  have hc_c₁ : c = c₁ := by_contra fun h ↦
    Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hc hc₁ h) hca ha_c₁
  have hc_c₂ : c = c₂ := by_contra fun h ↦
    Set.disjoint_left.mp (T.isTree.disjoint_sector_of_isChild_ne hc hc₂ h) hcb hb_c₂
  exact hne (hc_c₁.symm.trans hc_c₂)

theorem Iso.coarseType_eq [Fintype ι] [DecidableEq ι]
    {T₁ : PhylogeneticTreeGraph ι V₁} {T₂ : PhylogeneticTreeGraph ι V₂} (e : T₁.Iso T₂) :
    T₂.coarseType = T₁.coarseType := by
  ext P; rw [T₂.mem_coarseType_iff, T₁.mem_coarseType_iff]
  constructor
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨c, rfl⟩ := e.graphIso.surjective c'
    rw [iso_isChild_root_iff e] at hc'
    exact ⟨c, hc', (e.cladeOf_graphIso c).symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨e.graphIso c, ?_, e.cladeOf_graphIso c⟩
    rw [iso_isChild_root_iff e]; exact hc

end PhylogeneticTreeGraph

namespace EquidistantTree

variable {V : Type v}

private lemma notMem_range_leaf_of_isAncestor_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v)
    (hv : v ∉ Set.range T.toGraph.leaf) : u ∉ Set.range T.toGraph.leaf := by
  rintro ⟨i, rfl⟩
  exact hv ⟨i, (T.toGraph.leaf_not_isAncestor_ne i h).symm⟩

private lemma height_le_of_isAncestor_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v)
    (hv : v ∉ Set.range T.toGraph.leaf) : T.height v ≤ T.height u := by
  rcases eq_or_ne u v with rfl | hne
  · exact le_rfl
  · exact (T.height_lt_of_isAncestor_ne_internal h hne hv).le

/-- All internal (non-leaf) vertices of an equidistant tree `T`. -/
noncomputable def innerVerts (T : EquidistantTree ι V) : Finset V := by
  have := T.toGraph.finite_verts; have := Fintype.ofFinite V
  exact open scoped Classical in Finset.univ.filter fun v ↦ v ∉ Set.range T.toGraph.leaf

@[simp, grind =] theorem mem_innerVerts_iff (T : EquidistantTree ι V) {v : V} :
    v ∈ T.innerVerts ↔ v ∉ Set.range T.toGraph.leaf := by
  classical simp [innerVerts]

/-- All non-root internal vertices of an equidistant tree `T`. -/
noncomputable def nonRootInnerVerts (T : EquidistantTree ι V) : Finset V := by
  have := T.toGraph.finite_verts; have := Fintype.ofFinite V
  exact open scoped Classical in
    Finset.univ.filter fun v ↦ v ≠ T.toGraph.root ∧ v ∉ Set.range T.toGraph.leaf

@[simp, grind =] theorem mem_nonRootInnerVerts_iff (T : EquidistantTree ι V) {v : V} :
    v ∈ T.nonRootInnerVerts ↔ v ≠ T.toGraph.root ∧ v ∉ Set.range T.toGraph.leaf := by
  classical simp [nonRootInnerVerts]

theorem nonRootInnerVerts_subset_innerVerts (T : EquidistantTree ι V) :
    T.nonRootInnerVerts ⊆ T.innerVerts := fun _ hv ↦
  (T.mem_innerVerts_iff).mpr (T.mem_nonRootInnerVerts_iff.mp hv).2

theorem three_le_card_of_nonRootInnerVerts_nonempty [Fintype ι] {T : EquidistantTree ι V}
    (h : T.nonRootInnerVerts.Nonempty) : 3 ≤ Fintype.card ι := by
  classical
  obtain ⟨v, hv⟩ := h; rw [mem_nonRootInnerVerts_iff] at hv
  have hnt_V : Nontrivial V := ⟨⟨v, T.toGraph.root, hv.1⟩⟩
  have hnt_ι : Nontrivial ι := by
    by_contra hnot
    have : Subsingleton ι := not_nontrivial_iff_subsingleton.mp hnot
    have := T.toGraph.subsingleton_of_subsingleton_taxa
    exact hv.1 (Subsingleton.elim v T.toGraph.root)
  have hcard2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
  obtain ⟨c₁, c₂, hc₁, hc₂, hc_ne⟩ := T.toGraph.exists_two_children_of_nonleaf hv.2
  obtain ⟨i₁, hi₁⟩ := T.toGraph.exists_leaf_isAncestor c₁
  obtain ⟨i₂, hi₂⟩ := T.toGraph.exists_leaf_isAncestor c₂
  have hi12 : i₁ ≠ i₂ := fun heq ↦ Set.disjoint_left.mp
    (T.toGraph.isTree.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne) hi₁ (heq ▸ hi₂)
  obtain ⟨c₀, hc₀, hc₀v⟩ := PhylogeneticTreeGraph.exists_child_of_isAncestor_ne T.toGraph.isTree
    (T.toGraph.isTree.isAncestor_root T.toGraph.root v) hv.1.symm
  have hroot_leaf : T.toGraph.root ∉ Set.range T.toGraph.leaf := fun ⟨i, hi⟩ ↦
    T.toGraph.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard2) i hi
  obtain ⟨d₁, d₂, hd₁, hd₂, hd_ne⟩ := T.toGraph.exists_two_children_of_nonleaf hroot_leaf
  obtain ⟨c', hc', hc'ne⟩ : ∃ c', T.toGraph.isTree.IsChild T.toGraph.root T.toGraph.root c' ∧
      c' ≠ c₀ :=
    if h1 : d₁ = c₀ then ⟨d₂, hd₂, fun heq ↦ hd_ne (h1.trans heq.symm)⟩
    else ⟨d₁, hd₁, h1⟩
  obtain ⟨i₃, hi₃⟩ := T.toGraph.exists_leaf_isAncestor c'
  have hi13 : i₁ ≠ i₃ := fun heq ↦ Set.disjoint_left.mp
    (T.toGraph.isTree.disjoint_sector_of_isChild_ne hc₀ hc' hc'ne.symm)
    (T.toGraph.isTree.isAncestor_trans hc₀v (T.toGraph.isTree.isAncestor_trans hc₁.isAncestor hi₁))
    (heq ▸ hi₃)
  have hi23 : i₂ ≠ i₃ := fun heq ↦ Set.disjoint_left.mp
    (T.toGraph.isTree.disjoint_sector_of_isChild_ne hc₀ hc' hc'ne.symm)
    (T.toGraph.isTree.isAncestor_trans hc₀v (T.toGraph.isTree.isAncestor_trans hc₂.isAncestor hi₂))
    (heq ▸ hi₃)
  have hsub : ({i₁, i₂, i₃} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hi12, hi13]), Finset.card_pair hi23] at hsub
  exact hsub

/-- Internal vertex depth from the root (`0` at leaves and at the root). -/
noncomputable def innerDepth (T : EquidistantTree ι V) (v : V) : ℝ := by
  classical exact if v ∈ Set.range T.toGraph.leaf then 0 else T.height T.toGraph.root - T.height v

theorem innerDepth_def (T : EquidistantTree ι V) (v : V)
    [Decidable (v ∈ Set.range T.toGraph.leaf)] :
    T.innerDepth v =
      if v ∈ Set.range T.toGraph.leaf then 0 else T.height T.toGraph.root - T.height v := by
  classical simp [innerDepth]

@[simp, grind =] theorem innerDepth_root (T : EquidistantTree ι V) :
    T.innerDepth T.toGraph.root = 0 := by
  classical by_cases h : T.toGraph.root ∈ Set.range T.toGraph.leaf <;> simp [innerDepth, h]

@[simp, grind =] theorem innerDepth_leaf (T : EquidistantTree ι V) (i : ι) :
    T.innerDepth (T.toGraph.leaf i) = 0 := by
  classical simp [innerDepth]

theorem innerDepth_of_notMem_range_leaf (T : EquidistantTree ι V) {v : V}
    (hv : v ∉ Set.range T.toGraph.leaf) :
    T.innerDepth v = T.height T.toGraph.root - T.height v := by
  classical simp [innerDepth, hv]

theorem innerDepth_nonneg (T : EquidistantTree ι V) (v : V) : 0 ≤ T.innerDepth v := by
  classical by_cases hv : v ∈ Set.range T.toGraph.leaf
  · simp [innerDepth, hv]
  · rw [T.innerDepth_of_notMem_range_leaf hv, sub_nonneg]
    exact T.height_le_of_isAncestor_internal (T.toGraph.isTree.isAncestor_root _ _) hv

theorem innerDepth_pos_of_mem_nonRootInnerVerts (T : EquidistantTree ι V) {v : V}
    (hv : v ∈ T.nonRootInnerVerts) : 0 < T.innerDepth v := by
  rw [mem_nonRootInnerVerts_iff] at hv
  rw [T.innerDepth_of_notMem_range_leaf hv.2, sub_pos]
  exact T.height_lt_of_isAncestor_ne_internal (T.toGraph.isTree.isAncestor_root _ _) hv.1.symm hv.2

theorem innerDepth_lt_of_isAncestor_ne_internal (T : EquidistantTree ι V) {u v : V}
    (h : T.toGraph.isTree.IsAncestor T.toGraph.root u v) (hne : u ≠ v)
    (hv : v ∉ Set.range T.toGraph.leaf) : T.innerDepth u < T.innerDepth v := by
  have hu := T.notMem_range_leaf_of_isAncestor_internal h hv
  rw [T.innerDepth_of_notMem_range_leaf hu, T.innerDepth_of_notMem_range_leaf hv]
  linarith [T.height_lt_of_isAncestor_ne_internal h hne hv]

/-- Minimum depth $\nu(T)$ among non-root internal vertices (`0` when there are none). -/
noncomputable def minInnerDepth (T : EquidistantTree ι V) : ℝ := by
  classical exact if h : T.nonRootInnerVerts.Nonempty then T.nonRootInnerVerts.inf' h T.innerDepth
    else 0

theorem minInnerDepth_def (T : EquidistantTree ι V) [Decidable T.nonRootInnerVerts.Nonempty] :
    T.minInnerDepth = if h : T.nonRootInnerVerts.Nonempty then
      T.nonRootInnerVerts.inf' h T.innerDepth else 0 := by
  classical dsimp only [minInnerDepth]; split_ifs with h <;> simp

theorem minInnerDepth_pos (T : EquidistantTree ι V) (h : T.nonRootInnerVerts.Nonempty) :
    0 < T.minInnerDepth := by
  classical simp only [minInnerDepth, h, ↓reduceDIte, Finset.lt_inf'_iff]
  intro v hv; exact T.innerDepth_pos_of_mem_nonRootInnerVerts hv

theorem minInnerDepth_le (T : EquidistantTree ι V) {v : V} (hv : v ∈ T.nonRootInnerVerts) :
    T.minInnerDepth ≤ T.innerDepth v := by
  classical have hne : T.nonRootInnerVerts.Nonempty := ⟨v, hv⟩
  simp only [minInnerDepth, hne, ↓reduceDIte]; exact Finset.inf'_le T.innerDepth hv

/-- Maximum depth $\eta(T)$ among all internal vertices (`0` when there are none). -/
noncomputable def maxInnerDepth (T : EquidistantTree ι V) : ℝ := by
  classical exact if h : T.innerVerts.Nonempty then T.innerVerts.sup' h T.innerDepth else 0

theorem maxInnerDepth_def (T : EquidistantTree ι V) [Decidable T.innerVerts.Nonempty] :
    T.maxInnerDepth = if h : T.innerVerts.Nonempty then
      T.innerVerts.sup' h T.innerDepth else 0 := by
  classical dsimp only [maxInnerDepth]; split_ifs with h <;> simp

theorem maxInnerDepth_nonneg (T : EquidistantTree ι V) : 0 ≤ T.maxInnerDepth := by
  classical by_cases h : T.innerVerts.Nonempty
  · simp only [maxInnerDepth, h, ↓reduceDIte]
    obtain ⟨v, hv⟩ := h; exact (T.innerDepth_nonneg v).trans (Finset.le_sup' T.innerDepth hv)
  · simp [maxInnerDepth, h]

theorem le_maxInnerDepth (T : EquidistantTree ι V) {v : V} (hv : v ∈ T.innerVerts) :
    T.innerDepth v ≤ T.maxInnerDepth := by
  classical have hne : T.innerVerts.Nonempty := ⟨v, hv⟩
  simp only [maxInnerDepth, hne, ↓reduceDIte]; exact Finset.le_sup' T.innerDepth hv

theorem minInnerDepth_le_maxInnerDepth (T : EquidistantTree ι V)
    (h : T.nonRootInnerVerts.Nonempty) : T.minInnerDepth ≤ T.maxInnerDepth :=
  let ⟨_, hv⟩ := h; (T.minInnerDepth_le hv).trans
    (T.le_maxInnerDepth (T.nonRootInnerVerts_subset_innerVerts hv))

theorem maxInnerDepth_pos (T : EquidistantTree ι V) (h : T.nonRootInnerVerts.Nonempty) :
    0 < T.maxInnerDepth := (T.minInnerDepth_pos h).trans_le (T.minInnerDepth_le_maxInnerDepth h)

@[simp] theorem shiftInternalHeight_innerVerts (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).innerVerts = T.innerVerts := by
  ext v; simp

@[simp] theorem shiftInternalHeight_nonRootInnerVerts (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).nonRootInnerVerts = T.nonRootInnerVerts := by
  ext v; simp

@[simp, grind =] theorem shiftInternalHeight_innerDepth (T : EquidistantTree ι V) (c : ℝ)
    (v : V) : (T.shiftInternalHeight c).innerDepth v = T.innerDepth v := by
  classical by_cases hv : v ∈ Set.range T.toGraph.leaf
  · simp [innerDepth, hv]
  · have hv' : v ∉ Set.range (T.shiftInternalHeight c).toGraph.leaf := by
      rwa [shiftInternalHeight_toGraph]
    have hroot : T.toGraph.root ∉ Set.range T.toGraph.leaf :=
      T.notMem_range_leaf_of_isAncestor_internal (T.toGraph.isTree.isAncestor_root _ _) hv
    rw [(T.shiftInternalHeight c).innerDepth_of_notMem_range_leaf hv',
      T.innerDepth_of_notMem_range_leaf hv, shiftInternalHeight_toGraph,
      T.shiftInternalHeight_height_of_notMem c hroot, T.shiftInternalHeight_height_of_notMem c hv]
    ring

@[simp, grind =] theorem shiftInternalHeight_minInnerDepth (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).minInnerDepth = T.minInnerDepth := by
  classical simp [minInnerDepth, shiftInternalHeight_nonRootInnerVerts,
    shiftInternalHeight_innerDepth]

@[simp, grind =] theorem shiftInternalHeight_maxInnerDepth (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).maxInnerDepth = T.maxInnerDepth := by
  classical simp [maxInnerDepth, shiftInternalHeight_innerVerts, shiftInternalHeight_innerDepth]

/-- The *coarse type* of an equidistant tree `T`: `T.toGraph.coarseType`. -/
noncomputable def coarseType [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V) :
    Finset (Finset ι) := T.toGraph.coarseType

theorem coarseType_def [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V) :
    T.coarseType = T.toGraph.coarseType := by rfl

/-- The coarse type of an equidistant tree with at least two taxa as a `Finpartition`. -/
noncomputable def coarseTypePartition [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (hcard : 2 ≤ Fintype.card ι) : Finpartition (Finset.univ : Finset ι) :=
  T.toGraph.coarseTypePartition hcard

@[simp] theorem parts_coarseTypePartition [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (hcard : 2 ≤ Fintype.card ι) : (T.coarseTypePartition hcard).parts = T.coarseType := by rfl

@[simp, grind =] theorem shiftInternalHeight_coarseType [Fintype ι] [DecidableEq ι]
    (T : EquidistantTree ι V) (c : ℝ) :
    (T.shiftInternalHeight c).coarseType = T.coarseType := by
  rw [coarseType_def, coarseType_def, shiftInternalHeight_toGraph]

/-- Coarsest-partition property of `coarseType`. -/
theorem le_coarseTypePartition [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (h : T.nonRootInnerVerts.Nonempty) (Q : Finpartition (Finset.univ : Finset ι))
    (hQ : ∀ P ∈ Q.parts, P.card = 1 ∨
      ∃ v : V, P ⊆ T.toGraph.cladeOf v ∧ T.minInnerDepth ≤ T.innerDepth v) :
    Q ≤ T.coarseTypePartition
      (by have := three_le_card_of_nonRootInnerVerts_nonempty h; omega) := by
  have hcard : 2 ≤ Fintype.card ι := by
    have := three_le_card_of_nonRootInnerVerts_nonempty h; omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro P hP; rcases hQ P hP with h1 | ⟨v, hPv, hdepth⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨M, hM, hxM⟩ := (T.coarseTypePartition hcard).exists_mem (Finset.mem_univ x)
    exact ⟨M, hM, Finset.singleton_subset_iff.mpr hxM⟩
  · have hv_root : v ≠ T.toGraph.root := fun hr ↦ by
      rw [hr, T.innerDepth_root] at hdepth
      exact (T.minInnerDepth_pos h).not_ge hdepth
    obtain ⟨c, hc, hcv⟩ := PhylogeneticTreeGraph.exists_child_of_isAncestor_ne T.toGraph.isTree
      (T.toGraph.isTree.isAncestor_root _ v) hv_root.symm
    exact ⟨T.toGraph.cladeOf c, (T.toGraph.mem_coarseType_iff).mpr ⟨c, hc, rfl⟩,
      hPv.trans ((T.toGraph.cladeOf_subset_iff_isAncestor).mpr hcv)⟩

theorem treeDist_lt_of_mem_coarseType [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (ht : 0 < T.height T.toGraph.root) {P : Finset ι} (hP : P ∈ T.coarseType)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ P) : T.treeDist a b < 2 * T.height T.toGraph.root := by
  by_cases hab : a = b; · subst hab; rw [treeDist_self]; linarith
  obtain ⟨c, hc, rfl⟩ := (T.toGraph.mem_coarseType_iff).mp hP
  have ha_c := (T.toGraph.mem_cladeOf_iff_isAncestor).mp ha
  have hb_c := (T.toGraph.mem_cladeOf_iff_isAncestor).mp hb
  have hc_lca : T.toGraph.isTree.IsAncestor T.toGraph.root c (T.toGraph.lca a b) :=
    (T.toGraph.isAncestor_lca_iff_isAncestor).mpr ⟨ha_c, hb_c⟩
  have hlca_root : T.toGraph.root ≠ T.toGraph.lca a b := fun hr ↦ by
    rw [← hr] at hc_lca
    exact hc.ne_root (T.toGraph.isTree.isAncestor_antisymm hc_lca
      (T.toGraph.isTree.isAncestor_root _ _))
  have hlt := T.height_lt_of_isAncestor_ne_internal (T.toGraph.isTree.isAncestor_root _ _)
    hlca_root (T.toGraph.lca_notMem_range_leaf_of_ne hab)
  rw [T.treeDist_of_ne hab]; linarith

theorem treeDist_eq_of_mem_coarseType_ne [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    {P Q : Finset ι} (hP : P ∈ T.coarseType) (hQ : Q ∈ T.coarseType) (hPQ : P ≠ Q)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ Q) : T.treeDist a b = 2 * T.height T.toGraph.root := by
  have hab : a ≠ b := fun heq ↦
    Finset.disjoint_left.mp (T.toGraph.pairwiseDisjoint_coarseType hP hQ hPQ) ha (heq ▸ hb)
  rw [T.treeDist_of_ne hab, T.toGraph.lca_eq_root_of_mem_coarseType_ne hP hQ hPQ ha hb]

/-- Normalized height-$\eta(T)$ within-part strict bound. -/
theorem treeDist_shifted_lt_of_mem_coarseType [Fintype ι] [DecidableEq ι]
    (T : EquidistantTree ι V) (h : T.nonRootInnerVerts.Nonempty)
    {P : Finset ι} (hP : P ∈ T.coarseType) {a b : ι} (ha : a ∈ P) (hb : b ∈ P) :
    (T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)).treeDist a b <
      2 * T.maxInnerDepth := by
  have hcard : 2 ≤ Fintype.card ι := by
    have := three_le_card_of_nonRootInnerVerts_nonempty h; omega
  have hroot_int : T.toGraph.root ∉ Set.range T.toGraph.leaf := fun ⟨i, hi⟩ ↦
    T.toGraph.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i hi
  let T' := T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)
  have hht : T'.height T'.toGraph.root = T.maxInnerDepth := by
    rw [shiftInternalHeight_toGraph,
      T.shiftInternalHeight_height_of_notMem _ hroot_int]; ring
  have hpos : 0 < T'.height T'.toGraph.root := by rw [hht]; exact T.maxInnerDepth_pos h
  have hlt := T'.treeDist_lt_of_mem_coarseType hpos
    (by rw [shiftInternalHeight_coarseType]; exact hP) ha hb
  rwa [hht] at hlt

/-- Normalized height-$\eta(T)$ cross-part equality. -/
theorem treeDist_shifted_eq_of_mem_coarseType_ne [Fintype ι] [DecidableEq ι]
    (T : EquidistantTree ι V) (hcard : 2 ≤ Fintype.card ι) {P Q : Finset ι}
    (hP : P ∈ T.coarseType) (hQ : Q ∈ T.coarseType) (hPQ : P ≠ Q)
    {a b : ι} (ha : a ∈ P) (hb : b ∈ Q) :
    (T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)).treeDist a b =
      2 * T.maxInnerDepth := by
  have hroot_int : T.toGraph.root ∉ Set.range T.toGraph.leaf := fun ⟨i, hi⟩ ↦
    T.toGraph.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i hi
  let T' := T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)
  have hht : T'.height T'.toGraph.root = T.maxInnerDepth := by
    rw [shiftInternalHeight_toGraph,
      T.shiftInternalHeight_height_of_notMem _ hroot_int]; ring
  have heq := T'.treeDist_eq_of_mem_coarseType_ne
    (by rw [shiftInternalHeight_coarseType]; exact hP)
    (by rw [shiftInternalHeight_coarseType]; exact hQ) hPQ ha hb
  rwa [hht] at heq

private lemma treeDist_le_two_mul_height_root (T : EquidistantTree ι V) {a b : ι} (hab : a ≠ b) :
    T.treeDist a b ≤ 2 * T.height T.toGraph.root := by
  rw [T.treeDist_of_ne hab]
  have hle := T.height_le_of_isAncestor_internal (T.toGraph.isTree.isAncestor_root _ _)
    (T.toGraph.lca_notMem_range_leaf_of_ne hab)
  linarith

private lemma two_le_card_coarseType [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (hcard : 2 ≤ Fintype.card ι) : 2 ≤ T.coarseType.card := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hroot_leaf : T.toGraph.root ∉ Set.range T.toGraph.leaf := fun ⟨i, hi⟩ ↦
    T.toGraph.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i hi
  obtain ⟨c₁, c₂, hc₁, hc₂, hne⟩ := T.toGraph.exists_two_children_of_nonleaf hroot_leaf
  exact Finset.one_lt_card.mpr ⟨T.toGraph.cladeOf c₁, (T.toGraph.mem_coarseType_iff).mpr
    ⟨c₁, hc₁, rfl⟩, T.toGraph.cladeOf c₂, (T.toGraph.mem_coarseType_iff).mpr ⟨c₂, hc₂, rfl⟩,
    T.toGraph.cladeOf_injective.ne hne⟩

private lemma eq_of_mem_coarseType_mem [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    {P Q : Finset ι} (hP : P ∈ T.coarseType) (hQ : Q ∈ T.coarseType) {a : ι}
    (haP : a ∈ P) (haQ : a ∈ Q) : P = Q := by
  by_contra hne
  exact Finset.disjoint_left.mp (T.toGraph.pairwiseDisjoint_coarseType hP hQ hne) haP haQ

private lemma coarse_block_subset_of_cross [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (π : Finpartition (Finset.univ : Finset ι))
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      T.treeDist a b = 2 * T.height T.toGraph.root)
    {M P : Finset ι} (hM : M ∈ T.coarseType) (hP : P ∈ π.parts)
    {a : ι} (haP : a ∈ P) (haM : a ∈ M) : M ⊆ P := by
  intro b hbM; by_contra hbP; obtain ⟨Q, hQ, hbQ⟩ := π.exists_mem (Finset.mem_univ b)
  have hPQ : P ≠ Q := fun heq ↦ hbP (heq ▸ hbQ)
  have hab : a ≠ b := fun heq ↦ hbP (heq ▸ haP)
  obtain ⟨c, hc, rfl⟩ := (T.toGraph.mem_coarseType_iff).mp hM
  have ha_c := (T.toGraph.mem_cladeOf_iff_isAncestor).mp haM
  have hb_c := (T.toGraph.mem_cladeOf_iff_isAncestor).mp hbM
  have hc_lca : T.toGraph.isTree.IsAncestor T.toGraph.root c (T.toGraph.lca a b) :=
    (T.toGraph.isAncestor_lca_iff_isAncestor).mpr ⟨ha_c, hb_c⟩
  have hlca_root : T.toGraph.root ≠ T.toGraph.lca a b := fun hr ↦ by
    rw [← hr] at hc_lca
    exact hc.ne_root (T.toGraph.isTree.isAncestor_antisymm hc_lca
      (T.toGraph.isTree.isAncestor_root _ _))
  have hlt := T.height_lt_of_isAncestor_ne_internal (T.toGraph.isTree.isAncestor_root _ _)
    hlca_root (T.toGraph.lca_notMem_range_leaf_of_ne hab)
  have hcross_eq := hcross P hP Q hQ hPQ a haP b hbQ; rw [T.treeDist_of_ne hab] at hcross_eq
  linarith

/-- Converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_treeDist_split [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (hcard : 2 ≤ Fintype.card ι) (π : Finpartition (Finset.univ : Finset ι))
    (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, T.treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, T.treeDist a b = 2 * h) :
    π.parts = T.coarseType ∧ h = T.height T.toGraph.root := by
  have hle_height : h ≤ T.height T.toGraph.root := by
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.mp hπ
    obtain ⟨a, ha⟩ := π.nonempty_of_mem_parts hP; obtain ⟨b, hb⟩ := π.nonempty_of_mem_parts hQ
    have hab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp (π.disjoint hP hQ hPQ) ha (heq ▸ hb)
    linarith [hcross P hP Q hQ hPQ a ha b hb, T.treeDist_le_two_mul_height_root hab]
  have hle_part : π ≤ T.coarseTypePartition hcard := by
    intro P hP; by_contra hnot; obtain ⟨a, haP⟩ := π.nonempty_of_mem_parts hP
    obtain ⟨M, hM, haM⟩ := (T.coarseTypePartition hcard).exists_mem (Finset.mem_univ a)
    obtain ⟨b, hbP, hbM⟩ := Finset.not_subset.mp fun hsub ↦ hnot ⟨M, hM, hsub⟩
    obtain ⟨N, hN, hbN⟩ := (T.coarseTypePartition hcard).exists_mem (Finset.mem_univ b)
    have hMN : M ≠ N := fun heq ↦ hbM (heq ▸ hbN)
    rw [parts_coarseTypePartition] at hM hN
    linarith [T.treeDist_eq_of_mem_coarseType_ne hM hN hMN haM hbN, hwithin P hP a haP b hbP]
  have hh : h = T.height T.toGraph.root := by
    obtain ⟨M, hM, N, hN, hMN⟩ := Finset.one_lt_card.mp (T.two_le_card_coarseType hcard)
    obtain ⟨a, haM⟩ := T.toGraph.mem_coarseType_nonempty hM
    obtain ⟨b, hbN⟩ := T.toGraph.mem_coarseType_nonempty hN
    obtain ⟨P, hP, haP⟩ := π.exists_mem (Finset.mem_univ a)
    obtain ⟨Q, hQ, hbQ⟩ := π.exists_mem (Finset.mem_univ b)
    have hPQ : P ≠ Q := by
      rintro rfl; obtain ⟨R, hR, hPR⟩ := hle_part hP; rw [parts_coarseTypePartition] at hR
      exact hMN ((T.eq_of_mem_coarseType_mem hM hR haM (hPR haP)).trans
        (T.eq_of_mem_coarseType_mem hN hR hbN (hPR hbQ)).symm)
    linarith [hcross P hP Q hQ hPQ a haP b hbQ,
      T.treeDist_eq_of_mem_coarseType_ne hM hN hMN haM hbN]
  have hcross' : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      T.treeDist a b = 2 * T.height T.toGraph.root := fun P hP Q hQ hPQ a ha b hb ↦
    (hcross P hP Q hQ hPQ a ha b hb).trans (by rw [hh])
  refine ⟨Finset.Subset.antisymm ?_ ?_, hh⟩
  · intro P hP; obtain ⟨M, hM, hPM⟩ := hle_part hP; rw [parts_coarseTypePartition] at hM
    obtain ⟨a, haP⟩ := π.nonempty_of_mem_parts hP
    exact (Finset.Subset.antisymm hPM
      (T.coarse_block_subset_of_cross π hcross' hM hP haP (hPM haP))) ▸ hM
  · intro M hM; obtain ⟨a, haM⟩ := T.toGraph.mem_coarseType_nonempty hM
    obtain ⟨P, hP, haP⟩ := π.exists_mem (Finset.mem_univ a)
    obtain ⟨M', hM', hPM'⟩ := hle_part hP; rw [parts_coarseTypePartition] at hM'
    obtain rfl : M = M' := T.eq_of_mem_coarseType_mem hM hM' haM (hPM' haP)
    exact (Finset.Subset.antisymm hPM'
      (T.coarse_block_subset_of_cross π hcross' hM hP haP haM)) ▸ hP

/-- Normalized height-$\eta(T)$ converse of the coarse-type split characterization. -/
theorem eq_coarseType_of_shifted_treeDist_split [Fintype ι] [DecidableEq ι]
    (T : EquidistantTree ι V) (hcard : 2 ≤ Fintype.card ι)
    (π : Finpartition (Finset.univ : Finset ι)) (hπ : 2 ≤ π.parts.card) (h : ℝ)
    (hwithin : ∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P,
      (T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)).treeDist a b < 2 * h)
    (hcross : ∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q,
      (T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)).treeDist a b = 2 * h) :
    π.parts = T.coarseType ∧ h = T.maxInnerDepth := by
  have hroot_int : T.toGraph.root ∉ Set.range T.toGraph.leaf := fun ⟨i, hi⟩ ↦
    T.toGraph.leaf_ne_root (by simpa [Nat.card_eq_fintype_card] using hcard) i hi
  let T' := T.shiftInternalHeight (T.maxInnerDepth - T.height T.toGraph.root)
  have res := T'.eq_coarseType_of_treeDist_split hcard π hπ h hwithin hcross
  rw [shiftInternalHeight_coarseType, shiftInternalHeight_toGraph,
    T.shiftInternalHeight_height_of_notMem _ hroot_int] at res
  exact ⟨res.1, by linarith [res.2]⟩

/-- Full characterization of `π.parts = T.coarseType` via the height-split condition. -/
theorem parts_eq_coarseType_iff [Fintype ι] [DecidableEq ι] (T : EquidistantTree ι V)
    (hcard : 2 ≤ Fintype.card ι) (ht : 0 < T.height T.toGraph.root)
    (π : Finpartition (Finset.univ : Finset ι)) (hπ : 2 ≤ π.parts.card) :
    π.parts = T.coarseType ↔ ∃ h : ℝ,
        (∀ P ∈ π.parts, ∀ a ∈ P, ∀ b ∈ P, T.treeDist a b < 2 * h) ∧
        (∀ P ∈ π.parts, ∀ Q ∈ π.parts, P ≠ Q → ∀ a ∈ P, ∀ b ∈ Q, T.treeDist a b = 2 * h) := by
  refine ⟨fun heq ↦ ⟨T.height T.toGraph.root, fun P hP a ha b hb ↦ ?_,
      fun P hP Q hQ hPQ a ha b hb ↦ ?_⟩,
    fun ⟨h, hwithin, hcross⟩ ↦ (T.eq_coarseType_of_treeDist_split hcard π hπ h hwithin hcross).1⟩
  · rw [heq] at hP; exact T.treeDist_lt_of_mem_coarseType ht hP ha hb
  · rw [heq] at hP hQ; exact T.treeDist_eq_of_mem_coarseType_ne hP hQ hPQ ha hb

end EquidistantTree

end PhylogeneticTree
