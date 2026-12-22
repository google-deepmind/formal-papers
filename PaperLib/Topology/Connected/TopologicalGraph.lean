module

public import PaperLib.Topology.Connected.TopologicalArc

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Topology.Connected.Basic

/-!
# Topological Graphs, Local Connectedness, Subcontinua Finiteness, and Topological Trees

This module develops topological graphs (compact connected Hausdorff spaces admitting a finite arc
decomposition meeting pairwise only at arc endpoints) and topological trees (uniquely arcwise
connected topological graphs): free open edges, finiteness of `endPoints` and `branchPoints`, star
neighborhoods, local and arcwise connectedness, second-countability and metrizability, finiteness of
pairwise-disjoint subcontinua, and `IsTopologicalArc.isTopologicalTree`.

## Main declarations

- `IsGraphDecomposition`, `graphVertexSet`, `IsTopologicalGraph`, `branchPoints`.
- `IsGraphDecomposition.isOpen_arcOpenInterior`,
  `IsGraphDecomposition.compl_graphVertexSet_eq_iUnion`, `IsTopologicalGraph.endPoints_finite`,
  `IsTopologicalGraph.branchPoints_finite`.
- `IsGraphDecomposition.exists_isOpen_isConnected_star`, `IsTopologicalGraph.locallyConnectedSpace`,
  `IsTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected`,
  `IsTopologicalGraph.exists_isArcBetween`, `IsTopologicalGraph.secondCountableTopology`,
  `IsTopologicalGraph.metrizableSpace`.
- `finite_inter_nonempty_of_pairwise_disjoint`,
  `IsTopologicalGraph.finite_diam_ge_of_pairwise_disjoint`.
- `IsTopologicalTree`, `IsTopologicalTree.of_homeomorph`, `Homeomorph.isTopologicalTree_iff`,
  `IsTopologicalArc.isTopologicalTree`, `isTopologicalTree_unitInterval`, `isTopologicalTree_Icc`.

## References

* Jonathan Meddaugh, Elyssa Stephens, *Shadowing and inverse shadowing in spaces retractable
  onto graphs*, arXiv:2608.28845 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TopologicalSpace

section GraphDecompositionsAndBasicProperties

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite family `e : Fin n → Set X` is a *graph decomposition* of `X` if the sets `e i` cover
`X`, each `e i` is an arc subset, and distinct edges meet only within their respective subset
endpoints. -/
def IsGraphDecomposition {n : ℕ} (e : Fin n → Set X) : Prop :=
  (⋃ i, e i) = univ ∧ (∀ i, IsArcSubset (e i)) ∧
    ∀ i j, i ≠ j → e i ∩ e j ⊆ subEndPoints (e i) ∩ subEndPoints (e j)

lemma isGraphDecomposition_def {n : ℕ} (e : Fin n → Set X) :
    IsGraphDecomposition e =
      ((⋃ i, e i) = univ ∧ (∀ i, IsArcSubset (e i)) ∧
        ∀ i j, i ≠ j → e i ∩ e j ⊆ subEndPoints (e i) ∩ subEndPoints (e j)) := rfl

@[simp, grind =]
lemma isGraphDecomposition_iff {n : ℕ} {e : Fin n → Set X} :
    IsGraphDecomposition e ↔
      (⋃ i, e i) = univ ∧ (∀ i, IsArcSubset (e i)) ∧
        ∀ i j, i ≠ j → e i ∩ e j ⊆ subEndPoints (e i) ∩ subEndPoints (e j) := Iff.rfl

/-- The finite vertex set `⋃ i, subEndPoints (e i)` associated with a finite edge family `e`. -/
def graphVertexSet {n : ℕ} (e : Fin n → Set X) : Set X := ⋃ i, subEndPoints (e i)

lemma graphVertexSet_def {n : ℕ} (e : Fin n → Set X) :
    graphVertexSet e = ⋃ i, subEndPoints (e i) := rfl

@[simp, grind =]
lemma mem_graphVertexSet_iff {n : ℕ} {e : Fin n → Set X} {x : X} :
    x ∈ graphVertexSet e ↔ ∃ i, x ∈ subEndPoints (e i) := mem_iUnion

variable (X) in
/-- A topological space `X` is a *topological graph* if `X` is compact, connected, and Hausdorff,
and admits a finite graph decomposition. -/
def IsTopologicalGraph : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧
    ∃ (n : ℕ) (e : Fin n → Set X), IsGraphDecomposition e

variable (X) in
lemma isTopologicalGraph_def :
    IsTopologicalGraph X =
      (CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧
        ∃ (n : ℕ) (e : Fin n → Set X), IsGraphDecomposition e) := rfl

@[simp, grind =]
lemma isTopologicalGraph_iff :
    IsTopologicalGraph X ↔
      CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧
        ∃ (n : ℕ) (e : Fin n → Set X), IsGraphDecomposition e := Iff.rfl

/-- Every topological graph is compact. -/
lemma IsTopologicalGraph.compactSpace (hX : IsTopologicalGraph X) : CompactSpace X := hX.1

/-- Every topological graph is connected. -/
lemma IsTopologicalGraph.connectedSpace (hX : IsTopologicalGraph X) : ConnectedSpace X := hX.2.1

/-- Every topological graph is Hausdorff (`T2Space`). -/
lemma IsTopologicalGraph.t2Space (hX : IsTopologicalGraph X) : T2Space X := hX.2.2.1

/-- Any graph decomposition of a nonempty space has at least one edge. -/
lemma IsGraphDecomposition.pos [Nonempty X] {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) : 0 < n := by
  refine Nat.pos_of_ne_zero fun hn ↦ ?_
  subst hn; obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ ⋃ i : Fin 0, e i := he.1.symm ▸ mem_univ x; simp at hx

/-- Every topological graph is nontrivial. -/
theorem IsTopologicalGraph.nontrivial (hX : IsTopologicalGraph X) : Nontrivial X := by
  have : ConnectedSpace X := hX.connectedSpace
  obtain ⟨n, e, he⟩ := hX.2.2.2
  obtain ⟨x, _, y, _, hxy⟩ := (he.2.1 ⟨0, he.pos⟩).nontrivial
  exact ⟨x, y, hxy⟩

/-- A topological embedding `f : X → Y` commutes with `subEndPoints` on any arc subset `A ⊆ X`. -/
lemma IsArcSubset.subEndPoints_image_of_isEmbedding {A : Set X} (hA : IsArcSubset A) {f : X → Y}
    (hf : Topology.IsEmbedding f) : subEndPoints (f '' A) = f '' subEndPoints A := by
  obtain ⟨x, y, _, harc, hend⟩ := hA.exists_isArcBetween
  rw [(harc.image_of_isEmbedding hf).subEndPoints_eq, hend, image_pair]

/-- Pushing forward a graph decomposition along a homeomorphism `f : X ≃ₜ Y` yields a graph
decomposition of `Y`. -/
lemma IsGraphDecomposition.image {n : ℕ} {e : Fin n → Set X} (he : IsGraphDecomposition e)
    (f : X ≃ₜ Y) : IsGraphDecomposition (fun i ↦ f '' e i) := by
  refine ⟨?_, fun i ↦ (he.2.1 i).image_of_isEmbedding f.isEmbedding, fun i j hij ↦ ?_⟩
  · rw [← image_iUnion, he.1, image_univ, f.surjective.range_eq]
  · rw [← image_inter f.injective, (he.2.1 i).subEndPoints_image_of_isEmbedding f.isEmbedding,
      (he.2.1 j).subEndPoints_image_of_isEmbedding f.isEmbedding, ← image_inter f.injective]
    exact image_mono (he.2.2 i j hij)

/-- Transport of `IsTopologicalGraph` along a homeomorphism. -/
theorem IsTopologicalGraph.of_homeomorph (hX : IsTopologicalGraph X) (f : X ≃ₜ Y) :
    IsTopologicalGraph Y := by
  have : CompactSpace X := hX.compactSpace
  have : ConnectedSpace X := hX.connectedSpace
  have : T2Space X := hX.t2Space
  obtain ⟨n, e, he⟩ := hX.2.2.2
  exact ⟨f.compactSpace, f.surjective.connectedSpace f.continuous, f.symm.isEmbedding.t2Space,
    n, fun i ↦ f '' e i, he.image f⟩

/-- Homeomorphism invariance of `TopologicalSpace.IsTopologicalGraph`. -/
theorem _root_.Homeomorph.isTopologicalGraph_iff (f : X ≃ₜ Y) :
    IsTopologicalGraph X ↔ IsTopologicalGraph Y :=
  ⟨fun h ↦ h.of_homeomorph f, fun h ↦ h.of_homeomorph f.symm⟩

/-- Every topological arc is a topological graph. -/
theorem IsTopologicalArc.isTopologicalGraph (hX : IsTopologicalArc X) : IsTopologicalGraph X :=
  ⟨hX.compactSpace, hX.connectedSpace, hX.t2Space, 1, fun _ ↦ univ, iUnion_const univ,
    fun _ ↦ hX.of_homeomorph (Homeomorph.Set.univ X).symm,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- `unitInterval` is a topological graph. -/
theorem isTopologicalGraph_unitInterval : IsTopologicalGraph unitInterval :=
  isTopologicalArc_unitInterval.isTopologicalGraph

/-- Every nontrivial compact real interval `[a, b]` (`a < b`) is a topological graph. -/
theorem isTopologicalGraph_Icc {a b : ℝ} (hab : a < b) : IsTopologicalGraph (Icc a b) :=
  (isTopologicalArc_Icc hab).isTopologicalGraph

/-- The vertex set of any finite graph decomposition is finite. -/
theorem IsGraphDecomposition.graphVertexSet_finite {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) : (graphVertexSet e).Finite :=
  finite_iUnion fun i ↦ (he.2.1 i).subEndPoints_finite

/-- The complement of a free open edge `arcOpenInterior (e i)` in a graph decomposition equals the
union of its endpoints `subEndPoints (e i)` and all remaining edges `e j` (`j ≠ i`). -/
lemma IsGraphDecomposition.compl_arcOpenInterior_eq {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) (i : Fin n) :
    (arcOpenInterior (e i))ᶜ = subEndPoints (e i) ∪ ⋃ j ∈ {j : Fin n | j ≠ i}, e j := by
  ext x
  simp only [mem_compl_iff, mem_arcOpenInterior_iff, mem_union, mem_iUnion, mem_ofPred_eq]
  refine ⟨fun hx_not ↦ ?_, ?_⟩
  · by_cases hxe : x ∈ e i
    · exact Or.inl (by_contra fun hx_end ↦ hx_not ⟨hxe, hx_end⟩)
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ x)
      exact Or.inr ⟨j, fun hji ↦ hxe (hji ▸ hxj), hxj⟩
  · rintro (hx_end | ⟨j, hji, hxj⟩) ⟨hxe, hx_not_end⟩
    · exact hx_not_end hx_end
    · exact hx_not_end (he.2.2 i j hji.symm ⟨hxe, hxj⟩).1

/-- In a Hausdorff space, every free open edge `arcOpenInterior (e i)` of a graph decomposition is
open in `X`. -/
theorem IsGraphDecomposition.isOpen_arcOpenInterior [T2Space X] {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) (i : Fin n) : IsOpen (arcOpenInterior (e i)) := by
  rw [← isClosed_compl_iff, he.compl_arcOpenInterior_eq i]
  exact (he.2.1 i).subEndPoints_finite.isClosed.union
    ((toFinite _).isClosed_biUnion fun j _ ↦ (he.2.1 j).isContinuum.isCompact.isClosed)

/-- Every free open edge `arcOpenInterior (e i)` is homeomorphic to `Ioo (0 : ℝ) 1`. -/
theorem IsGraphDecomposition.nonempty_homeomorph_Ioo_arcOpenInterior {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) (i : Fin n) :
    Nonempty (arcOpenInterior (e i) ≃ₜ Ioo (0 : ℝ) 1) :=
  (he.2.1 i).nonempty_homeomorph_Ioo

/-- Distinct free open edges of a graph decomposition are pairwise disjoint. -/
theorem IsGraphDecomposition.pairwise_disjoint_arcOpenInterior {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) : Pairwise (Disjoint on fun i ↦ arcOpenInterior (e i)) := by
  intro i j hij; dsimp [Function.onFun]
  rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
  rintro x ⟨hx₁, hx₂⟩
  rw [mem_arcOpenInterior_iff] at hx₁ hx₂
  exact hx₁.2 (he.2.2 i j hij ⟨hx₁.1, hx₂.1⟩).1

/-- The complement of `graphVertexSet e` is the union of the free open edges. -/
theorem IsGraphDecomposition.compl_graphVertexSet_eq_iUnion {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) : (graphVertexSet e)ᶜ = ⋃ i, arcOpenInterior (e i) := by
  ext x
  simp only [mem_compl_iff, mem_graphVertexSet_iff, mem_iUnion, mem_arcOpenInterior_iff]
  refine ⟨fun hx_not ↦ ?_, ?_⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ x)
    exact ⟨i, hxi, fun h_end ↦ hx_not ⟨i, h_end⟩⟩
  · rintro ⟨i, hxi, hxi_not⟩ ⟨j, hxj_end⟩
    exact hxi_not (if hij : i = j then hij ▸ hxj_end
      else (he.2.2 i j hij ⟨hxi, subEndPoints_subset hxj_end⟩).1)

/-- Degree-`1` endpoint criterion: if `x ∈ subEndPoints (e i)` and `x ∉ e j` for all `j ≠ i`, then
`x ∈ endPoints X`. -/
theorem IsGraphDecomposition.mem_endPoints_of_unique_edge [T2Space X] {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) {i : Fin n} {x : X} (hx_end : x ∈ subEndPoints (e i))
    (hx_uniq : ∀ j, j ≠ i → x ∉ e j) : x ∈ endPoints X := by
  obtain ⟨u, v, _, harc_uv, hend_uv⟩ := (he.2.1 i).exists_isArcBetween
  have harc_x : ∃ y : X, IsArcBetween (e i) x y := by
    rw [hend_uv] at hx_end
    rcases hx_end with rfl | h_eq
    · exact ⟨v, harc_uv⟩
    · exact ⟨u, (mem_singleton_iff.mp h_eq) ▸ harc_uv.symm⟩
  obtain ⟨y, harc_xy⟩ := harc_x
  have hxy : x ≠ y := harc_xy.ne
  have hend_xy : subEndPoints (e i) = {x, y} := harc_xy.subEndPoints_eq
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_xy
  let F : Set X := {y} ∪ ⋃ j ∈ {j : Fin n | j ≠ i}, e j
  have hF_closed : IsClosed F := isClosed_singleton.union
    ((toFinite _).isClosed_biUnion fun j _ ↦ (he.2.1 j).isContinuum.isCompact.isClosed)
  have hx_not_F : x ∉ F := by
    simp only [F, mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, not_or, not_exists]
    exact ⟨hxy, fun j hji ↦ hx_uniq j hji⟩
  have hFc_eq : Fᶜ = f '' Ico 0 1 := by
    ext z
    simp only [F, mem_compl_iff, mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq, not_or,
      not_exists, mem_image, mem_Ico, unitInterval.nonneg', true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨hzy, hzj⟩
      obtain ⟨k, hzk⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ z)
      have hki : k = i := by_contra fun hne ↦ hzj k hne hzk
      rw [hki, ← hrng] at hzk; obtain ⟨t, rfl⟩ := hzk
      exact ⟨t, unitInterval.lt_one_iff_ne_one.mpr fun ht1 ↦ hzy (ht1 ▸ h1), rfl⟩
    · rintro ⟨t, ht1, rfl⟩
      refine ⟨fun h_eq ↦ ht1.ne (hf.injective (h_eq.trans h1.symm)), fun j hji hfj ↦ ?_⟩
      have h_sub := (he.2.2 i j hji.symm ⟨hrng ▸ mem_range_self t, hfj⟩).1
      rw [hend_xy, mem_insert_iff, mem_singleton_iff] at h_sub
      exact h_sub.elim (fun hfx ↦ hx_uniq j hji (hfx ▸ hfj))
        fun hfy ↦ ht1.ne (hf.injective (hfy.trans h1.symm))
  rw [mem_endPoints_iff]; intro V hV
  have hVF_nhds : f ⁻¹' (V ∩ Fᶜ) ∈ nhds (0 : unitInterval) :=
    hf.continuous.continuousAt (h0 ▸ Filter.inter_mem hV (hF_closed.isOpen_compl.mem_nhds hx_not_F))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hVF_nhds
  let r : unitInterval := ⟨min (ε / 2) (1 / 2), le_min (by positivity) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  have hr0 : (0 : unitInterval) < r := lt_min (half_pos hε) (by norm_num)
  have hIic_sub : Iic r ⊆ f ⁻¹' (V ∩ Fᶜ) := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg (unitInterval.nonneg t)]
    linarith [Subtype.coe_le_coe.mpr ht, min_le_left (ε / 2) (1 / 2)]
  let U : Set X := f '' Iio r
  have hUc_eq : Uᶜ = F ∪ f '' Ici r := by
    ext z; refine ⟨fun hzU ↦ ?_, ?_⟩
    · by_cases hzF : z ∈ F
      · exact Or.inl hzF
      · have hzFc : z ∈ f '' Ico 0 1 := hFc_eq ▸ (hzF : z ∈ Fᶜ)
        obtain ⟨t, _, rfl⟩ := hzFc
        exact Or.inr ⟨t, le_of_not_gt fun htr ↦ hzU ⟨t, htr, rfl⟩, rfl⟩
    · rintro (hzF | ⟨t, hrt, rfl⟩) ⟨s, hsr, hs_eq⟩
      · exact (hIic_sub hsr.le).2 (hs_eq ▸ hzF)
      · exact not_lt_of_ge hrt (hf.injective hs_eq ▸ hsr)
  have hUo : IsOpen U := by
    rw [← isClosed_compl_iff, hUc_eq]
    exact hF_closed.union (isClosed_Ici.isCompact.image hf.continuous).isClosed
  have hU_cl : closure U = f '' Iic r := by
    refine Subset.antisymm (closure_minimal (image_mono Iio_subset_Iic_self)
      (isClosed_Iic.isCompact.image hf.continuous).isClosed) ?_
    have hcl_r : Iic r = closure (Iio r) := by
      have hfr := frontier_Iio_unitInterval hr0
      rw [frontier, isOpen_Iio.interior_eq] at hfr
      refine Subset.antisymm (fun t ht ↦ ?_) (closure_minimal Iio_subset_Iic_self isClosed_Iic)
      rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr ht) with hlt | heq
      · exact subset_closure (Subtype.coe_lt_coe.mp hlt)
      · exact (Subtype.ext heq : t = r).symm ▸ (hfr ▸ mem_singleton r).1
    exact hcl_r ▸ image_closure_subset_closure_image hf.continuous
  refine ⟨U, hUo, ⟨0, hr0, h0⟩, fun _ ⟨t, ht, hft⟩ ↦ hft ▸ (hIic_sub ht.le).1, f r, ?_⟩
  rw [frontier, hUo.interior_eq, hU_cl, ← image_sdiff hf.injective]
  have hdiff : Iic r \ Iio r = {r} := by
    ext t; simp only [mem_sdiff, mem_Iic, mem_Iio, not_lt, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  rw [hdiff, image_singleton]

/-- In a `T₁` space, `endPoints X ⊆ graphVertexSet e` for every graph decomposition `e`. -/
lemma IsGraphDecomposition.endPoints_subset_graphVertexSet [T1Space X] {n : ℕ} {e : Fin n → Set X}
    (he : IsGraphDecomposition e) : endPoints X ⊆ graphVertexSet e := by
  intro x hx_end; by_contra hx_not
  have hx_int : x ∈ ⋃ i, arcOpenInterior (e i) := he.compl_graphVertexSet_eq_iUnion ▸ hx_not
  obtain ⟨i, hxi_int⟩ := mem_iUnion.mp hx_int
  obtain ⟨hxi, hxi_not_end⟩ := mem_arcOpenInterior_iff.mp hxi_int
  obtain ⟨u, v, _, harc, hend⟩ := (he.2.1 i).exists_isArcBetween
  rw [hend, mem_insert_iff, mem_singleton_iff, not_or] at hxi_not_end
  obtain ⟨A₁, A₂, h₁, h₂, _, hinter⟩ := harc.exists_split hxi hxi_not_end.1 hxi_not_end.2
  exact notMem_endPoints_of_inter_eq_singleton h₁.isContinuum.isPreconnected
    h₂.isContinuum.isPreconnected hinter
    ⟨u, h₁.fst_mem, Ne.symm hxi_not_end.1⟩ ⟨v, h₂.snd_mem, Ne.symm hxi_not_end.2⟩ hx_end

/-- The set of intrinsic endpoints of any topological graph is finite. -/
theorem IsTopologicalGraph.endPoints_finite (hX : IsTopologicalGraph X) :
    (endPoints X).Finite := by
  have : T2Space X := hX.t2Space
  obtain ⟨_, _, he⟩ := hX.2.2.2
  exact he.graphVertexSet_finite.subset he.endPoints_subset_graphVertexSet

variable (X) in
/-- The set of intrinsic *branch points* (Menger–Urysohn order `≥ 3`) of a topological space `X`,
consisting of points having no arbitrarily small open neighborhoods with frontier of cardinality at
most `2`. -/
def branchPoints : Set X :=
  {x : X | ¬ ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ 2}

variable (X) in
lemma branchPoints_def :
    branchPoints X =
      {x : X | ¬ ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ 2} :=
  rfl

@[simp, grind =]
lemma mem_branchPoints_iff {x : X} :
    x ∈ branchPoints X ↔
      ¬ ∀ V ∈ nhds x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ (frontier U).encard ≤ 2 := Iff.rfl

/-- In a Hausdorff space, `branchPoints X ⊆ graphVertexSet e` for every graph decomposition `e`. -/
lemma IsGraphDecomposition.branchPoints_subset_graphVertexSet [T2Space X] {n : ℕ}
    {e : Fin n → Set X} (he : IsGraphDecomposition e) : branchPoints X ⊆ graphVertexSet e := by
  intro x hx_br; by_contra hx_not
  have hx_int : x ∈ ⋃ i, arcOpenInterior (e i) := he.compl_graphVertexSet_eq_iUnion ▸ hx_not
  obtain ⟨i, hxi_int⟩ := mem_iUnion.mp hx_int
  obtain ⟨hxi_mem, hxi_not_end⟩ := mem_arcOpenInterior_iff.mp hxi_int
  obtain ⟨_, _, _, harc_uv, hend⟩ := (he.2.1 i).exists_isArcBetween
  obtain ⟨f, hf, hrng, h0, h1⟩ := isArcBetween_iff.mp harc_uv
  have hxi : x ∈ range f := hrng ▸ hxi_mem
  obtain ⟨t, rfl⟩ := hxi
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne (unitInterval.nonneg t) fun h_eq ↦ hxi_not_end <| by
    have ht_z : t = 0 := Subtype.ext h_eq.symm
    rw [hend, ht_z, h0]; exact Or.inl rfl
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one t) fun h_eq ↦ hxi_not_end <| by
    have ht_o : t = 1 := Subtype.ext h_eq
    rw [hend, ht_o, h1]; exact Or.inr rfl
  refine (mem_branchPoints_iff.mp hx_br) fun V hV ↦ ?_
  have hO : IsOpen (arcOpenInterior (e i)) := he.isOpen_arcOpenInterior i
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hf.continuous.continuousAt (Filter.inter_mem hV (hO.mem_nhds hxi_int)))
  let δ : ℝ := min (ε / 2) (min ((t : ℝ) / 2) ((1 - (t : ℝ)) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos ht0) (by linarith))
  have hδ_t : δ ≤ (t : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1 : δ ≤ (1 - (t : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a : unitInterval := ⟨(t : ℝ) - δ, by linarith, by linarith [unitInterval.le_one t]⟩
  let b : unitInterval := ⟨(t : ℝ) + δ, by linarith [unitInterval.nonneg t], by linarith⟩
  have hat : a < t := Subtype.coe_lt_coe.mp (by dsimp [a]; linarith)
  have htb : t < b := Subtype.coe_lt_coe.mp (by dsimp [b]; linarith)
  have hIcc_sub : Icc a b ⊆ f ⁻¹' (V ∩ arcOpenInterior (e i)) := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hs1 : (t : ℝ) - δ ≤ (s : ℝ) := Subtype.coe_le_coe.mpr hs.1
    have hs2 : (s : ℝ) ≤ (t : ℝ) + δ := Subtype.coe_le_coe.mpr hs.2
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  let U : Set X := f '' Ioo a b
  have hUc_eq : Uᶜ = (arcOpenInterior (e i))ᶜ ∪ f '' (Ioo a b)ᶜ := by
    ext z; refine ⟨fun hzU ↦ ?_, ?_⟩
    · by_cases hzO : z ∈ arcOpenInterior (e i)
      · obtain ⟨s, rfl⟩ := hrng ▸ (mem_arcOpenInterior_iff.mp hzO).1
        exact Or.inr ⟨s, fun hs ↦ hzU ⟨s, hs, rfl⟩, rfl⟩
      · exact Or.inl hzO
    · rintro (hzO | ⟨s, hs, rfl⟩) ⟨w, hw, hw_eq⟩
      · exact hzO (hw_eq ▸ (hIcc_sub ⟨hw.1.le, hw.2.le⟩).2)
      · exact hs (hf.injective hw_eq ▸ hw)
  have hUo : IsOpen U := by
    rw [← isClosed_compl_iff, hUc_eq]
    exact hO.isClosed_compl.union (isOpen_Ioo.isClosed_compl.isCompact.image hf.continuous).isClosed
  have hfr_sub : frontier U ⊆ {f a, f b} := by
    have hcl_sub : closure U ⊆ f '' Icc a b :=
      closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hf.continuous).isClosed
    rw [frontier, hUo.interior_eq]
    rintro z ⟨hz_cl, hz_notU⟩
    obtain ⟨s, hs_Icc, rfl⟩ := hcl_sub hz_cl
    rcases eq_or_lt_of_le hs_Icc.1 with rfl | has
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hs_Icc.2 with rfl | hsb
      · exact Or.inr rfl
      · exact absurd ⟨s, ⟨has, hsb⟩, rfl⟩ hz_notU
  exact ⟨U, hUo, ⟨t, ⟨hat, htb⟩, rfl⟩, fun _ ⟨s, hs, hfs⟩ ↦ hfs ▸ (hIcc_sub ⟨hs.1.le, hs.2.le⟩).1,
    (encard_le_encard hfr_sub).trans ((encard_insert_le _ _).trans (by norm_num))⟩

/-- The set of intrinsic branch points of any topological graph is finite. -/
theorem IsTopologicalGraph.branchPoints_finite (hX : IsTopologicalGraph X) :
    (branchPoints X).Finite := by
  have : T2Space X := hX.t2Space
  obtain ⟨_, _, he⟩ := hX.2.2.2
  exact he.graphVertexSet_finite.subset he.branchPoints_subset_graphVertexSet

end GraphDecompositionsAndBasicProperties

section LocalConnectednessAndMetrizability

open Set Function

variable {X : Type*} [TopologicalSpace X]

/-- Star-shaped open connected neighborhood theorem: around every `x ∈ X` in a Hausdorff space
admitting a finite graph decomposition, every `W ∈ nhds x` contains an open connected neighborhood
`U ⊆ W` of `x` in which every `y ∈ U \ {x}` is joined to `x` by an arc inside `U`. -/
theorem IsGraphDecomposition.exists_isOpen_isConnected_star [T2Space X] {n : ℕ}
    {e : Fin n → Set X} (he : IsGraphDecomposition e) (x : X) {W : Set X} (hW : W ∈ nhds x) :
    ∃ U : Set X,
      IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ IsConnected U ∧
        ∀ y ∈ U, y ≠ x → ∃ A ⊆ U, IsArcBetween A x y := by
  have hex_emb : ∀ i : Fin n, ∃ f : unitInterval → X,
      Topology.IsEmbedding f ∧ range f = e i := fun i ↦ by
    obtain ⟨_, _, _, harc, _⟩ := (he.2.1 i).exists_isArcBetween
    obtain ⟨f, hf, hrng, _, _⟩ := isArcBetween_iff.mp harc; exact ⟨f, hf, hrng⟩
  choose f hf hrng using hex_emb
  let F₁ : Set X := ⋃ i ∈ {i : Fin n | x ∉ e i}, e i
  have hF₁_closed : IsClosed F₁ :=
    (toFinite _).isClosed_biUnion fun i _ ↦ (he.2.1 i).isContinuum.isCompact.isClosed
  have hx_not_F₁ : x ∉ F₁ := by
    simp only [F₁, mem_iUnion, mem_ofPred_eq, not_exists]; exact fun _ hnot hxi ↦ hnot hxi
  let F₂ : Set X := graphVertexSet e \ {x}
  have hF₂_closed : IsClosed F₂ := he.graphVertexSet_finite.sdiff.isClosed
  let W' : Set X := interior W \ (F₁ ∪ F₂)
  have hW'_open : IsOpen W' := isOpen_interior.sdiff (hF₁_closed.union hF₂_closed)
  have hxW' : x ∈ W' :=
    ⟨mem_interior_iff_mem_nhds.mpr hW, not_or.mpr ⟨hx_not_F₁, fun hxF₂ ↦ hxF₂.2 rfl⟩⟩
  have hball_ex : ∀ (i : Fin n), x ∈ e i →
      ∃ (t : unitInterval) (δ : ℝ), 0 < δ ∧ f i t = x ∧ Metric.ball t δ ⊆ f i ⁻¹' W' := by
    intro i hxi; obtain ⟨t, ht⟩ := hrng i ▸ hxi
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      ((hf i).continuous.continuousAt (ht ▸ hW'_open.mem_nhds hxW'))
    exact ⟨t, δ, hδ, ht, hsub⟩
  let J : ∀ i : Fin n, x ∈ e i → Set unitInterval := fun i hxi ↦
    Metric.ball (Classical.choose (hball_ex i hxi))
      (Classical.choose (Classical.choose_spec (hball_ex i hxi)))
  have hJ_spec : ∀ (i : Fin n) (hxi : x ∈ e i),
      let t := Classical.choose (hball_ex i hxi)
      let δ := Classical.choose (Classical.choose_spec (hball_ex i hxi))
      0 < δ ∧ f i t = x ∧ J i hxi = Metric.ball t δ ∧ J i hxi ⊆ f i ⁻¹' W' := fun i hxi ↦ by
    have hs := Classical.choose_spec (Classical.choose_spec (hball_ex i hxi))
    exact ⟨hs.1, hs.2.1, rfl, hs.2.2⟩
  let U : Set X := ⋃ (i : Fin n) (hxi : x ∈ e i), f i '' J i hxi
  have hxU : x ∈ U := by
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ x)
    obtain ⟨hδ, hft, hJ_eq, _⟩ := hJ_spec i₀ hxi₀
    exact mem_iUnion₂.mpr ⟨i₀, hxi₀, Classical.choose (hball_ex i₀ hxi₀),
      hJ_eq ▸ Metric.mem_ball_self hδ, hft⟩
  have hUW' : U ⊆ W' := fun z hz ↦ by
    obtain ⟨i, hxi, s, hsJ, rfl⟩ := mem_iUnion₂.mp hz; exact (hJ_spec i hxi).2.2.2 hsJ
  have hstar : ∀ y ∈ U, y ≠ x → ∃ A ⊆ U, IsArcBetween A x y := by
    intro y hyU hyx
    obtain ⟨i, hxi, s, hsJ, rfl⟩ := mem_iUnion₂.mp hyU
    obtain ⟨_, hft, hJ_eq, _⟩ := hJ_spec i hxi
    set t := Classical.choose (hball_ex i hxi)
    have hst_ne : s ≠ t := fun h_eq ↦ hyx (h_eq ▸ hft)
    have hsub_J : Icc (min t s) (max t s) ⊆ J i hxi := fun u hu ↦ by
      rw [hJ_eq, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hsJ ⊢
      rcases le_total t s with hle | hge
      · rw [min_eq_left hle, max_eq_right hle] at hu
        exact ⟨by linarith [Subtype.coe_le_coe.mpr hu.1],
          by linarith [Subtype.coe_le_coe.mpr hu.2]⟩
      · rw [min_eq_right hge, max_eq_left hge] at hu
        exact ⟨by linarith [Subtype.coe_le_coe.mpr hu.1],
          by linarith [Subtype.coe_le_coe.mpr hu.2]⟩
    have hsub_U : f i '' Icc (min t s) (max t s) ⊆ U := fun z hz ↦
      mem_iUnion₂.mpr ⟨i, hxi, image_mono hsub_J hz⟩
    rcases lt_or_gt_of_ne hst_ne with hlt | hgt
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hsub_U
      exact ⟨f i '' Icc s t, hsub_U, hft ▸ (IsArcBetween.subarc (hf i) hlt).symm⟩
    · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hsub_U
      exact ⟨f i '' Icc t s, hsub_U, hft ▸ IsArcBetween.subarc (hf i) hgt⟩
  have hU_conn : IsConnected U := by
    refine ⟨⟨x, hxU⟩, isPreconnected_of_forall x fun y hyU ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; exact ⟨{y}, singleton_subset_iff.mpr hyU, rfl, rfl, isPreconnected_singleton⟩
    · obtain ⟨A, hAU, harc⟩ := hstar y hyU hyx
      exact ⟨A, hAU, harc.fst_mem, harc.snd_mem, harc.isContinuum.isPreconnected⟩
  have hUo : IsOpen U := by
    have hUc_eq : Uᶜ = ⋃ k : Fin n, (e k \ U) := by
      ext z; simp only [mem_compl_iff, mem_iUnion, mem_sdiff]
      refine ⟨fun hzU ↦ ?_, fun ⟨_, _, hzU⟩ ↦ hzU⟩
      obtain ⟨k, hzk⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ z); exact ⟨k, hzk, hzU⟩
    rw [← isClosed_compl_iff, hUc_eq]
    refine isClosed_iUnion_of_finite fun k ↦ ?_
    by_cases hxk : x ∈ e k
    · have hek_diff : e k \ U = f k '' (J k hxk)ᶜ := by
        ext z; refine ⟨fun ⟨hzek, hzU⟩ ↦ ?_, ?_⟩
        · obtain ⟨s, rfl⟩ := hrng k ▸ hzek
          exact ⟨s, fun hsJ ↦ hzU (mem_iUnion₂.mpr ⟨k, hxk, s, hsJ, rfl⟩), rfl⟩
        · rintro ⟨s, hs_notJ, rfl⟩
          refine ⟨hrng k ▸ mem_range_self s, fun hzU ↦ ?_⟩
          obtain ⟨i, hxi, w, hwJ, hfw⟩ := mem_iUnion₂.mp hzU
          by_cases hik : i = k
          · subst hik; exact hs_notJ ((hf i).injective hfw ▸ hwJ)
          · have hz_inter : f k s ∈ e i ∩ e k :=
              ⟨hfw ▸ (hrng i ▸ mem_range_self w), hrng k ▸ mem_range_self s⟩
            have hz_vert : f k s ∈ graphVertexSet e :=
              mem_graphVertexSet_iff.mpr ⟨i, (he.2.2 i k hik hz_inter).1⟩
            have hz_W' : f k s ∈ W' := hfw ▸ (hJ_spec i hxi).2.2.2 hwJ
            have hfk_eq_x : f k s = x := by_contra fun hne ↦ hz_W'.2 (Or.inr ⟨hz_vert, hne⟩)
            obtain ⟨hδ_k, hft_k, hJ_k_eq, _⟩ := hJ_spec k hxk
            have hs_eq_t : s = Classical.choose (hball_ex k hxk) :=
              (hf k).injective (hfk_eq_x.trans hft_k.symm)
            exact hs_notJ (hs_eq_t ▸ hJ_k_eq ▸ Metric.mem_ball_self hδ_k)
      rw [hek_diff]
      have hJ_open : IsOpen (J k hxk) := (hJ_spec k hxk).2.2.1 ▸ Metric.isOpen_ball
      exact (hJ_open.isClosed_compl.isCompact.image (hf k).continuous).isClosed
    · have hek_diff : e k \ U = e k := sdiff_eq_left.mpr <| disjoint_left.mpr fun z hzek hzU ↦
        (hUW' hzU).2 (Or.inl (mem_iUnion₂.mpr ⟨k, hxk, hzek⟩))
      rw [hek_diff]; exact (he.2.1 k).isContinuum.isCompact.isClosed
  exact ⟨U, hUo, hxU, fun _ hz ↦ interior_subset (hUW' hz).1, hU_conn, hstar⟩

/-- Every topological graph is a locally connected topological space. -/
theorem IsTopologicalGraph.locallyConnectedSpace (hX : IsTopologicalGraph X) :
    LocallyConnectedSpace X := by
  have : T2Space X := hX.t2Space
  obtain ⟨_, _, he⟩ := hX.2.2.2
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x W hW ↦ ?_
  obtain ⟨U, hUo, hxU, hUW, hUc, _⟩ := he.exists_isOpen_isConnected_star x hW
  exact ⟨U, hUW, hUo, hxU, hUc⟩

private lemma extend_arc_in_set [T2Space X] {Ω A B : Set X} {x z w : X}
    (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω) (hA : IsArcBetween A x z) (hB : IsArcBetween B z w)
    (hwx : w ≠ x) : ∃ C ⊆ Ω, IsArcBetween C x w := by
  by_cases hwA : w ∈ A
  · obtain ⟨A₁, _, hA₁, _, hA₁_sub, _⟩ := hA.exists_split hwA hwx hB.ne.symm
    exact ⟨A₁, (subset_union_left.trans hA₁_sub.le).trans hAΩ, hA₁⟩
  · obtain ⟨q, ⟨_, hqA⟩, B', hB'B, hB'arc, hB'inter⟩ :=
      hB.symm.exists_subarc_inter_eq_singleton hA.isContinuum.isCompact.isClosed hwA hA.snd_mem
    have hB'Ω : B' ⊆ Ω := hB'B.trans hBΩ
    by_cases hqx : q = x
    · exact hqx ▸ ⟨B', hB'Ω, hB'arc.symm⟩
    · by_cases hqz : q = z
      · subst hqz
        exact ⟨A ∪ B', union_subset hAΩ hB'Ω, hA.union hB'arc.symm (by rw [inter_comm, hB'inter])⟩
      · obtain ⟨A₁, _, hA₁, _, hA₁_sub, _⟩ := hA.exists_split hqA hqx hqz
        have hA₁A : A₁ ⊆ A := subset_union_left.trans hA₁_sub.le
        have hinter : A₁ ∩ B' = {q} := Subset.antisymm
          (fun p hp ↦ hB'inter ▸ ⟨hp.2, hA₁A hp.1⟩)
          (singleton_subset_iff.mpr ⟨hA₁.snd_mem, hB'arc.snd_mem⟩)
        exact ⟨A₁ ∪ B', union_subset (hA₁A.trans hAΩ) hB'Ω, hA₁.union hB'arc.symm hinter⟩

/-- Every open connected subset `Ω` of a topological graph `X` is arcwise connected: any `x ≠ y` in
`Ω` are joined by an arc `A ⊆ Ω`. -/
theorem IsTopologicalGraph.exists_isArcBetween_of_isOpen_isConnected (hX : IsTopologicalGraph X)
    {Ω : Set X} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) {x y : X} (hxΩ : x ∈ Ω) (hyΩ : y ∈ Ω)
    (hxy : x ≠ y) : ∃ A ⊆ Ω, IsArcBetween A x y := by
  have : T2Space X := hX.t2Space
  obtain ⟨_, _, he⟩ := hX.2.2.2
  let S : Set X := {z ∈ Ω | z = x ∨ ∃ A ⊆ Ω, IsArcBetween A x z}
  have hS_step : ∀ {z w : X} {B : Set X}, z ∈ S → B ⊆ Ω → IsArcBetween B z w → w ∈ S := by
    intro z w B hzS hBΩ hB; refine ⟨hBΩ hB.snd_mem, ?_⟩
    by_cases hwx : w = x
    · exact Or.inl hwx
    · refine Or.inr ?_
      rcases hzS.2 with rfl | ⟨A, hAΩ, hA⟩
      · exact ⟨B, hBΩ, hB⟩
      · exact extend_arc_in_set hAΩ hBΩ hA hB hwx
  have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun z hzS ↦ by
    obtain ⟨U, hUo, hzU, hUΩ, _, hstar⟩ :=
      he.exists_isOpen_isConnected_star z (hΩo.mem_nhds hzS.1)
    refine ⟨U, fun w hwU ↦ ?_, hUo, hzU⟩
    by_cases hwz : w = z
    · exact hwz ▸ hzS
    · obtain ⟨B, hBU, hB⟩ := hstar w hwU hwz; exact hS_step hzS (hBU.trans hUΩ) hB
  have hSc_open : IsOpen (Ω \ S) := isOpen_iff_forall_mem_open.mpr fun z ⟨hzΩ, hz_notS⟩ ↦ by
    obtain ⟨U, hUo, hzU, hUΩ, _, hstar⟩ := he.exists_isOpen_isConnected_star z (hΩo.mem_nhds hzΩ)
    refine ⟨U, fun w hwU ↦ ⟨hUΩ hwU, fun hwS ↦ hz_notS ?_⟩, hUo, hzU⟩
    by_cases hwz : w = z
    · exact hwz ▸ hwS
    · obtain ⟨B, hBU, hB⟩ := hstar w hwU hwz; exact hS_step hwS (hBU.trans hUΩ) hB.symm
  have hxS : x ∈ S := ⟨hxΩ, Or.inl rfl⟩
  have hyS : y ∈ S := by
    by_contra hy_notS
    obtain ⟨w, -, hwS, hw_notS⟩ := hΩc.isPreconnected S (Ω \ S) hS_open hSc_open
      (fun z hz ↦ by_cases (fun h : z ∈ S ↦ Or.inl h) fun h ↦ Or.inr ⟨hz, h⟩)
      ⟨x, hxΩ, hxS⟩ ⟨y, hyΩ, hyΩ, hy_notS⟩
    exact hw_notS.2 hwS
  exact hyS.2.resolve_left hxy.symm

/-- Every topological graph is arcwise connected: any `x ≠ y` are joined by an arc subset. -/
theorem IsTopologicalGraph.exists_isArcBetween (hX : IsTopologicalGraph X) {x y : X}
    (hxy : x ≠ y) : ∃ A : Set X, IsArcBetween A x y := by
  have : ConnectedSpace X := hX.connectedSpace
  obtain ⟨A, -, hA⟩ := hX.exists_isArcBetween_of_isOpen_isConnected isOpen_univ isConnected_univ
    (mem_univ x) (mem_univ y) hxy
  exact ⟨A, hA⟩

/-- Every topological graph has a second-countable topology. -/
theorem IsTopologicalGraph.secondCountableTopology (hX : IsTopologicalGraph X) :
    SecondCountableTopology X := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  obtain ⟨n, e, he⟩ := hX.2.2.2
  have hex : ∀ i : Fin n, ∃ f : unitInterval → X, Continuous f ∧ range f = e i := fun i ↦ by
    obtain ⟨_, _, _, harc, _⟩ := (he.2.1 i).exists_isArcBetween
    obtain ⟨f, hf, hrng, _, _⟩ := isArcBetween_iff.mp harc; exact ⟨f, hf.continuous, hrng⟩
  choose f hf_cont hrng using hex
  let q : (Σ _ : Fin n, unitInterval) → X := fun p ↦ f p.1 p.2
  have hq_cont : Continuous q := continuous_sigma hf_cont
  have hq_surj : Surjective q := fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (he.1.symm ▸ mem_univ x)
    obtain ⟨t, ht⟩ := hrng i ▸ hxi; exact ⟨⟨i, t⟩, ht⟩
  exact secondCountableTopology_of_isClosedMap_surjective hq_cont hq_cont.isClosedMap hq_surj
    fun _ ↦ (isClosed_singleton.preimage hq_cont).isCompact

/-- Every topological graph is metrizable (by Urysohn's metrization theorem). -/
theorem IsTopologicalGraph.metrizableSpace (hX : IsTopologicalGraph X) : MetrizableSpace X := by
  have : CompactSpace X := hX.compactSpace
  have : T2Space X := hX.t2Space
  have : SecondCountableTopology X := hX.secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable X

end LocalConnectednessAndMetrizability

section DisjointSubcontinuaFiniteness

open Set Function

/-- Any pairwise-disjoint family of subsets in `X` has at most finitely many members meeting a
given finite set `V ⊆ X`. -/
theorem finite_inter_nonempty_of_pairwise_disjoint {X ι : Type*} {V : Set X} (hV : V.Finite)
    {K : ι → Set X} (hdisj : Pairwise (Disjoint on K)) :
    {i : ι | (K i ∩ V).Nonempty}.Finite := by
  have : Finite V := hV.to_subtype
  let φ : {i : ι | (K i ∩ V).Nonempty} → V := fun i ↦
    ⟨Classical.choose i.property, (Classical.choose_spec i.property).2⟩
  refine Finite.of_injective φ fun i j hij ↦ by_contra fun hne ↦ ?_
  have hxi : (φ i : X) ∈ K i.val := (Classical.choose_spec i.property).1
  have hxj : (φ i : X) ∈ K j.val := congrArg Subtype.val hij ▸ (Classical.choose_spec j.property).1
  exact (hdisj fun h ↦ hne (Subtype.ext h)).le_bot ⟨hxi, hxj⟩

/-- Any pairwise-disjoint family of subsets of `X` has at most finitely many members meeting
`graphVertexSet e`. -/
theorem IsGraphDecomposition.finite_inter_graphVertexSet_of_pairwise_disjoint
    {X ι : Type*} [TopologicalSpace X] {n : ℕ} {e : Fin n → Set X} (he : IsGraphDecomposition e)
    {K : ι → Set X} (hdisj : Pairwise (Disjoint on K)) :
    {i : ι | (K i ∩ graphVertexSet e).Nonempty}.Finite :=
  finite_inter_nonempty_of_pairwise_disjoint he.graphVertexSet_finite hdisj

/-- On a topological graph `G`, any pairwise-disjoint family of subsets has at most finitely many
members meeting `endPoints G`. -/
theorem IsTopologicalGraph.finite_inter_endPoints_of_pairwise_disjoint
    {G ι : Type*} [TopologicalSpace G] (hG : IsTopologicalGraph G) {K : ι → Set G}
    (hdisj : Pairwise (Disjoint on K)) : {i : ι | (K i ∩ endPoints G).Nonempty}.Finite :=
  finite_inter_nonempty_of_pairwise_disjoint hG.endPoints_finite hdisj

/-- On a topological graph `G`, any pairwise-disjoint family of subsets has at most finitely many
members meeting `branchPoints G`. -/
theorem IsTopologicalGraph.finite_inter_branchPoints_of_pairwise_disjoint
    {G ι : Type*} [TopologicalSpace G] (hG : IsTopologicalGraph G) {K : ι → Set G}
    (hdisj : Pairwise (Disjoint on K)) : {i : ι | (K i ∩ branchPoints G).Nonempty}.Finite :=
  finite_inter_nonempty_of_pairwise_disjoint hG.branchPoints_finite hdisj

/-- On any metric topological graph `G` and `ε > 0`, any pairwise-disjoint family of continua
`K i ⊆ G` has at most finitely many members with `ε ≤ Metric.diam (K i)`. -/
theorem IsTopologicalGraph.finite_diam_ge_of_pairwise_disjoint
    {G ι : Type*} [MetricSpace G] (hG : IsTopologicalGraph G) {K : ι → Set G}
    (hK : ∀ i, IsContinuum (K i)) (hdisj : Pairwise (Disjoint on K)) {ε : ℝ} (hε : 0 < ε) :
    {i : ι | ε ≤ Metric.diam (K i)}.Finite := by
  obtain ⟨n, e, he⟩ := hG.2.2.2
  have hS₁ : {i : ι | (K i ∩ graphVertexSet e).Nonempty}.Finite :=
    he.finite_inter_graphVertexSet_of_pairwise_disjoint hdisj
  have hedge_fin : ∀ m : Fin n, {i : ι | K i ⊆ e m ∧ ε ≤ Metric.diam (K i)}.Finite := fun m ↦ by
    obtain ⟨_, _, _, harc, _⟩ := (he.2.1 m).exists_isArcBetween
    obtain ⟨f, hf, hrng, _, _⟩ := isArcBetween_iff.mp harc
    obtain ⟨δ, hδ, hδ_dist⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf.continuous) (ε / 2) (half_pos hε)
    let d : ℝ := δ / 2
    have hd : 0 < d := half_pos hδ
    let grid : Set ℝ := (fun k : ℕ ↦ (k : ℝ) * d) '' Iic (Nat.ceil (1 / d))
    have hgrid_fin : grid.Finite := (finite_Iic _).image _
    let S : ι → Set ℝ := fun i ↦ Subtype.val '' (f ⁻¹' K i)
    have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦ by
      dsimp [Function.onFun]; rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      exact (hdisj hij).le_bot ⟨hs, Subtype.ext hst.symm ▸ ht⟩
    refine (finite_inter_nonempty_of_pairwise_disjoint hgrid_fin hS_disj).subset fun i hi ↦ ?_
    obtain ⟨hi_sub, hi_diam⟩ := hi
    have hex_pair : ∃ x ∈ K i, ∃ y ∈ K i, ε / 2 < dist x y := by
      by_contra h_all; push Not at h_all
      linarith [Metric.diam_le_of_forall_dist_le (half_pos hε).le h_all]
    obtain ⟨x, hxK, y, hyK, hxy_dist⟩ := hex_pair
    obtain ⟨s, rfl⟩ := hrng ▸ hi_sub hxK
    obtain ⟨t, rfl⟩ := hrng ▸ hi_sub hyK
    have hst_ge : δ ≤ dist s t := le_of_not_gt fun hlt ↦ (hδ_dist hlt).not_ge hxy_dist.le
    rw [Subtype.dist_eq, Real.dist_eq] at hst_ge
    have hpre_conn : IsPreconnected (f ⁻¹' K i) :=
      (((hK i).isClosed.preimage hf.continuous).isCompact.isPreconnected_image_iff_of_injOn
        hf.continuous.continuousOn hf.injective.injOn).mp
        ((image_preimage_eq_of_subset (hrng ▸ hi_sub)).symm ▸ (hK i).isPreconnected)
    have hSi_ord : OrdConnected (S i) :=
      (hpre_conn.image Subtype.val continuous_subtypeVal.continuousOn).ordConnected
    have hs_mem : (s : ℝ) ∈ S i := ⟨s, hxK, rfl⟩
    have ht_mem : (t : ℝ) ∈ S i := ⟨t, hyK, rfl⟩
    have hex_ab : ∃ a b : ℝ, a ∈ S i ∧ b ∈ S i ∧ 0 ≤ a ∧ b ≤ 1 ∧ a + δ ≤ b := by
      rcases le_total (s : ℝ) (t : ℝ) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hst_ge
        exact ⟨s.val, t.val, hs_mem, ht_mem, s.property.1, t.property.2, by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hst_ge
        exact ⟨t.val, s.val, ht_mem, hs_mem, t.property.1, s.property.2, by linarith⟩
    obtain ⟨a, b, haS, hbS, ha0, hb1, hab_δ⟩ := hex_ab
    let k : ℕ := Nat.floor (a / d) + 1
    have hk_gt : a < (k : ℝ) * d := by
      rw [← div_lt_iff₀ hd]; simpa [k] using Nat.lt_floor_add_one (a / d)
    have hk_le : (k : ℝ) * d ≤ b := by
      have hfl : (Nat.floor (a / d) : ℝ) * d ≤ a :=
        (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ha0 hd.le))
      have hk_cast : (k : ℝ) = (Nat.floor (a / d) : ℝ) + 1 := by simp [k]
      nlinarith [show d = δ / 2 from rfl]
    have hkd_S : (k : ℝ) * d ∈ S i := hSi_ord.out haS hbS ⟨hk_gt.le, hk_le⟩
    have hk_ceil : k ≤ Nat.ceil (1 / d) := by
      exact_mod_cast ((le_div_iff₀ hd).mpr (hk_le.trans hb1)).trans (Nat.le_ceil (1 / d))
    exact ⟨(k : ℝ) * d, hkd_S, k, hk_ceil, rfl⟩
  refine (hS₁.union (finite_iUnion hedge_fin)).subset fun i hi ↦ ?_
  by_cases h_inter : (K i ∩ graphVertexSet e).Nonempty
  · exact Or.inl h_inter
  · have hdisj_i : Disjoint (K i) (graphVertexSet e) :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h_inter)
    have hsub : K i ⊆ ⋃ m, arcOpenInterior (e m) :=
      he.compl_graphVertexSet_eq_iUnion ▸ disjoint_left.mp hdisj_i
    obtain ⟨x₀, hx₀⟩ := (hK i).nonempty
    obtain ⟨m, hx₀m⟩ := mem_iUnion.mp (hsub hx₀)
    have hm_sub : K i ⊆ arcOpenInterior (e m) :=
      (hK i).isPreconnected.subset_of_subset_iUnion he.isOpen_arcOpenInterior
        he.pairwise_disjoint_arcOpenInterior hsub ⟨x₀, hx₀, hx₀m⟩
    exact Or.inr (mem_iUnion.mpr ⟨m, fun x hx ↦ (mem_arcOpenInterior_iff.mp (hm_sub hx)).1, hi⟩)

/-- Positive non-vacuity witness for `IsGraphDecomposition` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isGraphDecomposition :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (n : ℕ) (e : Fin n → Set X),
      IsGraphDecomposition e := by
  obtain ⟨n, e, he⟩ := isTopologicalGraph_unitInterval.2.2.2
  exact ⟨unitInterval, inferInstance, inferInstance, n, e, he⟩

/-- Negative non-tautology witness for `IsGraphDecomposition` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_not_isGraphDecomposition :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (n : ℕ) (e : Fin n → Set X),
      ¬ IsGraphDecomposition e := by
  let a : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let e : Fin 2 → Set unitInterval := fun i ↦ if i = 0 then Icc 0 a else Icc b 1
  refine ⟨unitInterval, inferInstance, inferInstance, 2, e, fun h ↦ ?_⟩
  have h0a : (0 : unitInterval) < a := Subtype.coe_lt_coe.mp (by dsimp [a]; norm_num)
  have harc0 : IsArcBetween (Icc 0 a) 0 a := by
    simpa using IsArcBetween.subarc (Homeomorph.refl unitInterval).isEmbedding h0a
  have hhalf_mem : half ∈ e 0 ∩ e 1 :=
    ⟨⟨unitInterval.nonneg', Subtype.coe_le_coe.mp (by dsimp [half, a]; norm_num)⟩,
      ⟨Subtype.coe_le_coe.mp (by dsimp [b, half]; norm_num), unitInterval.le_one'⟩⟩
  have hhalf_end : half ∈ subEndPoints (Icc 0 a) := (h.2.2 0 1 (by decide) hhalf_mem).1
  rw [harc0.subEndPoints_eq, mem_insert_iff, mem_singleton_iff] at hhalf_end
  rcases hhalf_end with h0 | ha
  · have hv := congrArg (Subtype.val : unitInterval → ℝ) h0; dsimp [half] at hv; norm_num at hv
  · have hv := congrArg (Subtype.val : unitInterval → ℝ) ha; dsimp [half, a] at hv; norm_num at hv

/-- Positive non-vacuity witness for `IsTopologicalGraph` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isTopologicalGraph :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsTopologicalGraph X :=
  ⟨unitInterval, inferInstance, inferInstance, isTopologicalGraph_unitInterval⟩

/-- Negative non-tautology witness for `IsTopologicalGraph` on `ℝ`. -/
theorem exists_nontrivial_not_isTopologicalGraph :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ¬ IsTopologicalGraph X := by
  refine ⟨ℝ, inferInstance, inferInstance, fun h ↦ ?_⟩
  have : CompactSpace ℝ := h.compactSpace
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (univ : Set ℝ)).bddAbove
  linarith [hM (mem_univ (M + 1))]

/-- Interior point `1 / 2 ∈ unitInterval` witnessing `x ∉ branchPoints unitInterval`. -/
theorem exists_nontrivial_not_mem_branchPoints :
    ∃ x : unitInterval, x ∉ branchPoints unitInterval := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨half, fun hbr ↦ ?_⟩
  have harc_univ : IsArcBetween (univ : Set unitInterval) 0 1 :=
    isArcBetween_iff.mpr ⟨id, Topology.IsEmbedding.id, range_id, rfl, rfl⟩
  have he_univ : IsGraphDecomposition (fun _ : Fin 1 ↦ (univ : Set unitInterval)) :=
    ⟨iUnion_const univ, fun _ ↦ harc_univ.isArcSubset,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨_, hsub⟩ := mem_graphVertexSet_iff.mp (he_univ.branchPoints_subset_graphVertexSet hbr)
  rw [harc_univ.subEndPoints_eq, mem_insert_iff, mem_singleton_iff] at hsub
  rcases hsub with h0 | h1
  · have h := congrArg (Subtype.val : unitInterval → ℝ) h0; dsimp [half] at h; linarith
  · have h := congrArg (Subtype.val : unitInterval → ℝ) h1; dsimp [half] at h; linarith

end DisjointSubcontinuaFiniteness

section TopologicalTreesFoundation

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- A topological space `X` is a *topological tree* if `X` is a topological graph and every pair of
distinct points `x ≠ y` in `X` is joined by a unique arc subset. -/
def IsTopologicalTree : Prop :=
  IsTopologicalGraph X ∧ ∀ x y : X, x ≠ y → ∃! A : Set X, IsArcBetween A x y

variable (X) in
lemma isTopologicalTree_def :
    IsTopologicalTree X =
      (IsTopologicalGraph X ∧ ∀ x y : X, x ≠ y → ∃! A : Set X, IsArcBetween A x y) := rfl

@[simp, grind =]
lemma isTopologicalTree_iff :
    IsTopologicalTree X ↔
      IsTopologicalGraph X ∧ ∀ x y : X, x ≠ y → ∃! A : Set X, IsArcBetween A x y := Iff.rfl

/-- Every topological tree is a topological graph. -/
lemma IsTopologicalTree.isTopologicalGraph (hX : IsTopologicalTree X) : IsTopologicalGraph X := hX.1

/-- Every topological tree is compact. -/
lemma IsTopologicalTree.compactSpace (hX : IsTopologicalTree X) : CompactSpace X :=
  hX.1.compactSpace

/-- Every topological tree is connected. -/
lemma IsTopologicalTree.connectedSpace (hX : IsTopologicalTree X) : ConnectedSpace X :=
  hX.1.connectedSpace

/-- Every topological tree is Hausdorff (`T2Space`). -/
lemma IsTopologicalTree.t2Space (hX : IsTopologicalTree X) : T2Space X := hX.1.t2Space

/-- Every topological tree is nontrivial. -/
lemma IsTopologicalTree.nontrivial (hX : IsTopologicalTree X) : Nontrivial X := hX.1.nontrivial

/-- Every topological tree is locally connected. -/
lemma IsTopologicalTree.locallyConnectedSpace (hX : IsTopologicalTree X) :
    LocallyConnectedSpace X := hX.1.locallyConnectedSpace

/-- Every topological tree is metrizable. -/
lemma IsTopologicalTree.metrizableSpace (hX : IsTopologicalTree X) : MetrizableSpace X :=
  hX.1.metrizableSpace

/-- Every topological tree has finitely many intrinsic endpoints. -/
lemma IsTopologicalTree.endPoints_finite (hX : IsTopologicalTree X) : (endPoints X).Finite :=
  hX.1.endPoints_finite

/-- Every topological tree has finitely many intrinsic branch points. -/
lemma IsTopologicalTree.branchPoints_finite (hX : IsTopologicalTree X) : (branchPoints X).Finite :=
  hX.1.branchPoints_finite

/-- In a topological tree, every pair of distinct points `x ≠ y` is joined by a unique arc subset.
-/
lemma IsTopologicalTree.existsUnique_isArcBetween (hX : IsTopologicalTree X) {x y : X}
    (hxy : x ≠ y) : ∃! A : Set X, IsArcBetween A x y := hX.2 x y hxy

/-- In a topological tree, any two arcs between the same endpoints `x` and `y` coincide. -/
lemma IsTopologicalTree.eq_of_isArcBetween (hX : IsTopologicalTree X) {A₁ A₂ : Set X} {x y : X}
    (h₁ : IsArcBetween A₁ x y) (h₂ : IsArcBetween A₂ x y) : A₁ = A₂ :=
  (hX.existsUnique_isArcBetween h₁.ne).unique h₁ h₂

/-- Transport of `IsTopologicalTree` along a homeomorphism. -/
theorem IsTopologicalTree.of_homeomorph (hX : IsTopologicalTree X) (e : X ≃ₜ Y) :
    IsTopologicalTree Y := by
  refine ⟨hX.1.of_homeomorph e, fun x y hxy ↦ ?_⟩
  have hxy' : e.symm x ≠ e.symm y := fun h ↦ hxy (by simpa using congrArg e h)
  obtain ⟨A, hA, huniq⟩ := hX.2 (e.symm x) (e.symm y) hxy'
  refine ⟨e '' A, by simpa using hA.image_of_isEmbedding e.isEmbedding, fun B hB ↦ ?_⟩
  have h_eq := huniq (e.symm '' B) (hB.image_of_isEmbedding e.symm.isEmbedding)
  rw [← h_eq, image_image]; simp

/-- Homeomorphism invariance of `TopologicalSpace.IsTopologicalTree`. -/
theorem _root_.Homeomorph.isTopologicalTree_iff (e : X ≃ₜ Y) :
    IsTopologicalTree X ↔ IsTopologicalTree Y :=
  ⟨fun h ↦ h.of_homeomorph e, fun h ↦ h.of_homeomorph e.symm⟩

private lemma eq_Icc_min_max_of_isArcBetween_unitInterval {A : Set unitInterval}
    {x y : unitInterval} (h : IsArcBetween A x y) : A = Icc (min x y) (max x y) := by
  obtain ⟨c, d, hcd, rfl⟩ := h.isContinuum.exists_lt_and_eq_Icc h.isArcSubset.nontrivial
  have hcd_arc : IsArcBetween (Icc c d) c d := by
    simpa using IsArcBetween.subarc (Topology.IsEmbedding.id (X := unitInterval)) hcd
  have hpair : ({c, d} : Set unitInterval) = {x, y} :=
    hcd_arc.subEndPoints_eq.symm.trans h.subEndPoints_eq
  have hc_mem : c = x ∨ c = y := by simpa using hpair.subset (Or.inl rfl)
  have hd_mem : d = x ∨ d = y := by simpa using hpair.subset (Or.inr rfl)
  rcases hc_mem with rfl | rfl <;> rcases hd_mem with rfl | rfl
  · exact (hcd.ne rfl).elim
  · rw [min_eq_left hcd.le, max_eq_right hcd.le]
  · rw [min_eq_right hcd.le, max_eq_left hcd.le]
  · exact (hcd.ne rfl).elim

/-- `unitInterval` is a topological tree. -/
theorem isTopologicalTree_unitInterval : IsTopologicalTree unitInterval := by
  refine ⟨isTopologicalGraph_unitInterval, fun x y hxy ↦ ?_⟩
  obtain ⟨A, hA⟩ := isTopologicalGraph_unitInterval.exists_isArcBetween hxy
  exact ⟨A, hA, fun B hB ↦ by
    rw [eq_Icc_min_max_of_isArcBetween_unitInterval hB,
      eq_Icc_min_max_of_isArcBetween_unitInterval hA]⟩

/-- Every topological arc is a topological tree. -/
theorem IsTopologicalArc.isTopologicalTree (hX : IsTopologicalArc X) : IsTopologicalTree X :=
  let ⟨h⟩ := hX; isTopologicalTree_unitInterval.of_homeomorph h.symm

/-- Every nontrivial compact real interval `[a, b]` (`a < b`) is a topological tree. -/
theorem isTopologicalTree_Icc {a b : ℝ} (hab : a < b) : IsTopologicalTree (Icc a b) :=
  (isTopologicalArc_Icc hab).isTopologicalTree

/-- Positive non-vacuity witness for `IsTopologicalTree` on a `[Nontrivial]` space. -/
theorem exists_nontrivial_isTopologicalTree :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), IsTopologicalTree X :=
  ⟨unitInterval, inferInstance, inferInstance, isTopologicalTree_unitInterval⟩

/-- Negative non-tautology witness for `IsTopologicalTree` on `ℝ`. -/
theorem exists_nontrivial_not_isTopologicalTree :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X), ¬ IsTopologicalTree X := by
  obtain ⟨X, htop, hnt, hnot⟩ := exists_nontrivial_not_isTopologicalGraph
  exact ⟨X, htop, hnt, fun h ↦ hnot h.isTopologicalGraph⟩

end TopologicalTreesFoundation

end TopologicalSpace
