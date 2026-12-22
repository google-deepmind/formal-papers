module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Vertex-Decomposable Simplicial Complexes, Shedding Vertices, and Shellability

Combinatorial theory of shedding vertices, facet adjacency, and pure and non-pure vertex
decomposability for `PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`:
characterization of pure shedding vertices via adjacent facets across the closed star and deletion,
finiteness and relabeling invariance, the pure Wachs shelling recursion
(`IsVertexDecomposable → IsShellable`), link permanence and `1`-skeleton connectivity of shellable
complexes, and positive, negative, and non-pure separation witnesses.

## Main declarations

- `PreAbstractSimplicialComplex.IsSheddingVertex`, `isSheddingVertex_def`, `isSheddingVertex_iff`,
  `IsSheddingVertex.mem_vertices`, `IsSheddingVertex.deletion_ne_bot`,
  `IsSheddingVertex.maximal_of_maximal_deletion`, `IsSheddingVertex.not_isCone`,
  `IsSheddingVertex.map_iff`, `IsPure.deletion_of_isSheddingVertex`.
- `PreAbstractSimplicialComplex.IsFacetAdjacent`, `isFacetAdjacent_def`, `isFacetAdjacent_iff`,
  `IsFacetAdjacent.symm`, `IsFacetAdjacent.ne`, `isFacetAdjacent_iff_exists_insert_erase`,
  `IsPure.isSheddingVertex_iff_forall_isFacetAdjacent`.
- `PreAbstractSimplicialComplex.IsVertexDecomposable`, `IsDecomposingVertex`,
  `isDecomposingVertex_def`, `isDecomposingVertex_iff`, `isVertexDecomposable_iff`,
  `isVertexDecomposable_bot`, `isVertexDecomposable_point`, `isVertexDecomposable_simplexBoundary`,
  `IsVertexDecomposable.finite_faces`, `IsVertexDecomposable.map`, `isVertexDecomposable_map_iff`,
  `AbstractSimplicialComplex.IsVertexDecomposable`, `isVertexDecomposable_def`,
  `toPreAbstractSimplicialComplex_isVertexDecomposable`,
  `AbstractSimplicialComplex.isVertexDecomposable_standardSuccSimplexBoundary`.
- `PreAbstractSimplicialComplex.IsPure.isShellable_of_deletion_of_link`,
  `isShellable_of_isPure_of_isSheddingVertex`, `IsVertexDecomposable.isShellable`,
  `AbstractSimplicialComplex.IsVertexDecomposable.isShellable`, `IsShellable.link`,
  `IsShellable.isConnected`, `IsShellable.oneSkeleton_reachable`,
  `IsShellable.connected_induce_oneSkeleton`, `IsShellable.connected_oneSkeleton`,
  `AbstractSimplicialComplex.IsShellable.isConnected`,
  `AbstractSimplicialComplex.IsShellable.connected_oneSkeleton`.
- `PreAbstractSimplicialComplex.isVertexDecomposable_simplexBoundary_fin_three`,
  `not_isVertexDecomposable_disjointTwoEdges`, `triangleWithPendantEdge`,
  `triangleWithPendantEdge_def`, `mem_triangleWithPendantEdge`,
  `isSheddingVertex_triangleWithPendantEdge`, `isShellable_deletion_triangleWithPendantEdge`,
  `isShellable_link_triangleWithPendantEdge`, `isVertexDecomposable_triangleWithPendantEdge`,
  `not_isPure_triangleWithPendantEdge`, `not_isShellable_triangleWithPendantEdge`.

## References

* Michaela Coleman, Anton Dochtermann, Nathan Geist, Suho Oh, *Completing and extending
  shellings of vertex decomposable complexes*, arXiv:2011.12225 (2020) (source licensed under CC
  BY 4.0).
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### Private combinatorial helpers -/

private lemma exists_maximal_of_card_le {ι : Type*} {M : PreAbstractSimplicialComplex ι} {N : ℕ}
    (hbound : ∀ τ ∈ M, τ.card ≤ N) :
    ∀ k : ℕ, ∀ σ ∈ M, N - σ.card ≤ k → ∃ F : Finset ι, Maximal (· ∈ M) F ∧ σ ⊆ F := by
  intro k
  induction k with
  | zero =>
    intro σ hσ hle
    have hcard : σ.card = N := by have := hbound σ hσ; omega
    refine ⟨σ, ⟨hσ, fun τ hτ hστ ↦ ?_⟩, Finset.Subset.rfl⟩
    exact (Finset.eq_of_subset_of_card_le hστ (by have := hbound τ hτ; omega)).symm.le
  | succ k ih =>
    intro σ hσ hle
    by_cases hmax : Maximal (· ∈ M) σ
    · exact ⟨σ, hmax, Finset.Subset.rfl⟩
    · have hnot : ¬ ∀ τ ∈ M, σ ⊆ τ → τ ⊆ σ := fun h ↦ hmax ⟨hσ, h⟩
      push Not at hnot
      obtain ⟨τ, hτ, hστ, hnotστ⟩ := hnot
      have hlt : σ.card < τ.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hστ, fun heq ↦ hnotστ heq.symm.le⟩)
      obtain ⟨F, hFmax, hτF⟩ := ih τ hτ (by have := hbound τ hτ; omega)
      exact ⟨F, hFmax, hστ.trans hτF⟩

private lemma map_eq_bot_iff_priv {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (f : ι → κ) :
    K.map f = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    refine eq_bot_iff.mpr fun σ hσ ↦ ?_
    have hmem : σ.image f ∈ K.map f := mem_map_iff.mpr ⟨σ, hσ, rfl⟩
    rw [h] at hmem
    exact hmem.elim
  · rintro rfl
    refine eq_bot_iff.mpr fun τ hτ ↦ ?_
    obtain ⟨σ, hσ, -⟩ := mem_map_iff.mp hτ
    exact hσ.elim

private lemma map_injective_priv {ι κ : Type*} [DecidableEq κ]
    (f : ι → κ) (hf : Function.Injective f) :
    Function.Injective (fun K : PreAbstractSimplicialComplex ι ↦ K.map f) := by
  intro K L hKL
  apply SetLike.ext'
  apply (Finset.image_injective hf).image_injective
  exact congrArg (fun P ↦ P.faces) hKL

private lemma maximal_map_image_iff {ι κ : Type*} [DecidableEq κ]
    {L : PreAbstractSimplicialComplex ι} {f : ι → κ} (hf : Function.Injective f) {F : Finset ι} :
    Maximal (· ∈ L.map f) (F.image f) ↔ Maximal (· ∈ L) F := by
  constructor
  · rintro ⟨hFmem, hFmax⟩
    obtain ⟨F', hF'L, heq⟩ := mem_map_iff.mp hFmem
    have hF'eq : F' = F := (Finset.image_inj hf).mp heq
    refine ⟨hF'eq ▸ hF'L, fun G hGL hFG ↦ ?_⟩
    exact (Finset.image_subset_image_iff hf).mp
      (hFmax (mem_map_iff.mpr ⟨G, hGL, rfl⟩) (Finset.image_subset_image hFG))
  · rintro ⟨hFL, hFmax⟩
    refine ⟨mem_map_iff.mpr ⟨F, hFL, rfl⟩, fun G hGL hFG ↦ ?_⟩
    obtain ⟨F', hF'L, rfl⟩ := mem_map_iff.mp hGL
    exact Finset.image_subset_image (hFmax hF'L ((Finset.image_subset_image_iff hf).mp hFG))

private lemma map_link_priv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (K : PreAbstractSimplicialComplex ι) (τ : Finset ι) (f : ι → κ) (hf : Function.Injective f) :
    (link K τ).map f = link (K.map f) (τ.image f) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_map_iff, mem_link_nonempty]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨hne, hdis, hρτ⟩ := mem_link_nonempty.mp hρ
    refine ⟨hne.image f, Finset.disjoint_left.mpr fun _ hx hy ↦ ?_, ?_⟩
    · obtain ⟨_, hxρ, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hyτ, he⟩ := Finset.mem_image.mp hy
      exact Finset.disjoint_left.mp hdis hxρ (hf he.symm ▸ hyτ)
    · rw [← Finset.image_union]
      exact mem_map_iff.mpr ⟨ρ ∪ τ, hρτ, rfl⟩
  · rintro ⟨hne, hdis, hωτ⟩
    obtain ⟨η, hηK, hη⟩ := mem_map_iff.mp hωτ
    obtain ⟨ρ, -, rfl⟩ := Finset.subset_image_iff.mp
      (hη ▸ Finset.subset_union_left : _ ⊆ η.image f)
    have hη_eq : ρ ∪ τ = η := (Finset.image_inj hf).mp (by rw [Finset.image_union, hη])
    refine ⟨ρ, mem_link_nonempty.mpr ⟨Finset.image_nonempty.mp hne, ?_, hη_eq.symm ▸ hηK⟩, rfl⟩
    exact Finset.disjoint_left.mpr fun _ hxρ hxτ ↦
      Finset.disjoint_left.mp hdis (Finset.mem_image_of_mem f hxρ)
        (Finset.mem_image_of_mem f hxτ)

private lemma finite_faces_of_deletion_of_link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hdel : (deletion K σ).faces.Finite) (hlk : (link K σ).faces.Finite) :
    K.faces.Finite := by
  have hstar : (closedStar K σ).faces.Finite := finite_faces_closedStar_iff.mpr hlk
  rw [← closedStar_sup_deletion (K := K) (σ := σ)]
  exact hstar.union hdel

private lemma eq_simplex_of_map_eq_simplex {ι κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {W : Finset κ} (f : ι → κ) (hf : Function.Injective f)
    (heq : simplex W = K.map f) : ∃ V : Finset ι, K = simplex V := by
  rcases W.eq_empty_or_nonempty with rfl | hW
  · rw [simplex_empty, eq_comm, map_eq_bot_iff_priv] at heq
    exact ⟨∅, heq.trans simplex_empty.symm⟩
  · obtain ⟨V, _, hVW⟩ := mem_map_iff.mp (heq ▸ self_mem_simplex.mpr hW)
    refine ⟨V, map_injective_priv f hf ?_⟩
    dsimp only
    rw [map_simplex, hVW, heq]

/-! ### 1. Shedding vertices and facet adjacency -/

section SheddingVertices

variable {ι : Type*}

/-- A vertex `v` is a **shedding vertex** of `K` if `v ∈ K.vertices`, `deletion K {v} ≠ ⊥`, and
every maximal face of `deletion K {v}` is also a maximal face of `K`. -/
def IsSheddingVertex (K : PreAbstractSimplicialComplex ι) (v : ι) : Prop :=
  v ∈ K.vertices ∧ deletion K {v} ≠ ⊥ ∧
    ∀ F : Finset ι, Maximal (· ∈ deletion K {v}) F → Maximal (· ∈ K) F

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsSheddingVertex`. -/
theorem isSheddingVertex_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    K.IsSheddingVertex v ↔ v ∈ K.vertices ∧ deletion K {v} ≠ ⊥ ∧
      ∀ F : Finset ι, Maximal (· ∈ deletion K {v}) F → Maximal (· ∈ K) F := by rfl

/-- Characterization of `K.IsSheddingVertex v`. -/
@[simp, grind =]
theorem isSheddingVertex_iff {K : PreAbstractSimplicialComplex ι} {v : ι} :
    K.IsSheddingVertex v ↔ v ∈ K.vertices ∧ deletion K {v} ≠ ⊥ ∧
      ∀ F : Finset ι, Maximal (· ∈ deletion K {v}) F → Maximal (· ∈ K) F := by rfl

/-- Every shedding vertex of `K` is an active vertex of `K`. -/
theorem IsSheddingVertex.mem_vertices {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : K.IsSheddingVertex v) : v ∈ K.vertices := hv.1

/-- Deleting a shedding vertex leaves a nonvoid precomplex. -/
theorem IsSheddingVertex.deletion_ne_bot {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : K.IsSheddingVertex v) : deletion K {v} ≠ ⊥ := hv.2.1

/-- Every maximal face of `deletion K {v}` at a shedding vertex `v` is maximal in `K`. -/
theorem IsSheddingVertex.maximal_of_maximal_deletion {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : K.IsSheddingVertex v) {F : Finset ι} (hF : Maximal (· ∈ deletion K {v}) F) :
    Maximal (· ∈ K) F := hv.2.2 F hF

/-- On a complex with finitely many faces, a shedding vertex cannot be a cone apex. -/
theorem IsSheddingVertex.not_isCone [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hv : K.IsSheddingVertex v) (hK : K.faces.Finite) : ¬ K.IsCone v := by
  intro hcone
  obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hv.deletion_ne_bot)
  obtain ⟨F, _, hFmax⟩ := (hK.subset deletion_le).exists_le_maximal hσ
  have hFK : Maximal (· ∈ K) F := hv.maximal_of_maximal_deletion hFmax
  obtain ⟨hFKmem, hvF⟩ := mem_deletion.mp hFmax.prop
  have hvmem : v ∈ F := hFK.2 (hcone.insert_mem hFKmem) (Finset.subset_insert v F)
    (Finset.mem_insert_self v F)
  exact hvF (Finset.singleton_subset_iff.mpr hvmem)

/-- Injective vertex relabeling preserves and reflects shedding vertices. -/
theorem IsSheddingVertex.map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} {v : ι} (f : ι ↪ κ) :
    (K.map f).IsSheddingVertex (f v) ↔ K.IsSheddingVertex v := by
  have hdel : deletion (K.map f) ({f v} : Finset κ) = (deletion K {v}).map f := by
    rw [← Finset.image_singleton, ← map_deletion f f.injective]
  have hv_iff : f v ∈ (K.map f).vertices ↔ v ∈ K.vertices := by
    rw [PreAbstractSimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_vertices,
      mem_map_iff]
    constructor
    · rintro ⟨σ, hσ, hσfv⟩
      rw [← Finset.image_singleton] at hσfv
      exact (Finset.image_inj f.injective).mp hσfv ▸ hσ
    · exact fun hvK ↦ ⟨{v}, hvK, by simp⟩
  have hne_iff : deletion (K.map f) {f v} ≠ ⊥ ↔ deletion K {v} ≠ ⊥ := by
    rw [hdel, ne_eq, ne_eq, map_eq_bot_iff_priv]
  have hmax_iff :
      (∀ G : Finset κ, Maximal (· ∈ deletion (K.map f) {f v}) G → Maximal (· ∈ K.map f) G) ↔
      (∀ F : Finset ι, Maximal (· ∈ deletion K {v}) F → Maximal (· ∈ K) F) := by
    rw [hdel]
    exact ⟨fun h F hF ↦ (maximal_map_image_iff f.injective).mp
        (h (F.image f) ((maximal_map_image_iff f.injective).mpr hF)),
      fun h G hG ↦ let ⟨F, _, hFeq⟩ := mem_map_iff.mp hG.prop
        hFeq ▸ (maximal_map_image_iff f.injective).mpr
          (h F ((maximal_map_image_iff f.injective).mp (hFeq ▸ hG)))⟩
  simp only [isSheddingVertex_iff, hv_iff, hne_iff, hmax_iff]

/-- Deleting a shedding vertex from a pure `d`-complex leaves a pure `d`-complex (no finiteness
assumption required). -/
theorem IsPure.deletion_of_isSheddingVertex {K : PreAbstractSimplicialComplex ι} {d : ℕ} {v : ι}
    (hK : K.IsPure d) (hv : K.IsSheddingVertex v) : (deletion K {v}).IsPure d := by
  refine isPure_iff.mpr fun σ hσ ↦ ?_
  have hbound : ∀ τ ∈ deletion K {v}, τ.card ≤ d + 1 := fun _ hτ ↦ hK.card_le (deletion_le hτ)
  obtain ⟨F, hFmax, hσF⟩ := exists_maximal_of_card_le hbound (d + 1 - σ.card) σ hσ le_rfl
  exact ⟨F, hFmax.prop, hσF, hK.card_eq_of_maximal (hv.maximal_of_maximal_deletion hFmax)⟩

/-- Two `d`-facets `F, G` are **facet-adjacent** (`IsFacetAdjacent d F G`) if both have
cardinality `d + 1` and their intersection has cardinality `d`. -/
def IsFacetAdjacent [DecidableEq ι] (d : ℕ) (F G : Finset ι) : Prop :=
  F.card = d + 1 ∧ G.card = d + 1 ∧ (F ∩ G).card = d

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsFacetAdjacent`. -/
theorem isFacetAdjacent_def [DecidableEq ι] (d : ℕ) (F G : Finset ι) :
    IsFacetAdjacent d F G ↔ F.card = d + 1 ∧ G.card = d + 1 ∧ (F ∩ G).card = d := by rfl

/-- Characterization of `IsFacetAdjacent d F G`. -/
@[simp, grind =]
theorem isFacetAdjacent_iff [DecidableEq ι] {d : ℕ} {F G : Finset ι} :
    IsFacetAdjacent d F G ↔ F.card = d + 1 ∧ G.card = d + 1 ∧ (F ∩ G).card = d := by rfl

/-- Facet adjacency is symmetric. -/
theorem IsFacetAdjacent.symm [DecidableEq ι] {d : ℕ} {F G : Finset ι}
    (h : IsFacetAdjacent d F G) : IsFacetAdjacent d G F := by
  refine isFacetAdjacent_iff.mpr ⟨h.2.1, h.1, ?_⟩
  rw [Finset.inter_comm]
  exact h.2.2

/-- Adjacent `d`-facets are distinct. -/
theorem IsFacetAdjacent.ne [DecidableEq ι] {d : ℕ} {F G : Finset ι}
    (h : IsFacetAdjacent d F G) : F ≠ G := by
  rintro rfl
  have h1 := h.1
  have h2 := h.2.2
  rw [Finset.inter_self] at h2
  omega

/-- Two facets are adjacent in dimension `d` iff `F.card = d + 1` and `G` is obtained from `F` by
replacing one vertex `x ∈ F` with a vertex `y ∉ F`. -/
theorem isFacetAdjacent_iff_exists_insert_erase [DecidableEq ι] {d : ℕ} {F G : Finset ι} :
    IsFacetAdjacent d F G ↔
      F.card = d + 1 ∧ ∃ x ∈ F, ∃ y ∉ F, G = insert y (F.erase x) := by
  constructor
  · rintro ⟨hF, hG, hFG⟩
    have hnot : ¬ F ⊆ G := fun hsub ↦ by
      have := Finset.inter_eq_left.mpr hsub
      rw [this, hF] at hFG; omega
    obtain ⟨x, hxF, hxG⟩ := Finset.not_subset.mp hnot
    have heq_er : F ∩ G = F.erase x := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨Finset.inter_subset_left, fun h ↦ hxG (Finset.mem_inter.mp h).2⟩)
      (by rw [Finset.card_erase_of_mem hxF, hF, hFG]; omega)
    have hnotG : ¬ G ⊆ F := fun hsub ↦ by
      have := Finset.inter_eq_right.mpr hsub
      rw [this, hG] at hFG; omega
    obtain ⟨y, hyG, hyF⟩ := Finset.not_subset.mp hnotG
    have heq_erG : F ∩ G = G.erase y := Finset.eq_of_subset_of_card_le
      (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h ↦ hyF (Finset.mem_inter.mp h).1⟩)
      (by rw [Finset.card_erase_of_mem hyG, hG, hFG]; omega)
    refine ⟨hF, x, hxF, y, hyF, ?_⟩
    rw [← Finset.insert_erase hyG, ← heq_erG, heq_er]
  · rintro ⟨hF, x, hxF, y, hyF, rfl⟩
    have hy_er : y ∉ F.erase x := fun h ↦ hyF (Finset.mem_of_mem_erase h)
    have hG : (insert y (F.erase x)).card = d + 1 := by
      rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hxF, hF]; omega
    have hinter : F ∩ insert y (F.erase x) = F.erase x := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hzF, hz⟩ ↦ hz.elim (fun h ↦ absurd (h ▸ hzF) hyF) id,
        fun hz ↦ ⟨hz.2, Or.inr hz⟩⟩
    refine isFacetAdjacent_iff.mpr ⟨hF, hG, ?_⟩
    rw [hinter, Finset.card_erase_of_mem hxF, hF]; omega

private lemma maximal_closedStar_singleton_iff {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} {F : Finset ι} :
    Maximal (· ∈ closedStar K {v}) F ↔ Maximal (· ∈ K) F ∧ v ∈ F := by
  constructor
  · rintro ⟨hF, hmax⟩
    have hFvK : F ∪ {v} ∈ K := (mem_closedStar.mp hF).2
    have hFv_star : F ∪ {v} ∈ closedStar K {v} := mem_closedStar.mpr ⟨hFvK, by simpa using hFvK⟩
    have hvF : v ∈ F :=
      (hmax hFv_star Finset.subset_union_left)
        (Finset.mem_union_right F (Finset.mem_singleton_self v))
    exact ⟨⟨(mem_closedStar.mp hF).1, fun τ hτK hFτ ↦
      hmax (mem_closedStar.mpr ⟨hτK, by simpa [Finset.insert_eq_of_mem (hFτ hvF)] using hτK⟩) hFτ⟩,
      hvF⟩
  · rintro ⟨⟨hFK, hmax⟩, hvF⟩
    exact ⟨mem_closedStar.mpr ⟨hFK, by simpa [Finset.insert_eq_of_mem hvF] using hFK⟩,
      fun τ hτstar hFτ ↦ hmax (closedStar_le hτstar) hFτ⟩

/-- In a pure `d`-complex `K`, an active vertex `v ∈ K.vertices` is a shedding vertex iff every
facet of `closedStar K {v}` is facet-adjacent to some facet of `deletion K {v}`. Works for all
`d : ℕ` (including `d = 0`) and without finiteness assumptions. -/
theorem IsPure.isSheddingVertex_iff_forall_isFacetAdjacent [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : K.IsPure d) {v : ι}
    (hv : v ∈ K.vertices) :
    K.IsSheddingVertex v ↔
      ∀ F : Finset ι, Maximal (· ∈ closedStar K {v}) F →
        ∃ G : Finset ι, Maximal (· ∈ deletion K {v}) G ∧ IsFacetAdjacent d F G := by
  have hbound : ∀ τ ∈ deletion K {v}, τ.card ≤ d + 1 := fun _ hτ ↦ hK.card_le (deletion_le hτ)
  constructor
  · intro hshed F hF
    obtain ⟨hFK, hvF⟩ := maximal_closedStar_singleton_iff.mp hF
    have hFcard : F.card = d + 1 := hK.card_eq_of_maximal hFK
    cases d with
    | zero =>
      obtain ⟨σ, hσ, -⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hshed.deletion_ne_bot)
      obtain ⟨G, hGmax, -⟩ := exists_maximal_of_card_le hbound (1 - σ.card) σ hσ le_rfl
      have hGcard : G.card = 1 := hK.card_eq_of_maximal (hshed.maximal_of_maximal_deletion hGmax)
      have hvG : v ∉ G := fun h ↦ (mem_deletion.mp hGmax.prop).2 (Finset.singleton_subset_iff.mpr h)
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hFcard
      have hwv : w = v := (Finset.mem_singleton.mp (hw ▸ hvF)).symm
      have hinter : F ∩ G = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
        (hw.trans (congrArg singleton hwv) ▸ Finset.disjoint_singleton_left.mpr hvG)
      exact ⟨G, hGmax, isFacetAdjacent_iff.mpr ⟨hFcard, hGcard, by rw [hinter, Finset.card_empty]⟩⟩
    | succ d' =>
      have her_ne : (F.erase v).Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hvF, hFcard]; omega)
      have her_del : F.erase v ∈ deletion K {v} := mem_deletion.mpr
        ⟨(K.isRelLowerSet_faces hFK.prop).2 (Finset.erase_subset v F) her_ne,
          fun hsub ↦ Finset.notMem_erase v F (hsub (Finset.mem_singleton_self v))⟩
      obtain ⟨G, hGmax, herG⟩ :=
        exists_maximal_of_card_le hbound (d' + 2 - (F.erase v).card) (F.erase v) her_del le_rfl
      have hGcard : G.card = d' + 2 :=
        hK.card_eq_of_maximal (hshed.maximal_of_maximal_deletion hGmax)
      have hvG : v ∉ G := fun h ↦ (mem_deletion.mp hGmax.prop).2 (Finset.singleton_subset_iff.mpr h)
      have hinter : F ∩ G = F.erase v := Finset.Subset.antisymm
        (Finset.subset_erase.mpr
          ⟨Finset.inter_subset_left, fun h ↦ hvG (Finset.mem_inter.mp h).2⟩)
        (Finset.subset_inter (Finset.erase_subset v F) herG)
      refine ⟨G, hGmax, isFacetAdjacent_iff.mpr ⟨hFcard, hGcard, ?_⟩⟩
      rw [hinter, Finset.card_erase_of_mem hvF, hFcard]; omega
  · intro hadj
    have hvK : ({v} : Finset ι) ∈ K := mem_vertices.mp hv
    have hv_star : ({v} : Finset ι) ∈ closedStar K {v} :=
      mem_closedStar.mpr ⟨hvK, by simpa using hvK⟩
    have hstar_bound : ∀ τ ∈ closedStar K {v}, τ.card ≤ d + 1 :=
      fun _ hτ ↦ hK.card_le (closedStar_le hτ)
    have hdel_ne : deletion K {v} ≠ ⊥ := by
      obtain ⟨F₀, hF₀max, -⟩ :=
        exists_maximal_of_card_le hstar_bound (d + 1 - 1) {v} hv_star (by simp)
      obtain ⟨G₀, hG₀max, -⟩ := hadj F₀ hF₀max
      intro hbot
      exact (hbot ▸ hG₀max.prop).elim
    refine isSheddingVertex_iff.mpr ⟨hv, hdel_ne, fun H hHmax ↦ ?_⟩
    obtain ⟨hHK, hvH⟩ := mem_deletion.mp hHmax.prop
    have hvH' : v ∉ H := fun h ↦ hvH (Finset.singleton_subset_iff.mpr h)
    obtain ⟨F, hFK, hHF, hFcard⟩ := hK.exists_coface hHK
    have hFmaxK : Maximal (· ∈ K) F := ⟨hFK, fun τ hτK hFτ ↦
      (Finset.eq_of_subset_of_card_le hFτ (by rw [hFcard]; exact hK.card_le hτK)).symm.le⟩
    by_cases hvF : v ∈ F
    · obtain ⟨G, hGmax, hFGadj⟩ := hadj F (maximal_closedStar_singleton_iff.mpr ⟨hFmaxK, hvF⟩)
      have hvG : v ∉ G := fun h ↦ (mem_deletion.mp hGmax.prop).2 (Finset.singleton_subset_iff.mpr h)
      have hFGeq : F ∩ G = F.erase v := Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr
          ⟨Finset.inter_subset_left, fun h ↦ hvG (Finset.mem_inter.mp h).2⟩)
        (by rw [Finset.card_erase_of_mem hvF, hFcard, hFGadj.2.2]; omega)
      have hHG : H ⊆ G :=
        (Finset.subset_erase.mpr ⟨hHF, hvH'⟩).trans (hFGeq ▸ Finset.inter_subset_right)
      have hHeqG : H = G := Finset.Subset.antisymm hHG (hHmax.2 hGmax.prop hHG)
      exact ⟨hHK, fun τ hτK hHτ ↦
        (Finset.eq_of_subset_of_card_le hHτ
          (by rw [hHeqG, hFGadj.2.1]; exact hK.card_le hτK)).symm.le⟩
    · have hFdel : F ∈ deletion K {v} :=
        mem_deletion.mpr ⟨hFK, fun hsub ↦ hvF (hsub (Finset.mem_singleton_self v))⟩
      exact (Finset.Subset.antisymm hHF (hHmax.2 hFdel hHF)) ▸ hFmaxK

end SheddingVertices

/-! ### 2. Vertex decomposability -/

section VertexDecomposable

variable {ι : Type*} [DecidableEq ι]

/-- A simplicial precomplex `K` is **vertex decomposable** if either `K = simplex V` for some
finset `V` (including `⊥ = simplex ∅`), or `K` has a shedding vertex `v` whose deletion
`deletion K {v}` and link `link K {v}` are both vertex decomposable. -/
inductive IsVertexDecomposable : PreAbstractSimplicialComplex ι → Prop
  | simplex (V : Finset ι) : IsVertexDecomposable (_root_.PreAbstractSimplicialComplex.simplex V)
  | step (K : PreAbstractSimplicialComplex ι) (v : ι) :
      K.IsSheddingVertex v →
      IsVertexDecomposable (deletion K {v}) →
      IsVertexDecomposable (link K {v}) →
      IsVertexDecomposable K

/-- `v` is a **decomposing vertex** of `K` if `v` is a shedding vertex of `K` and both
`deletion K {v}` and `link K {v}` are vertex decomposable. -/
def IsDecomposingVertex (K : PreAbstractSimplicialComplex ι) (v : ι) : Prop :=
  K.IsSheddingVertex v ∧ IsVertexDecomposable (deletion K {v}) ∧ IsVertexDecomposable (link K {v})

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsDecomposingVertex`. -/
theorem isDecomposingVertex_def (K : PreAbstractSimplicialComplex ι) (v : ι) :
    K.IsDecomposingVertex v ↔ K.IsSheddingVertex v ∧
      IsVertexDecomposable (deletion K {v}) ∧ IsVertexDecomposable (link K {v}) := by rfl

/-- Characterization of `K.IsDecomposingVertex v`. -/
@[simp, grind =]
theorem isDecomposingVertex_iff {K : PreAbstractSimplicialComplex ι} {v : ι} :
    K.IsDecomposingVertex v ↔ K.IsSheddingVertex v ∧
      IsVertexDecomposable (deletion K {v}) ∧ IsVertexDecomposable (link K {v}) := by rfl

/-- Recursive characterization of `K.IsVertexDecomposable`: either `K` is a simplex `simplex V` or
`K` admits a decomposing vertex `v`. -/
theorem isVertexDecomposable_iff {K : PreAbstractSimplicialComplex ι} :
    K.IsVertexDecomposable ↔
      (∃ V : Finset ι, K = simplex V) ∨ ∃ v : ι, K.IsDecomposingVertex v := by
  constructor
  · intro h
    cases h with
    | simplex V => exact Or.inl ⟨V, rfl⟩
    | step K v hv hdel hlk => exact Or.inr ⟨v, hv, hdel, hlk⟩
  · rintro (⟨V, rfl⟩ | ⟨v, hv, hdel, hlk⟩)
    · exact IsVertexDecomposable.simplex V
    · exact IsVertexDecomposable.step K v hv hdel hlk

/-- The void precomplex `⊥` is vertex decomposable. -/
@[simp]
theorem isVertexDecomposable_bot : (⊥ : PreAbstractSimplicialComplex ι).IsVertexDecomposable := by
  rw [← simplex_empty]
  exact IsVertexDecomposable.simplex ∅

/-- Every single-vertex precomplex `point v` is vertex decomposable. -/
@[simp]
theorem isVertexDecomposable_point (v : ι) : (point v).IsVertexDecomposable := by
  rw [← simplex_singleton]
  exact IsVertexDecomposable.simplex {v}

private lemma deletion_simplexBoundary_insert {V : Finset ι} {v : ι} (hv : v ∉ V) :
    deletion (simplexBoundary (insert v V)) {v} = simplex V := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_deletion, mem_simplexBoundary, mem_simplex, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨⟨hne, hssub⟩, hvσ⟩
    refine ⟨hne, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (hssub.subset hx) with rfl | hxV
    · exact absurd hx hvσ
    · exact hxV
  · rintro ⟨hne, hσV⟩
    have hvσ : v ∉ σ := fun h ↦ hv (hσV h)
    refine ⟨⟨hne, Finset.ssubset_iff_subset_ne.mpr
      ⟨hσV.trans (Finset.subset_insert v V), fun h ↦ hvσ (h ▸ Finset.mem_insert_self v V)⟩⟩, hvσ⟩

/-- The boundary `simplexBoundary V` of any finite simplex is vertex decomposable. -/
theorem isVertexDecomposable_simplexBoundary (V : Finset ι) :
    (simplexBoundary V).IsVertexDecomposable := by
  induction V using Finset.induction with
  | empty =>
    rw [simplexBoundary_empty]
    exact isVertexDecomposable_bot
  | @insert v W hvW ih =>
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · have hsing : insert v (∅ : Finset ι) = {v} := rfl
      rw [hsing, simplexBoundary_singleton]
      exact isVertexDecomposable_bot
    · have hv_vert : v ∈ (simplexBoundary (insert v W)).vertices := by
        rw [mem_vertices, singleton_mem_simplexBoundary]
        refine ⟨Finset.mem_insert_self v W, fun heq ↦ ?_⟩
        obtain ⟨w, hw⟩ := hWne
        exact hvW (Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem hw) ▸ hw)
      have hdel : deletion (simplexBoundary (insert v W)) {v} = simplex W :=
        deletion_simplexBoundary_insert hvW
      have hlk : link (simplexBoundary (insert v W)) {v} = simplexBoundary W := by
        rw [link_simplexBoundary (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v W)),
          Finset.sdiff_singleton_eq_erase, Finset.erase_insert hvW]
      have hshed : (simplexBoundary (insert v W)).IsSheddingVertex v := by
        refine isSheddingVertex_iff.mpr ⟨hv_vert, ?_, fun F hF ↦ ?_⟩
        · rw [hdel]
          intro hbot
          exact (hbot ▸ self_mem_simplex.mpr hWne).elim
        · rw [hdel] at hF
          have hFW : F = W := Finset.Subset.antisymm (mem_simplex.mp hF.prop).2
            (hF.2 (self_mem_simplex.mpr hWne) (mem_simplex.mp hF.prop).2)
          subst F
          have hWK : W ∈ simplexBoundary (insert v W) :=
            deletion_le (hdel.symm ▸ self_mem_simplex.mpr hWne)
          refine ⟨hWK, fun τ hτ hWτ ↦ ?_⟩
          have hcardW : W.card + 1 = (insert v W).card :=
            (Finset.card_insert_of_notMem hvW).symm
          have hcardτ : τ.card ≤ W.card := by
            have := Finset.card_lt_card (mem_simplexBoundary.mp hτ).2; omega
          exact (Finset.eq_of_subset_of_card_le hWτ hcardτ).symm.le
      exact IsVertexDecomposable.step (simplexBoundary (insert v W)) v hshed
        (hdel ▸ IsVertexDecomposable.simplex W) (hlk ▸ ih)

/-- Every vertex-decomposable precomplex has finitely many faces. -/
theorem IsVertexDecomposable.finite_faces {K : PreAbstractSimplicialComplex ι}
    (hK : K.IsVertexDecomposable) : K.faces.Finite := by
  induction hK with
  | simplex V => exact finite_faces_simplex V
  | step _ _ _ _ _ ih_del ih_lk => exact finite_faces_of_deletion_of_link ih_del ih_lk

/-- Injective vertex relabeling preserves vertex decomposability. -/
theorem IsVertexDecomposable.map {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (hK : K.IsVertexDecomposable) (f : ι ↪ κ) :
    (K.map f).IsVertexDecomposable := by
  induction hK with
  | simplex V =>
    rw [map_simplex]
    exact IsVertexDecomposable.simplex (V.image f)
  | step K v hv _ _ ih_del ih_lk =>
    have hv' : (K.map f).IsSheddingVertex (f v) := (IsSheddingVertex.map_iff f).mpr hv
    have hdel : deletion (K.map f) {f v} = (deletion K {v}).map f := by
      rw [← Finset.image_singleton, ← map_deletion f f.injective]
    have hlk : link (K.map f) {f v} = (link K {v}).map f := by
      rw [← Finset.image_singleton, map_link_priv K {v} f f.injective]
    exact IsVertexDecomposable.step (K.map f) (f v) hv' (hdel ▸ ih_del) (hlk ▸ ih_lk)

/-- Injective vertex relabeling preserves and reflects vertex decomposability. -/
theorem isVertexDecomposable_map_iff {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex ι} (f : ι ↪ κ) :
    (K.map f).IsVertexDecomposable ↔ K.IsVertexDecomposable := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  suffices ∀ L : PreAbstractSimplicialComplex κ, L.IsVertexDecomposable →
      ∀ M : PreAbstractSimplicialComplex ι, L = M.map f → M.IsVertexDecomposable from
    this (K.map f) h K rfl
  intro L hL
  induction hL with
  | simplex W =>
    intro M heq
    obtain ⟨V, rfl⟩ := eq_simplex_of_map_eq_simplex f f.injective heq
    exact IsVertexDecomposable.simplex V
  | step L w hw _ _ ih_del ih_lk =>
    intro M rfl
    obtain ⟨σ, hσM, hσw⟩ := mem_map_iff.mp (mem_vertices.mp hw.mem_vertices)
    obtain ⟨v, hvσ⟩ := (M.isRelLowerSet_faces hσM).1
    have hfv : f v = w := by
      have : f v ∈ σ.image f := Finset.mem_image_of_mem f hvσ
      rw [hσw, Finset.mem_singleton] at this
      exact this
    subst hfv
    have hvM : M.IsSheddingVertex v := (IsSheddingVertex.map_iff f).mp hw
    have hdel : deletion (M.map f) {f v} = (deletion M {v}).map f := by
      rw [← Finset.image_singleton, ← map_deletion f f.injective]
    have hlk : link (M.map f) {f v} = (link M {v}).map f := by
      rw [← Finset.image_singleton, map_link_priv M {v} f f.injective]
    exact IsVertexDecomposable.step M v hvM (ih_del (deletion M {v}) hdel)
      (ih_lk (link M {v}) hlk)

end VertexDecomposable

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- An abstract simplicial complex `K` is **vertex decomposable** if its underlying simplicial
precomplex is vertex decomposable. -/
def IsVertexDecomposable (K : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.IsVertexDecomposable

/-- Definitional characterization of `AbstractSimplicialComplex.IsVertexDecomposable`. -/
theorem isVertexDecomposable_def (K : AbstractSimplicialComplex ι) :
    K.IsVertexDecomposable ↔ K.toPreAbstractSimplicialComplex.IsVertexDecomposable := by rfl

/-- The underlying precomplex of `K` is vertex decomposable iff `K` is. -/
@[simp, grind =]
theorem toPreAbstractSimplicialComplex_isVertexDecomposable (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.IsVertexDecomposable ↔ K.IsVertexDecomposable := by rfl

/-- The standard `(d + 1)`-simplex boundary `standardSuccSimplexBoundary d` is vertex
decomposable. -/
theorem isVertexDecomposable_standardSuccSimplexBoundary (d : ℕ) :
    (standardSuccSimplexBoundary d).IsVertexDecomposable := by
  rw [isVertexDecomposable_def, standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
  exact PreAbstractSimplicialComplex.isVertexDecomposable_simplexBoundary _

end AbstractSimplicialComplex

/-! ### 3. Pure Wachs Lemma 6, Vertex Decomposable → Shellable, Links, and Connectivity -/

namespace PreAbstractSimplicialComplex
section PureShellingTransfer

private def concatFacets {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin (m₁ + m₂)) : Finset ι :=
  if h : i.val < m₁ then F₁ ⟨i.val, h⟩ else F₂ ⟨i.val - m₁, by omega⟩

private lemma concatFacets_of_lt {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) {i : Fin (m₁ + m₂)} (hi : i.val < m₁) :
    concatFacets F₁ F₂ i = F₁ ⟨i.val, hi⟩ := by
  rw [concatFacets]; split_ifs; rfl

private lemma concatFacets_of_not_lt {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) {i : Fin (m₁ + m₂)} (hi : ¬ i.val < m₁) :
    concatFacets F₁ F₂ i = F₂ ⟨i.val - m₁, by omega⟩ := by
  rw [concatFacets]; split_ifs; rfl

private lemma concatFacets_left {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (i : Fin m₁) :
    concatFacets F₁ F₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ = F₁ i :=
  concatFacets_of_lt F₁ F₂ i.isLt

private lemma concatFacets_right {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) (j : Fin m₂) :
    concatFacets F₁ F₂ ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩ = F₂ j :=
  (concatFacets_of_not_lt F₁ F₂ (Nat.not_lt.mpr (Nat.le_add_right m₁ j.val))).trans
    (congrArg F₂ (Fin.ext (Nat.add_sub_cancel_left m₁ j.val)))

private lemma ofFacets_concatFacets {ι : Type*} {m₁ m₂ : ℕ}
    (F₁ : Fin m₁ → Finset ι) (F₂ : Fin m₂ → Finset ι) :
    ofFacets (concatFacets F₁ F₂) = ofFacets F₁ ⊔ ofFacets F₂ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_sup, mem_ofFacets_iff, mem_ofFacets_iff, mem_ofFacets_iff]
  constructor
  · rintro ⟨hne, i, hσi⟩
    by_cases hi : i.val < m₁
    · exact Or.inl ⟨hne, ⟨i.val, hi⟩, concatFacets_of_lt F₁ F₂ hi ▸ hσi⟩
    · exact Or.inr ⟨hne, ⟨i.val - m₁, by omega⟩, concatFacets_of_not_lt F₁ F₂ hi ▸ hσi⟩
  · rintro (⟨hne, i, hσi⟩ | ⟨hne, j, hσj⟩)
    · exact ⟨hne, ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩,
        by rwa [concatFacets_left]⟩
    · exact ⟨hne, ⟨m₁ + j.val, Nat.add_lt_add_left j.isLt m₁⟩, by rwa [concatFacets_right]⟩

private lemma isShellingOrder_concatFacets {ι : Type*} [DecidableEq ι] {d m₁ m₂ : ℕ}
    {F₁ : Fin m₁ → Finset ι} {F₂ : Fin m₂ → Finset ι}
    (hF₁ : IsShellingOrder d F₁) (hF₂ : IsShellingOrder d F₂)
    (hcross : ∀ (i : Fin m₁) (j : Fin m₂), ∃ (k : Fin m₁) (x : ι),
      x ∈ F₂ j ∧ F₁ i ∩ F₂ j ⊆ F₁ k ∩ F₂ j ∧ F₁ k ∩ F₂ j = (F₂ j).erase x) :
    IsShellingOrder d (concatFacets F₁ F₂) := by
  refine isShellingOrder_iff_finset.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i.val < m₁
    · rw [concatFacets_of_lt _ _ hi]; exact (isShellingOrder_iff.mp hF₁).1 ⟨i.val, hi⟩
    · rw [concatFacets_of_not_lt _ _ hi]; exact (isShellingOrder_iff.mp hF₂).1 ⟨i.val -
        m₁, by omega⟩
  · by_cases hj : j.val < m₁
    · have hi : i.val < m₁ := Nat.lt_trans hij hj
      obtain ⟨k, x, hkj, hxj, hsub, hker⟩ :=
        (isShellingOrder_iff_finset.mp hF₁).2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩, x, hkj, ?_, ?_, ?_⟩
      · rw [concatFacets_of_lt _ _ hj]; exact hxj
      · rw [concatFacets_of_lt _ _ hi, concatFacets_of_lt _ _ hj, concatFacets_left]; exact hsub
      · rw [concatFacets_of_lt _ _ hj, concatFacets_left]; exact hker
    · by_cases hi : i.val < m₁
      · obtain ⟨k, x, hxj, hsub, hker⟩ := hcross ⟨i.val, hi⟩ ⟨j.val - m₁, by omega⟩
        refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩, x,
          Nat.lt_of_lt_of_le k.isLt (Nat.not_lt.mp hj), ?_, ?_, ?_⟩
        · rw [concatFacets_of_not_lt _ _ hj]; exact hxj
        · rw [concatFacets_of_lt _ _ hi, concatFacets_of_not_lt _ _ hj, concatFacets_left]
          exact hsub
        · rw [concatFacets_of_not_lt _ _ hj, concatFacets_left]; exact hker
      · have hij' : (⟨i.val - m₁, by omega⟩ : Fin m₂) < ⟨j.val - m₁, by omega⟩ :=
          Nat.sub_lt_sub_right (Nat.not_lt.mp hi) hij
        obtain ⟨k, x, hkj, hxj, hsub, hker⟩ :=
          (isShellingOrder_iff_finset.mp hF₂).2 ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩ hij'
        refine ⟨⟨m₁ + k.val, Nat.add_lt_add_left k.isLt m₁⟩, x,
          by change m₁ + k.val < j.val; have : k.val < j.val - m₁ := hkj; omega, ?_, ?_, ?_⟩
        · rw [concatFacets_of_not_lt _ _ hj]; exact hxj
        · rw [concatFacets_of_not_lt _ _ hi, concatFacets_of_not_lt _ _ hj, concatFacets_right]
          exact hsub
        · rw [concatFacets_of_not_lt _ _ hj, concatFacets_right]; exact hker

private lemma isShellable_bot_priv {ι : Type*} (d : ℕ) :
    (⊥ : PreAbstractSimplicialComplex ι).IsShellable d :=
  isShellable_iff.mpr ⟨0, Fin.elim0, isShellingOrder_iff.mpr ⟨fun j ↦ j.elim0, fun i ↦ i.elim0⟩,
    (ofFacets_zero _).symm⟩

private lemma isShellable_simplex_of_card {ι : Type*} {V : Finset ι} {d : ℕ}
    (hV : V.card = d + 1) : (simplex V).IsShellable d :=
  isShellable_iff.mpr ⟨1, fun _ ↦ V,
    isShellingOrder_iff.mpr ⟨fun _ ↦ hV, fun i j hij ↦ by omega⟩, (ofFacets_singleton V).symm⟩

private lemma isShellable_of_isPure_simplex {ι : Type*} {V : Finset ι} {d : ℕ}
    (hp : (simplex V).IsPure d) : (simplex V).IsShellable d := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · rw [simplex_empty]; exact isShellable_bot_priv d
  · obtain ⟨τ, hτ, hVτ, hτcard⟩ := isPure_iff.mp hp V (self_mem_simplex.mpr hV)
    exact isShellable_simplex_of_card
      ((Finset.Subset.antisymm hVτ (mem_simplex.mp hτ).2) ▸ hτcard)

private lemma shelling_cross_of_deletion {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F B : Finset ι} {d m₁ : ℕ}
    {G : Fin m₁ → Finset ι} (hd : 1 ≤ d) (hGcard : ∀ i : Fin m₁, (G i).card = d + 1)
    (hKdel : deletion K F = ofFacets G) (hFB : F ⊆ B) (hBK : B ∈ K) (hBcard : B.card = d + 1)
    (i : Fin m₁) :
    ∃ (k : Fin m₁) (x : ι), x ∈ B ∧ G i ∩ B ⊆ G k ∩ B ∧ G k ∩ B = B.erase x := by
  have hGmem : ∀ q : Fin m₁, G q ∈ deletion K F := fun q ↦ by
    rw [hKdel]
    exact mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by rw [hGcard q]; omega), q, Finset.Subset.rfl⟩
  have hnotF : ∀ q : Fin m₁, ¬ F ⊆ G q := fun q ↦ (mem_deletion.mp (hGmem q)).2
  obtain ⟨x, hxF, hxGi⟩ := Finset.not_subset.mp (hnotF i)
  have hxB : x ∈ B := hFB hxF
  have hBer_ne : (B.erase x).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxB, hBcard]; omega)
  have hBer_del : B.erase x ∈ deletion K F := mem_deletion.mpr
    ⟨(K.isRelLowerSet_faces hBK).2 (Finset.erase_subset x B) hBer_ne,
      fun hsub ↦ Finset.notMem_erase x B (hsub hxF)⟩
  rw [hKdel] at hBer_del
  obtain ⟨-, k, hk⟩ := mem_ofFacets_iff.mp hBer_del
  have hxk : x ∉ G k := fun hxk ↦ hnotF k fun y hyF ↦ by
    by_cases hyx : y = x
    · exact hyx ▸ hxk
    · exact hk (Finset.mem_erase.mpr ⟨hyx, hFB hyF⟩)
  have hker : G k ∩ B = B.erase x := Finset.Subset.antisymm
    (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h ↦ hxk (Finset.mem_inter.mp h).1⟩)
    (Finset.subset_inter hk (Finset.erase_subset x B))
  refine ⟨k, x, hxB, ?_, hker⟩
  rw [hker]
  exact Finset.subset_erase.mpr ⟨Finset.inter_subset_right, fun h ↦ hxGi (Finset.mem_inter.mp h).1⟩

/-- **Generalized pure Wachs Lemma 6**: if `K` is pure of dimension `d`, `F ∈ K`,
`deletion K F` is shellable of dimension `d`, and `link K F` is shellable of dimension
`d - F.card`, then `K` is shellable of dimension `d`. -/
theorem IsPure.isShellable_of_deletion_of_link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} {F : Finset ι}
    (hK : K.IsPure d) (hF : F ∈ K) (hdel : (deletion K F).IsShellable d)
    (hlk : (PreAbstractSimplicialComplex.link K F).IsShellable (d - F.card)) :
    K.IsShellable d := by
  obtain ⟨m₁, G, hG, hdel_eq⟩ := isShellable_iff.mp hdel
  have hGcard : ∀ q : Fin m₁, (G q).card = d + 1 := (isShellingOrder_iff.mp hG).1
  have hFpos : 1 ≤ F.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hF).1
  have hFcard : F.card ≤ d + 1 := hK.card_le hF
  by_cases hfull : F.card = d + 1
  · let F₂ : Fin 1 → Finset ι := fun _ ↦ F
    have hF₂ : IsShellingOrder d F₂ :=
      isShellingOrder_iff.mpr ⟨fun _ ↦ hfull, fun i j hij ↦ by omega⟩
    have hcross : ∀ (i : Fin m₁) (j : Fin 1), ∃ (k : Fin m₁) (x : ι),
        x ∈ F₂ j ∧ G i ∩ F₂ j ⊆ G k ∩ F₂ j ∧ G k ∩ F₂ j = (F₂ j).erase x := by
      intro i j
      cases d with
      | zero =>
        have hGi_del : G i ∈ deletion K F := hdel_eq.symm ▸ mem_ofFacets_iff.mpr
          ⟨Finset.card_pos.mp (by rw [hGcard i]; omega), i, Finset.Subset.rfl⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hfull
        have hxGi : x ∉ G i := fun hmem ↦
          (mem_deletion.mp hGi_del).2 (by rw [hx]; simpa using hmem)
        refine ⟨i, x, by simp [F₂, hx], Finset.Subset.rfl, ?_⟩
        rw [show (F₂ j).erase x = ∅ by simp [F₂, hx], Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyF : y ∈ F := (Finset.mem_inter.mp hy).2
        rw [hx, Finset.mem_singleton] at hyF
        exact hxGi (hyF ▸ (Finset.mem_inter.mp hy).1)
      | succ d'' =>
        exact shelling_cross_of_deletion (Nat.le_add_left 1 d'') hGcard hdel_eq
          Finset.Subset.rfl hF hfull i
    refine isShellable_iff.mpr
      ⟨m₁ + 1, concatFacets G F₂, isShellingOrder_concatFacets hG hF₂ hcross, ?_⟩
    rw [ofFacets_concatFacets, ← hdel_eq, ofFacets_singleton]
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_sup, mem_deletion, mem_simplex]
    constructor
    · intro hσ
      by_cases hFσ : F ⊆ σ
      · exact Or.inr ⟨(K.isRelLowerSet_faces hσ).1,
          (Finset.eq_of_subset_of_card_le hFσ (by rw [hfull]; exact hK.card_le hσ)).symm.le⟩
      · exact Or.inl ⟨hσ, hFσ⟩
    · rintro (⟨hσ, -⟩ | ⟨hσne, hσF⟩)
      · exact hσ
      · exact (K.isRelLowerSet_faces hF).2 hσF hσne
  · have hFle : F.card ≤ d := by omega
    have hdpos : 1 ≤ d := hFpos.trans hFle
    obtain ⟨m₂, H, hH, hlk_eq⟩ := isShellable_iff.mp hlk
    have hHcard : ∀ j : Fin m₂, (H j).card = d - F.card + 1 := (isShellingOrder_iff.mp hH).1
    have hH_mem : ∀ j : Fin m₂, H j ∈ PreAbstractSimplicialComplex.link K F := fun j ↦
      hlk_eq.symm ▸ mem_ofFacets_iff.mpr
        ⟨Finset.card_pos.mp (by rw [hHcard j]; omega), j, Finset.Subset.rfl⟩
    have hH_disj : ∀ j : Fin m₂, Disjoint (H j) F :=
      fun j ↦ (mem_link_nonempty.mp (hH_mem j)).2.1
    let F₂ : Fin m₂ → Finset ι := fun j ↦ H j ∪ F
    have hF₂ : IsShellingOrder d F₂ := by
      refine isShellingOrder_iff_finset.mpr ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · rw [Finset.card_union_of_disjoint (hH_disj j), hHcard j]; omega
      · obtain ⟨k, x, hkj, hxj, hsub, hker⟩ := (isShellingOrder_iff_finset.mp hH).2 i j hij
        have hxF : x ∉ F := Finset.disjoint_left.mp (hH_disj j) hxj
        refine ⟨k, x, hkj, Finset.mem_union_left F hxj, fun y hy ↦ ?_, ?_⟩
        · rcases Finset.mem_inter.mp hy with ⟨hyi, hyj⟩
          rcases Finset.mem_union.mp hyi with hyi' | hyF
          · rcases Finset.mem_union.mp hyj with hyj' | hyF
            · have hyk := Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hyi', hyj'⟩))
              exact Finset.mem_inter.mpr
                ⟨Finset.mem_union_left F hyk.1, Finset.mem_union_left F hyk.2⟩
            · exact Finset.mem_inter.mpr
                ⟨Finset.mem_union_right _ hyF, Finset.mem_union_right _ hyF⟩
          · exact Finset.mem_inter.mpr
              ⟨Finset.mem_union_right _ hyF, Finset.mem_union_right _ hyF⟩
        · ext y
          simp only [F₂, Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro ⟨hyk | hyF, hyj | hyF'⟩
            · have hyer := Finset.mem_erase.mp (hker ▸ Finset.mem_inter.mpr ⟨hyk, hyj⟩)
              exact ⟨hyer.1, Or.inl hyer.2⟩
            · exact ⟨fun h ↦ hxF (h ▸ hyF'), Or.inr hyF'⟩
            · exact ⟨fun h ↦ hxF (h ▸ hyF), Or.inr hyF⟩
            · exact ⟨fun h ↦ hxF (h ▸ hyF), Or.inr hyF⟩
          · rintro ⟨hyx, hyj | hyF⟩
            · have hyint := Finset.mem_inter.mp (hker ▸ Finset.mem_erase.mpr ⟨hyx, hyj⟩)
              exact ⟨Or.inl hyint.1, Or.inl hyint.2⟩
            · exact ⟨Or.inr hyF, Or.inr hyF⟩
    have hcross : ∀ (i : Fin m₁) (j : Fin m₂), ∃ (k : Fin m₁) (x : ι),
        x ∈ F₂ j ∧ G i ∩ F₂ j ⊆ G k ∩ F₂ j ∧ G k ∩ F₂ j = (F₂ j).erase x := fun i j ↦
      shelling_cross_of_deletion hdpos hGcard hdel_eq Finset.subset_union_right
        (mem_link_nonempty.mp (hH_mem j)).2.2 ((isShellingOrder_iff.mp hF₂).1 j) i
    refine isShellable_iff.mpr
      ⟨m₁ + m₂, concatFacets G F₂, isShellingOrder_concatFacets hG hF₂ hcross, ?_⟩
    rw [ofFacets_concatFacets, ← hdel_eq]
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_sup, mem_deletion, mem_ofFacets_iff]
    constructor
    · intro hσ
      by_cases hFσ : F ⊆ σ
      · obtain ⟨τ, hτK, hστ, hτcard⟩ := isPure_iff.mp hK σ hσ
        have hFτ : F ⊆ τ := hFσ.trans hστ
        have hdiff_ne : (τ \ F).Nonempty :=
          Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hFτ, hτcard]; omega)
        have hdiff_lk : τ \ F ∈ PreAbstractSimplicialComplex.link K F := mem_link_nonempty.mpr
          ⟨hdiff_ne, Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2,
            by rwa [Finset.sdiff_union_of_subset hFτ]⟩
        rw [hlk_eq, mem_ofFacets_iff] at hdiff_lk
        obtain ⟨-, j, hj⟩ := hdiff_lk
        refine Or.inr ⟨(K.isRelLowerSet_faces hσ).1, j, hστ.trans ?_⟩
        rw [← Finset.sdiff_union_of_subset hFτ]
        exact Finset.union_subset_union hj Finset.Subset.rfl
      · exact Or.inl ⟨hσ, hFσ⟩
    · rintro (⟨hσ, -⟩ | ⟨hσne, j, hσj⟩)
      · exact hσ
      · exact (K.isRelLowerSet_faces (mem_link_nonempty.mp (hH_mem j)).2.2).2 hσj hσne

/-- **Pure Wachs Lemma 6**: if `K` is pure of dimension `d`, `v` is a shedding vertex of `K`,
`deletion K {v}` is shellable of dimension `d`, and `link K {v}` is shellable of dimension
`d - 1`, then `K` is shellable of dimension `d`. -/
theorem isShellable_of_isPure_of_isSheddingVertex {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} {d : ℕ}
    (hK : K.IsPure d) (hv : K.IsSheddingVertex v)
    (hdel : (deletion K {v}).IsShellable d) (hlk : (link K {v}).IsShellable (d - 1)) :
    K.IsShellable d :=
  hK.isShellable_of_deletion_of_link (mem_vertices.mp hv.mem_vertices) hdel (by simpa using hlk)

/-- Every pure vertex-decomposable precomplex of dimension `d` is shellable of dimension `d`. -/
theorem IsVertexDecomposable.isShellable {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.IsPure d) (hvd : K.IsVertexDecomposable) : K.IsShellable d := by
  induction hvd generalizing d with
  | simplex V => exact isShellable_of_isPure_simplex hK
  | step K v hv _ _ ih_del ih_lk =>
    exact isShellable_of_isPure_of_isSheddingVertex hK hv
      (ih_del (hK.deletion_of_isSheddingVertex hv)) (ih_lk hK.link)

end PureShellingTransfer
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Every pure vertex-decomposable abstract simplicial complex of dimension `d` is shellable of
dimension `d`. -/
theorem IsVertexDecomposable.isShellable {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsPure d) (hvd : K.IsVertexDecomposable) :
    K.IsShellable d := by
  rw [isShellable_def]
  rw [isVertexDecomposable_def] at hvd
  exact hvd.isShellable hK

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex
section ShellableLinkAndConnected

/-- Links of faces in a shellable complex are shellable (Ziegler, Lemma 8.7). -/
theorem IsShellable.link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d) (σ : Finset ι) :
    (PreAbstractSimplicialComplex.link K σ).IsShellable (d - σ.card) := by
  by_cases hσK : σ ∈ K
  · by_cases hfull : σ.card = d + 1
    · rw [(hshell.isPure.link_eq_bot_iff hσK).mpr hfull]
      exact isShellable_bot_priv (d - σ.card)
    · have hle : σ.card ≤ d := by have := hshell.isPure.card_le hσK; omega
      obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
      have hFcard : ∀ j : Fin m, (F j).card = d + 1 := (isShellingOrder_iff.mp hF).1
      let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ σ ⊆ F j
      let e : Fin S.card ↪o Fin m := S.orderEmbOfFin rfl
      have he_mem : ∀ i : Fin S.card, σ ⊆ F (e i) := fun i ↦
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2
      let G : Fin S.card → Finset ι := fun i ↦ F (e i) \ σ
      have hG : IsShellingOrder (d - σ.card) G := by
        refine isShellingOrder_iff_finset.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · rw [Finset.card_sdiff_of_subset (he_mem i), hFcard (e i)]; omega
        · obtain ⟨k₀, x, hk₀j, hxj, hsub, hker⟩ :=
            (isShellingOrder_iff_finset.mp hF).2 (e i) (e j) (e.lt_iff_lt.mpr hij)
          have hσ_inter : σ ⊆ F (e i) ∩ F (e j) := Finset.subset_inter (he_mem i) (he_mem j)
          have hσ_k₀ : σ ⊆ F k₀ := (hσ_inter.trans hsub).trans Finset.inter_subset_left
          have hrange : k₀ ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hσ_k₀⟩)
          obtain ⟨k, hke⟩ := hrange
          have hxσ : x ∉ σ := fun hx ↦
            Finset.notMem_erase x (F (e j)) (hker ▸ (hσ_inter.trans hsub) hx)
          refine ⟨k, x, e.lt_iff_lt.mp (hke ▸ hk₀j), Finset.mem_sdiff.mpr ⟨hxj, hxσ⟩, ?_, ?_⟩
          · intro y hy
            simp only [G, Finset.mem_inter, Finset.mem_sdiff] at hy ⊢
            have hyint := Finset.mem_inter.mp (hke ▸ hsub (Finset.mem_inter.mpr ⟨hy.1.1, hy.2.1⟩))
            exact ⟨⟨hyint.1, hy.1.2⟩, ⟨hyint.2, hy.2.2⟩⟩
          · ext y
            simp only [G, hke, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hyk, hyσ⟩, hyj, -⟩
              have hyer := Finset.mem_erase.mp (hker ▸ Finset.mem_inter.mpr ⟨hyk, hyj⟩)
              exact ⟨hyer.1, hyer.2, hyσ⟩
            · rintro ⟨hyx, hyj, hyσ⟩
              have hyint := Finset.mem_inter.mp (hker ▸ Finset.mem_erase.mpr ⟨hyx, hyj⟩)
              exact ⟨⟨hyint.1, hyσ⟩, hyint.2, hyσ⟩
      refine isShellable_iff.mpr ⟨S.card, G, hG, SetLike.ext fun ρ ↦ ?_⟩
      rw [mem_link_nonempty]
      nth_rw 2 [mem_ofFacets_iff]
      constructor
      · rintro ⟨hρne, hdis, hρσ⟩
        obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hρσ
        have hrange : j ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.subset_union_right.trans hj⟩)
        obtain ⟨i, rfl⟩ := hrange
        exact ⟨hρne, i, Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hj, hdis⟩⟩
      · rintro ⟨hρne, i, hρi⟩
        refine ⟨hρne, Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp (hρi h)).2,
          mem_ofFacets_iff.mpr ⟨hρne.mono Finset.subset_union_left, e i,
            Finset.union_subset (hρi.trans Finset.sdiff_subset) (he_mem i)⟩⟩
  · rcases σ.eq_empty_or_nonempty with rfl | hσne
    · simpa [link_empty] using hshell
    · have hbot : PreAbstractSimplicialComplex.link K σ = ⊥ := eq_bot_iff.mpr fun _ hρ ↦
        hσK ((K.isRelLowerSet_faces (mem_link_nonempty.mp hρ).2.2).2
          Finset.subset_union_right hσne)
      rw [hbot]; exact isShellable_bot_priv (d - σ.card)

private lemma adj_of_mem_facet {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {τ : Finset ι} (hτ : τ ∈ K)
    {u v : ι} (hu : u ∈ τ) (hv : v ∈ τ) : K.Adj u v := by
  rw [adj_iff]
  exact (K.isRelLowerSet_faces hτ).2
    (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)) (Finset.insert_nonempty u {v})

private lemma reflTransGen_symm {ι : Type*} {r : ι → ι → Prop}
    (hsym : ∀ ⦃a b⦄, r a b → r b a) {a b : ι} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.head (hsym hbc)

/-- Every nonvoid shellable precomplex of dimension `d ≥ 1` is connected (`IsConnected`). -/
theorem IsShellable.isConnected {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hshell : K.IsShellable d) : K.IsConnected := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp hshell
  have hFcard : ∀ j : Fin m, (F j).card = d + 1 := (isShellingOrder_iff.mp hF).1
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm'; exact hK (ofFacets_zero F)
  have hFmem : ∀ j : Fin m, F j ∈ ofFacets F := fun j ↦
    mem_ofFacets_iff.mpr ⟨Finset.card_pos.mp (by rw [hFcard j]; omega), j, Finset.Subset.rfl⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hFcard ⟨0, hm⟩]; omega)
  have hreach_facet : ∀ (n : ℕ) (hn : n < m) (u : ι), u ∈ F ⟨n, hn⟩ →
      Relation.ReflTransGen (ofFacets F).Adj v₀ u := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn u hu
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · exact Relation.ReflTransGen.single (adj_of_mem_facet (hFmem ⟨0, hm⟩) hv₀ hu)
      · obtain ⟨k, x, hkn, hxj, _, hker⟩ :=
          (isShellingOrder_iff_finset.mp hF).2 ⟨0, hm⟩ ⟨n, hn⟩ hnpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hxj, hFcard ⟨n, hn⟩]; omega)
        have hwk_n : w ∈ F k ∩ F ⟨n, hn⟩ := hker ▸ hw
        exact (ih k.val hkn k.isLt w (Finset.mem_inter.mp hwk_n).1).tail
          (adj_of_mem_facet (hFmem ⟨n, hn⟩) (Finset.mem_inter.mp hwk_n).2 hu)
  have hreach_vert : ∀ u ∈ (ofFacets F).vertices, Relation.ReflTransGen (ofFacets F).Adj v₀ u := by
    intro u hu
    obtain ⟨_, i, hui⟩ := mem_ofFacets_iff.mp (mem_vertices.mp hu)
    exact hreach_facet i.val i.isLt u (hui (Finset.mem_singleton_self u))
  refine isConnected_iff.mpr ⟨⟨v₀, mem_vertices_of_mem (hFmem ⟨0, hm⟩) hv₀⟩, fun u hu v hv ↦ ?_⟩
  exact (reflTransGen_symm (fun _ _ h ↦ h.symm) (hreach_vert u hu)).trans (hreach_vert v hv)

private lemma reachable_induce_of_reflTransGen_adj {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {u x : ι} (hu : u ∈ K.vertices)
    (h : Relation.ReflTransGen K.Adj u x) :
    ∃ hx : x ∈ K.vertices, (K.oneSkeleton.induce K.vertices).Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
  induction h with
  | refl => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hreach⟩ := ih
    have hc : c ∈ K.vertices := hbc.right_mem_vertices
    refine ⟨hc, ?_⟩
    by_cases heq : b = c
    · subst heq; exact hreach
    · exact hreach.trans (SimpleGraph.Adj.reachable (oneSkeleton_adj.mpr ⟨heq, adj_iff.mp hbc⟩))

/-- Any two active vertices of a nonvoid shellable precomplex of dimension `d ≥ 1` are reachable in
its `1`-skeleton. -/
theorem IsShellable.oneSkeleton_reachable {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hshell : K.IsShellable d)
    {u v : ι} (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) :
    K.oneSkeleton.Reachable u v := by
  classical
  have hrt := (isConnected_iff.mp (hshell.isConnected hd hK)).2 u hu v hv
  clear hu hv hshell hd hK
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction hrt with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · exact heq ▸ ih
    · exact ih.tail (oneSkeleton_adj.mpr ⟨heq, adj_iff.mp hbc⟩)

/-- The `1`-skeleton induced on the active vertices of a nonvoid shellable precomplex of dimension
`d ≥ 1` is connected. -/
theorem IsShellable.connected_induce_oneSkeleton {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hshell : K.IsShellable d) :
    (K.oneSkeleton.induce K.vertices).Connected := by
  classical
  have hconn := hshell.isConnected hd hK
  have hne : Nonempty K.vertices := (isConnected_iff.mp hconn).1.to_subtype
  refine ⟨fun u v ↦ ?_⟩
  have hrt := (isConnected_iff.mp hconn).2 u.val u.property v.val v.property
  obtain ⟨_, hreach⟩ := reachable_induce_of_reflTransGen_adj u.property hrt
  exact hreach

/-- If a nonvoid shellable precomplex of dimension `d ≥ 1` has `K.vertices = Set.univ`, then
`K.oneSkeleton` is connected. -/
theorem IsShellable.connected_oneSkeleton {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hV : K.vertices = Set.univ) (hshell : K.IsShellable d) :
    K.oneSkeleton.Connected := by
  have hne : Nonempty ι := let ⟨v, _⟩ := vertices_nonempty_iff.mpr hK; ⟨v⟩
  exact ⟨fun u v ↦ hshell.oneSkeleton_reachable hd hK (hV ▸ Set.mem_univ u) (hV ▸ Set.mem_univ v)⟩

end ShellableLinkAndConnected
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

private theorem toPre_ne_bot_of_ne_bot {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hK : K ≠ ⊥) : K.toPreAbstractSimplicialComplex ≠ ⊥ := by
  have hne : Nonempty ι := by
    by_contra hEmpty
    have hi : IsEmpty ι := not_nonempty_iff.mp hEmpty
    apply hK
    refine SetLike.ext fun σ ↦ ?_
    constructor
    · intro hσ; obtain ⟨x, -⟩ := (K.isRelLowerSet_faces hσ).1; exact hi.elim x
    · intro hσ
      obtain ⟨x, -⟩ := ((⊥ : AbstractSimplicialComplex ι).isRelLowerSet_faces hσ).1
      exact hi.elim x
  obtain ⟨v⟩ := hne
  exact fun hbot ↦ (hbot ▸ K.singleton_mem v).elim

/-- Every nonvoid shellable abstract simplicial complex of dimension `d ≥ 1` has connected
underlying precomplex (`IsConnected`). -/
theorem IsShellable.isConnected {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hshell : K.IsShellable d) :
    K.toPreAbstractSimplicialComplex.IsConnected :=
  (toPreAbstractSimplicialComplex_isShellable K d |>.mpr hshell).isConnected hd
    (toPre_ne_bot_of_ne_bot hK)

/-- Every nonvoid shellable abstract simplicial complex of dimension `d ≥ 1` has a connected
`1`-skeleton (`K.oneSkeleton.Connected`). -/
theorem IsShellable.connected_oneSkeleton {ι : Type*}
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hd : 1 ≤ d) (hK : K ≠ ⊥) (hshell : K.IsShellable d) : K.oneSkeleton.Connected := by
  have hV : K.toPreAbstractSimplicialComplex.vertices = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ PreAbstractSimplicialComplex.mem_vertices.mpr (K.singleton_mem x)
  rw [oneSkeleton_def]
  exact (toPreAbstractSimplicialComplex_isShellable K d |>.mpr hshell).connected_oneSkeleton
    hd (toPre_ne_bot_of_ne_bot hK) hV

end AbstractSimplicialComplex

/-! ### 4. Concrete witnesses and non-pure counterexample -/

namespace PreAbstractSimplicialComplex
section Witnesses

/-- Positive pure witness: the triangle boundary `simplexBoundary {0, 1, 2}` on `Fin 3` is
vertex decomposable. -/
theorem isVertexDecomposable_simplexBoundary_fin_three :
    (simplexBoundary ({0, 1, 2} : Finset (Fin 3))).IsVertexDecomposable :=
  isVertexDecomposable_simplexBoundary {0, 1, 2}

/-- Negative witness: `disjointTwoEdges` on `Fin 4` is not vertex decomposable. -/
theorem not_isVertexDecomposable_disjointTwoEdges :
    ¬ disjointTwoEdges.IsVertexDecomposable := fun h ↦
  not_isShellable_disjointTwoEdges (h.isShellable isPure_disjointTwoEdges)

/-- The non-pure `Fin 4` complex generated by the triangle `{0, 1, 2}` and the pendant edge
`{2, 3}`, witnessing that unpure Wachs Lemma 6 fails without purity. -/
def triangleWithPendantEdge : PreAbstractSimplicialComplex (Fin 4) :=
  ofFacets ![({0, 1, 2} : Finset (Fin 4)), {2, 3}]

/-- Definitional formula for `triangleWithPendantEdge`. -/
theorem triangleWithPendantEdge_def :
    triangleWithPendantEdge = ofFacets ![({0, 1, 2} : Finset (Fin 4)), {2, 3}] := by rfl

/-- Membership characterization for `triangleWithPendantEdge`. -/
@[simp, grind =]
theorem mem_triangleWithPendantEdge {σ : Finset (Fin 4)} :
    σ ∈ triangleWithPendantEdge ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {2, 3}) := by
  rw [triangleWithPendantEdge_def, mem_ofFacets_iff, Fin.exists_fin_two]
  rfl

private lemma deletion_triangleWithPendantEdge_three :
    deletion triangleWithPendantEdge ({3} : Finset (Fin 4)) = simplex {0, 1, 2} := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_deletion, mem_triangleWithPendantEdge, mem_simplex, Finset.singleton_subset_iff]
  refine ⟨?_, fun ⟨hne, hsub⟩ ↦ ⟨⟨hne, Or.inl hsub⟩,
      fun h3 ↦ (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) (hsub h3)⟩⟩
  rintro ⟨⟨hne, hsub | hsub⟩, h3⟩
  · exact ⟨hne, hsub⟩
  · refine ⟨hne, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (hsub hx) with rfl | hx3
    · decide
    · exact absurd hx (Finset.mem_singleton.mp hx3 ▸ h3)

private lemma link_triangleWithPendantEdge_three :
    link triangleWithPendantEdge ({3} : Finset (Fin 4)) = simplex {2} := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_link_nonempty, mem_triangleWithPendantEdge, mem_simplex]
  constructor
  · rintro ⟨hne, hdis, -, hsub | hsub⟩
    · exact absurd (hsub (Finset.mem_union_right σ (Finset.mem_singleton_self 3))) (by decide)
    · refine ⟨hne, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp (hsub (Finset.mem_union_left {3} hx)) with rfl | hx3
      · exact Finset.mem_singleton_self 2
      · exact absurd hx (Finset.mem_singleton.mp hx3 ▸ Finset.disjoint_singleton_right.mp hdis)
  · rintro ⟨hne, hsub⟩
    exact ⟨hne, Finset.disjoint_singleton_right.mpr fun h3 ↦
        (by decide : (3 : Fin 4) ∉ ({2} : Finset (Fin 4))) (hsub h3),
      hne.mono Finset.subset_union_left,
      Or.inr (Finset.union_subset (hsub.trans (by decide)) (by decide))⟩

/-- Vertex `3` is a shedding vertex of `triangleWithPendantEdge`. -/
theorem isSheddingVertex_triangleWithPendantEdge :
    triangleWithPendantEdge.IsSheddingVertex 3 := by
  refine isSheddingVertex_iff.mpr ⟨?_, ?_, fun F hF ↦ ?_⟩
  · rw [mem_vertices, mem_triangleWithPendantEdge]
    exact ⟨Finset.singleton_nonempty 3, Or.inr (by decide)⟩
  · rw [deletion_triangleWithPendantEdge_three]
    intro hbot
    exact (hbot ▸ self_mem_simplex.mpr (by decide : ({0, 1, 2} : Finset (Fin 4)).Nonempty)).elim
  · rw [deletion_triangleWithPendantEdge_three] at hF
    have hFeq : F = {0, 1, 2} := Finset.Subset.antisymm (mem_simplex.mp hF.prop).2
      (hF.2 (self_mem_simplex.mpr (by decide)) (mem_simplex.mp hF.prop).2)
    subst F
    refine ⟨deletion_le (deletion_triangleWithPendantEdge_three ▸ hF.prop), fun τ hτ hsub ↦ ?_⟩
    rcases (mem_triangleWithPendantEdge.mp hτ).2 with h012 | h23
    · exact h012
    · exact False.elim
        ((by decide : (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))) (h23 (hsub (by decide))))

/-- The deletion of `triangleWithPendantEdge` at `3` is shellable of dimension `2`. -/
theorem isShellable_deletion_triangleWithPendantEdge :
    (deletion triangleWithPendantEdge ({3} : Finset (Fin 4))).IsShellable 2 :=
  deletion_triangleWithPendantEdge_three ▸ isShellable_simplex_of_card (by decide)

/-- The link of `triangleWithPendantEdge` at `3` is shellable of dimension `0`. -/
theorem isShellable_link_triangleWithPendantEdge :
    (link triangleWithPendantEdge ({3} : Finset (Fin 4))).IsShellable 0 :=
  link_triangleWithPendantEdge_three ▸ isShellable_simplex_of_card (by decide)

/-- `triangleWithPendantEdge` is vertex decomposable (with shedding vertex `3`). -/
theorem isVertexDecomposable_triangleWithPendantEdge :
    triangleWithPendantEdge.IsVertexDecomposable :=
  IsVertexDecomposable.step triangleWithPendantEdge 3 isSheddingVertex_triangleWithPendantEdge
    (deletion_triangleWithPendantEdge_three ▸ IsVertexDecomposable.simplex {0, 1, 2})
    (link_triangleWithPendantEdge_three ▸ IsVertexDecomposable.simplex {2})

/-- `triangleWithPendantEdge` is not pure in any dimension `d : ℕ`. -/
theorem not_isPure_triangleWithPendantEdge (d : ℕ) : ¬ triangleWithPendantEdge.IsPure d := by
  intro hp
  have h3le : 3 ≤ d + 1 := by
    simpa using hp.card_le (mem_triangleWithPendantEdge.mpr ⟨by decide, Or.inl Finset.Subset.rfl⟩)
  obtain ⟨τ, hτ, hsub, hτcard⟩ := isPure_iff.mp hp {2, 3}
    (mem_triangleWithPendantEdge.mpr ⟨by decide, Or.inr Finset.Subset.rfl⟩)
  rcases (mem_triangleWithPendantEdge.mp hτ).2 with h0 | h1
  · exact (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) (h0 (hsub (by decide)))
  · have hle2 : τ.card ≤ 2 := (Finset.card_le_card h1).trans (by decide)
    omega

/-- `triangleWithPendantEdge` is not shellable in any dimension `d : ℕ`, refuting the unpure
variant of Wachs's Lemma 6. -/
theorem not_isShellable_triangleWithPendantEdge (d : ℕ) :
    ¬ triangleWithPendantEdge.IsShellable d := fun hshell ↦
  not_isPure_triangleWithPendantEdge d hshell.isPure

end Witnesses
end PreAbstractSimplicialComplex
