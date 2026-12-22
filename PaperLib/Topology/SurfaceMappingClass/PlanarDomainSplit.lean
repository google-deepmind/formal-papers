module

public import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.FirstHit
import PaperLib.Topology.Path.Reparam
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Planar Graphs, Domains, Disk Decompositions, and Janiszewski Helpers

This module defines the foundational data structures and topological lemmas for the planar
domain disk-splitting theorem:

1. **Structures**:
   - `Homeomorph.MappingClassGroup.PlanarGraph`: finite embedded planar graph in `ℂ`.
   - `Homeomorph.MappingClassGroup.PlanarDomain`: bounded open connected region `U ⊆ ℂ` bounded
     one-sidedly by a `PlanarGraph`.
   - `Homeomorph.MappingClassGroup.PlanarDiskDecomp`: finite topological disk decomposition of
     `closure U` refining the bounding graph.
2. **Vertex subdivision**:
   - `Homeomorph.MappingClassGroup.PlanarGraph.exists_subdivide_one`,
     `Homeomorph.MappingClassGroup.PlanarDiskDecomp.exists_subdivide_point`, and
     `Homeomorph.MappingClassGroup.PlanarDiskDecomp.exists_subdivide_finset`.
3. **Path gluing and Janiszewski connectivity**:
   - `Homeomorph.MappingClassGroup.injective_trans_of_inter_eq_singleton`,
     `Homeomorph.MappingClassGroup.mem_connectedComponentIn_compl_arc`,
     `Homeomorph.MappingClassGroup.mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint`,
     `Homeomorph.MappingClassGroup.isConnected_sdiff_arc_of_circles`, and
     `Homeomorph.MappingClassGroup.PlanarGraph.edges_on_subset_eq_of_verts_eq`.
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval Real

namespace Homeomorph.MappingClassGroup

/-! ### 1. Embedded Planar Graphs, Domains, and Disk Decompositions -/

/-- A finite embedded planar graph in `ℂ`, specified by a finite set of vertices and a finite set
of compact simple arcs with distinct endpoints in `verts` and pairwise-disjoint open interiors. -/
structure PlanarGraph where
  /-- The finite vertex set. -/
  verts : Finset ℂ
  /-- The finite edge set (each edge stored as its compact image in `ℂ`). -/
  edges : Finset (Set ℂ)
  /-- Every edge is the range of an injective path between two distinct vertices, meeting `verts`
  only at its endpoints. -/
  edge_arc : ∀ e ∈ edges, ∃ a ∈ verts, ∃ b ∈ verts, a ≠ b ∧
    ∃ γ : Path a b, Injective γ ∧ range γ = e ∧ e ∩ (verts : Set ℂ) = {a, b}
  /-- Distinct edges intersect only at vertices. -/
  edge_disj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → e₁ ∩ e₂ ⊆ (verts : Set ℂ)
  /-- Every vertex is incident to at least one edge. -/
  vert_mem_edge : ∀ v ∈ verts, ∃ e ∈ edges, v ∈ e

/-- The union of all edges of a `PlanarGraph`. -/
def PlanarGraph.locus (G : PlanarGraph) : Set ℂ :=
  ⋃ e ∈ G.edges, e

/-- Definitional unfolding of `PlanarGraph.locus`. -/
theorem PlanarGraph.locus_def (G : PlanarGraph) : G.locus = ⋃ e ∈ G.edges, e := by rfl

/-- The finite set of edges of `G` incident to `v`. -/
noncomputable def PlanarGraph.incident (G : PlanarGraph) (v : ℂ) : Finset (Set ℂ) :=
  @Finset.filter _ (fun e ↦ v ∈ e) (Classical.decPred _) G.edges

/-- Definitional unfolding of `PlanarGraph.incident`. -/
@[simp]
theorem PlanarGraph.mem_incident_iff (G : PlanarGraph) {v : ℂ} {e : Set ℂ} :
    e ∈ G.incident v ↔ e ∈ G.edges ∧ v ∈ e := by
  simp [PlanarGraph.incident]

/-- The degree of a vertex `v` in `G`. -/
noncomputable def PlanarGraph.degree (G : PlanarGraph) (v : ℂ) : ℕ :=
  (G.incident v).card

/-- Definitional unfolding of `PlanarGraph.degree`. -/
theorem PlanarGraph.degree_def (G : PlanarGraph) (v : ℂ) :
    G.degree v = (G.incident v).card := by rfl

/-- The total degree excess `∑ v ∈ G.verts, (G.degree v - 2)` minimized by corner-chopping. -/
noncomputable def PlanarGraph.excess (G : PlanarGraph) : ℕ :=
  ∑ v ∈ G.verts, (G.degree v - 2)

/-- Definitional unfolding of `PlanarGraph.excess`. -/
theorem PlanarGraph.excess_def (G : PlanarGraph) :
    G.excess = ∑ v ∈ G.verts, (G.degree v - 2) := by rfl

/-- Every vertex of `G` belongs to `G.locus`. -/
theorem PlanarGraph.verts_subset_locus (G : PlanarGraph) : (G.verts : Set ℂ) ⊆ G.locus := by
  intro v hv
  obtain ⟨e, he, hve⟩ := G.vert_mem_edge v hv
  exact mem_iUnion₂.mpr ⟨e, he, hve⟩

/-- Every edge of `G` is compact. -/
theorem PlanarGraph.isCompact_edge (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges) :
    IsCompact e := by
  obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  exact isCompact_range γ.continuous

/-- Every edge of `G` is closed. -/
theorem PlanarGraph.isClosed_edge (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges) :
    IsClosed e := (G.isCompact_edge he).isClosed

/-- Every edge of `G` is connected. -/
theorem PlanarGraph.isConnected_edge (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges) :
    IsConnected e := by
  obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  exact isConnected_range γ.continuous

/-- `G.locus` is compact. -/
theorem PlanarGraph.isCompact_locus (G : PlanarGraph) : IsCompact G.locus :=
  G.edges.isCompact_biUnion fun _ he ↦ G.isCompact_edge he

/-- `G.locus` is closed. -/
theorem PlanarGraph.isClosed_locus (G : PlanarGraph) : IsClosed G.locus :=
  G.isCompact_locus.isClosed

/-- The closure of the open interior of an edge `e ∈ G.edges` is `e`. -/
theorem PlanarGraph.closure_edge_sdiff_verts (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges) :
    closure (e \ (G.verts : Set ℂ)) = e := by
  obtain ⟨a, _, b, _, hab, γ, hγ, rfl, hinter⟩ := G.edge_arc e he
  refine Subset.antisymm ((G.isClosed_edge he).closure_subset_iff.mpr sdiff_subset) ?_
  have hioo_sub : γ '' Ioo (0 : I) 1 ⊆ range γ \ (G.verts : Set ℂ) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨mem_range_self t, fun hvt ↦ ?_⟩
    have hmem : γ t ∈ range γ ∩ (G.verts : Set ℂ) := ⟨mem_range_self t, hvt⟩
    rw [hinter] at hmem
    rcases hmem with h0 | h1
    · exact ht0.ne' (hγ (h0.trans γ.source.symm))
    · exact ht1.ne (hγ (h1.trans γ.target.symm))
  have hcl : range γ ⊆ closure (γ '' Ioo (0 : I) 1) := by
    have h1 : closure (Ioo (0 : I) 1) = univ := by
      ext t; simp only [mem_univ, iff_true]
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      rcases le_total (t : ℝ) (1 / 2) with hhalf | hhalf
      · refine ⟨⟨t.val + δ, by linarith [t.property.1], by linarith⟩, ⟨?_, ?_⟩, ?_⟩
        · change (0 : ℝ) < t.val + δ; linarith [t.property.1]
        · change t.val + δ < 1; linarith
        · rw [Subtype.dist_eq, Real.dist_eq, show (t : ℝ) - (t.val + δ) = -δ by ring,
            abs_neg, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · refine ⟨⟨t.val - δ, by linarith, by linarith [t.property.2]⟩, ⟨?_, ?_⟩, ?_⟩
        · change (0 : ℝ) < t.val - δ; linarith
        · change t.val - δ < 1; linarith [t.property.2]
        · rw [Subtype.dist_eq, Real.dist_eq, show (t : ℝ) - (t.val - δ) = δ by ring,
            abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rw [← image_univ, ← h1]
    exact image_closure_subset_closure_image γ.continuous
  exact hcl.trans (closure_mono hioo_sub)

/-- Every open edge `e \ G.verts` is nonempty. -/
theorem PlanarGraph.edge_sdiff_verts_nonempty (G : PlanarGraph) {e : Set ℂ} (he : e ∈ G.edges) :
    (e \ (G.verts : Set ℂ)).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hcl := G.closure_edge_sdiff_verts he
  rw [hempty, closure_empty] at hcl
  obtain ⟨a, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  have : a ∈ (∅ : Set ℂ) := hcl ▸ γ.source_mem_range
  exact this

/-- A bounded open connected region `U ⊆ ℂ` whose frontier is a finite embedded planar graph
`graph` such that `U` lies on only one side of every open edge. -/
structure PlanarDomain where
  /-- The open connected planar region. -/
  region : Set ℂ
  /-- The bounding embedded planar graph. -/
  graph : PlanarGraph
  /-- `region` is open. -/
  isOpen_region : IsOpen region
  /-- `region` is bounded. -/
  isBounded_region : IsBounded region
  /-- `region` is connected. -/
  isConnected_region : IsConnected region
  /-- The frontier of `region` is `graph.locus`. -/
  frontier_eq : frontier region = graph.locus
  /-- `region` lies on only one side of every open edge. -/
  one_sided : ∀ e ∈ graph.edges, ∀ x ∈ e \ (graph.verts : Set ℂ), x ∉ interior (region ∪ e)

/-- `region` is disjoint from `graph.locus`. -/
theorem PlanarDomain.disjoint_region_locus (D : PlanarDomain) :
    Disjoint D.region D.graph.locus := by
  rw [← D.frontier_eq, D.isOpen_region.frontier_eq]
  exact disjoint_sdiff_self_right

/-- A finite decomposition of `closure D.region` into closed topological disks refining
`D.graph`. -/
structure PlanarDiskDecomp (D : PlanarDomain) where
  /-- The refined 1-skeleton planar graph. -/
  graph : PlanarGraph
  /-- The finite collection of closed topological disks covering `closure D.region`. -/
  cells : Finset (Set ℂ)
  /-- All original vertices are kept. -/
  verts_subset : D.graph.verts ⊆ graph.verts
  /-- The refined 1-skeleton contains `D.graph.locus`. -/
  locus_subset : D.graph.locus ⊆ graph.locus
  /-- The refined 1-skeleton lies in `closure D.region`. -/
  locus_subset_closure : graph.locus ⊆ closure D.region
  /-- Every edge is either contained in an original boundary edge or has interior in `D.region`. -/
  edge_dichotomy : ∀ e ∈ graph.edges,
    (∃ e₀ ∈ D.graph.edges, e ⊆ e₀) ∨ (e \ (graph.verts : Set ℂ) ⊆ D.region)
  /-- The cells cover `closure D.region`. -/
  cells_cover : (⋃ C ∈ cells, C) = closure D.region
  /-- Each cell is the filled hull of a Jordan curve formed by edges of `graph` with at least two
  vertices, whose open interior lies in `D.region` disjoint from `graph.locus`. -/
  cell_jordan : ∀ C ∈ cells, ∃ J : Set ℂ,
    TauCeti.IsJordanCurve J ∧ C = TauCeti.filledHull J ∧
    J ⊆ graph.locus ∧ (∀ e ∈ graph.edges, e ⊆ J ∨ Disjoint (e \ (graph.verts : Set ℂ)) J) ∧
    (∃ v₁ ∈ graph.verts, ∃ v₂ ∈ graph.verts, v₁ ≠ v₂ ∧ v₁ ∈ J ∧ v₂ ∈ J) ∧
    TauCeti.jordanInside J ⊆ D.region ∧ Disjoint (TauCeti.jordanInside J) graph.locus
  /-- Distinct cells intersect only along `graph.locus`. -/
  cell_disj : ∀ C₁ ∈ cells, ∀ C₂ ∈ cells, C₁ ≠ C₂ → C₁ ∩ C₂ ⊆ graph.locus
  /-- Every boundary edge lies in a unique cell. -/
  boundary_edge_unique_cell : ∀ e ∈ graph.edges, e ⊆ D.graph.locus →
    ∃! C, C ∈ cells ∧ e ⊆ C
  /-- Every interior edge lies in exactly two distinct cells. -/
  interior_edge_two_cells : ∀ e ∈ graph.edges, e \ (graph.verts : Set ℂ) ⊆ D.region →
    ∃ C₁ ∈ cells, ∃ C₂ ∈ cells, C₁ ≠ C₂ ∧ e ⊆ C₁ ∧ e ⊆ C₂ ∧
      ∀ C ∈ cells, e ⊆ C → C = C₁ ∨ C = C₂

/-! ### 2. Subdividing Edges at Interior Points -/

/-- Splitting one edge `e₀ ∈ G.edges` at a single interior point `w ∈ e₀ \ G.verts` yields a
refined `PlanarGraph` with the same locus, replacing `e₀` by two subarcs meeting at `w`. -/
theorem PlanarGraph.exists_subdivide_one (G : PlanarGraph) {e₀ : Set ℂ} (he₀ : e₀ ∈ G.edges)
    {w : ℂ} (hw : w ∈ e₀ \ (G.verts : Set ℂ)) :
    ∃ (G' : PlanarGraph) (e₁ e₂ : Set ℂ),
      G'.verts = insert w G.verts ∧
      G'.edges = insert e₁ (insert e₂ (G.edges.erase e₀)) ∧
      e₁ ≠ e₂ ∧ e₁ ∉ G.edges ∧ e₂ ∉ G.edges ∧
      e₁ ∪ e₂ = e₀ ∧ e₁ ∩ e₂ = {w} ∧ G'.locus = G.locus := by
  classical
  obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := G.edge_arc e₀ he₀
  obtain ⟨t₀, ht₀⟩ := hw.1
  have ht₀_pos : (0 : I) < t₀ := lt_of_le_of_ne t₀.property.1 fun h ↦
    hw.2 (by rw [← ht₀, ← h, γ.source]; exact haV)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne t₀.property.2 fun h ↦
    hw.2 (by rw [← ht₀, h, γ.target]; exact hbV)
  have hwa : a ≠ w := fun h ↦ hw.2 (h ▸ haV)
  have hwb : w ≠ b := fun h ↦ hw.2 (h.symm ▸ hbV)
  let γ₁ : Path a w := Path.cast (γ.subpath 0 t₀) γ.source.symm ht₀.symm
  let γ₂ : Path w b := Path.cast (γ.subpath t₀ 1) ht₀.symm γ.target.symm
  let e₁ : Set ℂ := range γ₁
  let e₂ : Set ℂ := range γ₂
  have hγ₁_inj : Injective γ₁ := (Path.injective_subpath_iff hγ 0 t₀).mpr ht₀_pos.ne
  have hγ₂_inj : Injective γ₂ := (Path.injective_subpath_iff hγ t₀ 1).mpr ht₀_lt1.ne
  have he₁_eq : e₁ = γ '' Icc 0 t₀ := by
    change range (γ.subpath 0 t₀) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ t₀ from t₀.property.1)]
  have he₂_eq : e₂ = γ '' Icc t₀ 1 := by
    change range (γ.subpath t₀ 1) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show t₀ ≤ (1 : I) from t₀.property.2)]
  have hunion : e₁ ∪ e₂ = range γ := by
    rw [he₁_eq, he₂_eq, ← image_union]
    have hI : Icc (0 : I) t₀ ∪ Icc t₀ 1 = univ := by
      ext t; simp only [mem_union, mem_Icc, mem_univ, iff_true]
      exact (le_total t t₀).imp (fun h ↦ ⟨t.property.1, h⟩) (fun h ↦ ⟨h, t.property.2⟩)
    rw [hI, image_univ]
  have hinter12 : e₁ ∩ e₂ = {w} := by
    rw [he₁_eq, he₂_eq]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨⟨t₀, ⟨t₀.property.1, le_rfl⟩, ht₀⟩, ⟨t₀, ⟨le_rfl, t₀.property.2⟩, ht₀⟩⟩)
    rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
    have huv : u = v := hγ hEq.symm
    have hut : u = t₀ := le_antisymm hu.2 (huv ▸ hv.1)
    exact mem_singleton_iff.mpr (by rw [hut, ht₀])
  have he₁_sub : e₁ ⊆ range γ := hunion ▸ subset_union_left
  have he₂_sub : e₂ ⊆ range γ := hunion ▸ subset_union_right
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h ↦ by
    have ha2 : a ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, h ▸ γ₁.source_mem_range⟩
    rw [hinter12, mem_singleton_iff] at ha2
    exact hwa ha2
  have he₁_not_mem : e₁ ∉ G.edges := fun h ↦ by
    have hne : e₁ ≠ range γ := fun hEq ↦ by
      have hb1 : b ∈ e₁ ∩ e₂ := ⟨hEq ▸ γ.target_mem_range, γ₂.target_mem_range⟩
      rw [hinter12, mem_singleton_iff] at hb1
      exact hwb hb1.symm
    have hsub := G.edge_disj e₁ h (range γ) he₀ hne
    have hioo : (e₁ \ (G.verts : Set ℂ)).Nonempty := by
      let tm : I := ⟨t₀.val / 2, by linarith [t₀.property.1], by linarith [t₀.property.2]⟩
      refine ⟨γ tm, ?_, ?_⟩
      · rw [he₁_eq]
        exact ⟨tm, ⟨by change (0 : ℝ) ≤ t₀.val / 2; linarith [t₀.property.1],
          by change t₀.val / 2 ≤ t₀.val; linarith [t₀.property.1]⟩, rfl⟩
      · intro hV
        have hmem : γ tm ∈ range γ ∩ (G.verts : Set ℂ) := ⟨mem_range_self tm, hV⟩
        rw [hinter] at hmem
        have ht0_real : (0 : ℝ) < t₀.val := ht₀_pos
        rcases hmem with h0 | h1
        · have := congrArg Subtype.val (hγ (h0.trans γ.source.symm))
          change t₀.val / 2 = 0 at this; linarith
        · have := congrArg Subtype.val (hγ (h1.trans γ.target.symm))
          change t₀.val / 2 = 1 at this; linarith [t₀.property.2]
    obtain ⟨z, hz1, hzV⟩ := hioo
    exact hzV (hsub ⟨hz1, he₁_sub hz1⟩)
  have he₂_not_mem : e₂ ∉ G.edges := fun h ↦ by
    have hne : e₂ ≠ range γ := fun hEq ↦ by
      have ha2 : a ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, hEq ▸ γ.source_mem_range⟩
      rw [hinter12, mem_singleton_iff] at ha2
      exact hwa ha2
    have hsub := G.edge_disj e₂ h (range γ) he₀ hne
    have ht1_real : t₀.val < 1 := ht₀_lt1
    have hmid : (t₀.val + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t₀.property.1], by linarith⟩
    have hz2 : γ ⟨(t₀.val + 1) / 2, hmid⟩ ∈ e₂ := by
      rw [he₂_eq]; exact ⟨⟨(t₀.val + 1) / 2, hmid⟩, ⟨by change t₀.val ≤ _; linarith,
        by change _ ≤ (1 : ℝ); linarith⟩, rfl⟩
    have hzV : γ ⟨(t₀.val + 1) / 2, hmid⟩ ∈ (G.verts : Set ℂ) := hsub ⟨hz2, he₂_sub hz2⟩
    have hmem : γ ⟨(t₀.val + 1) / 2, hmid⟩ ∈ range γ ∩ (G.verts : Set ℂ) := ⟨mem_range_self _, hzV⟩
    rw [hinter] at hmem
    rcases hmem with h0 | h1
    · have := congrArg Subtype.val (hγ (h0.trans γ.source.symm))
      change (t₀.val + 1) / 2 = 0 at this; linarith [t₀.property.1]
    · have := congrArg Subtype.val (hγ (h1.trans γ.target.symm))
      change (t₀.val + 1) / 2 = 1 at this; linarith
  have hw_not_other : ∀ e ∈ G.edges.erase (range γ), w ∉ e := fun e he hwe ↦ by
    have ⟨hne, heG⟩ := Finset.mem_erase.mp he
    exact hw.2 (G.edge_disj e heG (range γ) he₀ hne ⟨hwe, hw.1⟩)
  have he₁_interV : e₁ ∩ ((insert w G.verts : Finset ℂ) : Set ℂ) = {a, w} := by
    rw [Finset.coe_insert]
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, Or.inr haV⟩
      · exact ⟨γ₁.target_mem_range, Or.inl rfl⟩)
    rintro z ⟨hz1, rfl | hzV⟩
    · exact Or.inr rfl
    · have hmem : z ∈ range γ ∩ (G.verts : Set ℂ) := ⟨he₁_sub hz1, hzV⟩
      rw [hinter] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have hb12 : z ∈ e₁ ∩ e₂ := ⟨hz1, γ₂.target_mem_range⟩
        rw [hinter12, mem_singleton_iff] at hb12
        exact hwb hb12.symm
  have he₂_interV : e₂ ∩ ((insert w G.verts : Finset ℂ) : Set ℂ) = {w, b} := by
    rw [Finset.coe_insert]
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨γ₂.source_mem_range, Or.inl rfl⟩
      · exact ⟨γ₂.target_mem_range, Or.inr hbV⟩)
    rintro z ⟨hz2, rfl | hzV⟩
    · exact Or.inl rfl
    · have hmem : z ∈ range γ ∩ (G.verts : Set ℂ) := ⟨he₂_sub hz2, hzV⟩
      rw [hinter] at hmem
      rcases hmem with rfl | rfl
      · exfalso
        have ha12 : z ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, hz2⟩
        rw [hinter12, mem_singleton_iff] at ha12
        exact hwa ha12
      · exact Or.inr rfl
  let G' : PlanarGraph :=
    { verts := insert w G.verts
      edges := insert e₁ (insert e₂ (G.edges.erase (range γ)))
      edge_arc := fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨a, Finset.mem_insert_of_mem haV, w, Finset.mem_insert_self _ _, hwa,
            γ₁, hγ₁_inj, rfl, he₁_interV⟩
        · rcases Finset.mem_insert.mp he' with rfl | he''
          · exact ⟨w, Finset.mem_insert_self _ _, b, Finset.mem_insert_of_mem hbV, hwb,
              γ₂, hγ₂_inj, rfl, he₂_interV⟩
          · obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he''
            obtain ⟨u, huV, v, hvV, huv, δ, hδ, rfl, hδV⟩ := G.edge_arc e heG
            refine ⟨u, Finset.mem_insert_of_mem huV, v, Finset.mem_insert_of_mem hvV, huv,
              δ, hδ, rfl, ?_⟩
            rw [Finset.coe_insert]
            ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨hzδ, rfl | hzV⟩
              · exact (hw_not_other _ he'' hzδ).elim
              · have := hδV.subset ⟨hzδ, hzV⟩; exact this
            · rintro (rfl | rfl)
              · exact ⟨δ.source_mem_range, Or.inr huV⟩
              · exact ⟨δ.target_mem_range, Or.inr hvV⟩
      edge_disj := fun e₁' he₁' e₂' he₂' hne z ⟨hz1, hz2⟩ ↦ by
        rw [Finset.coe_insert]
        have hsub_of_old : ∀ e ∈ G.edges.erase (range γ),
            e ∩ range γ ⊆ (G.verts : Set ℂ) := fun e he ↦
          G.edge_disj e (Finset.mem_erase.mp he).2 (range γ) he₀ (Finset.mem_erase.mp he).1
        rcases Finset.mem_insert.mp he₁' with rfl | he₁''
        · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp he₂'' with rfl | he₂'''
            · exact Or.inl (mem_singleton_iff.mp (hinter12.subset ⟨hz1, hz2⟩))
            · exact Or.inr (hsub_of_old e₂' he₂''' ⟨hz2, he₁_sub hz1⟩)
        · rcases Finset.mem_insert.mp he₁'' with rfl | he₁'''
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · exact Or.inl (mem_singleton_iff.mp (hinter12.subset ⟨hz2, hz1⟩))
            · rcases Finset.mem_insert.mp he₂'' with rfl | he₂'''
              · exact (hne rfl).elim
              · exact Or.inr (hsub_of_old e₂' he₂''' ⟨hz2, he₂_sub hz1⟩)
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · exact Or.inr (hsub_of_old e₁' he₁''' ⟨hz1, he₁_sub hz2⟩)
            · rcases Finset.mem_insert.mp he₂'' with rfl | he₂'''
              · exact Or.inr (hsub_of_old e₁' he₁''' ⟨hz1, he₂_sub hz2⟩)
              · exact Or.inr (G.edge_disj e₁' (Finset.mem_erase.mp he₁''').2
                  e₂' (Finset.mem_erase.mp he₂''').2 hne ⟨hz1, hz2⟩)
      vert_mem_edge := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hvG
        · exact ⟨e₁, Finset.mem_insert_self _ _, γ₁.target_mem_range⟩
        · obtain ⟨e, heG, hve⟩ := G.vert_mem_edge v hvG
          by_cases heq : e = range γ
          · subst heq
            rcases (hunion.symm.subset hve) with hv1 | hv2
            · exact ⟨e₁, Finset.mem_insert_self _ _, hv1⟩
            · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hv2⟩
          · exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨heq, heG⟩)), hve⟩ }
  refine ⟨G', e₁, e₂, rfl, rfl, he₁_ne_e₂, he₁_not_mem, he₂_not_mem, hunion, hinter12, ?_⟩
  ext z
  simp only [PlanarGraph.locus, G', mem_iUnion, Finset.mem_insert, Finset.mem_erase, exists_prop]
  constructor
  · rintro ⟨e, rfl | rfl | ⟨_, heG⟩, hze⟩
    · exact ⟨range γ, he₀, he₁_sub hze⟩
    · exact ⟨range γ, he₀, he₂_sub hze⟩
    · exact ⟨e, heG, hze⟩
  · rintro ⟨e, heG, hze⟩
    by_cases heq : e = range γ
    · subst heq
      rcases hunion.symm.subset hze with h1 | h2
      · exact ⟨e₁, Or.inl rfl, h1⟩
      · exact ⟨e₂, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨e, Or.inr (Or.inr ⟨heq, heG⟩), hze⟩

/-- Subdividing a `PlanarDiskDecomp` at a single point `w ∈ decomp.graph.locus` preserves all disk
decomposition invariants (without changing the cells). -/
theorem PlanarDiskDecomp.exists_subdivide_point {D : PlanarDomain} (Δ : PlanarDiskDecomp D)
    {w : ℂ} (hw : w ∈ Δ.graph.locus) :
    ∃ Δ' : PlanarDiskDecomp D,
      Δ'.cells = Δ.cells ∧
      Δ'.graph.verts = insert w Δ.graph.verts ∧
      Δ'.graph.locus = Δ.graph.locus ∧
      ∀ e' ∈ Δ'.graph.edges, ∃ e ∈ Δ.graph.edges, e' ⊆ e := by
  classical
  by_cases hwV : w ∈ Δ.graph.verts
  · refine ⟨Δ, rfl, (Finset.insert_eq_of_mem hwV).symm, rfl, fun e he ↦ ⟨e, he, Subset.rfl⟩⟩
  · obtain ⟨e₀, he₀, hwe₀⟩ := mem_iUnion₂.mp hw
    obtain ⟨G', e₁, e₂, hV', hE', he₁₂, he₁_not, he₂_not, hunion, hinter12, hlocus⟩ :=
      Δ.graph.exists_subdivide_one he₀ ⟨hwe₀, hwV⟩
    have he₁_sub : e₁ ⊆ e₀ := hunion ▸ subset_union_left
    have he₂_sub : e₂ ⊆ e₀ := hunion ▸ subset_union_right
    have he_map : ∀ e' ∈ G'.edges, ∃ e ∈ Δ.graph.edges, e' ⊆ e := fun e' he' ↦ by
      rw [hE'] at he'
      rcases Finset.mem_insert.mp he' with rfl | h1
      · exact ⟨e₀, he₀, he₁_sub⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ⟨e₀, he₀, he₂_sub⟩
        · exact ⟨e', (Finset.mem_erase.mp h2).2, Subset.rfl⟩
    have hV_sub : (Δ.graph.verts : Set ℂ) ⊆ (G'.verts : Set ℂ) := by
      rw [hV', Finset.coe_insert]; exact subset_insert _ _
    have hcell_sub_iff : ∀ C ∈ Δ.cells, ∀ e' ∈ ({e₁, e₂} : Set (Set ℂ)),
        e' ⊆ C ↔ e₀ ⊆ C := fun C hC e' he' ↦ by
      obtain ⟨J, hJ, rfl, _, hJe, _, _, hJdisj⟩ := Δ.cell_jordan C hC
      have he'sub : e' ⊆ e₀ := by rcases he' with rfl | rfl <;> assumption
      have he'G' : e' ∈ G'.edges := by
        rw [hE']; rcases he' with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      constructor
      · intro hsub
        rcases hJe e₀ he₀ with he₀J | hdisj
        · exact he₀J.trans TauCeti.subset_filledHull
        · exfalso
          obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty he'G'
          have hz_in : z ∈ TauCeti.filledHull J := hsub hz1
          have hz_notJ : z ∉ J := disjoint_left.mp hdisj ⟨he'sub hz1, fun hV ↦ hzV' (hV_sub hV)⟩
          have hz_int : z ∈ TauCeti.jordanInside J :=
            TauCeti.mem_jordanInside_iff.mpr ⟨hz_in, hz_notJ⟩
          exact disjoint_left.mp hJdisj hz_int (mem_iUnion₂.mpr ⟨e₀, he₀, he'sub hz1⟩)
      · exact he'sub.trans
    let Δ' : PlanarDiskDecomp D :=
      { graph := G'
        cells := Δ.cells
        verts_subset := Δ.verts_subset.trans (by rw [hV']; exact Finset.subset_insert _ _)
        locus_subset := hlocus ▸ Δ.locus_subset
        locus_subset_closure := hlocus ▸ Δ.locus_subset_closure
        edge_dichotomy := fun e' he' ↦ by
          obtain ⟨e, he, hsub⟩ := he_map e' he'
          rcases Δ.edge_dichotomy e he with ⟨e_orig, he_orig, h0⟩ | hint
          · exact Or.inl ⟨e_orig, he_orig, hsub.trans h0⟩
          · exact Or.inr fun z ⟨hz1, hz2⟩ ↦ hint ⟨hsub hz1, fun hV ↦ hz2 (hV_sub hV)⟩
        cells_cover := Δ.cells_cover
        cell_jordan := fun C hC ↦ by
          obtain ⟨J, hJ, rfl, hJl, hJe, ⟨v₁, hv₁, v₂, hv₂, hne, hv₁J, hv₂J⟩, hJin, hJdisj⟩ :=
            Δ.cell_jordan C hC
          refine ⟨J, hJ, rfl, hlocus ▸ hJl, fun e' he' ↦ ?_,
            ⟨v₁, hV_sub hv₁, v₂, hV_sub hv₂, hne, hv₁J, hv₂J⟩, hJin, hlocus ▸ hJdisj⟩
          obtain ⟨e, he, hsub⟩ := he_map e' he'
          rcases hJe e he with heJ | hdisj
          · exact Or.inl (hsub.trans heJ)
          · exact Or.inr (hdisj.mono_left
              (show e' \ (G'.verts : Set ℂ) ⊆ e \ (Δ.graph.verts : Set ℂ)
                from fun z ⟨hz1, hz2⟩ ↦ ⟨hsub hz1, fun hV ↦ hz2 (hV_sub hV)⟩))
        cell_disj := fun C₁ hC₁ C₂ hC₂ hne ↦ hlocus ▸ Δ.cell_disj C₁ hC₁ C₂ hC₂ hne
        boundary_edge_unique_cell := fun e' he' hsub ↦ by
          rw [hE'] at he'
          rcases Finset.mem_insert.mp he' with rfl | h1
          · have he₀_sub : e₀ ⊆ D.graph.locus := by
              rcases Δ.edge_dichotomy e₀ he₀ with ⟨e_orig, he_orig, h0⟩ | hint
              · exact h0.trans (fun z hz ↦ mem_iUnion₂.mpr ⟨e_orig, he_orig, hz⟩)
              · exfalso
                obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty
                  (hE' ▸ Finset.mem_insert_self _ _)
                exact disjoint_left.mp D.disjoint_region_locus
                  (hint ⟨he₁_sub hz1, fun hV ↦ hzV' (hV_sub hV)⟩) (hsub hz1)
            obtain ⟨C, ⟨hC, hCe₀⟩, huniq⟩ := Δ.boundary_edge_unique_cell e₀ he₀ he₀_sub
            exact ⟨C, ⟨hC, (hcell_sub_iff C hC e' (Or.inl rfl)).mpr hCe₀⟩,
              fun C' ⟨hC', hC'e⟩ ↦ huniq C' ⟨hC', (hcell_sub_iff C' hC' e' (Or.inl rfl)).mp hC'e⟩⟩
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · have he₀_sub : e₀ ⊆ D.graph.locus := by
                rcases Δ.edge_dichotomy e₀ he₀ with ⟨e_orig, he_orig, h0⟩ | hint
                · exact h0.trans (fun z hz ↦ mem_iUnion₂.mpr ⟨e_orig, he_orig, hz⟩)
                · exfalso
                  obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty
                    (hE' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  exact disjoint_left.mp D.disjoint_region_locus
                    (hint ⟨he₂_sub hz1, fun hV ↦ hzV' (hV_sub hV)⟩) (hsub hz1)
              obtain ⟨C, ⟨hC, hCe₀⟩, huniq⟩ := Δ.boundary_edge_unique_cell e₀ he₀ he₀_sub
              exact ⟨C, ⟨hC, (hcell_sub_iff C hC e' (Or.inr rfl)).mpr hCe₀⟩,
                fun C' ⟨hC', hC'e⟩ ↦ huniq C' ⟨hC', (hcell_sub_iff C' hC' e' (Or.inr rfl)).mp hC'e⟩⟩
            · exact Δ.boundary_edge_unique_cell e' (Finset.mem_erase.mp h2).2 hsub
        interior_edge_two_cells := fun e' he' hint' ↦ by
          rw [hE'] at he'
          rcases Finset.mem_insert.mp he' with rfl | h1
          · have he₀_int : e₀ \ (Δ.graph.verts : Set ℂ) ⊆ D.region := by
              rcases Δ.edge_dichotomy e₀ he₀ with ⟨e_orig, he_orig, h0⟩ | hint
              · exfalso
                obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty
                  (hE' ▸ Finset.mem_insert_self _ _)
                exact disjoint_left.mp D.disjoint_region_locus (hint' ⟨hz1, hzV'⟩)
                  (mem_iUnion₂.mpr ⟨e_orig, he_orig, h0 (he₁_sub hz1)⟩)
              · exact hint
            obtain ⟨C₁, hC₁, C₂, hC₂, hne, h1C, h2C, hall⟩ :=
              Δ.interior_edge_two_cells e₀ he₀ he₀_int
            exact ⟨C₁, hC₁, C₂, hC₂, hne,
              (hcell_sub_iff C₁ hC₁ e' (Or.inl rfl)).mpr h1C,
              (hcell_sub_iff C₂ hC₂ e' (Or.inl rfl)).mpr h2C,
              fun C hC hCe ↦ hall C hC ((hcell_sub_iff C hC e' (Or.inl rfl)).mp hCe)⟩
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · have he₀_int : e₀ \ (Δ.graph.verts : Set ℂ) ⊆ D.region := by
                rcases Δ.edge_dichotomy e₀ he₀ with ⟨e_orig, he_orig, h0⟩ | hint
                · exfalso
                  obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty
                    (hE' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  exact disjoint_left.mp D.disjoint_region_locus (hint' ⟨hz1, hzV'⟩)
                    (mem_iUnion₂.mpr ⟨e_orig, he_orig, h0 (he₂_sub hz1)⟩)
                · exact hint
              obtain ⟨C₁, hC₁, C₂, hC₂, hne, h1C, h2C, hall⟩ :=
                Δ.interior_edge_two_cells e₀ he₀ he₀_int
              exact ⟨C₁, hC₁, C₂, hC₂, hne,
                (hcell_sub_iff C₁ hC₁ e' (Or.inr rfl)).mpr h1C,
                (hcell_sub_iff C₂ hC₂ e' (Or.inr rfl)).mpr h2C,
                fun C hC hCe ↦ hall C hC ((hcell_sub_iff C hC e' (Or.inr rfl)).mp hCe)⟩
            · have heG := (Finset.mem_erase.mp h2).2
              have he_int : e' \ (Δ.graph.verts : Set ℂ) ⊆ D.region := by
                intro z ⟨hz1, hzV⟩
                have hzw : z ≠ w := fun h ↦ by
                  have hne_e₀ := (Finset.mem_erase.mp h2).1
                  exact hwV (Δ.graph.edge_disj e' heG e₀ he₀ hne_e₀ ⟨h ▸ hz1, hwe₀⟩)
                exact hint' ⟨hz1, by
                  rw [hV', Finset.coe_insert]
                  rintro (rfl | h)
                  · exact hzw rfl
                  · exact hzV h⟩
              exact Δ.interior_edge_two_cells e' heG he_int }
    exact ⟨Δ', rfl, hV', hlocus, he_map⟩

/-- Subdividing a `PlanarDiskDecomp` at any finite set `W` of points on `Δ.graph.locus`. -/
theorem PlanarDiskDecomp.exists_subdivide_finset {D : PlanarDomain} (Δ : PlanarDiskDecomp D)
    (W : Finset ℂ) (hW : (W : Set ℂ) ⊆ Δ.graph.locus) :
    ∃ Δ' : PlanarDiskDecomp D,
      Δ'.cells = Δ.cells ∧
      Δ'.graph.verts = W ∪ Δ.graph.verts ∧
      Δ'.graph.locus = Δ.graph.locus ∧
      ∀ e' ∈ Δ'.graph.edges, ∃ e ∈ Δ.graph.edges, e' ⊆ e := by
  classical
  induction W using Finset.induction_on generalizing Δ with
  | empty =>
    exact ⟨Δ, rfl, by simp, rfl, fun e he ↦ ⟨e, he, Subset.rfl⟩⟩
  | @insert w s hws ih =>
    have hw : w ∈ Δ.graph.locus := hW (Finset.mem_coe.mpr (Finset.mem_insert_self w s))
    have hs : (s : Set ℂ) ⊆ Δ.graph.locus :=
      (Finset.coe_subset.mpr (Finset.subset_insert w s)).trans hW
    obtain ⟨Δ₁, hC₁, hV₁, hL₁, hE₁⟩ := Δ.exists_subdivide_point hw
    obtain ⟨Δ₂, hC₂, hV₂, hL₂, hE₂⟩ := ih Δ₁ (hL₁.symm ▸ hs)
    refine ⟨Δ₂, hC₂.trans hC₁, ?_, hL₂.trans hL₁, fun e' he' ↦ ?_⟩
    · rw [hV₂, hV₁]; ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    · obtain ⟨e₁, he₁, h1⟩ := hE₂ e' he'
      obtain ⟨e, he, h2⟩ := hE₁ e₁ he₁
      exact ⟨e, he, h1.trans h2⟩

/-! ### 3. Path Gluing and Janiszewski Connectivity Helpers -/

/-- Concatenating two injective paths that meet solely at their shared endpoint yields an
injective path. -/
theorem injective_trans_of_inter_eq_singleton {X : Type*} [TopologicalSpace X] {a b c : X}
    {γ₁ : Path a b} {γ₂ : Path b c} (h₁ : Injective γ₁) (h₂ : Injective γ₂)
    (hinter : range γ₁ ∩ range γ₂ = {b}) : Injective (γ₁.trans γ₂) := by
  intro s t hEq
  simp only [Path.trans_apply] at hEq
  split_ifs at hEq with hs ht ht
  · have hval := congrArg Subtype.val (h₁ hEq)
    exact Subtype.ext (by change 2 * (s : ℝ) = 2 * (t : ℝ) at hval; linarith)
  · have hb : γ₁ ⟨2 * s.val, by linarith [s.property.1], by linarith⟩ = b :=
      mem_singleton_iff.mp (hinter.subset ⟨mem_range_self _, hEq ▸ mem_range_self _⟩)
    have h1 := congrArg Subtype.val (h₁ (hb.trans γ₁.target.symm))
    have h2 := congrArg Subtype.val (h₂ (hEq.symm.trans (hb.trans γ₂.source.symm)))
    change 2 * (s : ℝ) = 1 at h1; change 2 * (t : ℝ) - 1 = 0 at h2
    exact Subtype.ext (by linarith)
  · have hb : γ₂ ⟨2 * s.val - 1, by linarith, by linarith [s.property.2]⟩ = b :=
      mem_singleton_iff.mp (hinter.subset ⟨hEq ▸ mem_range_self _, mem_range_self _⟩)
    have h1 := congrArg Subtype.val (h₂ (hb.trans γ₂.source.symm))
    have h2 := congrArg Subtype.val (h₁ (hEq.symm.trans (hb.trans γ₁.target.symm)))
    change 2 * (s : ℝ) - 1 = 0 at h1; change 2 * (t : ℝ) = 1 at h2
    exact Subtype.ext (by linarith)
  · have hval := congrArg Subtype.val (h₂ hEq)
    exact Subtype.ext (by change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hval; linarith)

/-- A compact simple arc does not separate `ℂ`: any two points off `range γ` lie in the same
connected component of `(range γ)ᶜ`. -/
theorem mem_connectedComponentIn_compl_arc {x y a b : ℂ} {γ : Path x y} (hγ : Injective γ)
    (ha : a ∉ range γ) (hb : b ∉ range γ) :
    b ∈ connectedComponentIn (range γ)ᶜ a := by
  classical
  have hcomp : IsCompact (range γ) := isCompact_range γ.continuous
  have hne : ∀ t : I, (γ t - a) / (γ t - b) ≠ 0 := fun t ↦
    div_ne_zero (sub_ne_zero.mpr fun h ↦ ha ⟨t, h⟩) (sub_ne_zero.mpr fun h ↦ hb ⟨t, h⟩)
  have hcont : Continuous (fun t : I ↦ (γ t - a) / (γ t - b)) :=
    (γ.continuous.sub continuous_const).div (γ.continuous.sub continuous_const)
      (fun t h ↦ hb ⟨t, sub_eq_zero.mp h⟩)
  obtain ⟨L, hLc, hLeq⟩ := exists_continuous_exp_eq_of_unitInterval hcont hne
  let emb := γ.continuous.isClosedEmbedding hγ
  let eγ : I ≃ₜ range γ :=
    { toEquiv := Equiv.ofInjective γ hγ
      continuous_toFun := Continuous.subtype_mk γ.continuous mem_range_self
      continuous_invFun := by
        rw [continuous_iff_isClosed]; intro s hs
        have himg : (Equiv.ofInjective γ hγ).symm ⁻¹' s =
            (Subtype.val : range γ → ℂ) ⁻¹' (γ '' s) := by
          ext ⟨_, ⟨t, rfl⟩⟩
          simp only [mem_preimage, Equiv.ofInjective_symm_apply, mem_image]
          exact ⟨fun ht ↦ ⟨t, ht, rfl⟩, fun ⟨t', ht', hEq⟩ ↦ hγ hEq ▸ ht'⟩
        change IsClosed ((Equiv.ofInjective γ hγ).symm ⁻¹' s)
        rw [himg]; exact (emb.isClosed_iff_image_isClosed.mp hs).preimage continuous_subtypeVal }
  have hlog : TauCeti.HasContinuousLogOn (fun z ↦ (z - a) / (z - b)) (range γ) := by
    rw [TauCeti.hasContinuousLogOn_iff]
    let g : ℂ → ℂ := fun z ↦ if hz : z ∈ range γ then L (eγ.symm ⟨z, hz⟩) else 0
    refine ⟨g, ?_, fun z hz ↦ ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hLc.comp eγ.symm.continuous).congr fun y ↦ by
        simp only [g, Set.domRestrict_apply, y.property, ↓reduceDIte]; rfl
    · simp only [g, hz, ↓reduceDIte, hLeq]
      have hEq : γ (eγ.symm ⟨z, hz⟩) = z := by
        change (eγ (eγ.symm ⟨z, hz⟩) : ℂ) = z
        exact congrArg Subtype.val (eγ.apply_symm_apply ⟨z, hz⟩)
      rw [hEq]
  exact TauCeti.mem_connectedComponentIn_of_hasContinuousLogOn hcomp.isClosed hcomp.isBounded hlog

/-- Iterated Janiszewski theorem for a finite family of pairwise-disjoint compact subsets of `ℂ`. -/
theorem mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint {r : ℕ} {K : Fin r → Set ℂ}
    (hK_comp : ∀ i, IsCompact (K i))
    (hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j))
    {a b : ℂ} (hmem : ∀ i, b ∈ connectedComponentIn (K i)ᶜ a) :
    b ∈ connectedComponentIn (⋃ i : Fin r, K i)ᶜ a := by
  have hstep : ∀ n : ℕ, n ≤ r →
      b ∈ connectedComponentIn (⋃ i : Fin r, ⋃ (_ : i.val < n), K i)ᶜ a := by
    intro n
    induction n with
    | zero =>
      intro _
      have hemp : (⋃ i : Fin r, ⋃ (_ : i.val < 0), K i) = ∅ := by simp
      rw [hemp, compl_empty, connectedComponentIn_univ]
      exact isPreconnected_univ.subset_connectedComponent (mem_univ a) (mem_univ b)
    | succ m ih =>
      intro hm
      let im : Fin r := ⟨m, hm⟩
      let S : Set ℂ := ⋃ i : Fin r, ⋃ (_ : i.val < m), K i
      have hunion : (⋃ i : Fin r, ⋃ (_ : i.val < m + 1), K i) = S ∪ K im := by
        ext z; simp only [S, mem_iUnion, mem_union, Nat.lt_succ_iff_lt_or_eq]
        constructor
        · rintro ⟨i, hlt | heq, hzi⟩
          · exact Or.inl ⟨i, hlt, hzi⟩
          · have hi : i = im := Fin.ext heq
            exact Or.inr (hi ▸ hzi)
        · rintro (⟨i, hlt, hzi⟩ | hzi)
          · exact ⟨i, Or.inl hlt, hzi⟩
          · exact ⟨im, Or.inr rfl, hzi⟩
      have hS_comp : IsCompact S := isCompact_iUnion fun i ↦ isCompact_iUnion fun _ ↦ hK_comp i
      have hST_empty : S ∩ K im = ∅ := by
        ext z; simp only [S, mem_inter_iff, mem_iUnion, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨i, hlt, hzi⟩ hzm
        exact disjoint_left.mp (hK_disj (fun h : i = im ↦ hlt.ne (congrArg Fin.val h))) hzi hzm
      rw [hunion]
      exact TauCeti.janiszewski hS_comp.isClosed (hK_comp im).isClosed hS_comp.isBounded
        (hK_comp im).isBounded (hST_empty ▸ isPreconnected_empty) (ih (Nat.le_of_succ_le hm))
        (hmem im)
  have hfull : (⋃ i : Fin r, ⋃ (_ : i.val < r), K i) = ⋃ i : Fin r, K i := by
    ext z; simp
  rw [← hfull]; exact hstep r le_rfl

/-- Removing an open-connected subset's closed frontier and a simple arc connecting two distinct
boundary circles keeps the remaining region connected. -/
theorem isConnected_sdiff_arc_of_circles {r : ℕ} {U : Set ℂ} (hU_open : IsOpen U)
    {C : Fin r → Set ℂ} (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hfr : frontier U = ⋃ i : Fin r, C i)
    {i₀ i₁ : Fin r} (hi₀₁ : i₀ ≠ i₁)
    (hU_in : U ⊆ TauCeti.jordanInside (C i₀))
    (hU_out : ∀ j, j ≠ i₀ → U ⊆ TauCeti.jordanOutside (C j))
    {p q : ℂ} {β : Path p q} (hβ_inj : Injective β)
    (hp : p ∈ C i₀) (hq : q ∈ C i₁)
    (hβ_int : β '' Ioo (0 : I) 1 ⊆ U) :
    IsConnected (U \ range β) := by
  -- First show `U \ range β` is nonempty (`U` is open and `range β` has empty interior, or pick a
  -- point of `U` off `range β` via `jordanInside (C i₀)`).
  have hU_disj_C : ∀ i, Disjoint U (C i) := fun i ↦ by
    rw [disjoint_left]; intro z hzU hzC
    have hzfr : z ∈ frontier U := hfr ▸ mem_iUnion.mpr ⟨i, hzC⟩
    rw [hU_open.frontier_eq] at hzfr; exact hzfr.2 hzU
  have hβ_inter_i₀ : C i₀ ∩ range β = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hp, β.source_mem_range⟩)
    rintro z ⟨hzC, ⟨t, rfl⟩⟩
    rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.property.1) with ht0 | ht0
    · exact mem_singleton_iff.mpr (by rw [← ht0, β.source])
    · rcases eq_or_lt_of_le (show t ≤ (1 : I) from t.property.2) with ht1 | ht1
      · exfalso
        exact disjoint_left.mp (hC_disj hi₀₁) hzC (by rw [ht1, β.target]; exact hq)
      · exact (disjoint_left.mp (hU_disj_C i₀) (hβ_int ⟨t, ⟨ht0, ht1⟩, rfl⟩) hzC).elim
  have hβ_inter_i₁ : (C i₀ ∪ range β) ∩ C i₁ = {q} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Or.inr β.target_mem_range, hq⟩)
    rintro z ⟨hz0 | ⟨t, rfl⟩, hz1⟩
    · exact (disjoint_left.mp (hC_disj hi₀₁) hz0 hz1).elim
    · rcases eq_or_lt_of_le (show t ≤ (1 : I) from t.property.2) with ht1 | ht1
      · exact mem_singleton_iff.mpr (by rw [ht1, β.target])
      · rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.property.1) with ht0 | ht0
        · exfalso
          exact disjoint_left.mp (hC_disj hi₀₁) (by rw [← ht0, β.source]; exact hp) hz1
        · exact (disjoint_left.mp (hU_disj_C i₁) (hβ_int ⟨t, ⟨ht0, ht1⟩, rfl⟩) hz1).elim
  have hβ_disj_other : ∀ j, j ≠ i₀ → j ≠ i₁ → Disjoint (range β) (C j) := fun j hj0 hj1 ↦ by
    rw [disjoint_left]; rintro _ ⟨t, rfl⟩ hzj
    rcases eq_or_lt_of_le (show (0 : I) ≤ t from t.property.1) with ht0 | ht0
    · exact disjoint_left.mp (hC_disj hj0.symm) (by rw [← ht0, β.source]; exact hp) hzj
    · rcases eq_or_lt_of_le (show t ≤ (1 : I) from t.property.2) with ht1 | ht1
      · exact disjoint_left.mp (hC_disj hj1.symm) (by rw [ht1, β.target]; exact hq) hzj
      · exact disjoint_left.mp (hU_disj_C j) (hβ_int ⟨t, ⟨ht0, ht1⟩, rfl⟩) hzj
  have hne : (U \ range β).Nonempty := by
    obtain ⟨eC⟩ := TauCeti.isJordanCurve_iff.mp (hC i₀)
    have hne_pts : ∃ p' ∈ C i₀, p' ≠ p := by
      let u₁ : Circle := 1
      let u₂ : Circle := -1
      have hu : u₁ ≠ u₂ := by
        intro h; have := congrArg Subtype.val h; norm_num [u₁, u₂] at this
      by_cases h1 : (eC.symm u₁ : ℂ) = p
      · exact ⟨(eC.symm u₂ : ℂ), (eC.symm u₂).property,
          fun h2 ↦ hu (eC.symm.injective (Subtype.ext (h1.trans h2.symm)))⟩
      · exact ⟨(eC.symm u₁ : ℂ), (eC.symm u₁).property, h1⟩
    obtain ⟨p', hp'C, hp'ne⟩ := hne_pts
    have hp'_notβ : p' ∉ range β := fun h ↦
      hp'ne (mem_singleton_iff.mp (hβ_inter_i₀.subset ⟨hp'C, h⟩))
    have hp'_cl : p' ∈ closure U := (hfr ▸ mem_iUnion.mpr ⟨i₀, hp'C⟩ : p' ∈ frontier U).1
    obtain ⟨z, hznotβ, hzU⟩ := mem_closure_iff.mp hp'_cl (range β)ᶜ
      (isCompact_range β.continuous).isClosed.isOpen_compl hp'_notβ
    exact ⟨z, hzU, hznotβ⟩
  obtain ⟨a, ha⟩ := hne
  have haU : a ∈ U := ha.1; have haβ : a ∉ range β := ha.2
  have ha_compl : a ∈ ((⋃ j : Fin r, C j) ∪ range β)ᶜ := by
    rw [mem_compl_iff, mem_union, not_or]
    exact ⟨fun h ↦ by
      rcases mem_iUnion.mp h with ⟨j, hj⟩; exact disjoint_left.mp (hU_disj_C j) haU hj, haβ⟩
  have hcc_conn : IsConnected (connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a) :=
    isConnected_connectedComponentIn_iff.mpr ha_compl
  have hcc_sub : connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a ⊆ U \ range β := by
    have hcc_disj_fr :
        Disjoint (connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a) (frontier U) := by
      rw [hfr, disjoint_left]; intro z hz hzC
      exact connectedComponentIn_subset _ _ hz (Or.inl hzC)
    have hcc_sub_U : connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a ⊆ U := by
      have hcov : connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a ⊆ U ∪ (closure U)ᶜ := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · exact Or.inr fun hcl ↦
            disjoint_left.mp hcc_disj_fr hz (hU_open.frontier_eq.symm ▸ ⟨hcl, hzU⟩)
      by_contra hnot
      obtain ⟨z, hzcc, hznotU⟩ := not_subset.mp hnot
      obtain ⟨w, _, hwU, hwnotcl⟩ := hcc_conn.isPreconnected U (closure U)ᶜ hU_open
        isClosed_closure.isOpen_compl hcov ⟨a, mem_connectedComponentIn ha_compl, haU⟩
        ⟨z, hzcc, (hcov hzcc).resolve_left hznotU⟩
      exact hwnotcl (subset_closure hwU)
    exact fun z hz ↦ ⟨hcc_sub_U hz, fun hzβ ↦ connectedComponentIn_subset _ _ hz (Or.inr hzβ)⟩
  have hsub_cc : U \ range β ⊆ connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a := by
    intro b ⟨hbU, hbβ⟩
    have hcomp_i₀ : b ∈ connectedComponentIn (C i₀)ᶜ a := by
      rw [(hC i₀).connectedComponentIn_compl_eq_jordanInside (hU_in haU)]; exact hU_in hbU
    have hcomp_β : b ∈ connectedComponentIn (range β)ᶜ a :=
      mem_connectedComponentIn_compl_arc hβ_inj haβ hbβ
    have hcomp_i₁ : b ∈ connectedComponentIn (C i₁)ᶜ a := by
      rw [(hC i₁).connectedComponentIn_compl_eq_jordanOutside (hU_out i₁ hi₀₁.symm haU)]
      exact hU_out i₁ hi₀₁.symm hbU
    have hS01 : b ∈ connectedComponentIn (C i₀ ∪ range β)ᶜ a :=
      TauCeti.janiszewski (hC i₀).isClosed (isCompact_range β.continuous).isClosed
        (hC i₀).isCompact.isBounded (isCompact_range β.continuous).isBounded
        (hβ_inter_i₀ ▸ isPreconnected_singleton) hcomp_i₀ hcomp_β
    have hS012 : b ∈ connectedComponentIn ((C i₀ ∪ range β) ∪ C i₁)ᶜ a :=
      TauCeti.janiszewski ((hC i₀).isClosed.union (isCompact_range β.continuous).isClosed)
        (hC i₁).isClosed
        ((hC i₀).isCompact.isBounded.union (isCompact_range β.continuous).isBounded)
        (hC i₁).isCompact.isBounded (hβ_inter_i₁ ▸ isPreconnected_singleton) hS01 hcomp_i₁
    let K_rest : Fin r → Set ℂ := fun j ↦ if j = i₀ ∨ j = i₁ then ∅ else C j
    have hK_rest_comp : ∀ j, IsCompact (K_rest j) := fun j ↦ by
      dsimp only [K_rest]; split_ifs
      · exact isCompact_empty
      · exact (hC j).isCompact
    have hK_rest_disj : Pairwise fun j k ↦ Disjoint (K_rest j) (K_rest k) := fun j k hjk ↦ by
      dsimp only [K_rest]; split_ifs
      · exact disjoint_bot_left
      · exact disjoint_bot_left
      · exact disjoint_bot_right
      · exact hC_disj hjk
    have hK_rest_mem : ∀ j, b ∈ connectedComponentIn (K_rest j)ᶜ a := fun j ↦ by
      dsimp only [K_rest]; split_ifs with h
      · rw [compl_empty, connectedComponentIn_univ]
        exact isPreconnected_univ.subset_connectedComponent (mem_univ a) (mem_univ b)
      · push Not at h
        rw [(hC j).connectedComponentIn_compl_eq_jordanOutside (hU_out j h.1 haU)]
        exact hU_out j h.1 hbU
    have hcomp_rest : b ∈ connectedComponentIn (⋃ j : Fin r, K_rest j)ᶜ a :=
      mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint
        hK_rest_comp hK_rest_disj hK_rest_mem
    have hdisj_S_rest : (((C i₀ ∪ range β) ∪ C i₁) ∩ ⋃ j : Fin r, K_rest j) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_union, mem_iUnion, mem_empty_iff_false, iff_false, not_and]
      rintro ((hz0 | hzβ) | hz1) ⟨j, hzj⟩
      · dsimp only [K_rest] at hzj; split_ifs at hzj with h
        · exact hzj
        · push Not at h; exact disjoint_left.mp (hC_disj h.1.symm) hz0 hzj
      · dsimp only [K_rest] at hzj; split_ifs at hzj with h
        · exact hzj
        · push Not at h; exact disjoint_left.mp (hβ_disj_other j h.1 h.2) hzβ hzj
      · dsimp only [K_rest] at hzj; split_ifs at hzj with h
        · exact hzj
        · push Not at h; exact disjoint_left.mp (hC_disj h.2.symm) hz1 hzj
    have hS012_comp : IsCompact ((C i₀ ∪ range β) ∪ C i₁) :=
      ((hC i₀).isCompact.union (isCompact_range β.continuous)).union (hC i₁).isCompact
    have hrest_comp : IsCompact (⋃ j : Fin r, K_rest j) := isCompact_iUnion hK_rest_comp
    have hcomp_all :
        b ∈ connectedComponentIn (((C i₀ ∪ range β) ∪ C i₁) ∪ ⋃ j : Fin r, K_rest j)ᶜ a :=
      TauCeti.janiszewski hS012_comp.isClosed hrest_comp.isClosed hS012_comp.isBounded
        hrest_comp.isBounded (hdisj_S_rest ▸ isPreconnected_empty) hS012 hcomp_rest
    have hunion_eq : ((C i₀ ∪ range β) ∪ C i₁) ∪ ⋃ j : Fin r, K_rest j =
        (⋃ j : Fin r, C j) ∪ range β := by
      ext z; simp only [mem_union, mem_iUnion]
      constructor
      · rintro (((h | h) | h) | ⟨j, h⟩)
        · exact Or.inl ⟨i₀, h⟩
        · exact Or.inr h
        · exact Or.inl ⟨i₁, h⟩
        · dsimp only [K_rest] at h; split_ifs at h
          · exact False.elim h
          · exact Or.inl ⟨j, h⟩
      · rintro (⟨j, hzj⟩ | hzβ)
        · by_cases h0 : j = i₀
          · exact Or.inl (Or.inl (Or.inl (h0 ▸ hzj)))
          · by_cases h1 : j = i₁
            · exact Or.inl (Or.inr (h1 ▸ hzj))
            · refine Or.inr ⟨j, ?_⟩
              dsimp only [K_rest]; simp only [h0, h1, or_self, ↓reduceIte]; exact hzj
        · exact Or.inl (Or.inl (Or.inr hzβ))
    rwa [hunion_eq] at hcomp_all
  have hEq : U \ range β = connectedComponentIn ((⋃ j : Fin r, C j) ∪ range β)ᶜ a :=
    Subset.antisymm hsub_cc hcc_sub
  rwa [hEq]

/-- If two planar graphs `G₁, G₂` both cover a subset `A ⊆ ℂ` by edges contained in `A`
(every edge of `G_i` is either contained in `A` or disjoint from `A` on its open interior) and
have the same vertices on `A`, then they have the exact same edges contained in `A`. -/
theorem PlanarGraph.edges_on_subset_eq_of_verts_eq {G₁ G₂ : PlanarGraph} {A : Set ℂ}
    (hA₁ : A ⊆ G₁.locus) (hA₂ : A ⊆ G₂.locus)
    (hdich₁ : ∀ e ∈ G₁.edges, e ⊆ A ∨ Disjoint (e \ (G₁.verts : Set ℂ)) A)
    (hdich₂ : ∀ e ∈ G₂.edges, e ⊆ A ∨ Disjoint (e \ (G₂.verts : Set ℂ)) A)
    (hverts : (G₁.verts : Set ℂ) ∩ A = (G₂.verts : Set ℂ) ∩ A) :
    ∀ e : Set ℂ, (e ∈ G₁.edges ∧ e ⊆ A) ↔ (e ∈ G₂.edges ∧ e ⊆ A) := by
  have hdir : ∀ (H₁ H₂ : PlanarGraph),
      A ⊆ H₂.locus →
      (∀ e ∈ H₂.edges, e ⊆ A ∨ Disjoint (e \ (H₂.verts : Set ℂ)) A) →
      (H₁.verts : Set ℂ) ∩ A = (H₂.verts : Set ℂ) ∩ A →
      ∀ e ∈ H₁.edges, e ⊆ A → e ∈ H₂.edges ∧ e ⊆ A := by
    intro H₁ H₂ hcov₂ hd₂ hv e he₁ heA
    obtain ⟨z₀, hz₀e, hz₀V₁⟩ := H₁.edge_sdiff_verts_nonempty he₁
    have hz₀A : z₀ ∈ A := heA hz₀e
    have hz₀V₂ : z₀ ∉ (H₂.verts : Set ℂ) := fun h ↦
      hz₀V₁ ((hv.symm.subset ⟨h, hz₀A⟩).1)
    obtain ⟨e₂, he₂, hz₀e₂⟩ := mem_iUnion₂.mp (hcov₂ hz₀A)
    have he₂A : e₂ ⊆ A := (hd₂ e₂ he₂).resolve_right fun hd ↦
      disjoint_left.mp hd ⟨hz₀e₂, hz₀V₂⟩ hz₀A
    -- Both `e \ H₁.verts` and `e₂ \ H₂.verts` are connected and avoid both vertex sets.
    have hopen_conn : ∀ (H : PlanarGraph) {e' : Set ℂ}, e' ∈ H.edges →
        IsConnected (e' \ (H.verts : Set ℂ)) := fun H e' he' ↦ by
      obtain ⟨a, haV, b, hbV, _, γ, hγ, rfl, hinter⟩ := H.edge_arc e' he'
      have hEq : range γ \ (H.verts : Set ℂ) = γ '' Ioo (0 : I) 1 := by
        ext z; constructor
        · rintro ⟨⟨t, rfl⟩, hzV⟩
          refine ⟨t, ⟨lt_of_le_of_ne t.property.1 fun h ↦ hzV (by rw [← h, γ.source]; exact haV),
            lt_of_le_of_ne t.property.2 fun h ↦ hzV (by rw [h, γ.target]; exact hbV)⟩, rfl⟩
        · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
          refine ⟨mem_range_self t, fun hzV ↦ ?_⟩
          rcases hinter.subset ⟨mem_range_self t, hzV⟩ with h | h
          · exact h0.ne' (hγ (h.trans γ.source.symm))
          · exact h1.ne (hγ (h.trans γ.target.symm))
      rw [hEq]
      exact (isConnected_Ioo zero_lt_one).image γ γ.continuous.continuousOn
    have hsub12 : e \ (H₁.verts : Set ℂ) ⊆ e₂ := by
      classical
      let rest : Set ℂ := ⋃ e' ∈ H₂.edges.erase e₂, e'
      have hrest_closed : IsClosed rest :=
        isClosed_biUnion_finset fun _ he' ↦ H₂.isClosed_edge (Finset.mem_erase.mp he').2
      have hcov : e \ (H₁.verts : Set ℂ) ⊆ e₂ ∪ rest := fun z ⟨hze, _⟩ ↦ by
        obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp (hcov₂ (heA hze))
        by_cases hEq : e' = e₂
        · exact Or.inl (hEq ▸ hze')
        · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hze'⟩)
      have hdisj_er : Disjoint (e \ (H₁.verts : Set ℂ)) (e₂ ∩ rest) := by
        rw [disjoint_left]
        rintro z ⟨hze, hzV₁⟩ ⟨hze₂, hzr⟩
        obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp hzr
        obtain ⟨hne, he'H₂⟩ := Finset.mem_erase.mp he'
        have hzV₂ : z ∈ (H₂.verts : Set ℂ) := H₂.edge_disj e' he'H₂ e₂ he₂ hne ⟨hze', hze₂⟩
        exact hzV₁ (hv.symm.subset ⟨hzV₂, heA hze⟩).1
      by_contra hnot
      obtain ⟨z, hz, hznot⟩ := not_subset.mp hnot
      have hcov2 : e \ (H₁.verts : Set ℂ) ⊆ e₂ᶜ ∪ restᶜ := fun w hw ↦ by
        by_contra hboth
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
        exact disjoint_left.mp hdisj_er hw hboth
      obtain ⟨w, hw, hwn2, hwnr⟩ := (hopen_conn H₁ he₁).isPreconnected e₂ᶜ restᶜ
        (H₂.isClosed_edge he₂).isOpen_compl hrest_closed.isOpen_compl hcov2 ⟨z, hz, hznot⟩
        ⟨z₀, ⟨hz₀e, hz₀V₁⟩, fun hr ↦ disjoint_left.mp hdisj_er ⟨hz₀e, hz₀V₁⟩ ⟨hz₀e₂, hr⟩⟩
      exact (hcov hw).elim hwn2 hwnr
    have hsub_cl : e ⊆ e₂ := by
      rw [← H₁.closure_edge_sdiff_verts he₁]
      exact (H₂.isClosed_edge he₂).closure_subset_iff.mpr hsub12
    have hsub21 : e₂ \ (H₂.verts : Set ℂ) ⊆ e := by
      obtain ⟨a₂, _, b₂, _, _, γ₂, hγ₂, hγ₂_eq, hγ₂V⟩ := H₂.edge_arc e₂ he₂
      subst hγ₂_eq
      obtain ⟨a₁, ha₁V, b₁, hb₁V, hab₁, γ₁, _, hγ₁_eq, _⟩ := H₁.edge_arc e he₁
      have ha₁_end : a₁ ∈ ({a₂, b₂} : Set ℂ) := by
        have h1 : a₁ ∈ range γ₂ := hsub_cl (hγ₁_eq ▸ γ₁.source_mem_range)
        have h2 : a₁ ∈ (H₂.verts : Set ℂ) :=
          (hv.subset ⟨ha₁V, heA (hγ₁_eq ▸ γ₁.source_mem_range)⟩).1
        exact hγ₂V.subset ⟨h1, h2⟩
      have hb₁_end : b₁ ∈ ({a₂, b₂} : Set ℂ) := by
        have h1 : b₁ ∈ range γ₂ := hsub_cl (hγ₁_eq ▸ γ₁.target_mem_range)
        have h2 : b₁ ∈ (H₂.verts : Set ℂ) :=
          (hv.subset ⟨hb₁V, heA (hγ₁_eq ▸ γ₁.target_mem_range)⟩).1
        exact hγ₂V.subset ⟨h1, h2⟩
      have h0_mem : (0 : I) ∈ γ₂ ⁻¹' e := by
        change γ₂ 0 ∈ e; rw [γ₂.source, ← hγ₁_eq]
        rcases ha₁_end with rfl | rfl
        · exact γ₁.source_mem_range
        · rcases hb₁_end with rfl | hEq
          · exact γ₁.target_mem_range
          · exact (hab₁ hEq.symm).elim
      have h1_mem : (1 : I) ∈ γ₂ ⁻¹' e := by
        change γ₂ 1 ∈ e; rw [γ₂.target, ← hγ₁_eq]
        rcases ha₁_end with rfl | rfl
        · rcases hb₁_end with hEq | rfl
          · exact (hab₁ hEq.symm).elim
          · exact γ₁.target_mem_range
        · exact γ₁.source_mem_range
      let emb := γ₂.continuous.isClosedEmbedding hγ₂
      have hpre_conn : IsPreconnected (γ₂ ⁻¹' e) := by
        have himg : γ₂ '' (γ₂ ⁻¹' e) = e := image_preimage_eq_iff.mpr hsub_cl
        exact (emb.isInducing.isPreconnected_image (s := γ₂ ⁻¹' e)).mp
          (by rw [himg]; exact (H₁.isConnected_edge he₁).isPreconnected)
      rintro z ⟨⟨t, rfl⟩, -⟩
      exact hpre_conn.Icc_subset h0_mem h1_mem ⟨t.property.1, t.property.2⟩
    have hEq : e = e₂ := Subset.antisymm hsub_cl (by
      rw [← H₂.closure_edge_sdiff_verts he₂]
      exact (H₁.isClosed_edge he₁).closure_subset_iff.mpr hsub21)
    exact ⟨hEq ▸ he₂, heA⟩
  intro e
  exact ⟨fun ⟨h1, h2⟩ ↦ hdir G₁ G₂ hA₂ hdich₂ hverts e h1 h2,
    fun ⟨h1, h2⟩ ↦ hdir G₂ G₁ hA₁ hdich₁ hverts.symm e h1 h2⟩

end Homeomorph.MappingClassGroup

