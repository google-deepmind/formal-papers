module

public import PaperLib.Topology.SurfaceMappingClass.ConnectedCubicGraph

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.JordanCurve.Separation

/-!
# Two Distinct Complementary Faces Across Every Edge

Provides general topology lemmas for connected components of open sets under open-embedding
charts and in locally connected spaces (`PaperLib.Topology.SurfaceMappingClass`), and establishes
that for any embedded surface graph `G` with `CycleCover` and `FaceInDisks φ` on a compact
Hausdorff 2-manifold `S`, the two local side disks across any edge `e` belong to **two distinct**
complementary faces `F₁ ≠ F₂` (`TopologicalSpace.two_distinct_faces_across_edge`), and this
unordered pair `{F₁, F₂}` is independent of the interior point along `e`
(`TopologicalSpace.exists_unique_two_faces_of_edge`).
-/

public section

noncomputable section

open Complex Metric Real Set TauCeti Topology unitInterval

namespace PaperLib.Topology.SurfaceMappingClass

/-! ### 0. General Component Topology Under Open Embeddings and Local Connectedness -/

/-- A connected component `connectedComponentIn U x₀` of an open set `U` is open whenever every
point of the component lies in the range of an open embedding from a locally connected space. -/
theorem isOpen_connectedComponentIn_of_open_cover
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set S} (hU : IsOpen U) {x₀ : S}
    (hcov : ∀ y ∈ connectedComponentIn U x₀, ∃ φ : X → S, IsOpenEmbedding φ ∧ y ∈ range φ) :
    IsOpen (connectedComponentIn U x₀) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨φ, hφ, z, rfl⟩ := hcov y hy
  have hzU : z ∈ φ ⁻¹' U := connectedComponentIn_subset U x₀ hy
  have hopen : IsOpen (connectedComponentIn (φ ⁻¹' U) z) :=
    (hU.preimage hφ.continuous).connectedComponentIn
  refine ⟨φ '' connectedComponentIn (φ ⁻¹' U) z, ?_, hφ.isOpenMap _ hopen,
    ⟨z, mem_connectedComponentIn hzU, rfl⟩⟩
  rw [connectedComponentIn_eq hy]
  exact (isPreconnected_connectedComponentIn.image φ
    hφ.continuous.continuousOn).subset_connectedComponentIn
    ⟨z, mem_connectedComponentIn hzU, rfl⟩
    (image_subset_iff.mpr (connectedComponentIn_subset _ _))

/-- If a connected component `connectedComponentIn U x₀` of an open set `U` lies inside the range
of an open embedding from a locally connected space, then it is open in `S`. -/
theorem isOpen_connectedComponentIn_of_subset_range
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] [LocallyConnectedSpace X]
    {φ : X → S} (hφ : IsOpenEmbedding φ) {U : Set S} (hU : IsOpen U) {x₀ : S}
    (hF_rng : connectedComponentIn U x₀ ⊆ range φ) :
    IsOpen (connectedComponentIn U x₀) :=
  isOpen_connectedComponentIn_of_open_cover hU fun _ hy ↦ ⟨φ, hφ, hF_rng hy⟩

/-- The preimage of a connected set contained in the range of a topological embedding is
connected. -/
theorem isConnected_preimage_of_subset_range
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {φ : X → S} (hφ : IsEmbedding φ) {F : Set S}
    (hF_conn : IsConnected F) (hF_rng : F ⊆ range φ) :
    IsConnected (φ ⁻¹' F) := by
  let φH : X ≃ₜ range φ := hφ.toHomeomorph
  let Usub : Set (range φ) := Subtype.val ⁻¹' F
  have hV_eq : φ ⁻¹' F = φH.symm '' Usub := by
    ext z
    simp only [Usub, mem_preimage, mem_image]
    constructor
    · intro hz
      exact ⟨⟨φ z, mem_range_self z⟩, hz, φH.symm_apply_apply z⟩
    · rintro ⟨⟨_, w, rfl⟩, hw, rfl⟩
      have hww : φH.symm ⟨φ w, mem_range_self w⟩ = w := φH.symm_apply_apply w
      simpa [hww] using hw
  obtain ⟨x₀, hx₀⟩ := hF_conn.nonempty
  have hUsub_conn : IsConnected Usub := by
    refine ⟨⟨⟨x₀, hF_rng hx₀⟩, hx₀⟩, ?_⟩
    intro A B hA hB hcov ⟨a, haU, haA⟩ ⟨b, hbU, hbB⟩
    obtain ⟨A', hA', rfl⟩ := isOpen_induced_iff.mp hA
    obtain ⟨B', hB', rfl⟩ := isOpen_induced_iff.mp hB
    obtain ⟨y, hyU, hyA', hyB'⟩ := hF_conn.isPreconnected A' B' hA' hB'
      (fun y hy ↦ hcov (show (⟨y, hF_rng hy⟩ : range φ) ∈ Usub from hy))
      ⟨a.val, haU, haA⟩ ⟨b.val, hbU, hbB⟩
    exact ⟨⟨y, hF_rng hyU⟩, hyU, hyA', hyB'⟩
  rw [hV_eq]
  exact hUsub_conn.image _ φH.symm.continuous.continuousOn

/-- If `φ` is continuous and injective and `closure F ⊆ φ '' V`, then
`closure (φ ⁻¹' F) ⊆ V`. -/
theorem closure_preimage_subset_of_closure_subset_image
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {φ : X → S} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    {F : Set S} {V : Set X} (hF_sub : closure F ⊆ φ '' V) :
    closure (φ ⁻¹' F) ⊆ V := by
  intro z hz
  have hφz : φ z ∈ closure F :=
    (closure_mono (image_preimage_subset φ F))
      (image_closure_subset_closure_image hφ_cont ⟨z, hz, rfl⟩)
  obtain ⟨w, hw, hweq⟩ := hF_sub hφz
  exact hφ_inj hweq ▸ hw

/-- If `φ : X → S` is continuous into a Hausdorff space, `F ⊆ range φ`, and
`closure (φ ⁻¹' F)` is compact, then `φ '' closure (φ ⁻¹' F) = closure F`. -/
theorem image_closure_preimage_eq
    {S X : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X]
    {φ : X → S} (hφ_cont : Continuous φ) {F : Set S}
    (hF_rng : F ⊆ range φ) (hcomp : IsCompact (closure (φ ⁻¹' F))) :
    φ '' closure (φ ⁻¹' F) = closure F := by
  refine Subset.antisymm
    ((image_closure_subset_closure_image hφ_cont).trans
      (closure_mono (image_preimage_subset φ F))) ?_
  have hclosed : IsClosed (φ '' closure (φ ⁻¹' F)) := (hcomp.image hφ_cont).isClosed
  refine hclosed.closure_subset_iff.mpr fun y hy ↦ ?_
  obtain ⟨z, rfl⟩ := hF_rng hy
  exact ⟨z, subset_closure hy, rfl⟩

/-- If `φ : X → S` is continuous and injective, `F` is open with `F ⊆ range φ`, and
`φ '' closure (φ ⁻¹' F) = closure F`, then `φ '' frontier (φ ⁻¹' F) = frontier F`. -/
theorem image_frontier_preimage_eq
    {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {φ : X → S} (hφ_cont : Continuous φ) (hφ_inj : Function.Injective φ)
    {F : Set S} (hF_open : IsOpen F) (hF_rng : F ⊆ range φ)
    (hcl_eq : φ '' closure (φ ⁻¹' F) = closure F) :
    φ '' frontier (φ ⁻¹' F) = frontier F := by
  rw [(hF_open.preimage hφ_cont).frontier_eq, hF_open.frontier_eq, image_sdiff hφ_inj,
    hcl_eq, image_preimage_eq_iff.mpr hF_rng]

/-- Pulling back a connected component `F = connectedComponentIn U x₀` of an open set `U` whose
closure lies inside `φ '' V` for a precompact set `V ⊆ X` (`IsCompact (closure V)`). -/
theorem preimage_connectedComponentIn_of_precompact
    {S X : Type*} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace X] [LocallyConnectedSpace X]
    {φ : X → S} (hφ : IsOpenEmbedding φ) {U : Set S} (hU : IsOpen U)
    {x₀ : S} (hx₀ : x₀ ∈ U) {V : Set X} (hV_comp : IsCompact (closure V))
    (hF_sub : closure (connectedComponentIn U x₀) ⊆ φ '' V) :
    let F := connectedComponentIn U x₀
    IsOpen F ∧ IsOpen (φ ⁻¹' F) ∧ IsConnected (φ ⁻¹' F) ∧
      closure (φ ⁻¹' F) ⊆ V ∧ φ '' closure (φ ⁻¹' F) = closure F ∧
      φ '' frontier (φ ⁻¹' F) = frontier F := by
  intro F
  have hF_rng : F ⊆ range φ :=
    subset_closure.trans (hF_sub.trans (image_subset_range φ V))
  have hF_open : IsOpen F := isOpen_connectedComponentIn_of_subset_range hφ hU hF_rng
  have hV_open : IsOpen (φ ⁻¹' F) := hF_open.preimage hφ.continuous
  have hF_conn : IsConnected F :=
    ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, isPreconnected_connectedComponentIn⟩
  have hV_conn : IsConnected (φ ⁻¹' F) :=
    isConnected_preimage_of_subset_range hφ.isEmbedding hF_conn hF_rng
  have hcl_sub : closure (φ ⁻¹' F) ⊆ V :=
    closure_preimage_subset_of_closure_subset_image hφ.continuous hφ.injective hF_sub
  have hcomp : IsCompact (closure (φ ⁻¹' F)) :=
    hV_comp.of_isClosed_subset isClosed_closure (hcl_sub.trans subset_closure)
  have hcl_eq : φ '' closure (φ ⁻¹' F) = closure F :=
    image_closure_preimage_eq hφ.continuous hF_rng hcomp
  have hfr_eq : φ '' frontier (φ ⁻¹' F) = frontier F :=
    image_frontier_preimage_eq hφ.continuous hφ.injective hF_open hF_rng hcl_eq
  exact ⟨hF_open, hV_open, hV_conn, hcl_sub, hcl_eq, hfr_eq⟩

/-- Pulling back a connected component `F = connectedComponentIn U x₀` of an open set `U` whose
closure lies inside `φ '' ball c r` for an arbitrary center `c : ℂ` and radius `r : ℝ`. -/
theorem preimage_connectedComponentIn_of_ball
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {U : Set S} (hU : IsOpen U)
    {x₀ : S} (hx₀ : x₀ ∈ U) (c : ℂ) (r : ℝ)
    (hF_sub : closure (connectedComponentIn U x₀) ⊆ φ '' ball c r) :
    let F := connectedComponentIn U x₀
    IsOpen F ∧ IsOpen (φ ⁻¹' F) ∧ IsConnected (φ ⁻¹' F) ∧
      closure (φ ⁻¹' F) ⊆ ball c r ∧ φ '' closure (φ ⁻¹' F) = closure F ∧
      φ '' frontier (φ ⁻¹' F) = frontier F :=
  preimage_connectedComponentIn_of_precompact hφ hU hx₀
    ((isCompact_closedBall c r).of_isClosed_subset isClosed_closure
      (isClosed_closedBall.closure_subset_iff.mpr ball_subset_closedBall))
    hF_sub

/-- If every connected component of `U` is open, then the frontier of every connected component
of `U` lies in `Uᶜ`. -/
theorem frontier_connectedComponentIn_subset_compl_of_isOpen
    {S : Type*} [TopologicalSpace S] {U : Set S}
    (hopen : ∀ x : S, IsOpen (connectedComponentIn U x)) (x₀ : S) :
    frontier (connectedComponentIn U x₀) ⊆ Uᶜ := by
  intro y hy hyU
  rw [(hopen x₀).frontier_eq] at hy
  obtain ⟨u, huY, huX⟩ :=
    mem_closure_iff.mp hy.1 _ (hopen y) (mem_connectedComponentIn hyU)
  have heq : connectedComponentIn U y = connectedComponentIn U x₀ :=
    (connectedComponentIn_eq huY).trans (connectedComponentIn_eq huX).symm
  exact hy.2 (heq ▸ mem_connectedComponentIn hyU)

/-- In a locally connected space, the frontier of any connected component of an open set `U`
lies in `Uᶜ`. -/
theorem frontier_connectedComponentIn_subset_compl
    {S : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]
    {U : Set S} (hU : IsOpen U) (x₀ : S) :
    frontier (connectedComponentIn U x₀) ⊆ Uᶜ :=
  frontier_connectedComponentIn_subset_compl_of_isOpen (fun _ ↦ hU.connectedComponentIn) x₀

/-- In a locally connected Hausdorff space, every complementary face of an embedded surface graph
is open. -/
theorem isOpen_face {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyConnectedSpace S]
    (G : TopologicalSpace.EmbeddedSurfaceGraph S) (x : S) :
    IsOpen (connectedComponentIn G.carrierᶜ x) :=
  G.isClosed_carrier.isOpen_compl.connectedComponentIn

/-- In a locally connected Hausdorff space, the frontier of any complementary face of an embedded
surface graph lies in `G.carrier`. -/
theorem frontier_face_subset_carrier
    {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyConnectedSpace S]
    (G : TopologicalSpace.EmbeddedSurfaceGraph S) (x₀ : S) :
    frontier (connectedComponentIn G.carrierᶜ x₀) ⊆ G.carrier := by
  simpa [compl_compl] using
    frontier_connectedComponentIn_subset_compl G.isClosed_carrier.isOpen_compl x₀

end PaperLib.Topology.SurfaceMappingClass

namespace TopologicalSpace

/-! ### 1. Face Edges and Two Distinct Faces Across Every Edge -/

section TwoDistinctFaces

/-- The finset of edges of `G` whose midpoint `G.edge e unitMidpoint` lies on `frontier F`. -/
@[expose]
def faceEdges {S : Type*} [TopologicalSpace S] (G : EmbeddedSurfaceGraph S) (F : Set S)
    [DecidablePred fun e : Fin G.numEdges ↦ G.edge e unitMidpoint ∈ frontier F] :
    Finset (Fin G.numEdges) :=
  Finset.univ.filter fun e ↦ G.edge e unitMidpoint ∈ frontier F

@[simp]
theorem mem_faceEdges_iff {S : Type*} [TopologicalSpace S] (G : EmbeddedSurfaceGraph S)
    (F : Set S) [DecidablePred fun e : Fin G.numEdges ↦ G.edge e unitMidpoint ∈ frontier F]
    (e : Fin G.numEdges) :
    e ∈ faceEdges G F ↔ G.edge e unitMidpoint ∈ frontier F := by
  simp [faceEdges]

private lemma unitMidpoint_mem_Ioo_fb : unitMidpoint ∈ Ioo (0 : I) 1 :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- Every complementary face `connectedComponentIn G.carrierᶜ x` is open in `S`.
See `PaperLib.Topology.SurfaceMappingClass.isOpen_connectedComponentIn_of_open_cover` and
`PaperLib.Topology.SurfaceMappingClass.isOpen_face` for the general versions. -/
theorem isOpen_face_of_atlas {S : Type*} [TopologicalSpace S] [T2Space S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (x : S) :
    IsOpen (connectedComponentIn G.carrierᶜ x) :=
  PaperLib.Topology.SurfaceMappingClass.isOpen_connectedComponentIn_of_open_cover
    G.isClosed_carrier.isOpen_compl fun y _ ↦ by
      obtain ⟨i, z, -, rfl⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ y)
      exact ⟨φ i, hφ_open i, z, rfl⟩

/-- Pulling back a face `F` whose closure lies inside `φ '' ball 0 3` yields an open connected
planar domain `φ ⁻¹' F` with `closure (φ ⁻¹' F) ⊆ ball 0 3`,
`φ '' closure (φ ⁻¹' F) = closure F`, and `φ '' frontier (φ ⁻¹' F) = frontier F`.
See `PaperLib.Topology.SurfaceMappingClass.preimage_connectedComponentIn_of_precompact` and
`PaperLib.Topology.SurfaceMappingClass.preimage_connectedComponentIn_of_ball` for general
versions. -/
theorem isOpen_preimage_face_and_connected {S : Type*} [TopologicalSpace S] [T2Space S]
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ) (G : EmbeddedSurfaceGraph S)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ)
    (hF_sub : closure (connectedComponentIn G.carrierᶜ x₀) ⊆ φ '' ball (0 : ℂ) 3) :
    let F := connectedComponentIn G.carrierᶜ x₀
    IsOpen F ∧ IsOpen (φ ⁻¹' F) ∧ IsConnected (φ ⁻¹' F) ∧
      closure (φ ⁻¹' F) ⊆ ball (0 : ℂ) 3 ∧ φ '' closure (φ ⁻¹' F) = closure F ∧
      φ '' frontier (φ ⁻¹' F) = frontier F :=
  PaperLib.Topology.SurfaceMappingClass.preimage_connectedComponentIn_of_ball
    hφ G.isClosed_carrier.isOpen_compl hx₀ 0 3 hF_sub

/-- The frontier of any complementary face lies inside `G.carrier`.
See `PaperLib.Topology.SurfaceMappingClass.frontier_connectedComponentIn_subset_compl` and
`PaperLib.Topology.SurfaceMappingClass.frontier_face_subset_carrier` for the general
locally connected versions. -/
theorem frontier_face_subset_carrier {S : Type*} [TopologicalSpace S] [T2Space S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (x₀ : S) :
    frontier (connectedComponentIn G.carrierᶜ x₀) ⊆ G.carrier := by
  simpa [compl_compl] using
    PaperLib.Topology.SurfaceMappingClass.frontier_connectedComponentIn_subset_compl_of_isOpen
      (isOpen_face_of_atlas hφ_open hφ_cov G) x₀

private lemma radial_path_injective {h : ℂ ≃ₜ ℂ} {w : ℂ} (hw : w ≠ 0) :
    Function.Injective (fun t : I ↦ h ((t : ℝ) • w)) := fun t₁ t₂ heq ↦ by
  have h' := h.injective heq
  have hsub : ((t₁ : ℝ) - (t₂ : ℝ)) • w = 0 := by rw [sub_smul, h', sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hw0
  · exact Subtype.ext (by linarith)
  · exact (hw hw0).elim

private lemma radial_sub_mem_ball {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) {t : I} (ht : t < 1) :
    (t : ℝ) • w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.property.1, mem_sphere_zero_iff_norm.mp
      hw,
    mul_one]
  exact ht

private lemma open_edge_sides_in_single_face_absurd
    {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover)
    {φ : ℂ → S} (hφ : IsOpenEmbedding φ)
    {x₀ : S} (hx₀ : x₀ ∈ G.carrierᶜ)
    (hF_rng : connectedComponentIn G.carrierᶜ x₀ ⊆ range φ)
    (e : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    {a b : I} {W : Set S} {h₁ h₂ : ℂ ≃ₜ ℂ}
    (hat : a < t₀) (htb : t₀ < b)
    (hW_open : IsOpen W) (hW_mem : G.edge e t₀ ∈ W)
    (hW_G : W ∩ G.carrier = G.edge e '' Ioo a b)
    (hW_split : W \ G.carrier =
      (φ '' (h₁ '' ball (0 : ℂ) 1)) ∪ (φ '' (h₂ '' ball (0 : ℂ) 1)))
    (hdisj : Disjoint (φ '' (h₁ '' ball (0 : ℂ) 1)) (φ '' (h₂ '' ball (0 : ℂ) 1)))
    (hS₁ : φ '' (h₁ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b)
    (hS₂ : φ '' (h₂ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b)
    (hD₁_F : φ '' (h₁ '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ x₀)
    (hD₂_F : φ '' (h₂ '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ x₀) :
    False := by
  classical
  let F := connectedComponentIn G.carrierᶜ x₀
  let V := φ ⁻¹' F
  have hF_open : IsOpen F :=
    PaperLib.Topology.SurfaceMappingClass.isOpen_connectedComponentIn_of_subset_range
      hφ G.isClosed_carrier.isOpen_compl hF_rng
  have hV_open : IsOpen V := hF_open.preimage hφ.continuous
  have hV_conn : IsConnected V :=
    PaperLib.Topology.SurfaceMappingClass.isConnected_preimage_of_subset_range
      hφ.isEmbedding ⟨⟨x₀, mem_connectedComponentIn hx₀⟩, isPreconnected_connectedComponentIn⟩
      hF_rng
  have hB₁_V : h₁ '' ball (0 : ℂ) 1 ⊆ V := image_subset_iff.mp hD₁_F
  have hB₂_V : h₂ '' ball (0 : ℂ) 1 ⊆ V := image_subset_iff.mp hD₂_F
  have hB_disj : Disjoint (h₁ '' ball (0 : ℂ) 1) (h₂ '' ball (0 : ℂ) 1) :=
    Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
      Set.disjoint_left.mp hdisj ⟨z, hz₁, rfl⟩ ⟨z, hz₂, rfl⟩
  have ht₀_Icc : G.edge e t₀ ∈ G.edge e '' Icc a b := ⟨t₀, ⟨hat.le, htb.le⟩, rfl⟩
  obtain ⟨_, ⟨w₁, hw₁_S, rfl⟩, hw₁_eq⟩ := (hS₁.symm ▸ ht₀_Icc).1
  obtain ⟨_, ⟨w₂, hw₂_S, rfl⟩, hw₂_eq⟩ := (hS₂.symm ▸ ht₀_Icc).1
  let z₀ : ℂ := h₁ w₁
  have hz₀_eq₂ : h₂ w₂ = z₀ := hφ.injective (hw₂_eq.trans hw₁_eq.symm)
  have hz₀_notV : z₀ ∉ V := fun hzV ↦
    connectedComponentIn_subset G.carrierᶜ x₀ hzV
      (hw₁_eq.symm ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, t₀, rfl⟩))
  have hw₁_ne0 : w₁ ≠ 0 := by intro h; rw [h] at hw₁_S; simp at hw₁_S
  have hw₂_ne0 : w₂ ≠ 0 := by intro h; rw [h] at hw₂_S; simp at hw₂_S
  let α₁ : Path (h₁ 0) z₀ :=
    ⟨⟨fun t ↦ h₁ ((t : ℝ) • w₁), h₁.continuous.comp (by fun_prop)⟩,
      by simp, by simp [z₀]⟩
  let α₂ : Path (h₂ 0) z₀ :=
    ⟨⟨fun t ↦ h₂ ((t : ℝ) • w₂), h₂.continuous.comp (by fun_prop)⟩,
      by simp, by simp [hz₀_eq₂]⟩
  have hα₁_inj : Function.Injective α₁ := radial_path_injective hw₁_ne0
  have hα₂_inj : Function.Injective α₂ := radial_path_injective hw₂_ne0
  have hα₁_B : ∀ t : I, t < 1 → α₁ t ∈ h₁ '' ball (0 : ℂ) 1 := fun t ht ↦
    ⟨(t : ℝ) • w₁, radial_sub_mem_ball hw₁_S ht, rfl⟩
  have hα₂_B : ∀ t : I, t < 1 → α₂ t ∈ h₂ '' ball (0 : ℂ) 1 := fun t ht ↦
    ⟨(t : ℝ) • w₂, radial_sub_mem_ball hw₂_S ht, rfl⟩
  have hα_inter : range α₁ ∩ range α₂ = {z₀} := by
    ext z; constructor
    · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
      by_cases h1 : t₁ = 1
      · exact h1 ▸ α₁.target
      · by_cases h2 : t₂ = 1
        · exact ht₂.symm.trans (h2 ▸ α₂.target)
        · exact (Set.disjoint_left.mp hB_disj
            (hα₁_B t₁ (lt_of_le_of_ne t₁.property.2 h1))
            (ht₂ ▸ hα₂_B t₂ (lt_of_le_of_ne t₂.property.2 h2))).elim
    · rintro rfl; exact ⟨⟨1, α₁.target⟩, ⟨1, α₂.target⟩⟩
  have hp1_V : h₁ 0 ∈ V := hB₁_V ⟨0, mem_ball_self zero_lt_one, rfl⟩
  have hp2_V : h₂ 0 ∈ V := hB₂_V ⟨0, mem_ball_self zero_lt_one, rfl⟩
  have hp12 : h₁ 0 ≠ h₂ 0 := fun heq ↦
    Set.disjoint_left.mp hB_disj ⟨0, mem_ball_self zero_lt_one, rfl⟩
      (heq ▸ ⟨0, mem_ball_self zero_lt_one, rfl⟩)
  obtain ⟨R, hR_inj, hR_V⟩ := exists_simple_path_in_open hV_open hV_conn hp1_V hp2_V hp12
  let C₁ : Set ℂ := range α₁ ∩ range R
  let C₂ : Set ℂ := range α₂ ∩ range R
  have hC₁_cl : IsClosed C₁ :=
    (isCompact_range α₁.continuous).isClosed.inter (isCompact_range R.continuous).isClosed
  have hC₂_cl : IsClosed C₂ :=
    (isCompact_range α₂.continuous).isClosed.inter (isCompact_range R.continuous).isClosed
  have hC_disj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun z ⟨hz1, hzR⟩ ⟨hz2, _⟩ ↦
    hz₀_notV ((mem_singleton_iff.mp (hα_inter.subset ⟨hz1, hz2⟩)) ▸ hR_V hzR)
  obtain ⟨s, s', γ, hs_lt, hγ_inj, hγ_rng, hsC₁, hs'C₂, -, hmid, -, -⟩ :=
    exists_trimmed_subpath_between_disjoint (R := R.toContinuousMap) hR_inj hC₁_cl hC₂_cl hC_disj
      ⟨⟨0, α₁.source.trans R.source.symm⟩, ⟨0, rfl⟩⟩
      ⟨⟨0, α₂.source.trans R.target.symm⟩, ⟨1, rfl⟩⟩
  obtain ⟨u₁, hu₁_eq⟩ := hsC₁.1
  obtain ⟨u₂, hu₂_eq⟩ := hs'C₂.1
  have hu₁_lt : u₁ < 1 := lt_of_le_of_ne u₁.property.2 fun h1 ↦
    hz₀_notV ((h1 ▸ hu₁_eq).symm.trans α₁.target ▸ hR_V (mem_range_self s))
  have hu₂_lt : u₂ < 1 := lt_of_le_of_ne u₂.property.2 fun h1 ↦
    hz₀_notV ((h1 ▸ hu₂_eq).symm.trans α₂.target ▸ hR_V (mem_range_self s'))
  let β₁ : Path (R s) z₀ :=
    ⟨α₁.toContinuousMap.comp (segParam u₁ 1), by simp [hu₁_eq], by simp [α₁.target]⟩
  let β₂ : Path z₀ (R s') :=
    ⟨α₂.toContinuousMap.comp (segParam 1 u₂), by simp [α₂.target], by simp [hu₂_eq]⟩
  have hβ₁_inj : Function.Injective β₁ := hα₁_inj.comp (segParam_injective hu₁_lt.ne)
  have hβ₂_inj : Function.Injective β₂ := hα₂_inj.comp (segParam_injective hu₂_lt.ne')
  have hβ₁_sub : range β₁ ⊆ range α₁ := by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  have hβ₂_sub : range β₂ ⊆ range α₂ := by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  have hβ_inter : range β₁ ∩ range β₂ ⊆ {z₀} :=
    (inter_subset_inter hβ₁_sub hβ₂_sub).trans hα_inter.subset
  let β : Path (R s) (R s') := β₁.trans β₂
  have hβ_inj : Function.Injective β := injective_path_trans hβ₁_inj hβ₂_inj hβ_inter
  have hγ_inter_β : range γ ∩ range β = {R s, R s'} := by
    ext z; constructor
    · rintro ⟨hzγ, hzβ⟩
      obtain ⟨t, ht, rfl⟩ := hγ_rng ▸ hzγ
      rcases eq_or_lt_of_le ht.1 with rfl | hst
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hts'
        · exact Or.inr rfl
        · rw [Path.trans_range] at hzβ
          rcases hzβ with hz1 | hz2
          · exact ((hmid t ⟨hst, hts'⟩).1 ⟨hβ₁_sub hz1, mem_range_self t⟩).elim
          · exact ((hmid t ⟨hst, hts'⟩).2 ⟨hβ₂_sub hz2, mem_range_self t⟩).elim
    · rintro (rfl | rfl)
      · exact ⟨⟨0, γ.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, γ.target⟩, ⟨1, β.target⟩⟩
  let K : Set ℂ := range γ ∪ range β
  have hK_J : IsJordanCurve K :=
    isJordanCurve_range_union_range_of_inter_eq_pair hγ_inj hβ_inj hγ_inter_β
  have hβ₁_V : ∀ t : I, t < 1 → β₁ t ∈ V := fun t ht ↦ by
    have hlt : segParam u₁ 1 t < 1 := by
      rcases eq_or_lt_of_le t.property.1 with h0 | ht0
      · have ht0' : t = 0 := Subtype.ext h0.symm
        rw [ht0']; simpa using hu₁_lt
      · exact (segParam_mem_Ioo hu₁_lt ⟨ht0, ht⟩).2
    exact hB₁_V (hα₁_B _ hlt)
  have hβ₂_V : ∀ t : I, (0 : I) < t → β₂ t ∈ V := fun t ht ↦ by
    have hlt : segParam 1 u₂ t < 1 := by
      have h1 : (u₂ : ℝ) < 1 := hu₂_lt
      have ht' : (0 : ℝ) < (t : ℝ) := ht
      change (1 - (t : ℝ)) * 1 + (t : ℝ) * (u₂ : ℝ) < 1
      nlinarith
    exact hB₂_V (hα₂_B _ hlt)
  have hK_sub_clV : K ⊆ V ∪ {z₀} := by
    rintro z (hzγ | hzβ)
    · exact Or.inl (hR_V (by obtain ⟨t, -, rfl⟩ := hγ_rng ▸ hzγ; exact mem_range_self t))
    · rw [Path.trans_range] at hzβ
      rcases hzβ with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · by_cases h1 : t = 1
        · exact Or.inr (h1 ▸ β₁.target)
        · exact Or.inl (hβ₁_V t (lt_of_le_of_ne t.property.2 h1))
      · by_cases h0 : t = 0
        · exact Or.inr (h0 ▸ β₂.source)
        · exact Or.inl (hβ₂_V t (lt_of_le_of_ne t.property.1 (Ne.symm h0)))
  have hφK_inter_G : (φ '' K) ∩ G.carrier = {G.edge e t₀} := by
    ext y; constructor
    · rintro ⟨⟨z, hzK, rfl⟩, hyG⟩
      rcases hK_sub_clV hzK with hzV | rfl
      · exact (connectedComponentIn_subset G.carrierᶜ x₀ hzV hyG).elim
      · exact hw₁_eq
    · rintro rfl
      exact ⟨⟨z₀, Or.inr ((Path.trans_range β₁ β₂).symm.subset (Or.inl ⟨1, β₁.target⟩)),
        hw₁_eq⟩, (G.mem_carrier_iff _).mpr (Or.inr ⟨e, t₀, rfl⟩)⟩
  -- Pull back `K` via `h₁` to apply straight-line local separation along the radial segment.
  let K' : Set ℂ := h₁.symm '' K
  have hK'_J : IsJordanCurve K' := hK_J.image_homeomorph h₁.symm
  obtain ⟨r₀, hr₀_pos, hr₀_W⟩ := Metric.isOpen_iff.mp
    (hW_open.preimage (hφ.continuous.comp h₁.continuous)) w₁
    (show φ (h₁ w₁) ∈ W from hw₁_eq.symm ▸ hW_mem)
  have hγ_cl : IsClosed (h₁.symm '' range γ) :=
    ((isCompact_range γ.continuous).image h₁.symm.continuous).isClosed
  have hw₁_notγ : w₁ ∉ h₁.symm '' range γ := by
    rintro ⟨z, hzγ, hzeq⟩
    have hz_eq : z = z₀ := by simpa [z₀] using congrArg h₁ hzeq
    exact hz₀_notV (hz_eq ▸ hR_V
      (by obtain ⟨t, -, rfl⟩ := hγ_rng ▸ hzγ; exact mem_range_self t))
  obtain ⟨r₁, hr₁_pos, hr₁_notγ⟩ :=
    Metric.isOpen_iff.mp hγ_cl.isOpen_compl w₁ hw₁_notγ
  let ε : ℝ := min (min r₀ r₁) (min (1 - (u₁ : ℝ)) 1)
  have hε_pos : 0 < ε :=
    lt_min (lt_min hr₀_pos hr₁_pos) (lt_min (sub_pos.mpr hu₁_lt) zero_lt_one)
  have hε_le_r0 : ε ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le_r1 : ε ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_u : ε ≤ 1 - (u₁ : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hsph_edge : ∀ w ∈ ball w₁ ε ∩ sphere (0 : ℂ) 1,
      φ (h₁ w) ∈ G.edge e '' Ioo a b := by
    intro w ⟨hw_b, hw_S⟩
    have hwW : φ (h₁ w) ∈ W := hr₀_W (ball_subset_ball hε_le_r0 hw_b)
    have hwG : φ (h₁ w) ∈ G.carrier := by
      by_contra hnot
      have hm : φ (h₁ w) ∈ W \ G.carrier := ⟨hwW, hnot⟩
      rw [hW_split] at hm
      rcases hm with ⟨_, ⟨u, hu, rfl⟩, heq⟩ | hm₂
      · exact (mem_ball_zero_iff.mp hu).ne
          (by rw [h₁.injective (hφ.injective heq), mem_sphere_zero_iff_norm.mp hw_S])
      · have hcl : φ (h₁ w) ∈ closure (φ '' (h₁ '' ball (0 : ℂ) 1)) := by
          have hclb : w ∈ closure (ball (0 : ℂ) 1) := by
            rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hw_S
          rw [← image_comp]
          exact image_closure_subset_closure_image
            (hφ.continuous.comp h₁.continuous) ⟨w, hclb, rfl⟩
        obtain ⟨p, hp2, hp1⟩ :=
          mem_closure_iff.mp hcl _ (hφ.isOpenMap _ (h₂.isOpenMap _ isOpen_ball)) hm₂
        exact Set.disjoint_left.mp hdisj hp1 hp2
    exact hW_G ▸ ⟨hwW, hwG⟩
  have hK'_in_U : ∀ w ∈ closedBall (0 : ℂ) 1 ∩ ball w₁ ε,
      w ∈ K' ↔ ∃ r : ℝ, (u₁ : ℝ) ≤ r ∧ r ≤ 1 ∧ w = r • w₁ := by
    intro w ⟨hw_cb, hw_b⟩
    constructor
    · rintro ⟨z, hzK, rfl⟩
      rcases hzK with hzγ | hzβ
      · exact (hr₁_notγ (ball_subset_ball hε_le_r1 hw_b) ⟨z, hzγ, rfl⟩).elim
      · rw [Path.trans_range] at hzβ
        rcases hzβ with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · refine ⟨(segParam u₁ 1 t : ℝ), (segParam_range hu₁_lt ▸ mem_range_self t).1,
            (segParam u₁ 1 t).property.2, ?_⟩
          change h₁.symm (h₁ ((segParam u₁ 1 t : ℝ) • w₁)) = _
          exact h₁.symm_apply_apply _
        · by_cases ht0 : t = 0
          · refine ⟨1, u₁.property.2, le_rfl, ?_⟩
            rw [ht0, β₂.source]; simp [z₀]
          · have hzB₂ : β₂ t ∈ h₂ '' ball (0 : ℂ) 1 := by
              have hlt : segParam 1 u₂ t < 1 := by
                have h1 : (u₂ : ℝ) < 1 := hu₂_lt
                have ht' : (0 : ℝ) < (t : ℝ) :=
                  lt_of_le_of_ne t.property.1 fun h ↦ ht0 (Subtype.ext h.symm)
                change (1 - (t : ℝ)) * 1 + (t : ℝ) * (u₂ : ℝ) < 1; nlinarith
              exact hα₂_B _ hlt
            rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw_cb) with hlt | heq
            · exact (Set.disjoint_left.mp hB_disj
                ⟨h₁.symm (β₂ t), mem_ball_zero_iff.mpr hlt,
                  h₁.apply_symm_apply _⟩ hzB₂).elim
            · have hE := hsph_edge (h₁.symm (β₂ t))
                ⟨hw_b, mem_sphere_zero_iff_norm.mpr heq⟩
              obtain ⟨s, -, hs⟩ := hE
              rw [h₁.apply_symm_apply] at hs
              exact (connectedComponentIn_subset G.carrierᶜ x₀ (hB₂_V hzB₂)
                (hs.symm ▸ (G.mem_carrier_iff _).mpr (Or.inr ⟨e, s, rfl⟩))).elim
    · rintro ⟨r, hru, hr1, rfl⟩
      have hr_mem : (⟨r, u₁.property.1.trans hru, hr1⟩ : I) ∈ range (segParam u₁ 1) := by
        rw [segParam_range hu₁_lt]; exact ⟨hru, hr1⟩
      obtain ⟨t, ht⟩ := hr_mem
      refine ⟨β₁ t, Or.inr ((Path.trans_range β₁ β₂).symm.subset (Or.inl ⟨t, rfl⟩)), ?_⟩
      change h₁.symm (h₁ ((segParam u₁ 1 t : ℝ) • w₁)) = r • w₁
      rw [h₁.symm_apply_apply, ht]
  let m₁ : ℂ := (1 - ε / 2) • w₁
  let ρ : ℝ := ε / 4
  have hρ_pos : 0 < ρ := by positivity
  have hball_m₁_sub : ball m₁ ρ ⊆ closedBall (0 : ℂ) 1 ∩ ball w₁ ε := by
    intro w hw
    have hd : ‖w - m₁‖ < ε / 4 := by rwa [mem_ball, dist_eq_norm] at hw
    have hm1_norm : ‖m₁‖ = 1 - ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp hw₁_S, mul_one]
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_ball.mpr ?_⟩
    · calc ‖w‖ = ‖(w - m₁) + m₁‖ := by ring_nf
        _ ≤ ‖w - m₁‖ + ‖m₁‖ := norm_add_le _ _
        _ ≤ 1 := by linarith
    · rw [dist_eq_norm]
      have hm1_w1 : ‖m₁ - w₁‖ = ε / 2 := by
        have hsub : m₁ - w₁ = (-(ε / 2)) • w₁ := by
          dsimp only [m₁]; rw [sub_smul, one_smul, neg_smul]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε_pos),
          mem_sphere_zero_iff_norm.mp hw₁_S, mul_one]
      calc ‖w - w₁‖ = ‖(w - m₁) + (m₁ - w₁)‖ := by ring_nf
        _ ≤ ‖w - m₁‖ + ‖m₁ - w₁‖ := norm_add_le _ _
        _ < ε := by linarith
  have hw₁_conj_mul : star w₁ * w₁ = 1 := by
    have hnorm : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp hw₁_S
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hline : ∀ w ∈ ball m₁ ρ, w ∈ K' ↔ (star w₁ * (w - m₁)).im = 0 := by
    intro w hw
    rw [hK'_in_U w (hball_m₁_sub hw)]
    constructor
    · rintro ⟨r, -, -, rfl⟩
      have hsub : r • w₁ - m₁ = ((r - (1 - ε / 2) : ℝ) : ℂ) * w₁ := by
        dsimp only [m₁]; simp [Complex.real_smul]; ring
      rw [hsub, show star w₁ * (((r - (1 - ε / 2) : ℝ) : ℂ) * w₁) =
        ((r - (1 - ε / 2) : ℝ) : ℂ) * (star w₁ * w₁) by ring, hw₁_conj_mul, mul_one,
        Complex.ofReal_im]
    · intro him
      have hzw : star w₁ * w = ((star w₁ * w).re : ℂ) := by
        apply Complex.ext
        · simp
        · simp only [Complex.ofReal_im]
          have hm_im : (star w₁ * m₁).im = 0 := by
            dsimp only [m₁]
            rw [Complex.real_smul, show star w₁ * (((1 - ε / 2 : ℝ) : ℂ) * w₁) =
              ((1 - ε / 2 : ℝ) : ℂ) * (star w₁ * w₁) by ring, hw₁_conj_mul, mul_one,
              Complex.ofReal_im]
          rw [mul_sub, Complex.sub_im, hm_im, sub_zero] at him; exact him
      let r : ℝ := (star w₁ * w).re
      have hw_eq : w = r • w₁ := by
        have h1 : w₁ * (star w₁ * w) = w := by
          rw [← mul_assoc, mul_comm w₁, hw₁_conj_mul, one_mul]
        rw [← h1, hzw, Complex.real_smul, mul_comm]
      have hdist : |r - (1 - ε / 2)| < ε / 4 := by
        have hd : ‖w - m₁‖ < ε / 4 := by rwa [mem_ball, dist_eq_norm] at hw
        have hsub : w - m₁ = (r - (1 - ε / 2)) • w₁ := by
          rw [hw_eq]; dsimp only [m₁]; rw [← sub_smul]
        rwa [hsub, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hw₁_S, mul_one] at hd
      rw [abs_lt] at hdist
      exact ⟨r, by linarith, by linarith, hw_eq⟩
  let a₁ : ℂ := m₁ + (ρ / 2) • (Complex.I * w₁)
  let b₁ : ℂ := m₁ - (ρ / 2) • (Complex.I * w₁)
  have ha₁_ball : a₁ ∈ ball m₁ ρ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : a₁ - m₁ = (ρ / 2) • (Complex.I * w₁) := by simp [a₁]
    rw [hsub, norm_smul, norm_mul, Complex.norm_I, mem_sphere_zero_iff_norm.mp hw₁_S,
      Real.norm_of_nonneg (half_pos hρ_pos).le]; linarith
  have hb₁_ball : b₁ ∈ ball m₁ ρ := by
    rw [mem_ball, dist_eq_norm]
    have hsub : b₁ - m₁ = (-(ρ / 2)) • (Complex.I * w₁) := by simp [b₁, sub_eq_add_neg]
    rw [hsub, norm_smul, norm_mul, Complex.norm_I, mem_sphere_zero_iff_norm.mp hw₁_S,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hρ_pos)]; linarith
  have ha₁_im : (star w₁ * (a₁ - m₁)).im = ρ / 2 := by
    have hsub : a₁ - m₁ = ((ρ / 2 : ℝ) : ℂ) * (Complex.I * w₁) := by
      simp [a₁, Complex.real_smul]
    rw [hsub, show star w₁ * (((ρ / 2 : ℝ) : ℂ) * (Complex.I * w₁)) =
      ((ρ / 2 : ℝ) : ℂ) * Complex.I * (star w₁ * w₁) by ring, hw₁_conj_mul, mul_one]
    simp
  have hb₁_im : (star w₁ * (b₁ - m₁)).im = -(ρ / 2) := by
    have hsub : b₁ - m₁ = ((-((ρ / 2 : ℝ)) : ℝ) : ℂ) * (Complex.I * w₁) := by
      simp [b₁, Complex.real_smul, sub_eq_add_neg]
    rw [hsub, show star w₁ * (((-(ρ / 2) : ℝ) : ℂ) * (Complex.I * w₁)) =
      ((-(ρ / 2) : ℝ) : ℂ) * Complex.I * (star w₁ * w₁) by ring, hw₁_conj_mul, mul_one]
    simp
  have hab_sep : a₁ ∈ filledHull K' ↔ b₁ ∉ filledHull K' := by
    let Hp : Set ℂ := ball m₁ ρ ∩ {w : ℂ | 0 < (star w₁ * (w - m₁)).im}
    let Hn : Set ℂ := ball m₁ ρ ∩ {w : ℂ | (star w₁ * (w - m₁)).im < 0}
    have hlin : ∀ (x y : ℂ) (a b : ℝ), a + b = 1 →
        (star w₁ * ((a • x + b • y) - m₁)).im =
          a * (star w₁ * (x - m₁)).im + b * (star w₁ * (y - m₁)).im := by
      intro x y a b hab
      have hsub : (a • x + b • y) - m₁ = a • (x - m₁) + b • (y - m₁) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hsub, mul_add, Complex.add_im, Complex.real_smul, Complex.real_smul,
        show star w₁ * ((a : ℂ) * (x - m₁)) = (a : ℂ) * (star w₁ * (x - m₁)) by ring,
        show star w₁ * ((b : ℂ) * (y - m₁)) = (b : ℂ) * (star w₁ * (y - m₁)) by ring]
      simp [Complex.mul_im]
    have hHp_conv : Convex ℝ Hp := by
      refine (convex_ball m₁ ρ).inter fun x hx y hy a b ha hb hab ↦ ?_
      change 0 < (star w₁ * (x - m₁)).im at hx
      change 0 < (star w₁ * (y - m₁)).im at hy
      change 0 < (star w₁ * ((a • x + b • y) - m₁)).im
      rw [hlin x y a b hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    have hHn_conv : Convex ℝ Hn := by
      refine (convex_ball m₁ ρ).inter fun x hx y hy a b ha hb hab ↦ ?_
      change (star w₁ * (x - m₁)).im < 0 at hx
      change (star w₁ * (y - m₁)).im < 0 at hy
      change (star w₁ * ((a • x + b • y) - m₁)).im < 0
      rw [hlin x y a b hab]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    have hHp_disj : Disjoint Hp K' :=
      Set.disjoint_left.mpr fun w hw hwK' ↦ (ne_of_gt hw.2) ((hline w hw.1).mp hwK')
    have hHn_disj : Disjoint Hn K' :=
      Set.disjoint_left.mpr fun w hw hwK' ↦ (ne_of_lt hw.2) ((hline w hw.1).mp hwK')
    have hcov_ball : ball m₁ ρ \ K' ⊆ Hp ∪ Hn := by
      intro w ⟨hwB, hwK'⟩
      have hne : (star w₁ * (w - m₁)).im ≠ 0 := fun h0 ↦ hwK' ((hline w hwB).mpr h0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hwB, hlt⟩
      · exact Or.inl ⟨hwB, hgt⟩
    have hm₁_K' : m₁ ∈ K' := (hline m₁ (mem_ball_self hρ_pos)).mpr (by simp)
    have hHp_side := hK'_J.subset_jordanInside_or_jordanOutside hHp_conv.isPreconnected hHp_disj
    have hHn_side := hK'_J.subset_jordanInside_or_jordanOutside hHn_conv.isPreconnected hHn_disj
    have ha₁_Hp : a₁ ∈ Hp := ⟨ha₁_ball, by change 0 < _; linarith [ha₁_im, half_pos hρ_pos]⟩
    have hb₁_Hn : b₁ ∈ Hn := ⟨hb₁_ball, by change _ < 0; linarith [hb₁_im, half_pos hρ_pos]⟩
    rcases hHp_side with hpin | hpout <;> rcases hHn_side with hnin | hnout
    · have hm_cl : m₁ ∈ closure (jordanOutside K') :=
        frontier_subset_closure (hK'_J.frontier_jordanOutside.symm ▸ hm₁_K')
      obtain ⟨w, hwB, hwOut⟩ :=
        mem_closure_iff.mp hm_cl (ball m₁ ρ) isOpen_ball (mem_ball_self hρ_pos)
      have hw_notK' : w ∉ K' :=
        fun hwK' ↦ (mem_jordanOutside_iff.mp hwOut) (subset_filledHull hwK')
      rcases hcov_ball ⟨hwB, hw_notK'⟩ with hwp | hwn
      · exact ((mem_jordanOutside_iff.mp hwOut)
          (jordanInside_subset_filledHull K' (hpin hwp))).elim
      · exact ((mem_jordanOutside_iff.mp hwOut)
          (jordanInside_subset_filledHull K' (hnin hwn))).elim
    · exact iff_of_true (jordanInside_subset_filledHull K' (hpin ha₁_Hp))
        (mem_jordanOutside_iff.mp (hnout hb₁_Hn))
    · exact iff_of_false (mem_jordanOutside_iff.mp (hpout ha₁_Hp))
        (not_not.mpr (jordanInside_subset_filledHull K' (hnin hb₁_Hn)))
    · have hm_cl : m₁ ∈ closure (jordanInside K') :=
        frontier_subset_closure (hK'_J.frontier_jordanInside.symm ▸ hm₁_K')
      obtain ⟨w, hwB, hwIn⟩ :=
        mem_closure_iff.mp hm_cl (ball m₁ ρ) isOpen_ball (mem_ball_self hρ_pos)
      have hw_notK' : w ∉ K' := (mem_jordanInside_iff.mp hwIn).2
      rcases hcov_ball ⟨hwB, hw_notK'⟩ with hwp | hwn
      · exact ((mem_jordanOutside_iff.mp (hpout hwp))
          (jordanInside_subset_filledHull K' hwIn)).elim
      · exact ((mem_jordanOutside_iff.mp (hnout hwn))
          (jordanInside_subset_filledHull K' hwIn)).elim
  -- Connect `a₁, b₁` by convex segments inside `closedBall 0 1 ∩ ball w₁ ε`.
  let θ : ℝ := min (ε / 4) (π / 4)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ_lt_pi : θ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  let wL : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * w₁
  let wR : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * w₁
  have hwL_S : wL ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mem_sphere_zero_iff_norm.mp hw₁_S, mul_one]
  have hwR_S : wR ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mem_sphere_zero_iff_norm.mp hw₁_S, mul_one]
  have hexp_dist : ∀ t : ℝ, |t| ≤ θ →
      ‖Complex.exp ((t : ℂ) * Complex.I) * w₁ - w₁‖ < ε := by
    intro t ht
    have hfac : Complex.exp ((t : ℂ) * Complex.I) * w₁ - w₁ =
        (Complex.exp ((t : ℂ) * Complex.I) - 1) * w₁ := by ring
    rw [hfac, norm_mul, mem_sphere_zero_iff_norm.mp hw₁_S, mul_one]
    have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
      have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_zero]
        have hcos2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
          have := Real.cos_two_mul (t / 2)
          have hsc := Real.sin_sq_add_cos_sq (t / 2)
          rw [show 2 * (t / 2) = t by ring] at this
          linarith
        have hsc1 := Real.sin_sq_add_cos_sq t
        have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := Real.sin_sq_le_sq
        rw [sq_abs]
        nlinarith [hcos2, hsc1, hsin_sq]
      nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * Complex.I) - 1), abs_nonneg t]
    have hθ_le : θ ≤ ε / 4 := min_le_left _ _
    linarith
  have hwL_b : wL ∈ ball w₁ ε := by
    rw [mem_ball, dist_eq_norm]; exact hexp_dist θ (by rw [abs_of_pos hθ_pos])
  have hwR_b : wR ∈ ball w₁ ε := by
    rw [mem_ball, dist_eq_norm]; exact hexp_dist (-θ) (by rw [abs_neg, abs_of_pos hθ_pos])
  have hm₁_im : (star w₁ * m₁).im = 0 := by
    dsimp only [m₁]
    rw [Complex.real_smul, show star w₁ * (((1 - ε / 2 : ℝ) : ℂ) * w₁) =
      ((1 - ε / 2 : ℝ) : ℂ) * (star w₁ * w₁) by ring,
      hw₁_conj_mul, mul_one, Complex.ofReal_im]
  have ha₁_im' : 0 < (star w₁ * a₁).im := by
    have : (star w₁ * (a₁ - m₁)).im = (star w₁ * a₁).im := by
      rw [mul_sub, Complex.sub_im, hm₁_im, sub_zero]
    linarith [half_pos hρ_pos]
  have hb₁_im' : (star w₁ * b₁).im < 0 := by
    have : (star w₁ * (b₁ - m₁)).im = (star w₁ * b₁).im := by
      rw [mul_sub, Complex.sub_im, hm₁_im, sub_zero]
    linarith [half_pos hρ_pos]
  have hwL_im : 0 < (star w₁ * wL).im := by
    dsimp only [wL]
    rw [show star w₁ * (Complex.exp ((θ : ℂ) * Complex.I) * w₁) =
      Complex.exp ((θ : ℂ) * Complex.I) * (star w₁ * w₁) by ring, hw₁_conj_mul, mul_one,
      Complex.exp_ofReal_mul_I_im]
    exact hsin_pos
  have hwR_im : (star w₁ * wR).im < 0 := by
    dsimp only [wR]
    rw [show star w₁ * (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * w₁) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * (star w₁ * w₁) by ring,
      hw₁_conj_mul, mul_one, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    linarith
  have hseg_same_side : ∀ (p q : ℂ),
      p ∈ closedBall (0 : ℂ) 1 ∩ ball w₁ ε →
      q ∈ closedBall (0 : ℂ) 1 ∩ ball w₁ ε →
      ((0 < (star w₁ * p).im ∧ 0 < (star w₁ * q).im) ∨
       ((star w₁ * p).im < 0 ∧ (star w₁ * q).im < 0)) →
      (p ∈ filledHull K' ↔ q ∈ filledHull K') := by
    intro p q hp hq hsign
    have hU_conv : Convex ℝ (closedBall (0 : ℂ) 1 ∩ ball w₁ ε) :=
      (convex_closedBall 0 1).inter (convex_ball w₁ ε)
    have hdisj_seg : Disjoint (segment ℝ p q) K' := by
      rw [Set.disjoint_left]; intro z hz hzK'
      obtain ⟨r, -, -, rfl⟩ := (hK'_in_U z (hU_conv.segment_subset hp hq hz)).mp hzK'
      have hz_im : (star w₁ * (r • w₁)).im = 0 := by
        rw [Complex.real_smul,
          show star w₁ * ((r : ℂ) * w₁) = (r : ℂ) * (star w₁ * w₁) by ring,
          hw₁_conj_mul, mul_one, Complex.ofReal_im]
      obtain ⟨u, v, hu, hv, huv, hzu⟩ := hz
      have him_eq : (star w₁ * (u • p + v • q)).im =
          u * (star w₁ * p).im + v * (star w₁ * q).im := by
        simp only [mul_add, Complex.add_im, Complex.real_smul,
          show star w₁ * ((u : ℂ) * p) = (u : ℂ) * (star w₁ * p) by ring,
          show star w₁ * ((v : ℂ) * q) = (v : ℂ) * (star w₁ * q) by ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [hzu] at him_eq
      rcases hsign with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
      · have hpos : 0 < u * (star w₁ * p).im + v * (star w₁ * q).im := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · nlinarith
        linarith
      · have hneg : u * (star w₁ * p).im + v * (star w₁ * q).im < 0 := by
          rcases eq_or_lt_of_le hu with rfl | hu'
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · nlinarith
        linarith
    have hconn_seg : IsPreconnected (segment ℝ p q) := (convex_segment p q).isPreconnected
    rcases hK'_J.subset_jordanInside_or_jordanOutside hconn_seg hdisj_seg with hIn | hOut
    · exact iff_of_true
        (jordanInside_subset_filledHull K' (hIn (left_mem_segment ℝ p q)))
        (jordanInside_subset_filledHull K' (hIn (right_mem_segment ℝ p q)))
    · exact iff_of_false
        (mem_jordanOutside_iff.mp (hOut (left_mem_segment ℝ p q)))
        (mem_jordanOutside_iff.mp (hOut (right_mem_segment ℝ p q)))
  have hwL_iff : wL ∈ filledHull K' ↔ wR ∉ filledHull K' := by
    rw [← hseg_same_side a₁ wL (hball_m₁_sub ha₁_ball)
        ⟨sphere_subset_closedBall hwL_S, hwL_b⟩ (Or.inl ⟨ha₁_im', hwL_im⟩),
      ← hseg_same_side b₁ wR (hball_m₁_sub hb₁_ball)
        ⟨sphere_subset_closedBall hwR_S, hwR_b⟩ (Or.inr ⟨hb₁_im', hwR_im⟩)]
    exact hab_sep
  have hwL_notK' : wL ∉ K' := fun h ↦ by
    obtain ⟨r, -, -, hr⟩ := (hK'_in_U wL ⟨sphere_subset_closedBall hwL_S, hwL_b⟩).mp h
    have : (star w₁ * wL).im = 0 := by
      rw [hr, Complex.real_smul,
        show star w₁ * ((r : ℂ) * w₁) = (r : ℂ) * (star w₁ * w₁) by ring,
        hw₁_conj_mul, mul_one, Complex.ofReal_im]
    linarith
  have hwR_notK' : wR ∉ K' := fun h ↦ by
    obtain ⟨r, -, -, hr⟩ := (hK'_in_U wR ⟨sphere_subset_closedBall hwR_S, hwR_b⟩).mp h
    have : (star w₁ * wR).im = 0 := by
      rw [hr, Complex.real_smul,
        show star w₁ * ((r : ℂ) * w₁) = (r : ℂ) * (star w₁ * w₁) by ring,
        hw₁_conj_mul, mul_one, Complex.ofReal_im]
    linarith
  -- Transfer back via `h₁` and contradict connectivity of `J \ {G.edge e t₀}`.
  obtain ⟨J, hJG, hJ_J, ht₀_J⟩ :=
    hcc (G.edge e t₀) ((G.mem_carrier_iff _).mpr (Or.inr ⟨e, t₀, rfl⟩))
  have hre_J : range (G.edge e) ⊆ J :=
    range_edge_subset_of_mem_isJordanCurve G hJG hJ_J e ht₀ ht₀_J
  have hwL_edge : φ (h₁ wL) ∈ G.edge e '' Ioo a b := hsph_edge wL ⟨hwL_b, hwL_S⟩
  have hwR_edge : φ (h₁ wR) ∈ G.edge e '' Ioo a b := hsph_edge wR ⟨hwR_b, hwR_S⟩
  have hwL_J : φ (h₁ wL) ∈ J \ {G.edge e t₀} := by
    refine ⟨hre_J (by obtain ⟨s, -, hs⟩ := hwL_edge; exact ⟨s, hs⟩), fun hEq ↦ ?_⟩
    have hwL_eq : wL = w₁ := h₁.injective (hφ.injective (hEq.trans hw₁_eq.symm))
    have : (star w₁ * wL).im = 0 := by rw [hwL_eq, hw₁_conj_mul, Complex.one_im]
    linarith
  have hwR_J : φ (h₁ wR) ∈ J \ {G.edge e t₀} := by
    refine ⟨hre_J (by obtain ⟨s, -, hs⟩ := hwR_edge; exact ⟨s, hs⟩), fun hEq ↦ ?_⟩
    have hwR_eq : wR = w₁ := h₁.injective (hφ.injective (hEq.trans hw₁_eq.symm))
    have : (star w₁ * wR).im = 0 := by rw [hwR_eq, hw₁_conj_mul, Complex.one_im]
    linarith
  have hJ_disj_K : Disjoint (J \ {G.edge e t₀}) (φ '' K) := by
    rw [Set.disjoint_left]; intro y ⟨hyJ, hyne⟩ hyK
    exact hyne (mem_singleton_iff.mp (hφK_inter_G ▸ ⟨hyK, hJG hyJ⟩))
  have hIn_open : IsOpen (φ '' jordanInside K) := hφ.isOpenMap _ hK_J.isOpen_jordanInside
  have hOut_open : IsOpen (φ '' filledHull K)ᶜ :=
    ((hK_J.isCompact_filledHull.image hφ.continuous).isClosed).isOpen_compl
  have hJ_cov : J \ {G.edge e t₀} ⊆ (φ '' jordanInside K) ∪ (φ '' filledHull K)ᶜ := by
    intro y hy
    by_cases hyH : y ∈ φ '' filledHull K
    · obtain ⟨z, hzH, rfl⟩ := hyH
      refine Or.inl ⟨z, mem_jordanInside_iff.mpr ⟨hzH, fun hzK ↦ ?_⟩, rfl⟩
      exact Set.disjoint_left.mp hJ_disj_K hy ⟨z, hzK, rfl⟩
    · exact Or.inr hyH
  have hfill_img : h₁ '' filledHull K' = filledHull K := by
    rw [image_filledHull_homeomorph h₁ K']
    congr 1; simp [K', image_image]
  have hwL_mem_fill : h₁ wL ∈ filledHull K ↔ wL ∈ filledHull K' := by
    rw [← hfill_img]; exact h₁.injective.mem_set_image
  have hwR_mem_fill : h₁ wR ∈ filledHull K ↔ wR ∈ filledHull K' := by
    rw [← hfill_img]; exact h₁.injective.mem_set_image
  have hJ_conn : IsPreconnected (J \ {G.edge e t₀}) :=
    (hJ_J.isPathConnected_sdiff_singleton (G.edge e t₀)).isConnected.isPreconnected
  have hsep : (φ (h₁ wL) ∈ φ '' jordanInside K ∧ φ (h₁ wR) ∈ (φ '' filledHull K)ᶜ) ∨
      (φ (h₁ wR) ∈ φ '' jordanInside K ∧ φ (h₁ wL) ∈ (φ '' filledHull K)ᶜ) := by
    by_cases hL : wL ∈ filledHull K'
    · left
      refine ⟨⟨h₁ wL, mem_jordanInside_iff.mpr ⟨hwL_mem_fill.mpr hL,
        fun hK ↦ hwL_notK' ⟨h₁ wL, hK, h₁.symm_apply_apply wL⟩⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzeq⟩
      exact (hwL_iff.mp hL) (hwR_mem_fill.mp (hφ.injective hzeq ▸ hz))
    · right
      have hR : wR ∈ filledHull K' := by
        by_contra hRn; exact hL (hwL_iff.mpr hRn)
      refine ⟨⟨h₁ wR, mem_jordanInside_iff.mpr ⟨hwR_mem_fill.mpr hR,
        fun hK ↦ hwR_notK' ⟨h₁ wR, hK, h₁.symm_apply_apply wR⟩⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz, hzeq⟩
      exact hL (hwL_mem_fill.mp (hφ.injective hzeq ▸ hz))
  have hmeet : ((J \ {G.edge e t₀}) ∩
      (φ '' jordanInside K ∩ (φ '' filledHull K)ᶜ)).Nonempty := by
    rcases hsep with ⟨hL_in, hR_out⟩ | ⟨hR_in, hL_out⟩
    · exact hJ_conn _ _ hIn_open hOut_open hJ_cov ⟨_, hwL_J, hL_in⟩ ⟨_, hwR_J, hR_out⟩
    · exact hJ_conn _ _ hIn_open hOut_open hJ_cov ⟨_, hwR_J, hR_in⟩ ⟨_, hwL_J, hL_out⟩
  obtain ⟨_, -, ⟨z, hzIn, rfl⟩, hzOut⟩ := hmeet
  exact hzOut ⟨z, jordanInside_subset_filledHull K hzIn, rfl⟩

/-- **Two distinct faces across every edge**: if `G` satisfies `CycleCover` and `FaceInDisks φ`,
then the two local side disks of `exists_open_edge_two_sides` around any interior point of any
edge `e` lie in **distinct** complementary faces of `G.carrier`. -/
theorem two_distinct_faces_across_edge
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {N : ℕ} {φ : Fin N → ℂ → S} (hφ_open : ∀ i, IsOpenEmbedding (φ i))
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (i : Fin N) (e : Fin G.numEdges) {t₀ : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1)
    {a b : I} {W : Set S} {h₁ h₂ : ℂ ≃ₜ ℂ}
    (hW_open : IsOpen W) (hW_mem : G.edge e t₀ ∈ W)
    (hW_split : W \ G.carrier =
      (φ i '' (h₁ '' ball (0 : ℂ) 1)) ∪ (φ i '' (h₂ '' ball (0 : ℂ) 1)))
    (hS₁ : φ i '' (h₁ '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b)
    (hat : a < t₀) (htb : t₀ < b) :
    connectedComponentIn G.carrierᶜ (φ i (h₁ 0)) ≠
      connectedComponentIn G.carrierᶜ (φ i (h₂ 0)) := by
  intro heq
  let x₀ : S := φ i (h₁ 0)
  have hx₀_D1 : x₀ ∈ φ i '' (h₁ '' ball (0 : ℂ) 1) :=
    ⟨h₁ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩
  have hD₁_compl : φ i '' (h₁ '' ball (0 : ℂ) 1) ⊆ G.carrierᶜ := fun p hp ↦
    (hW_split.symm ▸ Or.inl hp : p ∈ W \ G.carrier).2
  have hD₂_compl : φ i '' (h₂ '' ball (0 : ℂ) 1) ⊆ G.carrierᶜ := fun p hp ↦
    (hW_split.symm ▸ Or.inr hp : p ∈ W \ G.carrier).2
  have hx₀ : x₀ ∈ G.carrierᶜ := hD₁_compl hx₀_D1
  have hD₁_F : φ i '' (h₁ '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ x₀ :=
    ((((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
      h₁.continuous.continuousOn).image _ (hφ_open i).continuous.continuousOn).isPreconnected
      |>.subset_connectedComponentIn hx₀_D1 hD₁_compl
  have hD₂_F : φ i '' (h₂ '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ x₀ := by
    rw [heq]
    exact ((((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
      h₂.continuous.continuousOn).image _ (hφ_open i).continuous.continuousOn).isPreconnected
      |>.subset_connectedComponentIn
        ⟨h₂ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩ hD₂_compl
  have hW_sub_F : W \ G.carrier ⊆ connectedComponentIn G.carrierᶜ x₀ := by
    rw [hW_split]; exact union_subset hD₁_F hD₂_F
  obtain ⟨j, hF_sub⟩ := hfid x₀ hx₀
  have ht₀_cl : G.edge e t₀ ∈ closure (connectedComponentIn G.carrierᶜ x₀) := by
    obtain ⟨_, ⟨w₁, hw₁_S, rfl⟩, hw₁_eq⟩ :=
      (hS₁.symm.subset ⟨t₀, ⟨hat.le, htb.le⟩, rfl⟩).1
    have hcl_b : w₁ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hw₁_S
    rw [← hw₁_eq]
    have h1 : φ i (h₁ w₁) ∈ closure (φ i '' (h₁ '' ball (0 : ℂ) 1)) := by
      rw [← image_comp]
      exact image_closure_subset_closure_image ((hφ_open i).continuous.comp h₁.continuous)
        ⟨w₁, hcl_b, rfl⟩
    exact closure_mono hD₁_F h1
  obtain ⟨a', b', W', h₁', h₂', -, ha't, htb', -, hW'_open, hW'_mem, -, hW'_G,
    hW'_split, hdisj', -, -, hS₁', hS₂'⟩ :=
    exists_open_edge_two_sides G (hφ_open j) e ht₀ (hF_sub ht₀_cl)
  have hside_in_F : ∀ (h' : ℂ ≃ₜ ℂ),
      φ j '' (h' '' ball (0 : ℂ) 1) ⊆ W' \ G.carrier →
      φ j '' (h' '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a' b' →
      φ j '' (h' '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ x₀ := by
    intro h' hsub hS'
    obtain ⟨_, ⟨w, hwS, rfl⟩, hweq⟩ :=
      (hS'.symm.subset ⟨t₀, ⟨ha't.le, htb'.le⟩, rfl⟩).1
    have hcl_b : w ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hwS
    have hmem_cl : G.edge e t₀ ∈ closure (φ j '' (h' '' ball (0 : ℂ) 1)) := by
      rw [← hweq, ← image_comp]
      exact image_closure_subset_closure_image ((hφ_open j).continuous.comp h'.continuous)
        ⟨w, hcl_b, rfl⟩
    obtain ⟨p, hpW, hpD⟩ := mem_closure_iff.mp hmem_cl W hW_open hW_mem
    have hpF : p ∈ connectedComponentIn G.carrierᶜ x₀ := hW_sub_F ⟨hpW, (hsub hpD).2⟩
    rw [connectedComponentIn_eq hpF]
    exact ((((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
      h'.continuous.continuousOn).image _ (hφ_open j).continuous.continuousOn).isPreconnected
      |>.subset_connectedComponentIn hpD (fun q hq ↦ (hsub hq).2)
  have hD₁'_F := hside_in_F h₁' (hW'_split.symm ▸ subset_union_left) hS₁'
  have hD₂'_F := hside_in_F h₂' (hW'_split.symm ▸ subset_union_right) hS₂'
  exact open_edge_sides_in_single_face_absurd G hcc (hφ_open j) hx₀
    (subset_closure.trans (hF_sub.trans (image_subset_range _ _))) e ht₀
    ha't htb' hW'_open hW'_mem hW'_G hW'_split hdisj' hS₁' hS₂' hD₁'_F hD₂'_F

/-- **Unique pair of distinct faces along an edge**: for every edge `e` of `G` satisfying
`CycleCover` and `FaceInDisks φ`, there exist two distinct complementary faces `F₁ ≠ F₂` such
that every interior point `G.edge e t` (`t ∈ (0, 1)`) lies in `closure F` for a face `F` if and
only if `F = F₁` or `F = F₂`, and the entire closed edge `range (G.edge e)` lies in
`frontier F₁ ∩ frontier F₂`. -/
theorem exists_unique_two_faces_of_edge
    {S : Type*} [TopologicalSpace S] [T2Space S]
    {N : ℕ} {φ : Fin N → ℂ → S}
    (hφ_open : ∀ i, IsOpenEmbedding (φ i)) (hφ_cov : ⋃ i, φ i '' ball (0 : ℂ) 1 = univ)
    (G : EmbeddedSurfaceGraph S) (hcc : G.CycleCover) (hfid : G.FaceInDisks φ)
    (e : Fin G.numEdges) :
    ∃ x₁ x₂ : S, x₁ ∈ G.carrierᶜ ∧ x₂ ∈ G.carrierᶜ ∧
      connectedComponentIn G.carrierᶜ x₁ ≠ connectedComponentIn G.carrierᶜ x₂ ∧
      (∀ t ∈ Ioo (0 : I) 1, ∀ x ∈ G.carrierᶜ,
        G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ x) ↔
          connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ x₁ ∨
          connectedComponentIn G.carrierᶜ x = connectedComponentIn G.carrierᶜ x₂) ∧
      range (G.edge e) ⊆
        frontier (connectedComponentIn G.carrierᶜ x₁) ∩
          frontier (connectedComponentIn G.carrierᶜ x₂) := by
  classical
  let faceSet : I → Set (Set S) := fun t ↦
    {F : Set S |
      ∃ x ∈ G.carrierᶜ, F = connectedComponentIn G.carrierᶜ x ∧ G.edge e t ∈ closure F}
  have hloc : ∀ t ∈ Ioo (0 : I) 1,
      ∃ a b x₁ x₂, (0 : I) < a ∧ a < t ∧ t < b ∧ b < 1 ∧
        x₁ ∈ G.carrierᶜ ∧ x₂ ∈ G.carrierᶜ ∧
        connectedComponentIn G.carrierᶜ x₁ ≠ connectedComponentIn G.carrierᶜ x₂ ∧
        ∀ s ∈ Ioo a b, faceSet s =
          {connectedComponentIn G.carrierᶜ x₁, connectedComponentIn G.carrierᶜ x₂} := by
    intro t ht
    obtain ⟨i, z, hz, hz_eq⟩ := mem_iUnion.mp (hφ_cov.symm ▸ mem_univ (G.edge e t))
    have hmem : G.edge e t ∈ φ i '' ball (0 : ℂ) 3 :=
      ⟨z, ball_subset_ball (by norm_num) hz, hz_eq⟩
    obtain ⟨a, b, W, h₁, h₂, ha0, hat, htb, hb1, hW_open, hW_mem, -, hW_G, hW_split,
      -, -, -, hS₁, hS₂⟩ := exists_open_edge_two_sides G (hφ_open i) e ht hmem
    let x₁ := φ i (h₁ 0); let x₂ := φ i (h₂ 0)
    have hx₁ : x₁ ∈ G.carrierᶜ :=
      (hW_split.symm ▸ Or.inl ⟨h₁ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩ :
        x₁ ∈ W \ G.carrier).2
    have hx₂ : x₂ ∈ G.carrierᶜ :=
      (hW_split.symm ▸ Or.inr ⟨h₂ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩ :
        x₂ ∈ W \ G.carrier).2
    have hne : connectedComponentIn G.carrierᶜ x₁ ≠ connectedComponentIn G.carrierᶜ x₂ :=
      two_distinct_faces_across_edge hφ_open G hcc hfid i e ht
        hW_open hW_mem hW_split hS₁ hat htb
    have hD₁_sub : φ i '' (h₁ '' ball (0 : ℂ) 1) ⊆
        connectedComponentIn G.carrierᶜ x₁ :=
      ((((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
        h₁.continuous.continuousOn).image _ (hφ_open i).continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn ⟨h₁ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩
        (fun p hp ↦ (hW_split.symm ▸ Or.inl hp : p ∈ W \ G.carrier).2)
    have hD₂_sub : φ i '' (h₂ '' ball (0 : ℂ) 1) ⊆
        connectedComponentIn G.carrierᶜ x₂ :=
      ((((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩).image _
        h₂.continuous.continuousOn).image _ (hφ_open i).continuous.continuousOn).isPreconnected
        |>.subset_connectedComponentIn ⟨h₂ 0, ⟨0, mem_ball_self zero_lt_one, rfl⟩, rfl⟩
        (fun p hp ↦ (hW_split.symm ▸ Or.inr hp : p ∈ W \ G.carrier).2)
    refine ⟨a, b, x₁, x₂, ha0, hat, htb, hb1, hx₁, hx₂, hne, fun s hs ↦ ?_⟩
    ext F; simp only [faceSet, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hxC, rfl, hs_cl⟩
      have hsW : G.edge e s ∈ W := (hW_G.symm.subset ⟨s, hs, rfl⟩).1
      obtain ⟨p, hpW, hpF⟩ := mem_closure_iff.mp hs_cl W hW_open hsW
      have hp_diff : p ∈ W \ G.carrier :=
        ⟨hpW, connectedComponentIn_subset G.carrierᶜ x hpF⟩
      rw [hW_split] at hp_diff
      rcases hp_diff with hp1 | hp2
      · left
        exact (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hD₁_sub hp1)).symm
      · right
        exact (connectedComponentIn_eq hpF).trans (connectedComponentIn_eq (hD₂_sub hp2)).symm
    · have hcl_side : ∀ (h : ℂ ≃ₜ ℂ) (y : S),
          φ i '' (h '' ball (0 : ℂ) 1) ⊆ connectedComponentIn G.carrierᶜ y →
          φ i '' (h '' sphere (0 : ℂ) 1) ∩ G.carrier = G.edge e '' Icc a b →
          G.edge e s ∈ closure (connectedComponentIn G.carrierᶜ y) := fun h y hsub hS ↦ by
        obtain ⟨_, ⟨w, hwS, rfl⟩, hweq⟩ := (hS.symm.subset ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩).1
        have hcl_b : w ∈ closure (ball (0 : ℂ) 1) := by
          rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hwS
        rw [← hweq]
        refine closure_mono hsub ?_
        rw [← image_comp]
        exact image_closure_subset_closure_image ((hφ_open i).continuous.comp h.continuous)
          ⟨w, hcl_b, rfl⟩
      rintro (rfl | rfl)
      · exact ⟨x₁, hx₁, rfl, hcl_side h₁ x₁ hD₁_sub hS₁⟩
      · exact ⟨x₂, hx₂, rfl, hcl_side h₂ x₂ hD₂_sub hS₂⟩
  obtain ⟨a₀, b₀, x₁, x₂, -, ha₀, hb₀, -, hx₁, hx₂, hne, hmid_eq⟩ :=
    hloc unitMidpoint unitMidpoint_mem_Ioo_fb
  let F₀ : Set (Set S) :=
    {connectedComponentIn G.carrierᶜ x₁, connectedComponentIn G.carrierᶜ x₂}
  have hconst : ∀ t ∈ Ioo (0 : I) 1, faceSet t = F₀ := by
    let A : Set (Ioo (0 : I) 1) := {t | faceSet t.val = F₀}
    have hA_open : IsOpen A := by
      rw [isOpen_iff_forall_mem_open]; intro t ht
      obtain ⟨a, b, y₁, y₂, -, hat, htb, -, -, -, -, hloc_eq⟩ := hloc t.val t.property
      have hF_eq :
          {connectedComponentIn G.carrierᶜ y₁, connectedComponentIn G.carrierᶜ y₂} = F₀ :=
        (hloc_eq t.val ⟨hat, htb⟩).symm.trans ht
      refine ⟨Subtype.val ⁻¹' Ioo a b, fun s hs ↦ ?_,
        isOpen_Ioo.preimage continuous_subtypeVal, ⟨hat, htb⟩⟩
      exact (hloc_eq s.val hs).trans hF_eq
    have hA_cl : IsClosed A := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro t ht
      obtain ⟨a, b, y₁, y₂, -, hat, htb, -, -, -, -, hloc_eq⟩ := hloc t.val t.property
      have hF_ne :
          {connectedComponentIn G.carrierᶜ y₁, connectedComponentIn G.carrierᶜ y₂} ≠ F₀ :=
        fun h ↦ ht ((hloc_eq t.val ⟨hat, htb⟩).trans h)
      refine ⟨Subtype.val ⁻¹' Ioo a b,
        fun s hs hEq ↦ hF_ne ((hloc_eq s.val hs).symm.trans hEq),
        isOpen_Ioo.preimage continuous_subtypeVal, ⟨hat, htb⟩⟩
    have _ : PreconnectedSpace (Ioo (0 : I) 1) :=
      Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : I)) (b := 1))
    have hconn : IsPreconnected (univ : Set (Ioo (0 : I) 1)) := isPreconnected_univ
    have hA_univ : A = univ := by
      by_contra hne_u
      obtain ⟨s, -, hs⟩ : ∃ s ∈ (univ : Set (Ioo (0 : I) 1)), s ∉ A := by
        by_contra hall; push Not at hall
        exact hne_u (eq_univ_of_forall fun s ↦ hall s (mem_univ s))
      obtain ⟨u, -, hu1, hu2⟩ := hconn A Aᶜ hA_open hA_cl.isOpen_compl
        (fun u _ ↦ em (u ∈ A))
        ⟨⟨unitMidpoint, unitMidpoint_mem_Ioo_fb⟩, mem_univ _,
          hmid_eq unitMidpoint ⟨ha₀, hb₀⟩⟩
        ⟨s, mem_univ _, hs⟩
      exact hu2 hu1
    intro t ht
    have hm : (⟨t, ht⟩ : Ioo (0 : I) 1) ∈ A := hA_univ ▸ mem_univ _
    exact hm
  refine ⟨x₁, x₂, hx₁, hx₂, hne, ?_, ?_⟩
  · intro t ht x hxC
    have hmem : connectedComponentIn G.carrierᶜ x ∈ faceSet t ↔
        G.edge e t ∈ closure (connectedComponentIn G.carrierᶜ x) :=
      ⟨fun ⟨_, _, heq, hcl⟩ ↦ heq ▸ hcl, fun hcl ↦ ⟨x, hxC, rfl, hcl⟩⟩
    rw [← hmem, hconst t ht]; simp [F₀]
  · have hIoo_fr : ∀ y ∈ ({x₁, x₂} : Set S),
        range (G.edge e) ⊆ frontier (connectedComponentIn G.carrierᶜ y) := by
      intro y hy
      have hsub_Ioo :
          G.edge e '' Ioo (0 : I) 1 ⊆ frontier (connectedComponentIn G.carrierᶜ y) := by
        rintro _ ⟨t, ht, rfl⟩
        rw [(isOpen_face_of_atlas hφ_open hφ_cov G y).frontier_eq]
        refine ⟨?_, fun hF ↦ connectedComponentIn_subset G.carrierᶜ y hF
          ((G.mem_carrier_iff _).mpr (Or.inr ⟨e, t, rfl⟩))⟩
        have hmem : connectedComponentIn G.carrierᶜ y ∈ faceSet t := by
          rw [hconst t ht]; rcases hy with rfl | rfl <;> simp [F₀]
        obtain ⟨z, -, hzeq, hcl⟩ := hmem; exact hzeq ▸ hcl
      have hcl_Ioo : closure (Ioo (0 : I) 1) = univ := by
        ext t; refine ⟨fun _ ↦ mem_univ t, fun _ ↦ ?_⟩
        rw [Metric.mem_closure_iff]; intro ε hε
        let δ : ℝ := min (ε / 2) (1 / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
        have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
        have ht1 : (t : ℝ) ≤ 1 := t.property.2
        let s : I := ⟨(1 - δ) * (t : ℝ) + δ * (1 / 2),
          by nlinarith, by nlinarith⟩
        have hs_Ioo : s ∈ Ioo (0 : I) 1 :=
          ⟨show (0 : ℝ) < (1 - δ) * (t : ℝ) + δ * (1 / 2) by nlinarith,
           show (1 - δ) * (t : ℝ) + δ * (1 / 2) < 1 by nlinarith⟩
        refine ⟨s, hs_Ioo, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hs_val : (s : ℝ) = (1 - δ) * (t : ℝ) + δ * (1 / 2) := rfl
        constructor <;> nlinarith [hs_val]
      calc range (G.edge e) = G.edge e '' closure (Ioo (0 : I) 1) := by rw [hcl_Ioo, image_univ]
        _ ⊆ closure (G.edge e '' Ioo (0 : I) 1) :=
            image_closure_subset_closure_image (G.edge e).continuous
        _ ⊆ frontier (connectedComponentIn G.carrierᶜ y) :=
            isClosed_frontier.closure_subset_iff.mpr hsub_Ioo
    exact subset_inter (hIoo_fr x₁ (Or.inl rfl)) (hIoo_fr x₂ (Or.inr rfl))

end TwoDistinctFaces

end TopologicalSpace
