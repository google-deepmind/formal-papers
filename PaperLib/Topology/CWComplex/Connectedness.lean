module

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.CWComplex.Classical.Graph
public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TauCeti.Topology.CWComplex.Classical.Product
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.CWComplex.Classical.WedgeSum.Circles

import TauCeti.Topology.CWComplex.Classical.Subcomplex

/-!
# Connected Components, One-Skeleton Graphs, and Cellular Dimension of CW Complexes

This module establishes the topological and combinatorial connectivity properties of classical
relative and absolute CW complexes together with the theory of cellular dimension in
`WithBot ℕ∞`.

For any relative CW complex `(C, D)`, open and closed cells are continuous images of convex unit
balls and are therefore nonempty, path-connected, and connected. When `X` is Hausdorff, every
absolute CW complex `C` is delta-generated (`TauCeti.instDeltaGeneratedSpaceCWComplex`) and hence
locally path-connected, so its path components and connected components coincide and are clopen in
`C`. Each connected component `c: ConnectedComponents C` determines a canonical connected,
path-connected subcomplex `CWComplex.componentSubcomplex C c`, and `C` decomposes as the
topological disjoint union (`CWComplex.sigmaComponentHomeomorph`) of its component subcomplexes.

On the combinatorial side, two `0`-cells of a Hausdorff CW complex `C` are joined by a path in `C`
if and only if they are reachable by a walk in `(CWComplex.OneSkeletonGraph C).toSimpleGraph`
(`CWComplex.joined_zeroCell_iff_reachable`), yielding a canonical bijection
`CWComplex.connectedComponentsEquivGraph` between `ConnectedComponents C` and the graph components
of the `1`-skeleton and an unconditional four-way connectedness equivalence
`CWComplex.isConnected_tfae`.

Finally, `RelCWComplex.cellDim` assigns to `(C, D)` its supremum of inhabited cell dimensions in
`WithBot ℕ∞`, characterizing empty complexes (`⊥`), finite-dimensional complexes (`< ⊤`), and
skeletal stabilization (`cellDim C ≤ n ↔ (skeleton C n: Set X) = C`), and satisfying the disjoint
union law (`CWComplex.cellDim_sigma`), the product formula (`CWComplex.cellDim_prod`), and exact
evaluations on discrete spaces, spheres, real and complex projective spaces, and wedges of circles.

## Main declarations

- `RelCWComplex.isPathConnected_openCell`, `RelCWComplex.isConnected_openCell`,
  `RelCWComplex.isPathConnected_closedCell`, `RelCWComplex.isConnected_closedCell`:
  path-connectedness and connectedness of open and closed cells.
- `CWComplex.pathComponent_eq_connectedComponent`, `CWComplex.isOpen_connectedComponent`:
  equality of path and connected components and openness of connected components in Hausdorff CW
  complexes.
- `CWComplex.componentSubcomplex`, `CWComplex.sigmaComponentHomeomorph`: connected-component
  subcomplexes and the topological sum homeomorphism `(Σ c, componentSubcomplex C c) ≃ₜ C`.
- `CWComplex.joined_zeroCell_iff_reachable`, `CWComplex.connectedComponentsEquivGraph`,
  `CWComplex.isConnected_tfae`: combinatorial `1`-skeleton reachability, component bijection, and
  four-way connectedness equivalence.
- `RelCWComplex.cellDim`, `RelCWComplex.cellDim_le_natCast_iff_skeleton_eq`,
  `RelCWComplex.Subcomplex.cellDim_mono`, `CWComplex.cellDim_sigma`, `CWComplex.cellDim_prod`:
  cellular dimension, skeletal stabilization, monotonicity, disjoint union law, and product
  dimension formula.
- `CWComplex.cellDim_univ_of_discreteTopology`, `CWComplex.cellDim_sphere`,
  `CWComplex.cellDim_realProjectiveSpace`, `CWComplex.cellDim_complexProjectiveSpace`,
  `CWComplex.cellDim_wedgeCircles_of_nonempty`, `CWComplex.cellDim_wedgeCircles_of_isEmpty`:
  cellular dimensions of standard CW complexes.

## Source correspondence

- module overview.
- `RelCWComplex.isPathConnected_openCell`,
  `RelCWComplex.isConnected_openCell`, `RelCWComplex.isPathConnected_closedCell`,
  `RelCWComplex.isConnected_closedCell`, `CWComplex.pathComponent_eq_connectedComponent`,
  `CWComplex.isOpen_connectedComponent`.
- `CWComplex.componentSubcomplex`,
  `CWComplex.openCell_subset_componentSubcomplex_iff`,
  `CWComplex.closedCell_subset_componentSubcomplex_iff`,
  `CWComplex.isPathConnected_componentSubcomplex`, `CWComplex.isConnected_componentSubcomplex`,
  `CWComplex.isOpen_preimage_componentSubcomplex`, `CWComplex.pairwiseDisjoint_componentSubcomplex`,
  `CWComplex.iUnion_componentSubcomplex`, `CWComplex.sigmaComponentHomeomorph`.
- `CWComplex.joined_zeroCell_iff_reachable`,
  `CWComplex.connectedComponentsEquivGraph`, `CWComplex.isConnected_tfae`,
  `CWComplex.isConnected_iff_isPathConnected`,
  `CWComplex.isConnected_iff_isConnected_skeleton_one`,
  `CWComplex.isConnected_iff_oneSkeletonGraph_connected`.
- `RelCWComplex.cellDim`, `CWComplex.cellDim`.
- `RelCWComplex.cellDim_eq_bot_iff`,
  `CWComplex.cellDim_eq_bot_iff`, `RelCWComplex.cellDim_lt_top_iff_finiteDimensional`,
  `RelCWComplex.cellDim_le_natCast_iff_skeleton_eq`, `RelCWComplex.Subcomplex.cellDim_mono`,
  `CWComplex.cellDim_sigma`, `CWComplex.cellDim_sigmaUniv`, `CWComplex.cellDim_prod`,
  `CWComplex.cellDim_univ_of_discreteTopology`, `CWComplex.cellDim_sphere`,
  `CWComplex.cellDim_realProjectiveSpace`, `CWComplex.cellDim_complexProjectiveSpace`,
  `CWComplex.cellDim_wedgeCircles_of_nonempty`, `CWComplex.cellDim_wedgeCircles_of_isEmpty`.
-/

public section

noncomputable section

open Filter Function Metric Set

namespace Topology

/-! ### Path-connectedness of cells and local path-connectedness -/

section CellConnectedness
variable {X : Type*} [TopologicalSpace X] {C D : Set X}

/-- Every open `n`-cell of a relative CW complex is path-connected. -/
@[alias_in CWComplex]
theorem RelCWComplex.isPathConnected_openCell [RelCWComplex C D] (n : ℕ) (i : cell C n) :
    IsPathConnected (openCell (C := C) n i) :=
  (Metric.isPathConnected_ball zero_lt_one).image' ((continuousOn n i).mono ball_subset_closedBall)

/-- Every open `n`-cell of a relative CW complex is connected. -/
@[alias_in CWComplex]
theorem RelCWComplex.isConnected_openCell [RelCWComplex C D] (n : ℕ) (i : cell C n) :
    IsConnected (openCell (C := C) n i) :=
  (isPathConnected_openCell n i).isConnected

/-- Every closed `n`-cell of a relative CW complex is path-connected. -/
@[alias_in CWComplex]
theorem RelCWComplex.isPathConnected_closedCell [RelCWComplex C D] (n : ℕ) (i : cell C n) :
    IsPathConnected (closedCell (C := C) n i) :=
  (Metric.isPathConnected_closedBall zero_le_one).image' (continuousOn n i)

/-- Every closed `n`-cell of a relative CW complex is connected. -/
@[alias_in CWComplex]
theorem RelCWComplex.isConnected_closedCell [RelCWComplex C D] (n : ℕ) (i : cell C n) :
    IsConnected (closedCell (C := C) n i) :=
  (isPathConnected_closedCell n i).isConnected

end CellConnectedness

namespace CWComplex

/-! ### Connected-component subcomplexes and topological sum decomposition -/

private lemma closedCell_subset_image_preimage_component {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] {c : ConnectedComponents C} {n : ℕ} {i : cell C n}
    (h : (openCell (C := C) n i ∩ (↑) '' (ConnectedComponents.mk ⁻¹' {c})).Nonempty) :
    closedCell (C := C) n i ⊆ (↑) '' (ConnectedComponents.mk ⁻¹' {c}) := by
  obtain ⟨_, hxopen, ⟨⟨x', hx'C⟩, hx'c, rfl⟩⟩ := h
  obtain ⟨c₀, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton] at hx'c ⊢
  intro y hy
  have hyC : y ∈ C := closedCell_subset_complex n i hy
  have hpre : IsPreconnected (((↑) : C → X) ⁻¹' closedCell (C := C) n i) :=
    ((isPathConnected_closedCell n i).preimage_coe (closedCell_subset_complex n i)).isConnected.2
  refine ⟨⟨y, hyC⟩, ?_, rfl⟩
  rw [connectedComponent_eq hx'c]
  exact hpre.subset_connectedComponent (openCell_subset_closedCell n i hxopen) hy

section ComponentSubcomplex
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- In a Hausdorff CW complex `C`, the path component of every point in `C` coincides with its
connected component. -/
@[simp]
theorem pathComponent_eq_connectedComponent {C : Set X} [CWComplex C] (x : C) :
    pathComponent x = connectedComponent x :=
  _root_.pathComponent_eq_connectedComponent x

/-- In a Hausdorff CW complex `C`, every connected component of `C` is open in the subspace
topology. -/
theorem isOpen_connectedComponent {C : Set X} [CWComplex C] (x : C) :
    IsOpen (connectedComponent x) := by
  rw [← pathComponent_eq_connectedComponent]
  exact IsOpen.pathComponent x

/-- The connected-component subcomplex `E_c` of a Hausdorff CW complex `C` associated to
`c : ConnectedComponents C`, with carrier `(↑) '' (ConnectedComponents.mk ⁻¹' {c})` and `n`-cells
those `i : cell C n` whose open cell lies in that component. -/
def componentSubcomplex (C : Set X) [CWComplex C] (c : ConnectedComponents C) :
    Subcomplex C :=
  Subcomplex.mk' C ((↑) '' (ConnectedComponents.mk ⁻¹' {c}))
    (fun n ↦ {i : cell C n | openCell (C := C) n i ⊆ (↑) '' (ConnectedComponents.mk ⁻¹' {c})})
    (fun n ⟨i, hi⟩ ↦ closedCell_subset_image_preimage_component
      ⟨map n i 0, map_zero_mem_openCell n i, hi (map_zero_mem_openCell n i)⟩)
    (by
      refine subset_antisymm (iUnion₂_subset fun n ⟨i, hi⟩ ↦ hi) ?_
      rintro _ ⟨⟨x, hxC⟩, hxc, rfl⟩
      have hxU : x ∈ ⋃ (n : ℕ) (i : cell C n), openCell (C := C) n i := by
        rwa [iUnion_openCell_eq_complex]
      obtain ⟨n, i, hxi⟩ := mem_iUnion₂.mp hxU
      exact mem_iUnion₂.mpr ⟨n, ⟨i, (openCell_subset_closedCell n i).trans <|
        closedCell_subset_image_preimage_component ⟨x, hxi, ⟨⟨x, hxC⟩, hxc, rfl⟩⟩⟩, hxi⟩)

theorem componentSubcomplex_def (C : Set X) [CWComplex C] (c : ConnectedComponents C) :
    (componentSubcomplex C c : Set X) = (↑) '' (ConnectedComponents.mk ⁻¹' {c}) := by
  simp [componentSubcomplex, Subcomplex.coe_mk']

section ComponentProperties
variable {C : Set X} [CWComplex C]

@[simp, grind =]
theorem mem_componentSubcomplex_iff {c : ConnectedComponents C} {x : X} :
    x ∈ componentSubcomplex C c ↔ ∃ hx : x ∈ C, ConnectedComponents.mk ⟨x, hx⟩ = c := by
  rw [← SetLike.mem_coe, componentSubcomplex_def]
  simp [Subtype.exists]

@[simp, grind =]
theorem mem_componentSubcomplex_I_iff {c : ConnectedComponents C} {n : ℕ} {i : cell C n} :
    i ∈ (componentSubcomplex C c).I n ↔
      openCell (C := C) n i ⊆ (componentSubcomplex C c : Set X) := by
  rw [componentSubcomplex_def, componentSubcomplex, Subcomplex.mk'_I]
  rfl

/-- An open cell of `C` is contained in `componentSubcomplex C c` if and only if it meets
`componentSubcomplex C c`. -/
theorem openCell_subset_componentSubcomplex_iff {c : ConnectedComponents C} {n : ℕ}
    {i : cell C n} :
    openCell (C := C) n i ⊆ (componentSubcomplex C c : Set X) ↔
      (openCell (C := C) n i ∩ (componentSubcomplex C c : Set X)).Nonempty := by
  rw [componentSubcomplex_def]
  exact ⟨fun h ↦ ⟨map n i 0, map_zero_mem_openCell n i, h (map_zero_mem_openCell n i)⟩,
    fun h ↦ (openCell_subset_closedCell n i).trans (closedCell_subset_image_preimage_component h)⟩

/-- A closed cell of `C` is contained in `componentSubcomplex C c` if and only if its open cell is
contained in `componentSubcomplex C c`. -/
theorem closedCell_subset_componentSubcomplex_iff {c : ConnectedComponents C} {n : ℕ}
    {i : cell C n} :
    closedCell (C := C) n i ⊆ (componentSubcomplex C c : Set X) ↔
      openCell (C := C) n i ⊆ (componentSubcomplex C c : Set X) :=
  ⟨fun h ↦ (openCell_subset_closedCell n i).trans h,
    fun h ↦ Subcomplex.closedCell_subset_of_mem (componentSubcomplex C c)
      (mem_componentSubcomplex_I_iff.mpr h)⟩

/-- Every connected-component subcomplex of a Hausdorff CW complex is path-connected. -/
theorem isPathConnected_componentSubcomplex (c : ConnectedComponents C) :
    IsPathConnected (componentSubcomplex C c : Set X) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentSubcomplex_def, connectedComponents_preimage_singleton,
    ← pathComponent_eq_connectedComponent]
  exact isPathConnected_pathComponent.image continuous_subtypeVal

/-- Every connected-component subcomplex of a Hausdorff CW complex is connected. -/
theorem isConnected_componentSubcomplex (c : ConnectedComponents C) :
    IsConnected (componentSubcomplex C c : Set X) :=
  (isPathConnected_componentSubcomplex c).isConnected

/-- The preimage of each connected-component subcomplex in `C` is open in `C`. -/
theorem isOpen_preimage_componentSubcomplex (c : ConnectedComponents C) :
    IsOpen (((↑) : C → X) ⁻¹' (componentSubcomplex C c : Set X)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [componentSubcomplex_def, Subtype.coe_injective.preimage_image,
    connectedComponents_preimage_singleton]
  exact isOpen_connectedComponent x

/-- Distinct connected-component subcomplexes of `C` have disjoint underlying sets. -/
theorem pairwiseDisjoint_componentSubcomplex :
    Pairwise (Disjoint on fun c : ConnectedComponents C ↦ (componentSubcomplex C c : Set X)) := by
  intro c₁ c₂ hne
  refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  obtain ⟨_, hc₁⟩ := mem_componentSubcomplex_iff.mp hx₁
  obtain ⟨_, hc₂⟩ := mem_componentSubcomplex_iff.mp hx₂
  exact hc₁.symm.trans hc₂

/-- The connected-component subcomplexes of `C` cover `C`. -/
theorem iUnion_componentSubcomplex :
    ⋃ c : ConnectedComponents C, (componentSubcomplex C c : Set X) = C := by
  ext x
  simp only [mem_iUnion, SetLike.mem_coe, mem_componentSubcomplex_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨ConnectedComponents.mk ⟨x, hx⟩, hx, rfl⟩⟩

end ComponentProperties

/-- Canonical homeomorphism exhibiting a Hausdorff CW complex `C` as the topological disjoint union
of its connected-component subcomplexes. -/
def sigmaComponentHomeomorph (C : Set X) [CWComplex C] :
    (Σ c : ConnectedComponents C, (componentSubcomplex C c : Set X)) ≃ₜ C where
  toFun p := ⟨p.2.val, (componentSubcomplex C p.1).subset_complex p.2.property⟩
  invFun x := ⟨ConnectedComponents.mk x, ⟨x.val, mem_componentSubcomplex_iff.mpr ⟨x.property, rfl⟩⟩⟩
  left_inv p := by
    rcases p with ⟨c, ⟨y, hy⟩⟩
    obtain ⟨_, hyc⟩ := mem_componentSubcomplex_iff.mp hy
    exact Sigma.ext hyc (by subst hyc; rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ ↦ continuous_subtypeVal.subtype_mk _
  continuous_invFun := by
    refine continuous_def.mpr fun U hU ↦ isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_
    obtain ⟨W, hWopen, hWeq⟩ :=
      isOpen_induced_iff.mp (isOpen_sigma_iff.mp hU (ConnectedComponents.mk x))
    refine ⟨((↑) : C → X) ⁻¹' ((componentSubcomplex C (ConnectedComponents.mk x) : Set X) ∩ W),
      fun y ⟨hycomp, hyW⟩ ↦ ?_,
      preimage_inter.symm ▸ (isOpen_preimage_componentSubcomplex _).inter
        (hWopen.preimage continuous_subtypeVal),
      ⟨mem_componentSubcomplex_iff.mpr ⟨x.property, rfl⟩, ?_⟩⟩
    · obtain ⟨_, hyc⟩ := mem_componentSubcomplex_iff.mp hycomp
      have hsigma_eq {c₁ c₂ : ConnectedComponents C} (hc : c₁ = c₂)
          (z₁ : (componentSubcomplex C c₁ : Set X))
          (z₂ : (componentSubcomplex C c₂ : Set X)) (hz : (z₁ : X) = z₂) :
          (⟨c₁, z₁⟩ : Σ c' : ConnectedComponents C, (componentSubcomplex C c' : Set X)) =
            ⟨c₂, z₂⟩ := by
        subst hc
        exact congrArg (Sigma.mk c₁) (Subtype.ext hz)
      change (⟨ConnectedComponents.mk y, ⟨y.val, mem_componentSubcomplex_iff.mpr ⟨y.property,
          rfl⟩⟩⟩ :
        Σ c' : ConnectedComponents C, (componentSubcomplex C c' : Set X)) ∈ U
      rw [hsigma_eq hyc _ ⟨y.val, hycomp⟩ rfl]
      have hmem : (⟨y.val, hycomp⟩ :
          (componentSubcomplex C (ConnectedComponents.mk x) : Set X)) ∈ Subtype.val ⁻¹' W := hyW
      rwa [hWeq] at hmem
    · have hxW : (⟨x.val, mem_componentSubcomplex_iff.mpr ⟨x.property, rfl⟩⟩ :
          (componentSubcomplex C (ConnectedComponents.mk x) : Set X)) ∈ Subtype.val ⁻¹' W := by
        rwa [hWeq]
      exact hxW

@[simp]
theorem sigmaComponentHomeomorph_apply {C : Set X} [CWComplex C]
    (p : Σ c : ConnectedComponents C, (componentSubcomplex C c : Set X)) :
    (sigmaComponentHomeomorph C p : X) = p.2 := by
  simp [sigmaComponentHomeomorph]

@[simp]
theorem sigmaComponentHomeomorph_symm_apply {C : Set X} [CWComplex C] (x : C) :
    (sigmaComponentHomeomorph C).symm x =
      ⟨ConnectedComponents.mk x, ⟨x.val, mem_componentSubcomplex_iff.mpr ⟨x.property, rfl⟩⟩⟩ := by
  simp [sigmaComponentHomeomorph]

end ComponentSubcomplex

/-! ### Combinatorial one-skeleton graph connectivity equivalence -/

private lemma map_zero_empty_mem_closedCell {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] (u : cell C 0) :
    map 0 u ![] ∈ closedCell (C := C) 0 u := by
  rw [closedCell_zero_eq_singleton]
  exact mem_singleton _

private def oneSkeletonCutSet {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] (T : Set (cell C 0)) : Set X :=
  (⋃ w ∈ T, closedCell (C := C) 0 w) ∪
    ⋃ (e : cell C 1) (_ : ∃ x ∈ T, closedCell (C := C) 0 x ⊆ cellFrontier (C := C) 1 e),
      closedCell (C := C) 1 e

private lemma mem_of_edge_frontier {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] {T : Set (cell C 0)}
    (hT : ∀ e : cell C 1, ∀ x y : cell C 0,
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y →
      (x ∈ T ↔ y ∈ T))
    {e : cell C 1} {x w : cell C 0} (hxT : x ∈ T)
    (hxe : closedCell (C := C) 0 x ⊆ cellFrontier (C := C) 1 e)
    (hwf : map 0 w ![] ∈ cellFrontier (C := C) 1 e) : w ∈ T := by
  obtain ⟨x₁, y₁, heq⟩ := exists_cellFrontier_one_eq e
  have hx_xy : x = x₁ ∨ x = y₁ := by
    have hxmem := hxe (map_zero_empty_mem_closedCell x)
    rw [heq, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hxmem
    simpa [or_comm] using hxmem
  have hw_xy : w = x₁ ∨ w = y₁ := by
    rw [heq, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hwf
    simpa [or_comm] using hwf
  have hiff := hT e x₁ y₁ heq
  rcases hx_xy with rfl | rfl <;> rcases hw_xy with rfl | rfl
  · exact hxT
  · exact hiff.mp hxT
  · exact hiff.mpr hxT
  · exact hxT

private lemma mem_of_map_zero_mem_oneSkeletonCutSet {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] {T : Set (cell C 0)}
    (hT : ∀ e : cell C 1, ∀ x y : cell C 0,
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y →
      (x ∈ T ↔ y ∈ T))
    {w : cell C 0} (hw : map 0 w ![] ∈ oneSkeletonCutSet (C := C) T) : w ∈ T := by
  rcases hw with hw0 | hw1
  · obtain ⟨w', hw'T, hw'⟩ := mem_iUnion₂.mp hw0
    rw [closedCell_zero_eq_singleton, mem_singleton_iff, map_zero_eq_self_iff] at hw'
    exact hw' ▸ hw'T
  · obtain ⟨e, ⟨x, hxT, hxe⟩, hwe⟩ := mem_iUnion₂.mp hw1
    rcases (cellFrontier_union_openCell_eq_closedCell 1 e ▸ hwe) with hwf | hwo
    · exact mem_of_edge_frontier hT hxT hxe hwf
    · exact False.elim ((disjoint_openCell_of_ne (n := 0) (m := 1) (i := w) (j := e)
        (by simp)).notMem_of_mem_left (by simp [openCell_zero_eq_singleton]) hwo)

private lemma joined_zeroCell_of_adj {X : Type*} [TopologicalSpace X]
    {C : Set X} [CWComplex C] {u v : cell C 0}
    (h : (OneSkeletonGraph C).toSimpleGraph.Adj ⟨u, trivial⟩ ⟨v, trivial⟩) :
    Joined
      (⟨map 0 u ![], closedCell_subset_complex 0 u (map_zero_empty_mem_closedCell u)⟩ : C)
      ⟨map 0 v ![], closedCell_subset_complex 0 v (map_zero_empty_mem_closedCell v)⟩ := by
  obtain ⟨_, e, he⟩ := Graph.toSimpleGraph_adj .. ▸ h
  have hu : map 0 u ![] ∈ closedCell (C := C) 1 e :=
    cellFrontier_subset_closedCell 1 e (he ▸ mem_union_left _ (map_zero_empty_mem_closedCell u))
  have hv : map 0 v ![] ∈ closedCell (C := C) 1 e :=
    cellFrontier_subset_closedCell 1 e (he ▸ mem_union_right _ (map_zero_empty_mem_closedCell v))
  exact (joinedIn_iff_joined _ _).mp
    (((isPathConnected_closedCell 1 e).joinedIn _ hu _ hv).mono (closedCell_subset_complex 1 e))

section OneSkeletonConnectivity
variable {X : Type*} [TopologicalSpace X] [T2Space X]

private lemma isClosed_oneSkeletonCutSet {C : Set X} [CWComplex C] (T : Set (cell C 0)) :
    IsClosed (oneSkeletonCutSet (C := C) T) := by
  have hsub : oneSkeletonCutSet (C := C) T ⊆ (skeletonLT C ((1 + 1 : ℕ) : ℕ∞) : Set X) := by
    refine union_subset (iUnion₂_subset fun w _ ↦ ?_) (iUnion₂_subset fun e _ ↦ ?_)
    · exact (closedCell_subset_skeletonLT 0 w).trans (skeletonLT_mono (by norm_cast))
    · exact_mod_cast closedCell_subset_skeletonLT 1 e
  refine isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
    (hsub.trans (skeletonLT C _).subset_complex) fun m hm j ↦ ?_
  match m with
  | 0 => exact absurd hm (lt_irrefl 0)
  | 1 =>
    by_cases hj : ∃ x ∈ T, closedCell (C := C) 0 x ⊆ cellFrontier (C := C) 1 j
    · right
      have hsub1 : closedCell (C := C) 1 j ⊆ oneSkeletonCutSet (C := C) T :=
        subset_union_of_subset_right
          (subset_iUnion₂ (s := fun (e : cell C 1)
            (_ : ∃ x ∈ T, closedCell (C := C) 0 x ⊆ cellFrontier (C := C) 1 e) ↦
            closedCell (C := C) 1 e) j hj) _
      rw [inter_eq_right.mpr hsub1]
      exact isClosed_closedCell
    · left
      rw [oneSkeletonCutSet, disjoint_union_left]
      refine ⟨disjoint_iUnion₂_left.mpr fun _ _ ↦
          TauCeti.disjoint_closedCell_openCell_of_ne 1 zero_le_one (by simp),
        disjoint_iUnion₂_left.mpr fun _ he ↦
          TauCeti.disjoint_closedCell_openCell_of_ne 1 le_rfl
            fun h' ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h').2 ▸ he)⟩
  | k + 2 =>
    exact Or.inl ((disjoint_skeletonLT_openCell (by exact_mod_cast Nat.le_add_left 2 k)).mono_left
      hsub)

private lemma reachable_of_joined_zeroCell {C : Set X} [CWComplex C] {u v : cell C 0}
    (h : Joined
      (⟨map 0 u ![], closedCell_subset_complex 0 u (map_zero_empty_mem_closedCell u)⟩ : C)
      ⟨map 0 v ![], closedCell_subset_complex 0 v (map_zero_empty_mem_closedCell v)⟩) :
    (OneSkeletonGraph C).toSimpleGraph.Reachable ⟨u, trivial⟩ ⟨v, trivial⟩ := by
  let S : Set (cell C 0) :=
    {w : cell C 0 | (OneSkeletonGraph C).toSimpleGraph.Reachable ⟨u, trivial⟩ ⟨w, trivial⟩}
  have hedg : ∀ e : cell C 1, ∀ x y : cell C 0,
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y →
      (x ∈ S ↔ y ∈ S) := by
    intro e x y hxy
    by_cases hne : x = y
    · subst hne; exact Iff.rfl
    · have hadj : (OneSkeletonGraph C).toSimpleGraph.Adj ⟨x, trivial⟩ ⟨y, trivial⟩ :=
        ⟨fun hsub ↦ hne (congrArg Subtype.val hsub), e, hxy⟩
      exact ⟨fun hx ↦ hx.trans hadj.reachable, fun hy ↦ hy.trans hadj.symm.reachable⟩
  have hedg_compl : ∀ e : cell C 1, ∀ x y : cell C 0,
      cellFrontier (C := C) 1 e = closedCell (C := C) 0 x ∪ closedCell (C := C) 0 y →
      (x ∈ Sᶜ ↔ y ∈ Sᶜ) := fun e x y hxy ↦ (hedg e x y hxy).not
  let A := oneSkeletonCutSet (C := C) S
  let B := oneSkeletonCutSet (C := C) Sᶜ
  have hdisj : Disjoint A B := by
    refine disjoint_left.mpr fun z hzA hzB ↦ ?_
    rcases hzA with hzA0 | hzA1
    · obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp hzA0
      rw [closedCell_zero_eq_singleton, mem_singleton_iff] at hzw
      subst hzw
      exact mem_of_map_zero_mem_oneSkeletonCutSet hedg_compl hzB hwS
    · obtain ⟨e, ⟨x, hxS, hxe⟩, hze⟩ := mem_iUnion₂.mp hzA1
      rcases (cellFrontier_union_openCell_eq_closedCell 1 e ▸ hze) with hzf | hzo
      · obtain ⟨x₁, y₁, heq⟩ := exists_cellFrontier_one_eq e
        have hzf' := hzf
        rw [heq, closedCell_zero_eq_singleton, closedCell_zero_eq_singleton] at hzf'
        rcases hzf' with rfl | rfl
        · exact mem_of_map_zero_mem_oneSkeletonCutSet hedg_compl hzB
            (mem_of_edge_frontier hedg hxS hxe hzf)
        · exact mem_of_map_zero_mem_oneSkeletonCutSet hedg_compl hzB
            (mem_of_edge_frontier hedg hxS hxe hzf)
      · rcases hzB with hzB0 | hzB1
        · obtain ⟨_, _, hzw⟩ := mem_iUnion₂.mp hzB0
          exact (TauCeti.disjoint_closedCell_openCell_of_ne 1 zero_le_one
            (by simp)).notMem_of_mem_left hzw hzo
        · obtain ⟨e', ⟨y, hyS, hye'⟩, hze'⟩ := mem_iUnion₂.mp hzB1
          by_cases hee : e' = e
          · subst hee
            exact hyS (mem_of_edge_frontier hedg hxS hxe
              (hye' (map_zero_empty_mem_closedCell y)))
          · exact (TauCeti.disjoint_closedCell_openCell_of_ne 1 le_rfl
              (by simpa using hee)).notMem_of_mem_left hze' hzo
  have hcover : (skeleton C 1 : Set X) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨m, hm, j, hzj⟩ := mem_skeleton_iff.mp hz
    have hm1 : m ≤ 1 := by exact_mod_cast hm
    have hzcl : z ∈ closedCell (C := C) m j := openCell_subset_closedCell m j hzj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
    · by_cases hjS : j ∈ S
      · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨j, hjS, hzcl⟩))
      · exact Or.inr (Or.inl (mem_iUnion₂.mpr ⟨j, hjS, hzcl⟩))
    · obtain ⟨x, _, heq⟩ := exists_cellFrontier_one_eq j
      have hsub : closedCell (C := C) 0 x ⊆ cellFrontier (C := C) 1 j := heq ▸ subset_union_left
      by_cases hxS : x ∈ S
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, ⟨x, hxS, hsub⟩, hzcl⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, ⟨x, hxS, hsub⟩, hzcl⟩))
  have hu1 : map 0 u ![] ∈ (skeleton C 1 : Set X) :=
    skeleton_mono zero_le_one (closedCell_subset_skeleton 0 u (map_zero_empty_mem_closedCell u))
  have hv1 : map 0 v ![] ∈ (skeleton C 1 : Set X) :=
    skeleton_mono zero_le_one (closedCell_subset_skeleton 0 v (map_zero_empty_mem_closedCell v))
  have hsk1 : Joined (⟨map 0 u ![], hu1⟩ : (skeleton C 1 : Set X)) ⟨map 0 v ![], hv1⟩ :=
    (TauCeti.joined_skeletonLT_iff zero_lt_one rfl (skeleton C 1).subset_complex).mp h
  rcases hsk1 with ⟨γ⟩
  have hclop : IsClopen ((fun t ↦ (γ t : X)) ⁻¹' A) := by
    refine ⟨(isClosed_oneSkeletonCutSet S).preimage (continuous_subtypeVal.comp γ.continuous), ?_⟩
    rw [← isClosed_compl_iff]
    have heq : ((fun t ↦ (γ t : X)) ⁻¹' A)ᶜ = (fun t ↦ (γ t : X)) ⁻¹' B := by
      ext t
      exact ⟨fun ht ↦ (hcover (γ t).property).resolve_left ht, fun ht htA ↦ hdisj.le_bot ⟨htA, ht⟩⟩
    rw [heq]
    exact (isClosed_oneSkeletonCutSet Sᶜ).preimage (continuous_subtypeVal.comp γ.continuous)
  have huA : (0 : unitInterval) ∈ (fun t ↦ (γ t : X)) ⁻¹' A := by
    change (γ 0 : X) ∈ A
    rw [γ.source]
    exact Or.inl (mem_iUnion₂.mpr
      ⟨u, SimpleGraph.Reachable.refl _, map_zero_empty_mem_closedCell u⟩)
  have huniv := (isClopen_iff.mp hclop).resolve_left (nonempty_of_mem huA).ne_empty
  have hvA : map 0 v ![] ∈ A := by
    have h1 : (1 : unitInterval) ∈ (fun t ↦ (γ t : X)) ⁻¹' A := huniv ▸ mem_univ _
    simpa [γ.target] using h1
  exact mem_of_map_zero_mem_oneSkeletonCutSet hedg hvA

/-- Two `0`-cells of a Hausdorff CW complex `C` have their characteristic points joined by a path in
`C` if and only if they are reachable by a walk in the simple graph of the `1`-skeleton. -/
theorem joined_zeroCell_iff_reachable {C : Set X} [CWComplex C] (u v : cell C 0) :
    Joined
      (⟨map 0 u ![], closedCell_subset_complex 0 u
        (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩ : C)
      ⟨map 0 v ![], closedCell_subset_complex 0 v
        (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 v)⟩ ↔
      (OneSkeletonGraph C).toSimpleGraph.Reachable ⟨u, trivial⟩ ⟨v, trivial⟩ := by
  refine ⟨reachable_of_joined_zeroCell, fun h ↦ ?_⟩
  have hgen : ∀ x y : ↑(OneSkeletonGraph C).vertexSet,
      Relation.ReflTransGen (OneSkeletonGraph C).toSimpleGraph.Adj x y →
      Joined
        (⟨map 0 x.val ![], closedCell_subset_complex 0 x.val
          (map_zero_empty_mem_closedCell x.val)⟩ : C)
        ⟨map 0 y.val ![], closedCell_subset_complex 0 y.val
          (map_zero_empty_mem_closedCell y.val)⟩ := by
    intro x y hrt
    induction hrt with
    | refl => exact Joined.refl _
    | tail _ hadj ih => exact ih.trans (joined_zeroCell_of_adj hadj)
  exact hgen ⟨u, trivial⟩ ⟨v, trivial⟩ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)

private def graphToConnectedComponents (C : Set X) [CWComplex C] :
    (OneSkeletonGraph C).toSimpleGraph.ConnectedComponent → ConnectedComponents C :=
  Quot.lift
    (fun w : ↑(OneSkeletonGraph C).vertexSet ↦
      ConnectedComponents.mk
        (⟨map 0 w.val ![], closedCell_subset_complex 0 w.val
          (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 w.val)⟩ : C))
    (fun u v (h : (OneSkeletonGraph C).toSimpleGraph.Reachable u v) ↦ by
      rw [ConnectedComponents.coe_eq_coe, _root_.connectedComponent_eq_iff_joined]
      exact (joined_zeroCell_iff_reachable (C := C) u.val v.val).mpr h)

private lemma bijective_graphToConnectedComponents (C : Set X) [CWComplex C] :
    Bijective (graphToConnectedComponents C) :=
  ⟨SimpleGraph.ConnectedComponent.ind₂ fun u v h ↦
    SimpleGraph.ConnectedComponent.sound <|
      (joined_zeroCell_iff_reachable (C := C) u.val v.val).mp <|
        (_root_.connectedComponent_eq_iff_joined _ _).mp (ConnectedComponents.coe_eq_coe.mp h),
   fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨a, ha⟩ := TauCeti.exists_joined_skeletonLT (C := C) (n := 0) rfl
      (skeletonLT C 1).subset_complex x
    obtain ⟨m, hm, u, hau⟩ := mem_skeletonLT_iff.mp a.property
    obtain rfl : m = 0 := by simpa using hm
    rw [openCell_zero_eq_singleton, mem_singleton_iff] at hau
    refine ⟨(OneSkeletonGraph C).toSimpleGraph.connectedComponentMk ⟨u, trivial⟩, ?_⟩
    change ConnectedComponents.mk
      (⟨map 0 u ![], closedCell_subset_complex 0 u
        (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩ : C) =
      ConnectedComponents.mk x
    rw [ConnectedComponents.coe_eq_coe, _root_.connectedComponent_eq_iff_joined]
    have ha_eq : inclusion (skeletonLT C 1).subset_complex a =
        (⟨map 0 u ![], closedCell_subset_complex 0 u
          (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩ : C) :=
      Subtype.ext hau
    rwa [← ha_eq]⟩

/-- Canonical bijection between the topological connected components of a Hausdorff CW complex `C`
and the combinatorial connected components of its `1`-skeleton simple graph. -/
def connectedComponentsEquivGraph (C : Set X) [CWComplex C] :
    ConnectedComponents C ≃ (OneSkeletonGraph C).toSimpleGraph.ConnectedComponent :=
  (Equiv.ofBijective (graphToConnectedComponents C)
    (bijective_graphToConnectedComponents C)).symm

@[simp]
theorem connectedComponentsEquivGraph_symm_mk {C : Set X} [CWComplex C] (u : cell C 0) :
    (connectedComponentsEquivGraph C).symm
      ((OneSkeletonGraph C).toSimpleGraph.connectedComponentMk ⟨u, trivial⟩) =
      ConnectedComponents.mk
        ⟨map 0 u ![], closedCell_subset_complex 0 u
          (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩ := by
  rw [connectedComponentsEquivGraph, Equiv.symm_symm, Equiv.ofBijective_apply]
  rfl

@[simp]
theorem connectedComponentsEquivGraph_mk {C : Set X} [CWComplex C] (u : cell C 0) :
    connectedComponentsEquivGraph C
      (ConnectedComponents.mk
        ⟨map 0 u ![], closedCell_subset_complex 0 u
          (Subsingleton.elim (![] : Fin 0 → ℝ) 0 ▸ map_zero_mem_closedCell 0 u)⟩) =
      (OneSkeletonGraph C).toSimpleGraph.connectedComponentMk ⟨u, trivial⟩ := by
  apply (connectedComponentsEquivGraph C).symm.injective
  rw [Equiv.symm_apply_apply, connectedComponentsEquivGraph_symm_mk]

private def skeletonOneGraphIso (C : Set X) [CWComplex C] :
    (OneSkeletonGraph (skeleton C 1 : Set X)).toSimpleGraph ≃g
      (OneSkeletonGraph C).toSimpleGraph where
  toFun v := ⟨v.val.val, trivial⟩
  invFun u := ⟨⟨u.val, by simp [skeleton, skeletonLT_I]⟩, trivial⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' {v w} := by
    simp only [Equiv.coe_fn_mk, Graph.toSimpleGraph_adj, ne_eq, OneSkeletonGraph.adj_iff]
    refine and_congr
      ⟨fun h hvw ↦ h (by subst hvw; rfl),
        fun h hsub ↦ h (Subtype.ext (Subtype.ext (Subtype.mk.inj hsub)))⟩
      ⟨fun ⟨e, he⟩ ↦
        ⟨⟨e, by simpa [skeleton, skeletonLT_I] using (by norm_cast : (1 : ℕ∞) < 1 + 1)⟩,
        by simpa using he⟩,
       fun ⟨e, he⟩ ↦ ⟨e.val, by simpa using he⟩⟩

/-- A Hausdorff CW complex `C` is connected if and only if the simple graph of its `1`-skeleton is
connected. -/
theorem isConnected_iff_oneSkeletonGraph_connected {C : Set X} [CWComplex C] :
    IsConnected C ↔ (OneSkeletonGraph C).toSimpleGraph.Connected := by
  rw [isConnected_iff_connectedSpace, ← SimpleGraph.card_connectedComponent_eq_one_iff,
    Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    obtain ⟨x⟩ := h.toNonempty
    have hsub : Subsingleton (ConnectedComponents C) := inferInstance
    exact ⟨(connectedComponentsEquivGraph C).symm.injective.subsingleton,
      ⟨connectedComponentsEquivGraph C (ConnectedComponents.mk x)⟩⟩
  · rintro ⟨hsubG, ⟨g₀⟩⟩
    have hsub : Subsingleton (ConnectedComponents C) :=
      (connectedComponentsEquivGraph C).injective.subsingleton
    obtain ⟨x⟩ :=
      ConnectedComponents.nonempty_iff_nonempty.mp ⟨(connectedComponentsEquivGraph C).symm g₀⟩
    rw [connectedSpace_iff_connectedComponent]
    refine ⟨x, eq_univ_of_forall fun y ↦ ?_⟩
    rw [← ConnectedComponents.coe_eq_coe']
    exact Subsingleton.elim _ _

/-- A Hausdorff CW complex `C` is connected if and only if it is path-connected. -/
theorem isConnected_iff_isPathConnected {C : Set X} [CWComplex C] :
    IsConnected C ↔ IsPathConnected C := by
  rw [isConnected_iff_connectedSpace, isPathConnected_iff_pathConnectedSpace]
  exact pathConnectedSpace_iff_connectedSpace.symm

/-- A Hausdorff CW complex `C` is connected if and only if its `1`-skeleton `skeleton C 1` is
connected. -/
theorem isConnected_iff_isConnected_skeleton_one {C : Set X} [CWComplex C] :
    IsConnected C ↔ IsConnected (skeleton C 1 : Set X) := by
  rw [isConnected_iff_oneSkeletonGraph_connected,
    isConnected_iff_oneSkeletonGraph_connected (C := (skeleton C 1 : Set X)),
    (skeletonOneGraphIso C).connected_iff]

/-- Unconditional four-way connectedness equivalence for a Hausdorff CW complex `C` (valid
including when `C = ∅`). -/
theorem isConnected_tfae (C : Set X) [CWComplex C] :
    [IsConnected C, IsPathConnected C, IsConnected (skeleton C 1 : Set X),
      (OneSkeletonGraph C).toSimpleGraph.Connected].TFAE := by
  tfae_have 1 ↔ 2 := isConnected_iff_isPathConnected
  tfae_have 1 ↔ 3 := isConnected_iff_isConnected_skeleton_one
  tfae_have 1 ↔ 4 := isConnected_iff_oneSkeletonGraph_connected
  tfae_finish

end OneSkeletonConnectivity
end CWComplex

/-! ### Cellular dimension and product/union laws -/

namespace RelCWComplex

section CellDim
variable {X : Type*} [TopologicalSpace X]

/-- The cellular dimension of a relative CW complex `(C, D)` in `WithBot ℕ∞`, defined as the
supremum of `(n : WithBot ℕ∞)` over all `n : ℕ` with `Nonempty (cell C n)` (`⊥` when all relative
cell types are empty, `⊤` when inhabited cell dimensions are unbounded). -/
def cellDim (C : Set X) {D : Set X} [RelCWComplex C D] : WithBot ℕ∞ :=
  ⨆ (n : ℕ) (_ : Nonempty (cell C n)), ((n : ℕ∞) : WithBot ℕ∞)

theorem cellDim_def (C : Set X) {D : Set X} [RelCWComplex C D] :
    cellDim C = ⨆ (n : ℕ) (_ : Nonempty (cell C n)), ((n : ℕ∞) : WithBot ℕ∞) := by
  rw [cellDim]

/-- Any inhabited `n`-cell of `(C, D)` bounds `cellDim C` below by `n`. -/
theorem le_cellDim_of_nonempty_cell {C D : Set X} [RelCWComplex C D] {n : ℕ}
    (hn : Nonempty (cell C n)) : ((n : ℕ∞) : WithBot ℕ∞) ≤ cellDim C :=
  le_iSup₂ (f := fun (m : ℕ) (_ : Nonempty (cell C m)) ↦ ((m : ℕ∞) : WithBot ℕ∞)) n hn

@[simp, grind =]
theorem cellDim_le_iff {C D : Set X} [RelCWComplex C D] {d : WithBot ℕ∞} :
    cellDim C ≤ d ↔ ∀ n : ℕ, Nonempty (cell C n) → ((n : ℕ∞) : WithBot ℕ∞) ≤ d :=
  iSup₂_le_iff

/-- A relative CW complex `(C, D)` has cellular dimension `⊥` if and only if it has no relative
cells in any dimension. -/
@[simp]
theorem cellDim_eq_bot_iff {C D : Set X} [RelCWComplex C D] :
    cellDim C = ⊥ ↔ ∀ n : ℕ, IsEmpty (cell C n) := by
  rw [← le_bot_iff, cellDim_le_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← not_nonempty_iff]
  simp

/-- A relative CW complex `(C, D)` has cellular dimension strictly less than `⊤` if and only if it
is finite-dimensional. -/
@[simp]
theorem cellDim_lt_top_iff_finiteDimensional {C D : Set X} [RelCWComplex C D] :
    cellDim C < ⊤ ↔ FiniteDimensional C := by
  constructor
  · intro h
    cases hd : cellDim C with
    | bot =>
      have hbot := cellDim_eq_bot_iff.mp hd
      exact ⟨eventually_atTop.mpr ⟨0, fun m _ ↦ hbot m⟩⟩
    | coe a =>
      cases a with
      | top => exact absurd (hd ▸ h) (lt_irrefl ⊤)
      | coe N =>
        refine ⟨eventually_atTop.mpr ⟨N + 1, fun m hm ↦ not_nonempty_iff.mp fun hne ↦ ?_⟩⟩
        have hmn : m ≤ N := by
          exact_mod_cast WithBot.coe_le_coe.mp (hd ▸ le_cellDim_of_nonempty_cell hne)
        omega
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h.eventually_isEmpty_cell
    refine lt_of_le_of_lt (cellDim_le_iff.mpr fun m hm ↦ ?_)
      (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top N))
    by_contra! hgt
    have hlt : N < m := by exact_mod_cast WithBot.coe_lt_coe.mp hgt
    exact (hN m hlt.le).false hm.some

/-- In a Hausdorff space `X`, a relative CW complex `(C, D)` has cellular dimension at most `n` if
and only if its `n`-skeleton equals `C`. -/
theorem cellDim_le_natCast_iff_skeleton_eq [T2Space X] {C D : Set X} [RelCWComplex C D]
    (n : ℕ) :
    cellDim C ≤ (n : ℕ∞) ↔ (skeleton C n : Set X) = C := by
  rw [cellDim_le_iff]
  constructor
  · intro h
    refine TauCeti.skeletonLT_eq_complex_of_isEmpty_cell C (n + 1) fun m hm ↦
      not_nonempty_iff.mp fun hne ↦ ?_
    have hmn : m ≤ n := by exact_mod_cast WithBot.coe_le_coe.mp (h m hne)
    omega
  · intro h m ⟨j⟩
    by_contra! hgt
    have hlt : (n : ℕ∞) < (m : ℕ∞) := WithBot.coe_lt_coe.mp hgt
    have hmem : map m j 0 ∈ (skeleton C n : Set X) :=
      h.symm ▸ openCell_subset_complex m j (map_zero_mem_openCell m j)
    exact (disjoint_skeleton_openCell hlt).notMem_of_mem_left hmem (map_zero_mem_openCell m j)

/-- Cellular dimension is monotone with respect to inclusion of subcomplexes in a Hausdorff
space. -/
@[alias_in CWComplex.Subcomplex]
theorem Subcomplex.cellDim_mono [T2Space X] {C D : Set X} [RelCWComplex C D]
    {E F : Subcomplex C} (h : E ≤ F) : cellDim (E : Set X) ≤ cellDim (F : Set X) :=
  cellDim_le_iff.mpr fun n ⟨⟨i, hi⟩⟩ ↦
    le_cellDim_of_nonempty_cell ⟨⟨i, (Subcomplex.le_iff_I_subset.mp h n) hi⟩⟩

end CellDim
end RelCWComplex

namespace CWComplex

export RelCWComplex (cellDim)

section AbsCellDim
universe u
variable {X : Type*} [TopologicalSpace X]

/-- An absolute CW complex `C` has cellular dimension `⊥` if and only if `C = ∅`. -/
@[simp high]
theorem cellDim_eq_bot_iff {C : Set X} [CWComplex C] :
    cellDim C = ⊥ ↔ C = ∅ := by
  rw [RelCWComplex.cellDim_eq_bot_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← iUnion_openCell_eq_complex (C := C)]
    simp [fun n ↦ @iUnion_of_empty _ _ (cell C n) (h n)]
  · rintro rfl n
    exact ⟨fun i ↦ notMem_empty _ (openCell_subset_complex n i (map_zero_mem_openCell n i))⟩

/-- Disjoint union law for cellular dimension: the cellular dimension of `univ.sigma C` is the
supremum of the cellular dimensions of its summands. -/
theorem cellDim_sigma {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    (C : ∀ i, Set (Y i)) [∀ i, CWComplex (C i)] :
    cellDim (univ.sigma C) = ⨆ i : ι, cellDim (C i) := by
  refine le_antisymm
    (RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦
      le_iSup_of_le (sigmaCellEquiv C n c).1
        (RelCWComplex.le_cellDim_of_nonempty_cell ⟨(sigmaCellEquiv C n c).2⟩))
    (iSup_le fun i ↦ RelCWComplex.cellDim_le_iff.mpr fun n ⟨j⟩ ↦
      RelCWComplex.le_cellDim_of_nonempty_cell ⟨(sigmaCellEquiv C n).symm ⟨i, j⟩⟩)

/-- Whole-space disjoint union law for cellular dimension on `Σ i, Y i`. -/
theorem cellDim_sigmaUniv {ι : Type u} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    [∀ i, CWComplex (univ : Set (Y i))] :
    cellDim (univ : Set (Σ i, Y i)) = ⨆ i : ι, cellDim (univ : Set (Y i)) := by
  refine le_antisymm
    (RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦
      le_iSup_of_le (sigmaUnivCellEquiv n c).1
        (RelCWComplex.le_cellDim_of_nonempty_cell ⟨(sigmaUnivCellEquiv n c).2⟩))
    (iSup_le fun i ↦ RelCWComplex.cellDim_le_iff.mpr fun n ⟨j⟩ ↦
      RelCWComplex.le_cellDim_of_nonempty_cell ⟨(sigmaUnivCellEquiv n).symm ⟨i, j⟩⟩)

private lemma exists_max_cell_of_finiteDimensional {C : Set X} [CWComplex C]
    [FiniteDimensional C] (hC : C.Nonempty) :
    ∃ p : ℕ, Nonempty (cell C p) ∧ cellDim C = ((p : ℕ∞) : WithBot ℕ∞) := by
  have hbot : cellDim C ≠ ⊥ := mt cellDim_eq_bot_iff.mp hC.ne_empty
  have htop : cellDim C < ⊤ := RelCWComplex.cellDim_lt_top_iff_finiteDimensional.mpr inferInstance
  cases hd : cellDim C with
  | bot => exact absurd hd hbot
  | coe a =>
    cases a with
    | top => exact absurd (hd ▸ htop) (lt_irrefl ⊤)
    | coe p =>
      refine ⟨p, ?_, rfl⟩
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      cases p with
      | zero =>
        refine hbot (RelCWComplex.cellDim_eq_bot_iff.mpr fun n ↦ not_nonempty_iff.mp fun hne ↦ ?_)
        have hn0 : n ≤ 0 := by
          exact_mod_cast WithBot.coe_le_coe.mp (hd ▸ RelCWComplex.le_cellDim_of_nonempty_cell hne)
        exact hempty.false (Nat.eq_zero_of_le_zero hn0 ▸ hne.some)
      | succ k =>
        have hle : cellDim C ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
          refine RelCWComplex.cellDim_le_iff.mpr fun n hne ↦ ?_
          have hle' : n ≤ k + 1 := by
            exact_mod_cast WithBot.coe_le_coe.mp
              (hd ▸ RelCWComplex.le_cellDim_of_nonempty_cell hne)
          rcases hle'.lt_or_eq with hlt | rfl
          · exact WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_of_lt_succ hlt)
          · exact False.elim (hempty.false hne.some)
        have hkp : k + 1 ≤ k := by exact_mod_cast WithBot.coe_le_coe.mp (hd ▸ hle)
        omega

/-- Product dimension formula for finite CW complexes (holding unconditionally, including when
`C = ∅` or `D = ∅` since `⊥ + d = d + ⊥ = ⊥` in `WithBot ℕ∞`). -/
theorem cellDim_prod {Y : Type*} [TopologicalSpace Y] {C : Set X} {D : Set Y}
    [CWComplex C] [CWComplex D] [Finite C] [Finite D] :
    cellDim (C ×ˢ D) = cellDim C + cellDim D := by
  rcases C.eq_empty_or_nonempty with hC | hC
  · rw [cellDim_eq_bot_iff.mpr (by simp [hC]), cellDim_eq_bot_iff.mpr hC, WithBot.bot_add]
  rcases D.eq_empty_or_nonempty with hD | hD
  · rw [cellDim_eq_bot_iff.mpr (by simp [hD]), cellDim_eq_bot_iff.mpr hD, WithBot.add_bot]
  obtain ⟨p, ⟨ip⟩, hp⟩ := exists_max_cell_of_finiteDimensional hC
  obtain ⟨q, ⟨jq⟩, hq⟩ := exists_max_cell_of_finiteDimensional hD
  rw [hp, hq, ← WithBot.coe_add, ← Nat.cast_add]
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun n ⟨c⟩ ↦ ?_)
    (RelCWComplex.le_cellDim_of_nonempty_cell
      ⟨(TauCeti.cellProdEquiv (p + q)).symm ⟨⟨(p, q), Finset.mem_antidiagonal.mpr rfl⟩, ip, jq⟩⟩)
  obtain ⟨⟨⟨r, s⟩, hrs⟩, ir, js⟩ := TauCeti.cellProdEquiv n c
  have hr : r ≤ p := by
    exact_mod_cast WithBot.coe_le_coe.mp (hp ▸ RelCWComplex.le_cellDim_of_nonempty_cell ⟨ir⟩)
  have hs : s ≤ q := by
    exact_mod_cast WithBot.coe_le_coe.mp (hq ▸ RelCWComplex.le_cellDim_of_nonempty_cell ⟨js⟩)
  exact WithBot.coe_le_coe.mpr
    (by exact_mod_cast (Finset.mem_antidiagonal.mp hrs ▸ add_le_add hr hs : n ≤ p + q))

/-- Any nonempty discrete space has cellular dimension `0`. -/
theorem cellDim_univ_of_discreteTopology [DiscreteTopology X] [Nonempty X] :
    cellDim (univ : Set X) = 0 := by
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun n ⟨i⟩ ↦ ?_) ?_
  · cases n with
    | zero => rfl
    | succ _ => exact PEmpty.elim i
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact RelCWComplex.le_cellDim_of_nonempty_cell (n := 0) ⟨⟨x, mem_univ x⟩⟩

/-- The standard CW structure `TauCeti.sphereCWComplex` on the Euclidean `n`-sphere `S^n` has
cellular dimension `n`. -/
theorem cellDim_sphere {ι : Type*} [Fintype ι] {n : ℕ} (h : Fintype.card ι = n + 1) :
    let _ := TauCeti.sphereCWComplex h
    cellDim (sphere (0 : EuclideanSpace ℝ ι) 1) = (n : ℕ∞) := by
  let _ := TauCeti.sphereCWComplex h
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun m ⟨i⟩ ↦ ?_) ?_
  · by_contra! hgt
    have hlt : n < m := by exact_mod_cast WithBot.coe_lt_coe.mp hgt
    exact (TauCeti.isEmpty_cell_sphereCWComplex h hlt).false i
  · have hcard : 0 < Nat.card (cell (sphere (0 : EuclideanSpace ℝ ι) 1) n) := by
      rw [TauCeti.nat_card_cell_sphereCWComplex h n]
      simp
    exact RelCWComplex.le_cellDim_of_nonempty_cell (Nat.card_pos_iff.mp hcard).1

/-- The standard CW structure `TauCeti.RealProjectiveSpace.cwComplex` on real projective `n`-space
has cellular dimension `n`. -/
theorem cellDim_realProjectiveSpace (n : ℕ) :
    let _ := TauCeti.RealProjectiveSpace.cwComplex n
    cellDim (univ : Set (TauCeti.RealProjectiveSpace n)) = (n : ℕ∞) := by
  let _ := TauCeti.RealProjectiveSpace.cwComplex n
  exact le_antisymm
    (RelCWComplex.cellDim_le_iff.mpr fun _ ⟨c⟩ ↦
      WithBot.coe_le_coe.mpr
        (by exact_mod_cast TauCeti.RealProjectiveSpace.le_of_cell_cwComplex c))
    (RelCWComplex.le_cellDim_of_nonempty_cell
      (TauCeti.RealProjectiveSpace.nonempty_cell_cwComplex le_rfl))

/-- The standard CW structure `TauCeti.ComplexProjectiveSpace.cwComplex` on complex projective
`n`-space has cellular dimension `2 * n`. -/
theorem cellDim_complexProjectiveSpace (n : ℕ) :
    let _ := TauCeti.ComplexProjectiveSpace.cwComplex n
    cellDim (univ : Set (TauCeti.ComplexProjectiveSpace n)) = ((2 * n : ℕ) : ℕ∞) := by
  let _ := TauCeti.ComplexProjectiveSpace.cwComplex n
  have := TauCeti.ComplexProjectiveSpace.finite_cwComplex (n := n)
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun m ⟨c⟩ ↦ ?_) ?_
  · have hm : 0 < Nat.card (cell (univ : Set (TauCeti.ComplexProjectiveSpace n)) m) :=
      Nat.card_pos_iff.mpr ⟨⟨c⟩, FiniteType.finite_cell m⟩
    rw [TauCeti.ComplexProjectiveSpace.nat_card_cell_cwComplex m] at hm
    split_ifs at hm with h
    · exact WithBot.coe_le_coe.mpr (by exact_mod_cast h.2)
    · exact absurd hm (lt_irrefl 0)
  · have hcard : 0 < Nat.card (cell (univ : Set (TauCeti.ComplexProjectiveSpace n)) (2 * n)) := by
      rw [TauCeti.ComplexProjectiveSpace.nat_card_cell_cwComplex (2 * n)]
      simp
    exact RelCWComplex.le_cellDim_of_nonempty_cell (Nat.card_pos_iff.mp hcard).1

/-- A wedge of circles indexed by a nonempty type `S` has cellular dimension `1`. -/
theorem cellDim_wedgeCircles_of_nonempty {S : Type*} [Nonempty S] :
    cellDim (univ : Set (TauCeti.WedgeSum fun _ : S ↦ (1 : Circle))) = 1 := by
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun n ⟨i⟩ ↦ ?_) ?_
  · by_contra! hgt
    have h1n : 1 < n := by exact_mod_cast WithBot.coe_lt_coe.mp hgt
    exact (TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (by omega)).false i
  · obtain ⟨s⟩ := ‹Nonempty S›
    exact RelCWComplex.le_cellDim_of_nonempty_cell (n := 1)
      ⟨TauCeti.WedgeSum.circleCellOneEquiv.symm s⟩

/-- A wedge of circles indexed by an empty type `S` has cellular dimension `0`. -/
theorem cellDim_wedgeCircles_of_isEmpty {S : Type*} [IsEmpty S] :
    cellDim (univ : Set (TauCeti.WedgeSum fun _ : S ↦ (1 : Circle))) = 0 := by
  refine le_antisymm (RelCWComplex.cellDim_le_iff.mpr fun n ⟨i⟩ ↦ ?_)
    (RelCWComplex.le_cellDim_of_nonempty_cell (n := 0) ⟨default⟩)
  match n with
  | 0 => rfl
  | 1 => exact False.elim (IsEmpty.false (TauCeti.WedgeSum.circleCellOneEquiv i))
  | m + 2 =>
    exact False.elim
      ((TauCeti.WedgeSum.isEmpty_cell_circleCWComplex (Nat.le_add_left 2 m)).false i)

end AbsCellDim

/-! ### Domain-authentic `[Nontrivial]` non-vacuity witnesses -/

section Witnesses
/-- Discrete `ℤ` is a nontrivial `0`-dimensional CW complex that is disconnected and has infinitely
many connected components. -/
theorem not_isConnected_and_infinite_components_int :
    Nontrivial ℤ ∧ ¬ IsConnected (univ : Set ℤ) ∧ cellDim (univ : Set ℤ) = 0 ∧
      Infinite (ConnectedComponents (univ : Set ℤ)) := by
  refine ⟨inferInstance, ?_, cellDim_univ_of_discreteTopology, ?_⟩
  · rw [← connectedSpace_iff_univ]
    intro hconn
    exact not_subsingleton ℤ subsingleton_of_preconnected_totallyDisconnected
  · refine Infinite.of_injective
      (fun z : ℤ ↦ ConnectedComponents.mk (⟨z, mem_univ z⟩ : (univ : Set ℤ))) fun a b hab ↦ ?_
    have heq := ConnectedComponents.coe_eq_coe.mp hab
    simp only [connectedComponent_eq_singleton, singleton_eq_singleton_iff, Subtype.mk.injEq] at heq
    exact heq

/-- The wedge of `Fin 2` circles is a nontrivial connected `1`-dimensional CW complex. -/
theorem isConnected_and_cellDim_wedgeCircles_fin_two :
    Nontrivial (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) ∧
      IsConnected (univ : Set (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) ∧
      cellDim (univ : Set (TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle))) = 1 := by
  refine ⟨⟨TauCeti.WedgeSum.base _, TauCeti.WedgeSum.incl _ 0 (-1), ?_⟩,
    isConnected_univ, cellDim_wedgeCircles_of_nonempty⟩
  intro h
  have h1 : (-1 : Circle) = 1 := TauCeti.WedgeSum.incl_eq_base_iff.mp h.symm
  have hval : (-1 : ℂ) = 1 := congrArg Subtype.val h1
  norm_num at hval

/-- The Euclidean `2`-sphere `S^2 ⊆ EuclideanSpace ℝ (Fin 3)` is a nontrivial connected
`2`-dimensional CW complex. -/
theorem isConnected_and_cellDim_sphere_two :
    let _ := TauCeti.sphereCWComplex (Fintype.card_fin 3)
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      cellDim (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  let _ := TauCeti.sphereCWComplex (Fintype.card_fin 3)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have hnt : Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    refine ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩,
      ⟨EuclideanSpace.single 1 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩, fun h ↦ ?_⟩
    have h0 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (x.val : EuclideanSpace ℝ (Fin 3)) 0) h
    simp at h0
  exact ⟨hnt, isConnected_sphere hrank 0 zero_le_one, cellDim_sphere (Fintype.card_fin 3)⟩

end Witnesses
end CWComplex
end Topology
