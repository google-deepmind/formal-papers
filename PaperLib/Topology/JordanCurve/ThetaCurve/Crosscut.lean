module

public import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.ConnectedComponents

/-!
# Connected-Component Open Covers and the Planar Crosscut Domain-Splitting Theorem

This module provides two general topological open-cover lemmas characterizing the connected
components and component count of a subspace covered by pairwise disjoint open connected subsets,
and proves the **Planar Crosscut Domain-Splitting Theorem** for planar theta triads.

Given a theta triad `h : IsThetaTriad α₁ γ α₂` in `ℂ` with outer Jordan curve
`C = Set.range α₁ ∪ Set.range α₂` and inner Jordan curves `C₁ = Set.range α₁ ∪ Set.range γ`,
`C₂ = Set.range α₂ ∪ Set.range γ`, when the open arc `γ '' (0, 1)` forms an interior crosscut inside
the Jordan inside `filledHull C \ C`, Borsuk's continuous logarithm criterion yields the filled-hull
decomposition `filledHull C = filledHull C₁ ∪ filledHull C₂`. From this follow the disjointness and
frontier identifications of the two Jordan subdomains `filledHull C₁ \ C₁` and `filledHull C₂ \ C₂`,
the cut-domain and full-inside decompositions, and the identification of these two subdomains as the
exact two connected components of `(filledHull C \ C) \ Set.range γ`.

## Main declarations

- `TauCeti.connectedComponentIn_eq_of_isOpen_cover`,
  `TauCeti.natCard_connectedComponents_subtype_eq_of_isOpen_cover`: connected-component
  identification (for arbitrary index types) and cardinality count (for finite index types) for a
  subspace covered by pairwise disjoint open connected sets.
- `TauCeti.IsThetaTriad.filledHull_eq_union_of_crosscut`,
  `TauCeti.IsThetaTriad.disjoint_inside_of_crosscut`,
  `TauCeti.IsThetaTriad.inside_sdiff_range_eq_union_of_crosscut`,
  `TauCeti.IsThetaTriad.inside_eq_union_of_crosscut`,
  `TauCeti.IsThetaTriad.frontier_inside_left_of_crosscut`,
  `TauCeti.IsThetaTriad.frontier_inside_right_of_crosscut`,
  `TauCeti.IsThetaTriad.connectedComponentIn_inside_sdiff_eq_left_of_crosscut`,
  `TauCeti.IsThetaTriad.connectedComponentIn_inside_sdiff_eq_right_of_crosscut`,
  `TauCeti.IsThetaTriad.natCard_connectedComponents_inside_sdiff_eq_two_of_crosscut`: the Planar
  Crosscut Domain-Splitting Theorem.

## References

* Shinwoo An, Eunjin Oh, Jie Xue, *Sparse Outerstring Graphs Have Logarithmic Treewidth*,
  arXiv:2406.17424 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Function Set Topology
open scoped unitInterval

/-! ### Connected components of pairwise disjoint open covers -/

section OpenCoverComponents

/-- If a subset `S` of a topological space `X` is covered by pairwise disjoint open connected
subsets `U i`, then the connected component in `S` of any point `x ∈ U i` is `U i`. -/
theorem connectedComponentIn_eq_of_isOpen_cover {X ι : Type*} [TopologicalSpace X]
    {S : Set X} {U : ι → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hunion : (⋃ i, U i) = S) (hconn : ∀ i, IsConnected (U i))
    {i : ι} {x : X} (hx : x ∈ U i) :
    connectedComponentIn S x = U i := by
  have hsub : U i ⊆ S := hunion ▸ subset_iUnion U i
  refine Subset.antisymm ?_ ((hconn i).isPreconnected.subset_connectedComponentIn hx hsub)
  have hWopen : IsOpen (⋃ (j : ι) (_ : j ≠ i), U j) :=
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hopen j
  have hUW : Disjoint (U i) (⋃ (j : ι) (_ : j ≠ i), U j) :=
    disjoint_left.mpr fun _ hzi hzW ↦ by
      obtain ⟨j, hji, hzj⟩ := mem_iUnion₂.mp hzW
      exact disjoint_left.mp (hdisj hji) hzj hzi
  have hcov : connectedComponentIn S x ⊆ U i ∪ ⋃ (j : ι) (_ : j ≠ i), U j := fun z hz ↦ by
    obtain ⟨j, hzj⟩ := mem_iUnion.mp (hunion.symm ▸ connectedComponentIn_subset S x hz)
    rcases eq_or_ne j i with rfl | hji
    · exact Or.inl hzj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hzj⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen i) hWopen hUW hcov
    ⟨x, mem_connectedComponentIn (hsub hx), hx⟩

/-- If a subset `S` of a topological space `X` is covered by finitely many pairwise disjoint open
connected subsets `U i`, then the number of connected components of the subspace `↥S` equals
`Nat.card ι`. -/
theorem natCard_connectedComponents_subtype_eq_of_isOpen_cover {X ι : Type*} [TopologicalSpace X]
    [Finite ι] {S : Set X} {U : ι → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hunion : (⋃ i, U i) = S) (hconn : ∀ i, IsConnected (U i)) :
    Nat.card (ConnectedComponents ↥S) = Nat.card ι := by
  let V : ι → Set ↥S := fun i ↦ ((↑) : ↥S → X) ⁻¹' U i
  have hVopen : ∀ i, IsOpen (V i) := fun i ↦ (hopen i).preimage continuous_subtypeVal
  have hVdisj : Pairwise (Function.onFun Disjoint V) :=
    fun i j hij ↦ (hdisj hij).preimage ((↑) : ↥S → X)
  have hVunion : (⋃ i, V i) = univ := by
    ext ⟨z, hz⟩
    simp only [mem_iUnion, V, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp (hunion.symm ▸ hz)
  have hVclosed : ∀ i, IsClosed (V i) := by
    intro i
    rw [← isOpen_compl_iff]
    have hcompl : (V i)ᶜ = ⋃ (j : ι) (_ : j ≠ i), V j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion]
      refine ⟨fun hni ↦ ?_, fun ⟨j, hji, hj⟩ hi ↦ disjoint_left.mp (hVdisj hji) hj hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hVunion ▸ mem_univ z)
      exact ⟨j, fun hji ↦ hni (hji ▸ hj), hj⟩
    rw [hcompl]
    exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hVopen j
  have hVconn : ∀ i, IsConnected (V i) := by
    intro i
    obtain ⟨z, hz⟩ := (hconn i).nonempty
    have himg : ((↑) : ↥S → X) '' V i = U i := image_preimage_eq_of_subset
      (by simpa [Subtype.range_coe_subtype] using (hunion ▸ subset_iUnion U i : U i ⊆ S))
    refine ⟨⟨⟨z, hunion ▸ mem_iUnion.mpr ⟨i, hz⟩⟩, hz⟩, ?_⟩
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image, himg]
    exact (hconn i).isPreconnected
  exact natCard_connectedComponents_eq_of_iUnion_eq_univ hVclosed hVdisj hVunion hVconn

end OpenCoverComponents

/-! ### Planar crosscut domain-splitting theorem -/

section PlanarCrosscutSplitting

private lemma mid_unitInterval_mem_Ioo : (⟨1 / 2, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 :=
  ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩

/-- **Planar Crosscut Domain-Splitting Theorem (filled-hull decomposition).** For a theta triad
`h : IsThetaTriad α₁ γ α₂` in `ℂ` with outer Jordan curve `C = range α₁ ∪ range α₂` and inner
Jordan curves `C₁ = range α₁ ∪ range γ`, `C₂ = range α₂ ∪ range γ`, if `γ '' (0, 1)` lies inside
`filledHull C \ C`, then `filledHull C = filledHull C₁ ∪ filledHull C₂`. -/
theorem IsThetaTriad.filledHull_eq_union_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    filledHull (range α₁ ∪ range α₂) =
      filledHull (range α₁ ∪ range γ) ∪ filledHull (range α₂ ∪ range γ) := by
  set C := range α₁ ∪ range α₂
  set C₁ := range α₁ ∪ range γ
  set C₂ := range α₂ ∪ range γ
  have hJC : IsJordanCurve C := h.isJordanCurve_union_right
  have hJC₁ : IsJordanCurve C₁ := h.isJordanCurve_union_left
  have hJC₂ : IsJordanCurve C₂ := h.symm₂₃.isJordanCurve_union_mid
  have hγ_sub : range γ ⊆ filledHull C := by
    rintro _ ⟨t, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · rw [γ.source]; exact subset_filledHull (Or.inl α₁.source_mem_range)
    · rw [γ.target]; exact subset_filledHull (Or.inl α₁.target_mem_range)
    · exact (hcross ⟨t, ht, rfl⟩).1
  have hC₁_sub : filledHull C₁ ⊆ filledHull C :=
    subset_filledHull_iff.mp (union_subset (subset_union_left.trans subset_filledHull) hγ_sub)
  have hC₂_sub : filledHull C₂ ⊆ filledHull C :=
    subset_filledHull_iff.mp (union_subset (subset_union_right.trans subset_filledHull) hγ_sub)
  refine Subset.antisymm (fun z hz ↦ ?_) (union_subset hC₁_sub hC₂_sub)
  by_contra hnot
  rw [mem_union, not_or] at hnot
  have hlog₁ :=
    (hasContinuousLogOn_sub_iff_notMem_filledHull hJC₁.isClosed hJC₁.isCompact.isBounded).mpr hnot.1
  have hlog₂ :=
    (hasContinuousLogOn_sub_iff_notMem_filledHull hJC₂.isClosed hJC₂.isCompact.isBounded).mpr hnot.2
  have hinter_conn : IsPreconnected (C₁ ∩ C₂) :=
    h.union_inter_union_eq_range.symm ▸ isPreconnected_range γ.continuous
  have hlog_union := hlog₁.union hJC₁.isClosed hJC₂.isClosed hinter_conn hlog₂
  have hC_sub_union : C ⊆ C₁ ∪ C₂ :=
    union_subset (subset_union_left.trans subset_union_left)
      (subset_union_left.trans subset_union_right)
  exact (hasContinuousLogOn_sub_iff_notMem_filledHull hJC.isClosed hJC.isCompact.isBounded).mp
    (hlog_union.mono hC_sub_union) hz

private lemma IsThetaTriad.inside_left_subset_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ) ⊆
      (filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ := by
  have hJC : IsJordanCurve (range α₁ ∪ range α₂) := h.isJordanCurve_union_right
  have hJC₁ : IsJordanCurve (range α₁ ∪ range γ) := h.isJordanCurve_union_left
  have hsubH : filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ) ⊆
      filledHull (range α₁ ∪ range α₂) := by
    rw [h.filledHull_eq_union_of_crosscut hcross]; exact sdiff_subset.trans subset_union_left
  have hdisjC := hJC.disjoint_of_isOpen_of_subset_filledHull hJC₁.isClosed.isOpen_filledHull_sdiff
    hsubH
  exact fun _ hz ↦ ⟨⟨hsubH hz, disjoint_left.mp hdisjC hz⟩, fun hzγ ↦ hz.2 (Or.inr hzγ)⟩

private lemma IsThetaTriad.inside_right_subset_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ) ⊆
      (filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ := by
  have hcross' : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₂ ∪ range α₁) \ (range α₂ ∪ range α₁) := by
    simpa only [union_comm (range α₂) (range α₁)] using hcross
  simpa only [union_comm (range α₂) (range α₁)] using
    h.symm₁₃.inside_left_subset_of_crosscut hcross'

/-- **Planar Crosscut Domain-Splitting Theorem (disjointness of subdomains).** Under an interior
crosscut `γ '' (0, 1) ⊆ filledHull C \ C`, the bounded insides of `C₁ = range α₁ ∪ range γ` and
`C₂ = range α₂ ∪ range γ` are disjoint. -/
theorem IsThetaTriad.disjoint_inside_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    Disjoint (filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ))
      (filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)) := by
  set C₁ := range α₁ ∪ range γ
  set C₂ := range α₂ ∪ range γ
  have hJC₁ : IsJordanCurve C₁ := h.isJordanCurve_union_left
  have hJC₂ : IsJordanCurve C₂ := h.symm₂₃.isJordanCurve_union_mid
  refine disjoint_iff_inter_eq_empty.mpr ?_
  by_contra hne
  obtain ⟨z, hz₁, hz₂⟩ := ne_empty_iff_nonempty.mp hne
  have h₁_miss : filledHull C₁ \ C₁ ⊆ C₂ᶜ := fun w hw hmem ↦
    let hw' := h.inside_left_subset_of_crosscut hcross hw
    hmem.elim (fun hα₂ ↦ hw'.1.2 (Or.inr hα₂)) hw'.2
  have h₂_miss : filledHull C₂ \ C₂ ⊆ C₁ᶜ := fun w hw hmem ↦
    let hw' := h.inside_right_subset_of_crosscut hcross hw
    hmem.elim (fun hα₁ ↦ hw'.1.2 (Or.inl hα₁)) hw'.2
  have hsub₁₂ : filledHull C₁ \ C₁ ⊆ filledHull C₂ \ C₂ :=
    hJC₂.filledHull_sdiff_eq_connectedComponentIn hz₂ ▸
      hJC₁.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz₁ h₁_miss
  have hsub₂₁ : filledHull C₂ \ C₂ ⊆ filledHull C₁ \ C₁ :=
    hJC₁.filledHull_sdiff_eq_connectedComponentIn hz₁ ▸
      hJC₂.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz₂ h₂_miss
  have hCeq : C₁ = C₂ := by
    rw [← hJC₁.frontier_filledHull_sdiff, Subset.antisymm hsub₁₂ hsub₂₁,
      hJC₂.frontier_filledHull_sdiff]
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm₁ : α₁ m ∈ range γ ∪ range α₂ := by
    rw [union_comm]; change α₁ m ∈ C₂; rw [← hCeq]; exact Or.inl (mem_range_self m)
  exact disjoint_left.mp h.disjoint_image_Ioo_left_union ⟨m, mid_unitInterval_mem_Ioo, rfl⟩ hm₁

/-- **Planar Crosscut Domain-Splitting Theorem (cut-domain identity).** Removing `Set.range γ` from
`filledHull C \ C` yields `(filledHull C₁ \ C₁) ∪ (filledHull C₂ \ C₂)`. -/
theorem IsThetaTriad.inside_sdiff_range_eq_union_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    (filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ =
      (filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)) ∪
        (filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)) := by
  refine Subset.antisymm ?_
    (union_subset (h.inside_left_subset_of_crosscut hcross)
      (h.inside_right_subset_of_crosscut hcross))
  rintro z ⟨⟨hzH, hzC⟩, hzγ⟩
  rcases h.filledHull_eq_union_of_crosscut hcross ▸ hzH with hz₁ | hz₂
  · exact Or.inl ⟨hz₁, fun hmem ↦ hmem.elim (fun hα₁ ↦ hzC (Or.inl hα₁)) hzγ⟩
  · exact Or.inr ⟨hz₂, fun hmem ↦ hmem.elim (fun hα₂ ↦ hzC (Or.inr hα₂)) hzγ⟩

/-- **Planar Crosscut Domain-Splitting Theorem (full Jordan-inside decomposition).** Under an
interior crosscut `γ '' (0, 1) ⊆ filledHull C \ C`, the Jordan inside `filledHull C \ C` decomposes
into `(filledHull C₁ \ C₁) ∪ (filledHull C₂ \ C₂) ∪ (γ '' (0, 1))`. -/
theorem IsThetaTriad.inside_eq_union_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) =
      (filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)) ∪
        (filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)) ∪
        (γ '' Ioo (0 : I) 1) := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (union_subset (union_subset ((h.inside_left_subset_of_crosscut hcross).trans sdiff_subset)
      ((h.inside_right_subset_of_crosscut hcross).trans sdiff_subset)) hcross)
  by_cases hzγ : z ∈ range γ
  · obtain ⟨t, rfl⟩ := hzγ
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
    · rw [γ.source] at hz; exact (hz.2 (Or.inl α₁.source_mem_range)).elim
    · rw [γ.target] at hz; exact (hz.2 (Or.inl α₁.target_mem_range)).elim
    · exact Or.inr ⟨t, ht, rfl⟩
  · exact Or.inl (h.inside_sdiff_range_eq_union_of_crosscut hcross ▸ ⟨hz, hzγ⟩)

/-- The frontier of `filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)` equals
`range α₁ ∪ range γ`. -/
theorem IsThetaTriad.frontier_inside_left_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂) :
    frontier (filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)) = range α₁ ∪ range γ :=
  h.isJordanCurve_union_left.frontier_filledHull_sdiff

/-- The frontier of `filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)` equals
`range α₂ ∪ range γ`. -/
theorem IsThetaTriad.frontier_inside_right_of_crosscut {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂) :
    frontier (filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)) = range α₂ ∪ range γ :=
  h.symm₂₃.isJordanCurve_union_mid.frontier_filledHull_sdiff

private lemma crosscut_components_aux {p q : ℂ} {α₁ γ α₂ : Path p q}
    (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    let Ω := filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)
    let Ω₁ := filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)
    let Ω₂ := filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)
    Nat.card (ConnectedComponents ↥(Ω \ range γ)) = 2 ∧
      (∀ z ∈ Ω₁, connectedComponentIn (Ω \ range γ) z = Ω₁) ∧
      (∀ z ∈ Ω₂, connectedComponentIn (Ω \ range γ) z = Ω₂) := by
  intro Ω Ω₁ Ω₂
  have hJC₁ : IsJordanCurve (range α₁ ∪ range γ) := h.isJordanCurve_union_left
  have hJC₂ : IsJordanCurve (range α₂ ∪ range γ) := h.symm₂₃.isJordanCurve_union_mid
  let U : Bool → Set ℂ := fun b ↦ bif b then Ω₁ else Ω₂
  have hopen : ∀ b, IsOpen (U b) := Bool.rec hJC₂.isClosed.isOpen_filledHull_sdiff
    hJC₁.isClosed.isOpen_filledHull_sdiff
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · exact (h.disjoint_inside_of_crosscut hcross).symm
    · exact h.disjoint_inside_of_crosscut hcross
    · exact (hne rfl).elim
  have hunion : (⋃ b, U b) = Ω \ range γ := by
    have hUb : (⋃ b, U b) = Ω₁ ∪ Ω₂ := by
      ext z
      simp only [mem_iUnion, Bool.exists_bool, U, Bool.cond_false, Bool.cond_true, mem_union,
        or_comm]
    rw [hUb, ← h.inside_sdiff_range_eq_union_of_crosscut hcross]
  have hconn : ∀ b, IsConnected (U b) := Bool.rec hJC₂.isConnected_filledHull_sdiff
    hJC₁.isConnected_filledHull_sdiff
  have hcard := natCard_connectedComponents_subtype_eq_of_isOpen_cover hopen hdisj hunion hconn
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard
  exact ⟨hcard,
    fun z hz ↦ connectedComponentIn_eq_of_isOpen_cover hopen hdisj hunion hconn (i := true) hz,
    fun z hz ↦ connectedComponentIn_eq_of_isOpen_cover hopen hdisj hunion hconn (i := false) hz⟩

/-- **Planar Crosscut Domain-Splitting Theorem (left component).** Every point `z` of
`Ω₁ = filledHull C₁ \ C₁` has `Ω₁` as its connected component in `(filledHull C \ C) \ range γ`. -/
theorem IsThetaTriad.connectedComponentIn_inside_sdiff_eq_left_of_crosscut {p q : ℂ}
    {α₁ γ α₂ : Path p q} (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂))
    {z : ℂ} (hz : z ∈ filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ)) :
    connectedComponentIn ((filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ) z =
      filledHull (range α₁ ∪ range γ) \ (range α₁ ∪ range γ) :=
  (crosscut_components_aux h hcross).2.1 z hz

/-- **Planar Crosscut Domain-Splitting Theorem (right component).** Every point `z` of
`Ω₂ = filledHull C₂ \ C₂` has `Ω₂` as its connected component in `(filledHull C \ C) \ range γ`. -/
theorem IsThetaTriad.connectedComponentIn_inside_sdiff_eq_right_of_crosscut {p q : ℂ}
    {α₁ γ α₂ : Path p q} (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂))
    {z : ℂ} (hz : z ∈ filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ)) :
    connectedComponentIn ((filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ) z =
      filledHull (range α₂ ∪ range γ) \ (range α₂ ∪ range γ) :=
  (crosscut_components_aux h hcross).2.2 z hz

/-- **Planar Crosscut Domain-Splitting Theorem (component count).** Cutting `filledHull C \ C`
along an interior crosscut `γ` produces a space with exactly two connected components. -/
theorem IsThetaTriad.natCard_connectedComponents_inside_sdiff_eq_two_of_crosscut {p q : ℂ}
    {α₁ γ α₂ : Path p q} (h : IsThetaTriad α₁ γ α₂)
    (hcross : γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) :
    Nat.card
        (ConnectedComponents
          ↥((filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂)) \ range γ)) = 2 :=
  (crosscut_components_aux h hcross).1

end PlanarCrosscutSplitting

end TauCeti
