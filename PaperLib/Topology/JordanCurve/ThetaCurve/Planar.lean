module

public import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
public import TauCeti.Topology.FilledHull

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# The Planar Theta-Curve Theorem, Kuratowski Three-Pole Obstruction, and Concrete Witnesses

This module proves the **Planar Theta-Curve Theorem** for topological theta triads and theta curves
in `ℂ`, derives the three-pole closure obstruction underlying Kuratowski's `K₃,₃` non-planarity
theorem, and exhibits concrete `[Nontrivial]` positive and negative planar witnesses.

Building on the point-set structure in `PaperLib.Topology.JordanCurve.ThetaCurve.Basic` and the
crosscut domain-splitting theorem in `PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut`, we
establish:
- the equivalence between enclosing the full theta trace `thetaSet γ₁ γ₂ γ₃` inside the filled hull
  of two arcs and having the third open arc form an interior crosscut;
- mutual exclusivity and existence (**crosscut trichotomy**) of the unique interior crosscut among
  the three arcs of any planar theta triad;
- filled-hull and complement decompositions in the interior-crosscut configuration;
- the **Planar Theta-Curve Theorem**: every planar theta curve `Θ ⊆ ℂ` divides its complement `Θᶜ`
  into exactly three connected components, each having one of the three constituent Jordan curves
  as its frontier;
- the **Kuratowski three-pole obstruction**: the closure of no complementary component of a planar
  theta curve meets all three open arc interiors;
- concrete witnesses: the standard unit-circle theta triad `standardThetaUpper`, `standardThetaMid`,
  `standardThetaLower` in `ℂ`, and the negative witness showing `Metric.sphere (0 : ℂ) 1` is not a
  theta curve.

## Main declarations

- `TauCeti.IsThetaTriad.thetaSet_subset_filledHull_left_right_iff`,
  `TauCeti.IsThetaTriad.thetaSet_subset_filledHull_left_mid_iff`,
  `TauCeti.IsThetaTriad.thetaSet_subset_filledHull_mid_right_iff`,
  `TauCeti.IsThetaTriad.not_crosscut_left_right_and_left_mid`,
  `TauCeti.IsThetaTriad.not_crosscut_left_right_and_mid_right`,
  `TauCeti.IsThetaTriad.not_crosscut_left_mid_and_mid_right`,
  `TauCeti.IsThetaTriad.crosscut_trichotomy`: filled-hull enclosure characterizations, mutual
  exclusivity, and crosscut trichotomy for planar theta triads.
- `TauCeti.IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_left_right`,
  `TauCeti.IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_left_mid`,
  `TauCeti.IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_mid_right`,
  `TauCeti.IsThetaTriad.compl_thetaSet_eq_union_of_crosscut_left_right`: filled-hull and complement
  identities in the interior-crosscut configuration.
- `TauCeti.IsThetaTriad.natCard_connectedComponents_compl_thetaSet`,
  `TauCeti.IsThetaCurve.natCard_connectedComponents_compl_eq_three`,
  `TauCeti.IsThetaTriad.frontier_connectedComponentIn_compl_thetaSet_eq`,
  `TauCeti.IsThetaTriad.exists_notMem_closure_connectedComponentIn_compl_of_mem_open_arcs`,
  `TauCeti.IsThetaTriad.not_all_open_arcs_inter_closure_connectedComponentIn_compl`: the Planar
  Theta-Curve Theorem, frontier classification, and Kuratowski three-pole obstruction.
- `TauCeti.standardThetaUpper`, `TauCeti.standardThetaUpper_def`,
  `TauCeti.standardThetaUpper_apply`, `TauCeti.standardThetaMid`, `TauCeti.standardThetaMid_def`,
  `TauCeti.standardThetaMid_apply`, `TauCeti.standardThetaLower`, `TauCeti.standardThetaLower_def`,
  `TauCeti.standardThetaLower_apply`, `TauCeti.isThetaTriad_standardTheta`,
  `TauCeti.isThetaCurve_standardThetaSet`, `TauCeti.not_isThetaCurve_unitSphere`: concrete positive
  and negative planar witnesses.
-/

public section

namespace TauCeti

open Function Metric Set Topology
open scoped unitInterval

/-! ### The planar theta-curve theorem and Kuratowski three-pole obstruction -/

section PlanarThetaCurveTheorem

private lemma mid_unitInterval_mem_Ioo : (⟨1 / 2, by norm_num⟩ : I) ∈ Ioo (0 : I) 1 :=
  ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩

private lemma open_arc_dichotomy {p q : ℂ} {α₁ γ α₂ : Path p q} (h : IsThetaTriad α₁ γ α₂) :
    γ '' Ioo (0 : I) 1 ⊆ filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) ∨
      γ '' Ioo (0 : I) 1 ⊆ (filledHull (range α₁ ∪ range α₂))ᶜ := by
  rw [← jordanInside_def, ← jordanOutside_def]
  exact h.isJordanCurve_union_right.subset_jordanInside_or_jordanOutside
    (isPreconnected_Ioo.image γ γ.continuous.continuousOn) h.disjoint_image_Ioo_mid_union

/-- For a planar theta triad `(γ₁, γ₂, γ₃)`, `C₁₃ = range γ₁ ∪ range γ₃` encloses
`thetaSet γ₁ γ₂ γ₃` iff `γ₂ '' (0, 1) ⊆ filledHull C₁₃ \ C₁₃`. -/
theorem IsThetaTriad.thetaSet_subset_filledHull_left_right_iff {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    thetaSet γ₁ γ₂ γ₃ ⊆ filledHull (range γ₁ ∪ range γ₃) ↔
      γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃) := by
  refine ⟨fun hsub z hz ↦
    ⟨hsub (mem_thetaSet_iff.mpr (Or.inr (Or.inl (image_subset_range _ _ hz)))),
      disjoint_left.mp h.disjoint_image_Ioo_mid_union hz⟩, fun hcross ↦ ?_⟩
  rw [thetaSet_def, union_assoc, union_comm (range γ₂) (range γ₃), ← union_assoc]
  refine union_subset subset_filledHull ?_
  rintro _ ⟨t, rfl⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.property with rfl | rfl | ht
  · rw [γ₂.source]; exact subset_filledHull (Or.inl γ₁.source_mem_range)
  · rw [γ₂.target]; exact subset_filledHull (Or.inl γ₁.target_mem_range)
  · exact (hcross ⟨t, ht, rfl⟩).1

/-- For a planar theta triad `(γ₁, γ₂, γ₃)`, `C₁₂ = range γ₁ ∪ range γ₂` encloses
`thetaSet γ₁ γ₂ γ₃` iff `γ₃ '' (0, 1) ⊆ filledHull C₁₂ \ C₁₂`. -/
theorem IsThetaTriad.thetaSet_subset_filledHull_left_mid_iff {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    thetaSet γ₁ γ₂ γ₃ ⊆ filledHull (range γ₁ ∪ range γ₂) ↔
      γ₃ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂) := by
  rw [← thetaSet_comm₂₃ γ₁ γ₂ γ₃]; exact h.symm₂₃.thetaSet_subset_filledHull_left_right_iff

/-- For a planar theta triad `(γ₁, γ₂, γ₃)`, `C₂₃ = range γ₂ ∪ range γ₃` encloses
`thetaSet γ₁ γ₂ γ₃` iff `γ₁ '' (0, 1) ⊆ filledHull C₂₃ \ C₂₃`. -/
theorem IsThetaTriad.thetaSet_subset_filledHull_mid_right_iff {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    thetaSet γ₁ γ₂ γ₃ ⊆ filledHull (range γ₂ ∪ range γ₃) ↔
      γ₁ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₂ ∪ range γ₃) \ (range γ₂ ∪ range γ₃) := by
  rw [← thetaSet_comm₁₂ γ₁ γ₂ γ₃]; exact h.symm₁₂.thetaSet_subset_filledHull_left_right_iff

/-- Mutual exclusivity of `γ₂` inside `C₁₃` and `γ₃` inside `C₁₂`. -/
theorem IsThetaTriad.not_crosscut_left_right_and_left_mid {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    ¬ ((γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) ∧
        (γ₃ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂))) := by
  rintro ⟨hc₂, hc₃⟩
  have hJC₁₂ : IsJordanCurve (range γ₁ ∪ range γ₂) := h.isJordanCurve_union_left
  have hJC₁₃ : IsJordanCurve (range γ₁ ∪ range γ₃) := h.isJordanCurve_union_right
  have hsub₁₃ : filledHull (range γ₁ ∪ range γ₃) ⊆ filledHull (range γ₁ ∪ range γ₂) :=
    subset_filledHull_iff.mp
      ((union_subset (range_left_subset_thetaSet γ₁ γ₂ γ₃)
        (range_right_subset_thetaSet γ₁ γ₂ γ₃)).trans
        (h.thetaSet_subset_filledHull_left_mid_iff.mpr hc₃))
  have hsub₁₂ : filledHull (range γ₁ ∪ range γ₂) ⊆ filledHull (range γ₁ ∪ range γ₃) :=
    subset_filledHull_iff.mp
      ((union_subset (range_left_subset_thetaSet γ₁ γ₂ γ₃)
        (range_mid_subset_thetaSet γ₁ γ₂ γ₃)).trans
        (h.thetaSet_subset_filledHull_left_right_iff.mpr hc₂))
  have hCeq : range γ₁ ∪ range γ₂ = range γ₁ ∪ range γ₃ := by
    rw [← hJC₁₂.frontier_filledHull, Subset.antisymm hsub₁₂ hsub₁₃, hJC₁₃.frontier_filledHull]
  let m : I := ⟨1 / 2, by norm_num⟩
  exact disjoint_left.mp h.disjoint_image_Ioo_mid_union ⟨m, mid_unitInterval_mem_Ioo, rfl⟩
    (hCeq ▸ Or.inr (mem_range_self m))

/-- Mutual exclusivity of `γ₂` inside `C₁₃` and `γ₁` inside `C₂₃`. -/
theorem IsThetaTriad.not_crosscut_left_right_and_mid_right {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    ¬ ((γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) ∧
        (γ₁ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₂ ∪ range γ₃) \ (range γ₂ ∪ range γ₃))) :=
  fun ⟨hc₂, hc₁⟩ ↦ h.symm₁₃.not_crosscut_left_right_and_left_mid
    ⟨by simpa only [union_comm (range γ₃) (range γ₁)] using hc₂,
      by simpa only [union_comm (range γ₃) (range γ₂)] using hc₁⟩

/-- Mutual exclusivity of `γ₃` inside `C₁₂` and `γ₁` inside `C₂₃`. -/
theorem IsThetaTriad.not_crosscut_left_mid_and_mid_right {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    ¬ ((γ₃ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂)) ∧
        (γ₁ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₂ ∪ range γ₃) \ (range γ₂ ∪ range γ₃))) :=
  fun ⟨hc₃, hc₁⟩ ↦ h.symm₂₃.not_crosscut_left_right_and_mid_right
    ⟨hc₃, by simpa only [union_comm (range γ₃) (range γ₂)] using hc₁⟩

/-- **Planar Theta-Curve Theorem (crosscut trichotomy).** In any planar theta triad
`(γ₁, γ₂, γ₃)`, at least one (and by mutual exclusivity, exactly one) of the three open arcs lies
in the bounded inside of the Jordan curve formed by the other two arcs. -/
theorem IsThetaTriad.crosscut_trichotomy {p q : ℂ} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃) :
    (γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) ∨
      (γ₃ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂)) ∨
      (γ₁ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₂ ∪ range γ₃) \ (range γ₂ ∪ range γ₃)) := by
  rcases open_arc_dichotomy h with h₂_in | h₂_out
  · exact Or.inl h₂_in
  rcases open_arc_dichotomy h.symm₂₃ with h₃_in | h₃_out
  · exact Or.inr (Or.inl h₃_in)
  rcases open_arc_dichotomy h.symm₁₂ with h₁_in | h₁_out
  · exact Or.inr (Or.inr h₁_in)
  exfalso
  set C₁₂ := range γ₁ ∪ range γ₂
  set C₂₃ := range γ₂ ∪ range γ₃
  set C₁₃ := range γ₁ ∪ range γ₃
  have hJC₁₂ : IsJordanCurve C₁₂ := h.isJordanCurve_union_left
  have hJC₂₃ : IsJordanCurve C₂₃ := h.isJordanCurve_union_mid
  have hJC₁₃ : IsJordanCurve C₁₃ := h.isJordanCurve_union_right
  obtain ⟨z, hz⟩ := hJC₁₂.nonempty_filledHull_sdiff
  have hΩ₁₂_miss_Θ : Disjoint (filledHull C₁₂ \ C₁₂) (thetaSet γ₁ γ₂ γ₃) := by
    refine disjoint_left.mpr fun w hw hwΘ ↦ ?_
    rcases mem_thetaSet_iff.mp hwΘ with hw₁ | hw₂ | ⟨t, rfl⟩
    · exact hw.2 (Or.inl hw₁)
    · exact hw.2 (Or.inr hw₂)
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b :=
        1) t.property with rfl | rfl | ht
      · rw [γ₃.source] at hw; exact hw.2 (Or.inl γ₁.source_mem_range)
      · rw [γ₃.target] at hw; exact hw.2 (Or.inl γ₁.target_mem_range)
      · exact h₃_out ⟨t, ht, rfl⟩ hw.1
  have hz_mem_or : z ∈ filledHull C₁₃ ∨ z ∈ filledHull C₂₃ := by
    by_contra hnot
    rw [not_or] at hnot
    have hlog₁₃ := (hasContinuousLogOn_sub_iff_notMem_filledHull hJC₁₃.isClosed
      hJC₁₃.isCompact.isBounded).mpr hnot.1
    have hlog₂₃ := (hasContinuousLogOn_sub_iff_notMem_filledHull hJC₂₃.isClosed
      hJC₂₃.isCompact.isBounded).mpr hnot.2
    have hlog_union := hlog₁₃.union hJC₁₃.isClosed hJC₂₃.isClosed
      (h.symm₂₃.union_inter_union_eq_range ▸ isPreconnected_range γ₃.continuous) hlog₂₃
    have hC₁₂_sub : C₁₂ ⊆ C₁₃ ∪ C₂₃ :=
      union_subset (subset_union_left.trans subset_union_left)
        (subset_union_left.trans subset_union_right)
    exact (hasContinuousLogOn_sub_iff_notMem_filledHull hJC₁₂.isClosed
      hJC₁₂.isCompact.isBounded).mp (hlog_union.mono hC₁₂_sub) hz.1
  have htrap {K : Set ℂ} (hJK : IsJordanCurve K) (hKΘ : K ⊆ thetaSet γ₁ γ₂ γ₃)
      (hzK : z ∈ filledHull K) : C₁₂ ⊆ filledHull K := by
    have hzK' : z ∈ filledHull K \ K :=
      ⟨hzK, fun hmem ↦ disjoint_left.mp hΩ₁₂_miss_Θ hz (hKΘ hmem)⟩
    have hΩ_sub : filledHull C₁₂ \ C₁₂ ⊆ filledHull K \ K :=
      hJK.filledHull_sdiff_eq_connectedComponentIn hzK' ▸
        hJC₁₂.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hz
          (fun w hw hmem ↦ disjoint_left.mp hΩ₁₂_miss_Θ hw (hKΘ hmem))
    exact subset_filledHull.trans (hJC₁₂.closure_filledHull_sdiff.symm ▸
      (closure_mono hΩ_sub).trans hJK.closure_filledHull_sdiff.le)
  let m : I := ⟨1 / 2, by norm_num⟩
  have hm := mid_unitInterval_mem_Ioo
  rcases hz_mem_or with hz₁₃ | hz₂₃
  · exact h₂_out ⟨m, hm, rfl⟩ (htrap hJC₁₃
      (union_subset (range_left_subset_thetaSet γ₁ γ₂ γ₃)
        (range_right_subset_thetaSet γ₁ γ₂ γ₃)) hz₁₃
      (Or.inr (mem_range_self m)))
  · exact h₁_out ⟨m, hm, rfl⟩ (htrap hJC₂₃
      (union_subset (range_mid_subset_thetaSet γ₁ γ₂ γ₃)
        (range_right_subset_thetaSet γ₁ γ₂ γ₃)) hz₂₃
      (Or.inl (mem_range_self m)))

/-- Filled-hull identity when `γ₂` is an interior crosscut of `C₁₃ = range γ₁ ∪ range γ₃`. -/
theorem IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_left_right {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃)
    (hcross : γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) :
    filledHull (thetaSet γ₁ γ₂ γ₃) = filledHull (range γ₁ ∪ range γ₃) :=
  Subset.antisymm
    (subset_filledHull_iff.mp (h.thetaSet_subset_filledHull_left_right_iff.mpr hcross))
    (filledHull_mono (union_subset (range_left_subset_thetaSet γ₁ γ₂ γ₃)
      (range_right_subset_thetaSet γ₁ γ₂ γ₃)))

/-- Filled-hull identity when `γ₃` is an interior crosscut of `C₁₂ = range γ₁ ∪ range γ₂`. -/
theorem IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_left_mid {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃)
    (hcross : γ₃ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂)) :
    filledHull (thetaSet γ₁ γ₂ γ₃) = filledHull (range γ₁ ∪ range γ₂) := by
  rw [← thetaSet_comm₂₃ γ₁ γ₂ γ₃]
  exact h.symm₂₃.filledHull_thetaSet_eq_of_crosscut_left_right hcross

/-- Filled-hull identity when `γ₁` is an interior crosscut of `C₂₃ = range γ₂ ∪ range γ₃`. -/
theorem IsThetaTriad.filledHull_thetaSet_eq_of_crosscut_mid_right {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃)
    (hcross : γ₁ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₂ ∪ range γ₃) \ (range γ₂ ∪ range γ₃)) :
    filledHull (thetaSet γ₁ γ₂ γ₃) = filledHull (range γ₂ ∪ range γ₃) := by
  rw [← thetaSet_comm₁₂ γ₁ γ₂ γ₃]
  exact h.symm₁₂.filledHull_thetaSet_eq_of_crosscut_left_right hcross

/-- Complement decomposition when `γ₂` is an interior crosscut of `C₁₃ = range γ₁ ∪ range γ₃`. -/
theorem IsThetaTriad.compl_thetaSet_eq_union_of_crosscut_left_right {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃)
    (hcross : γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) :
    (thetaSet γ₁ γ₂ γ₃)ᶜ =
      (filledHull (range γ₁ ∪ range γ₃))ᶜ ∪
        (filledHull (range γ₁ ∪ range γ₂) \ (range γ₁ ∪ range γ₂)) ∪
        (filledHull (range γ₃ ∪ range γ₂) \ (range γ₃ ∪ range γ₂)) := by
  have hΘ_eq : thetaSet γ₁ γ₂ γ₃ = (range γ₁ ∪ range γ₃) ∪ range γ₂ := by
    rw [thetaSet_def, union_assoc, union_comm (range γ₂) (range γ₃), ← union_assoc]
  rw [union_assoc, ← h.inside_sdiff_range_eq_union_of_crosscut hcross]
  ext z
  rw [hΘ_eq, mem_compl_iff, mem_union (a := range γ₁ ∪ range γ₃), not_or,
    mem_union (a := (filledHull (range γ₁ ∪ range γ₃))ᶜ), mem_compl_iff, mem_sdiff, mem_sdiff]
  refine ⟨fun ⟨hz13, hz2⟩ ↦ ?_, ?_⟩
  · by_cases hzH : z ∈ filledHull (range γ₁ ∪ range γ₃)
    · exact Or.inr ⟨⟨hzH, hz13⟩, hz2⟩
    · exact Or.inl hzH
  · rintro (hzOut | ⟨⟨_, hz13⟩, hz2⟩)
    · exact ⟨fun h13 ↦ hzOut (subset_filledHull h13), fun h2 ↦ hzOut
        (h.thetaSet_subset_filledHull_left_right_iff.mpr hcross
          (mem_thetaSet_iff.mpr (Or.inr (Or.inl h2))))⟩
    · exact ⟨hz13, hz2⟩

private lemma theta_compl_three_components_of_crosscut {p q : ℂ} {γ₁ γ₂ γ₃ : Path p q}
    (h : IsThetaTriad γ₁ γ₂ γ₃)
    (hcross : γ₂ '' Ioo (0 : I) 1 ⊆ filledHull (range γ₁ ∪ range γ₃) \ (range γ₁ ∪ range γ₃)) :
    Nat.card (ConnectedComponents ↥(thetaSet γ₁ γ₂ γ₃)ᶜ) = 3 ∧
      ∀ z ∉ thetaSet γ₁ γ₂ γ₃,
        frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₁ ∪ range γ₂ ∨
          frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₂ ∪ range γ₃ ∨
          frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₁ ∪ range γ₃ := by
  set C₁₃ := range γ₁ ∪ range γ₃
  set C₁₂ := range γ₁ ∪ range γ₂
  set C₃₂ := range γ₃ ∪ range γ₂
  have hJC₁₃ : IsJordanCurve C₁₃ := h.isJordanCurve_union_right
  have hJC₁₂ : IsJordanCurve C₁₂ := h.isJordanCurve_union_left
  have hJC₃₂ : IsJordanCurve C₃₂ := h.symm₂₃.isJordanCurve_union_mid
  let U : Fin 3 → Set ℂ := fun i ↦
    if i.val = 0 then (filledHull C₁₃)ᶜ
    else if i.val = 1 then filledHull C₁₂ \ C₁₂
    else filledHull C₃₂ \ C₃₂
  have hU0 : U 0 = (filledHull C₁₃)ᶜ := rfl
  have hU1 : U 1 = filledHull C₁₂ \ C₁₂ := rfl
  have hU2 : U 2 = filledHull C₃₂ \ C₃₂ := rfl
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  have hopen : ∀ i, IsOpen (U i) := by
    intro i; rcases hfin3 i with rfl | rfl | rfl
    · exact hJC₁₃.isClosed.isClosed_filledHull.isOpen_compl
    · exact hJC₁₂.isClosed.isOpen_filledHull_sdiff
    · exact hJC₃₂.isClosed.isOpen_filledHull_sdiff
  have hcut := h.inside_sdiff_range_eq_union_of_crosscut hcross
  have h01 : Disjoint (U 0) (U 1) :=
    disjoint_left.mpr fun _ hz0 hz1 ↦ hz0 (hcut.ge (Or.inl hz1)).1.1
  have h02 : Disjoint (U 0) (U 2) :=
    disjoint_left.mpr fun _ hz0 hz2 ↦ hz0 (hcut.ge (Or.inr hz2)).1.1
  have h12 : Disjoint (U 1) (U 2) := h.disjoint_inside_of_crosscut hcross
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact (hij rfl).elim
    · exact h01
    · exact h02
    · exact h01.symm
    · exact (hij rfl).elim
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact (hij rfl).elim
  have hunion : (⋃ i, U i) = (thetaSet γ₁ γ₂ γ₃)ᶜ := by
    have hfin : (⋃ i, U i) = U 0 ∪ U 1 ∪ U 2 := by
      ext z
      refine ⟨fun hz ↦ ?_, fun h012 ↦ ?_⟩
      · obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
        rcases hfin3 i with rfl | rfl | rfl
        · exact Or.inl (Or.inl hzi)
        · exact Or.inl (Or.inr hzi)
        · exact Or.inr hzi
      · rcases h012 with (hz0 | hz1) | hz2
        · exact mem_iUnion.mpr ⟨0, hz0⟩
        · exact mem_iUnion.mpr ⟨1, hz1⟩
        · exact mem_iUnion.mpr ⟨2, hz2⟩
    rw [hfin, hU0, hU1, hU2, ← h.compl_thetaSet_eq_union_of_crosscut_left_right hcross]
  have hconn : ∀ i, IsConnected (U i) := by
    intro i; rcases hfin3 i with rfl | rfl | rfl
    · rw [hU0, ← jordanOutside_def]; exact hJC₁₃.isConnected_jordanOutside
    · exact hJC₁₂.isConnected_filledHull_sdiff
    · exact hJC₃₂.isConnected_filledHull_sdiff
  have hcard := natCard_connectedComponents_subtype_eq_of_isOpen_cover hopen hdisj hunion hconn
  rw [Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin] at hcard
  refine ⟨hcard, fun z hz ↦ ?_⟩
  obtain ⟨i, hzi⟩ := mem_iUnion.mp (hunion.symm ▸ mem_compl hz)
  rw [connectedComponentIn_eq_of_isOpen_cover hopen hdisj hunion hconn hzi]
  rcases hfin3 i with rfl | rfl | rfl
  · rw [hU0, ← jordanOutside_def]; exact Or.inr (Or.inr hJC₁₃.frontier_jordanOutside)
  · rw [hU1]; exact Or.inl hJC₁₂.frontier_filledHull_sdiff
  · rw [hU2]; exact Or.inr (Or.inl (hJC₃₂.frontier_filledHull_sdiff.trans (union_comm _ _)))

/-- **The Planar Theta-Curve Theorem (three complementary components).** For any theta triad
`h : IsThetaTriad γ₁ γ₂ γ₃` in `ℂ`, `(thetaSet γ₁ γ₂ γ₃)ᶜ` has three connected components. -/
theorem IsThetaTriad.natCard_connectedComponents_compl_thetaSet {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) :
    Nat.card (ConnectedComponents ↥(thetaSet γ₁ γ₂ γ₃)ᶜ) = 3 := by
  rcases h.crosscut_trichotomy with hc₂ | hc₃ | hc₁
  · exact (theta_compl_three_components_of_crosscut h hc₂).1
  · rw [← thetaSet_comm₂₃ γ₁ γ₂ γ₃]
    exact (theta_compl_three_components_of_crosscut h.symm₂₃ hc₃).1
  · rw [← thetaSet_comm₁₂ γ₁ γ₂ γ₃]
    exact (theta_compl_three_components_of_crosscut h.symm₁₂ hc₁).1

/-- **The Planar Theta-Curve Theorem (`IsThetaCurve` form).** Every topological theta curve
`Θ ⊆ ℂ` divides its complement `Θᶜ` into exactly three connected components. -/
theorem IsThetaCurve.natCard_connectedComponents_compl_eq_three {Θ : Set ℂ}
    (hΘ : IsThetaCurve Θ) : Nat.card (ConnectedComponents ↥Θᶜ) = 3 := by
  obtain ⟨_, _, _, _, _, h, rfl⟩ := isThetaCurve_iff.mp hΘ
  exact h.natCard_connectedComponents_compl_thetaSet

/-- **Frontier classification of complementary components of a planar theta curve.** For any theta
triad `(γ₁, γ₂, γ₃)` in `ℂ` and `z ∉ thetaSet γ₁ γ₂ γ₃`, `frontier (connectedComponentIn Θᶜ z)`
equals `range γ₁ ∪ range γ₂`, `range γ₂ ∪ range γ₃`, or `range γ₁ ∪ range γ₃`. -/
theorem IsThetaTriad.frontier_connectedComponentIn_compl_thetaSet_eq {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) {z : ℂ}
    (hz : z ∉ thetaSet γ₁ γ₂ γ₃) :
    frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₁ ∪ range γ₂ ∨
      frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₂ ∪ range γ₃ ∨
      frontier (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) = range γ₁ ∪ range γ₃ := by
  rcases h.crosscut_trichotomy with hc₂ | hc₃ | hc₁
  · exact (theta_compl_three_components_of_crosscut h hc₂).2 z hz
  · have hz' : z ∉ thetaSet γ₁ γ₃ γ₂ := by rwa [thetaSet_comm₂₃]
    have hfr := (theta_compl_three_components_of_crosscut h.symm₂₃ hc₃).2 z hz'
    rw [thetaSet_comm₂₃] at hfr
    exact hfr.elim (Or.inr ∘ Or.inr) fun h' ↦ h'.elim
      (fun h32 ↦ Or.inr (Or.inl (h32.trans (union_comm _ _)))) Or.inl
  · have hz' : z ∉ thetaSet γ₂ γ₁ γ₃ := by rwa [thetaSet_comm₁₂]
    have hfr := (theta_compl_three_components_of_crosscut h.symm₁₂ hc₁).2 z hz'
    rw [thetaSet_comm₁₂] at hfr
    exact hfr.elim (fun h21 ↦ Or.inl (h21.trans (union_comm _ _))) fun h' ↦ h'.elim
      (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)

/-- **Kuratowski three-pole obstruction (point form).** Given interior points `b₁ ∈ γ₁ '' (0, 1)`,
`b₂ ∈ γ₂ '' (0, 1)`, and `b₃ ∈ γ₃ '' (0, 1)` on the three open arcs of a planar theta triad and
any exterior point `z ∉ thetaSet γ₁ γ₂ γ₃`, at least one of `b₁, b₂, b₃` lies outside
`closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z)`. -/
theorem IsThetaTriad.exists_notMem_closure_connectedComponentIn_compl_of_mem_open_arcs {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) {b₁ b₂ b₃ z : ℂ}
    (hb₁ : b₁ ∈ γ₁ '' Ioo (0 : I) 1) (hb₂ : b₂ ∈ γ₂ '' Ioo (0 : I) 1)
    (hb₃ : b₃ ∈ γ₃ '' Ioo (0 : I) 1) (hz : z ∉ thetaSet γ₁ γ₂ γ₃) :
    b₁ ∉ closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) ∨
      b₂ ∉ closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) ∨
      b₃ ∉ closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z) := by
  set U := connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z
  have hUo : IsOpen U := h.isThetaCurve.isClosed.isOpen_compl.connectedComponentIn
  have hcl_fr : ∀ w ∈ thetaSet γ₁ γ₂ γ₃, w ∈ closure U ↔ w ∈ frontier U := fun w hwΘ ↦ by
    rw [hUo.frontier_eq, mem_sdiff]
    exact ⟨fun hcl ↦ ⟨hcl, fun hwU ↦ connectedComponentIn_subset _ _ hwU hwΘ⟩, And.left⟩
  rw [hcl_fr b₁ (mem_thetaSet_iff.mpr (Or.inl (image_subset_range _ _ hb₁))),
    hcl_fr b₂ (mem_thetaSet_iff.mpr (Or.inr (Or.inl (image_subset_range _ _ hb₂)))),
    hcl_fr b₃ (mem_thetaSet_iff.mpr (Or.inr (Or.inr (image_subset_range _ _ hb₃))))]
  rcases h.frontier_connectedComponentIn_compl_thetaSet_eq hz with hfr12 | hfr23 | hfr13
  · exact Or.inr (Or.inr (hfr12.symm ▸ disjoint_left.mp h.disjoint_image_Ioo_right_union hb₃))
  · exact Or.inl (hfr23.symm ▸ disjoint_left.mp h.disjoint_image_Ioo_left_union hb₁)
  · exact Or.inr (Or.inl (hfr13.symm ▸ disjoint_left.mp h.disjoint_image_Ioo_mid_union hb₂))

/-- **No complementary component of a planar theta curve touches all three open arcs.** For any
theta triad `(γ₁, γ₂, γ₃)` in `ℂ` and `z ∉ thetaSet γ₁ γ₂ γ₃`, the closure of
`connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z` cannot simultaneously intersect all three open arc
interiors `γ₁ '' (0, 1)`, `γ₂ '' (0, 1)`, and `γ₃ '' (0, 1)`. -/
theorem IsThetaTriad.not_all_open_arcs_inter_closure_connectedComponentIn_compl {p q : ℂ}
    {γ₁ γ₂ γ₃ : Path p q} (h : IsThetaTriad γ₁ γ₂ γ₃) {z : ℂ}
    (hz : z ∉ thetaSet γ₁ γ₂ γ₃) :
    ¬ (((γ₁ '' Ioo (0 : I) 1) ∩
          closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z)).Nonempty ∧
        ((γ₂ '' Ioo (0 : I) 1) ∩
          closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z)).Nonempty ∧
        ((γ₃ '' Ioo (0 : I) 1) ∩
          closure (connectedComponentIn (thetaSet γ₁ γ₂ γ₃)ᶜ z)).Nonempty) := by
  rintro ⟨⟨b₁, hb₁, hb₁cl⟩, ⟨b₂, hb₂, hb₂cl⟩, ⟨b₃, hb₃, hb₃cl⟩⟩
  rcases h.exists_notMem_closure_connectedComponentIn_compl_of_mem_open_arcs hb₁ hb₂ hb₃ hz with
    h1 | h2 | h3
  · exact h1 hb₁cl
  · exact h2 hb₂cl
  · exact h3 hb₃cl

end PlanarThetaCurveTheorem

/-! ### Concrete planar witnesses: the standard unit-circle theta curve vs. `S¹` -/

section ConcreteWitnesses

/-- The upper unit-semicircle path in `ℂ` from `-1` to `1`, parametrized by
`t ↦ (2t - 1) + i √(1 - (2t - 1)²)`. -/
noncomputable def standardThetaUpper : Path (-1 : ℂ) 1 where
  toFun t := ((2 * (t : ℝ) - 1 : ℝ) : ℂ) + ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Explicit unfolding of `TauCeti.standardThetaUpper`. -/
theorem standardThetaUpper_def :
    standardThetaUpper =
      { toFun := fun t : I ↦
          ((2 * (t : ℝ) - 1 : ℝ) : ℂ) + ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I
        continuous_toFun := by fun_prop
        source' := by norm_num
        target' := by norm_num } :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.standardThetaUpper` in `ℂ`. -/
@[simp, grind =]
theorem standardThetaUpper_apply (t : I) :
    standardThetaUpper t =
      ((2 * (t : ℝ) - 1 : ℝ) : ℂ) + ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I :=
  (rfl)

/-- The straight horizontal segment in `ℂ` from `-1` to `1`, parametrized by `t ↦ 2t - 1`. -/
noncomputable def standardThetaMid : Path (-1 : ℂ) 1 where
  toFun t := ((2 * (t : ℝ) - 1 : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Explicit unfolding of `TauCeti.standardThetaMid`. -/
theorem standardThetaMid_def :
    standardThetaMid =
      { toFun := fun t : I ↦ ((2 * (t : ℝ) - 1 : ℝ) : ℂ)
        continuous_toFun := by fun_prop
        source' := by norm_num
        target' := by norm_num } :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.standardThetaMid` in `ℂ`. -/
@[simp, grind =]
theorem standardThetaMid_apply (t : I) :
    standardThetaMid t = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) :=
  (rfl)

/-- The lower unit-semicircle path in `ℂ` from `-1` to `1`, parametrized by
`t ↦ (2t - 1) - i √(1 - (2t - 1)²)`. -/
noncomputable def standardThetaLower : Path (-1 : ℂ) 1 where
  toFun t := ((2 * (t : ℝ) - 1 : ℝ) : ℂ) - ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I
  continuous_toFun := by fun_prop
  source' := by norm_num
  target' := by norm_num

/-- Explicit unfolding of `TauCeti.standardThetaLower`. -/
theorem standardThetaLower_def :
    standardThetaLower =
      { toFun := fun t : I ↦
          ((2 * (t : ℝ) - 1 : ℝ) : ℂ) - ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I
        continuous_toFun := by fun_prop
        source' := by norm_num
        target' := by norm_num } :=
  (rfl)

/-- Pointwise evaluation of `TauCeti.standardThetaLower` in `ℂ`. -/
@[simp, grind =]
theorem standardThetaLower_apply (t : I) :
    standardThetaLower t =
      ((2 * (t : ℝ) - 1 : ℝ) : ℂ) - ↑(Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2)) * Complex.I :=
  (rfl)

private lemma eq_zero_or_one_of_sqrt_one_sub_sq_eq_zero {t : I}
    (h0 : Real.sqrt (1 - (2 * (t : ℝ) - 1) ^ 2) = 0) :
    t = 0 ∨ t = 1 := by
  have hsq : 1 - (2 * (t : ℝ) - 1) ^ 2 = 0 :=
    (Real.sqrt_eq_zero (by nlinarith [t.property.1, t.property.2])).mp h0
  rcases sq_eq_one_iff.mp (by linarith : (2 * (t : ℝ) - 1) ^ 2 = 1) with hpos | hneg
  · exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))
  · exact Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith))

/-- **Positive `[Nontrivial]` witness (`IsThetaTriad`).** The upper unit semicircle, horizontal
diameter `[-1, 1]`, and lower unit semicircle form a planar theta triad from `-1` to `1` in `ℂ`. -/
theorem isThetaTriad_standardTheta :
    IsThetaTriad standardThetaUpper standardThetaMid standardThetaLower := by
  have hinj_re {f : Path (-1 : ℂ) 1} (hf : ∀ t : I, (f t).re = 2 * (t : ℝ) - 1) : Injective f :=
    fun s t hst ↦ Subtype.ext (by have h := congrArg Complex.re hst; rw [hf s, hf t] at h; linarith)
  have hpair_sub {α β : Path (-1 : ℂ) 1} : ({(-1 : ℂ), 1} : Set ℂ) ⊆ range α ∩ range β := by
    rintro _ (rfl | rfl)
    · exact ⟨α.source_mem_range, β.source_mem_range⟩
    · exact ⟨α.target_mem_range, β.target_mem_range⟩
  refine isThetaTriad_iff.mpr
    ⟨hinj_re fun t ↦ by simp, hinj_re fun t ↦ by simp, hinj_re fun t ↦ by simp,
      Subset.antisymm ?_ hpair_sub, Subset.antisymm ?_ hpair_sub, Subset.antisymm ?_ hpair_sub⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have him : (standardThetaUpper s).im = (standardThetaMid t).im := by rw [hst]
    simp only [standardThetaUpper_apply, standardThetaMid_apply, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add] at him
    rcases eq_zero_or_one_of_sqrt_one_sub_sq_eq_zero him with rfl | rfl
    · exact Or.inl standardThetaUpper.source
    · exact Or.inr standardThetaUpper.target
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have him : (standardThetaMid s).im = (standardThetaLower t).im := by rw [hst]
    simp only [standardThetaMid_apply, standardThetaLower_apply, Complex.sub_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_sub] at him
    rcases eq_zero_or_one_of_sqrt_one_sub_sq_eq_zero (by linarith) with rfl | rfl
    · rw [← hst]; exact Or.inl standardThetaLower.source
    · rw [← hst]; exact Or.inr standardThetaLower.target
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hre : (standardThetaUpper s).re = (standardThetaLower t).re := by rw [hst]
    simp only [standardThetaUpper_apply, standardThetaLower_apply, Complex.add_re,
      Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    obtain rfl : s = t := Subtype.ext (by linarith)
    have him : (standardThetaUpper s).im = (standardThetaLower s).im := by rw [hst]
    simp only [standardThetaUpper_apply, standardThetaLower_apply, Complex.add_im,
      Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_sub] at him
    rcases eq_zero_or_one_of_sqrt_one_sub_sq_eq_zero (by linarith) with rfl | rfl
    · exact Or.inl standardThetaUpper.source
    · exact Or.inr standardThetaUpper.target

/-- **Positive `[Nontrivial]` witness (`IsThetaCurve`).** The union of the unit circle with its
horizontal diameter `[-1, 1]` is a planar topological theta curve in `ℂ`. -/
theorem isThetaCurve_standardThetaSet :
    IsThetaCurve (thetaSet standardThetaUpper standardThetaMid standardThetaLower) :=
  isThetaTriad_standardTheta.isThetaCurve

/-- **Negative `[Nontrivial]` witness (`¬ IsThetaCurve`).** The Euclidean unit circle
`Metric.sphere (0 : ℂ) 1` is a Jordan curve and is therefore not a theta curve. -/
theorem not_isThetaCurve_unitSphere : ¬ IsThetaCurve (sphere (0 : ℂ) 1) :=
  fun hΘ ↦ hΘ.not_isJordanCurve (isJordanCurve_sphere 0 one_pos)

end ConcreteWitnesses

end TauCeti
