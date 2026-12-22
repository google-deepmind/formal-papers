/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Active-Vertex Nerve Complex and Distance-Threshold Nerve Map

Defines the active-vertex nerve complex `AbstractSimplicialComplex.finsetNerveComplex I U` for a
finite index set `I : Finset ι` and family `U : ι → Set V` (allowing empty and unbounded members),
functorial inclusions `finsetNerveComplexInclusion`, the identification
`finsetNerveComplexUnivHomeomorph` with `AbstractSimplicialComplex.nerve`, and the canonical
distance-threshold barycentric nerve map `closedConvexNerveMap` into
`Realization (finsetNerveComplex I U)`.

## Main declarations

- `AbstractSimplicialComplex.finsetNerveComplex`,
  `AbstractSimplicialComplex.finsetNerveComplex_def`,
  `AbstractSimplicialComplex.mem_finsetNerveComplex_iff`,
  `AbstractSimplicialComplex.mem_vertices_finsetNerve_iff`,
  `AbstractSimplicialComplex.finsetNerveComplex_eq_vertexComplex`,
  `AbstractSimplicialComplex.finite_finsetNerve_vertices`,
  `AbstractSimplicialComplex.finite_faces_finsetNerveComplex`.
- `AbstractSimplicialComplex.finsetNerveComplexInclusion`,
  `AbstractSimplicialComplex.finsetNerveComplexInclusion_apply_val`,
  `AbstractSimplicialComplex.finsetNerveComplexInclusion_injective`,
  `AbstractSimplicialComplex.finsetNerveComplexInclusion_refl`,
  `AbstractSimplicialComplex.finsetNerveComplexInclusion_comp`.
- `AbstractSimplicialComplex.finsetNerveComplexUnivHomeomorph`,
  `AbstractSimplicialComplex.finsetNerveComplexUnivHomeomorph_apply_val`,
  `AbstractSimplicialComplex.finsetNerveComplexUnivHomeomorph_naturality`.
- `AbstractSimplicialComplex.closedConvexNerveMap`,
  `AbstractSimplicialComplex.closedConvexNerveMap_apply_nonneg`,
  `AbstractSimplicialComplex.closedConvexNerveMap_apply_le_of_mem`,
  `AbstractSimplicialComplex.closedConvexNerveMap_apply_lt_of_notMem`,
  `AbstractSimplicialComplex.mem_support_closedConvexNerveMap_of_mem`.

## References

* Nello Blaser, Morten Brun, Odin Hoff Gardaa, Lars M. Salbu, *Core Bifiltration*,
  arXiv:2405.01214 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousMap Set TauCeti TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

/-! ### 1. Active-Vertex Nerve Complex for Finite Families -/

section FinsetNerveComplex

variable {ι V : Type*}

/-- `i` is an active vertex of `finsetNerve I U` iff `i ∈ I` and `(U i).Nonempty`. -/
@[grind =]
theorem mem_vertices_finsetNerve_iff {I : Finset ι} {U : ι → Set V} {i : ι} :
    i ∈ (PreAbstractSimplicialComplex.finsetNerve I U).vertices ↔ i ∈ I ∧ (U i).Nonempty := by
  simp [PreAbstractSimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_finsetNerve_iff]

/-- The abstract simplicial complex on active vertices `(finsetNerve I U).vertices` of nonempty
finite subfamilies with nonempty common intersection. -/
@[expose]
def finsetNerveComplex (I : Finset ι) (U : ι → Set V) :
    AbstractSimplicialComplex (PreAbstractSimplicialComplex.finsetNerve I U).vertices where
  faces := {σ | σ.Nonempty ∧ (⋂ i ∈ σ, U i.val).Nonempty}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, x, hx⟩
    exact ⟨hσ, fun τ hτσ hτ ↦
      ⟨hτ, x, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i (hτσ hi)⟩⟩
  singleton_mem i := by
    obtain ⟨x, hx⟩ := (mem_vertices_finsetNerve_iff.mp i.property).2
    exact ⟨Finset.singleton_nonempty i, x, by simpa using hx⟩

/-- Definitional face set of `AbstractSimplicialComplex.finsetNerveComplex`. -/
theorem finsetNerveComplex_def (I : Finset ι) (U : ι → Set V) :
    (finsetNerveComplex I U).faces = {σ | σ.Nonempty ∧ (⋂ i ∈ σ, U i.val).Nonempty} := rfl

/-- Face membership characterization for `AbstractSimplicialComplex.finsetNerveComplex`. -/
@[simp, grind =]
theorem mem_finsetNerveComplex_iff {I : Finset ι} {U : ι → Set V}
    {σ : Finset (PreAbstractSimplicialComplex.finsetNerve I U).vertices} :
    σ ∈ finsetNerveComplex I U ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i.val).Nonempty := Iff.rfl

/-- Under `[DecidableEq ι]`, `finsetNerveComplex I U` equals `(finsetNerve I U).vertexComplex`. -/
theorem finsetNerveComplex_eq_vertexComplex [DecidableEq ι] (I : Finset ι) (U : ι → Set V) :
    finsetNerveComplex I U = (PreAbstractSimplicialComplex.finsetNerve I U).vertexComplex := by
  ext σ
  change σ ∈ finsetNerveComplex I U ↔
    σ ∈ (PreAbstractSimplicialComplex.finsetNerve I U).vertexComplex
  rw [mem_finsetNerveComplex_iff, PreAbstractSimplicialComplex.mem_vertexComplex,
    PreAbstractSimplicialComplex.mem_finsetNerve_iff]
  simp only [Finset.image_nonempty, Finset.image_subset_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun i _ ↦ (mem_vertices_finsetNerve_iff.mp i.property).1,
      by simpa [Set.biInter_image] using h⟩,
    fun ⟨hne, _, h⟩ ↦ ⟨hne, by simpa [Set.biInter_image] using h⟩⟩

/-- The active vertex type `(PreAbstractSimplicialComplex.finsetNerve I U).vertices` is finite. -/
theorem finite_finsetNerve_vertices (I : Finset ι) (U : ι → Set V) :
    Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
  (I.finite_toSet.subset fun _ hi ↦ (mem_vertices_finsetNerve_iff.mp hi).1).to_subtype

/-- `finsetNerveComplex I U` has finitely many faces. -/
theorem finite_faces_finsetNerveComplex (I : Finset ι) (U : ι → Set V) :
    (finsetNerveComplex I U).faces.Finite := by
  classical
  rw [finsetNerveComplex_eq_vertexComplex]
  exact PreAbstractSimplicialComplex.vertexComplex_faces_finite
    (PreAbstractSimplicialComplex.isFinite_iff_faces_finite.mpr
      (PreAbstractSimplicialComplex.finite_faces_finsetNerve I U))

/-- Canonical simplicial map between active-vertex nerve complexes induced by `I ⊆ J` and
pointwise inclusions `U i ⊆ W i` for `i ∈ I`. -/
@[expose]
def finsetNerveComplexInclusion [DecidableEq ι] {I J : Finset ι} {U W : ι → Set V}
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) :
    PreAbstractSimplicialComplex.SimplicialMap
      (finsetNerveComplex I U).toPreAbstractSimplicialComplex
      (finsetNerveComplex J W).toPreAbstractSimplicialComplex where
  toFun i := ⟨i.val, mem_vertices_finsetNerve_iff.mpr ⟨hIJ
      (mem_vertices_finsetNerve_iff.mp i.property).1,
    (mem_vertices_finsetNerve_iff.mp i.property).2.mono
      (hUW i.val (mem_vertices_finsetNerve_iff.mp i.property).1)⟩⟩
  map_face' σ hσ := by
    rcases mem_finsetNerveComplex_iff.mp hσ with ⟨hσne, x, hx⟩
    refine mem_finsetNerveComplex_iff.mpr ⟨hσne.image _, x, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact hUW i.val (mem_vertices_finsetNerve_iff.mp i.property).1 (Set.mem_iInter₂.mp hx i hi)

@[simp, grind =]
theorem finsetNerveComplexInclusion_apply_val [DecidableEq ι] {I J : Finset ι} {U W : ι → Set V}
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i)
    (i : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    (finsetNerveComplexInclusion hIJ hUW i : ι) = i.val := rfl

/-- `finsetNerveComplexInclusion` is injective on active vertices. -/
theorem finsetNerveComplexInclusion_injective [DecidableEq ι] {I J : Finset ι} {U W : ι → Set V}
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) :
    Function.Injective (finsetNerveComplexInclusion hIJ hUW) :=
  fun _ _ h ↦ Subtype.ext
    (congrArg (Subtype.val : (PreAbstractSimplicialComplex.finsetNerve J W).vertices → ι) h)

@[simp]
theorem finsetNerveComplexInclusion_refl [DecidableEq ι] (I : Finset ι) (U : ι → Set V) :
    finsetNerveComplexInclusion (I := I) (U := U) Subset.rfl (fun _ _ ↦ Subset.rfl) =
      PreAbstractSimplicialComplex.SimplicialMap.id
        (finsetNerveComplex I U).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext (by
    rw [PreAbstractSimplicialComplex.SimplicialMap.id_apply]
    rfl)

@[simp]
theorem finsetNerveComplexInclusion_comp [DecidableEq ι] {I J K : Finset ι}
    {U W Z : ι → Set V} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (hUW : ∀ i ∈ I, U i ⊆ W i) (hWZ : ∀ j ∈ J, W j ⊆ Z j) :
    (finsetNerveComplexInclusion hJK hWZ).comp (finsetNerveComplexInclusion hIJ hUW) =
      finsetNerveComplexInclusion (hIJ.trans hJK) (fun i hi ↦ (hUW i hi).trans (hWZ i (hIJ hi))) :=
  DFunLike.ext _ _ fun _ ↦ Subtype.ext (by
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
    rfl)

private def toNerveMap [DecidableEq ι] [Fintype ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty) :
    PreAbstractSimplicialComplex.SimplicialMap
      (finsetNerveComplex Finset.univ U).toPreAbstractSimplicialComplex
      (nerve U hU).toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := by
    rcases mem_finsetNerveComplex_iff.mp hσ with ⟨hne, x, hx⟩
    refine mem_nerve_iff.mpr ⟨hne.image _, x, Set.mem_iInter₂.mpr fun _ hi ↦ ?_⟩
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact Set.mem_iInter₂.mp hx j hj

private def ofNerveMap [DecidableEq ι] [Fintype ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty) :
    PreAbstractSimplicialComplex.SimplicialMap (nerve U hU).toPreAbstractSimplicialComplex
      (finsetNerveComplex Finset.univ U).toPreAbstractSimplicialComplex where
  toFun i := ⟨i, mem_vertices_finsetNerve_iff.mpr ⟨Finset.mem_univ i, hU i⟩⟩
  map_face' σ hσ := by
    rcases mem_nerve_iff.mp hσ with ⟨hne, x, hx⟩
    refine mem_finsetNerveComplex_iff.mpr ⟨hne.image _, x, Set.mem_iInter₂.mpr fun _ hj ↦ ?_⟩
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Set.mem_iInter₂.mp hx i hi

/-- `Realization (finsetNerveComplex Finset.univ U)` is homeomorphic to `Realization (nerve U hU)`
for a finite index type `ι` and nonempty family `U : ι → Set V`. -/
def finsetNerveComplexUnivHomeomorph [Fintype ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty) :
    Realization (finsetNerveComplex Finset.univ U) ≃ₜ Realization (nerve U hU) := by
  classical
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph
    (toNerveMap U hU) (ofNerveMap U hU)
    (DFunLike.ext _ _ fun _ ↦ Subtype.ext (by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl))
    (DFunLike.ext _ _ fun _ ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      rfl)

/-- `finsetNerveComplexUnivHomeomorph U hU` pushes coordinates forward along `Subtype.val`. -/
theorem finsetNerveComplexUnivHomeomorph_apply_val [Fintype ι] (U : ι → Set V)
    (hU : ∀ i, (U i).Nonempty) (x : Realization (finsetNerveComplex Finset.univ U)) :
    (finsetNerveComplexUnivHomeomorph U hU x : ι →₀ ℝ) = Finsupp.mapDomain Subtype.val x.val := by
  classical
  simp only [finsetNerveComplexUnivHomeomorph,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  rfl

/-- `finsetNerveComplexUnivHomeomorph` intertwines `finsetNerveComplexInclusion` with
`nerveInclusion` under pointwise inclusions `U i ⊆ W i`. -/
theorem finsetNerveComplexUnivHomeomorph_naturality [DecidableEq ι] [Fintype ι]
    {U W : ι → Set V} (hU : ∀ i, (U i).Nonempty) (hW : ∀ i, (W i).Nonempty)
    (hUW : ∀ i, U i ⊆ W i) (x : Realization (finsetNerveComplex Finset.univ U)) :
    (nerveInclusion hU hW hUW).realizationMap (finsetNerveComplexUnivHomeomorph U hU x) =
      finsetNerveComplexUnivHomeomorph W hW
        ((finsetNerveComplexInclusion (Subset.rfl : Finset.univ ⊆ Finset.univ)
          (fun i _ ↦ hUW i)).realizationMap x) := by
  apply Subtype.ext
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    finsetNerveComplexUnivHomeomorph_apply_val, finsetNerveComplexUnivHomeomorph_apply_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  ext j
  rw [Function.comp_apply, Function.comp_apply, nerveInclusion_apply]
  rfl

end FinsetNerveComplex

/-! ### 2. Distance-Threshold Nerve Map -/

section DistanceMap

private lemma continuous_to_realization_of_finite_faces {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) {g : P → Realization K}
    (hg : ∀ a : α, Continuous fun p ↦ (g p).val a) : Continuous g :=
  (K.isClosedEmbedding_realization_coe hfin).isEmbedding.continuous_iff.mpr (continuous_pi hg)

variable {ι V : Type*} [SeminormedAddCommGroup V] (I : Finset ι) (U : ι → Set V)

private abbrev ActiveV := (PreAbstractSimplicialComplex.finsetNerve I U).vertices

private def faceMaxDist (σ : Finset (ActiveV I U)) (x : V) : ℝ :=
  if hσ : σ.Nonempty then σ.sup' hσ (fun j ↦ Metric.infDist x (U j.val)) else 0

private lemma continuous_faceMaxDist (σ : Finset (ActiveV I U)) :
    Continuous (faceMaxDist I U σ) := by
  unfold faceMaxDist
  split_ifs with hσ
  · exact Continuous.finset_sup'_apply hσ fun j _ ↦ Metric.continuous_infDist_pt (U j.val)
  · exact continuous_const

private lemma faceMaxDist_pos_of_empty_iInter (hU_closed : ∀ i ∈ I, IsClosed (U i))
    {σ : Finset (ActiveV I U)} (hσ : σ.Nonempty) (hempty : (⋂ j ∈ σ, U j.val) = ∅) (x : V) :
    0 < faceMaxDist I U σ x := by
  have hxnot : x ∉ ⋂ j ∈ σ, U j.val := by rw [hempty]; exact Set.notMem_empty x
  simp only [Set.mem_iInter, not_forall] at hxnot
  obtain ⟨j, hj, hxj⟩ := hxnot
  have hj_mem := mem_vertices_finsetNerve_iff.mp j.property
  have hpos := ((hU_closed j.val hj_mem.1).notMem_iff_infDist_pos hj_mem.2).mp hxj
  exact hpos.trans_le (by
    unfold faceMaxDist
    simp only [hσ, ↓reduceDIte]
    exact Finset.le_sup' (fun k ↦ Metric.infDist x (U k.val)) hj)

private def badSubfamilies [Fintype (ActiveV I U)] : Finset (Finset (ActiveV I U)) := by
  classical
  exact Finset.univ.filter fun σ ↦ σ.Nonempty ∧ (⋂ j ∈ σ, U j.val) = ∅

private def coverGapRadius [Fintype (ActiveV I U)] (x : V) : ℝ :=
  let bad := badSubfamilies I U
  (1 / 2 : ℝ) * if hB : bad.Nonempty then min 1 (bad.inf' hB fun σ ↦ faceMaxDist I U σ x) else 1

private lemma continuous_coverGapRadius [Fintype (ActiveV I U)] :
    Continuous (coverGapRadius I U) := by
  unfold coverGapRadius
  dsimp only
  split_ifs with hB
  · exact continuous_const.mul (continuous_const.min
      (Continuous.finset_inf'_apply hB fun σ _ ↦ continuous_faceMaxDist I U σ))
  · exact continuous_const

private lemma coverGapRadius_pos [Fintype (ActiveV I U)] (hU_closed : ∀ i ∈ I, IsClosed (U i))
    (x : V) : 0 < coverGapRadius I U x := by
  unfold coverGapRadius
  dsimp only
  split_ifs with hB
  · refine mul_pos (by norm_num) (lt_min zero_lt_one ?_)
    rw [Finset.lt_inf'_iff]
    intro σ hσ
    simp only [badSubfamilies, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact faceMaxDist_pos_of_empty_iInter I U hU_closed hσ.1 hσ.2 x
  · norm_num

private lemma exists_lt_infDist_of_empty_iInter [Fintype (ActiveV I U)]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) {σ : Finset (ActiveV I U)} (hσ : σ.Nonempty)
    (hempty : (⋂ j ∈ σ, U j.val) = ∅) (x : V) :
    ∃ j ∈ σ, coverGapRadius I U x < Metric.infDist x (U j.val) := by
  have hbad : σ ∈ badSubfamilies I U := by
    rw [badSubfamilies, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσ, hempty⟩
  have hle : coverGapRadius I U x ≤ (1 / 2 : ℝ) * faceMaxDist I U σ x := by
    have hB : (badSubfamilies I U).Nonempty := ⟨σ, hbad⟩
    unfold coverGapRadius
    simp only [hB, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (Finset.inf'_le (fun τ ↦ faceMaxDist I U τ x) hbad)) (by norm_num)
  have hpos := faceMaxDist_pos_of_empty_iInter I U hU_closed hσ hempty x
  have hlt : coverGapRadius I U x < σ.sup' hσ fun j ↦ Metric.infDist x (U j.val) := by
    have hsup : faceMaxDist I U σ x = σ.sup' hσ fun j ↦ Metric.infDist x (U j.val) := by
      simp [faceMaxDist, hσ]
    linarith
  obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hσ fun j ↦ Metric.infDist x (U j.val)
  exact ⟨j, hj, hj_eq ▸ hlt⟩

private def rawWeight [Fintype (ActiveV I U)] (j : ActiveV I U) (x : V) : ℝ :=
  max 0 (coverGapRadius I U x - Metric.infDist x (U j.val))

private def rawTotalWeight [Fintype (ActiveV I U)] (x : V) : ℝ :=
  ∑ j : ActiveV I U, rawWeight I U j x

private lemma rawTotalWeight_pos_of_mem_biUnion [Fintype (ActiveV I U)]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) {x : V} (hx : x ∈ ⋃ i ∈ I, U i) :
    0 < rawTotalWeight I U x := by
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨i, hiI, hxi⟩ := hx
  let j : ActiveV I U := ⟨i, mem_vertices_finsetNerve_iff.mpr ⟨hiI, ⟨x, hxi⟩⟩⟩
  have hjpos : 0 < rawWeight I U j x := by
    rw [rawWeight, Metric.infDist_zero_of_mem hxi, sub_zero,
      max_eq_right (coverGapRadius_pos I U hU_closed x).le]
    exact coverGapRadius_pos I U hU_closed x
  exact Finset.sum_pos' (fun k _ ↦ le_max_left 0 _) ⟨j, Finset.mem_univ j, hjpos⟩

private def rawNerveFinsupp [Fintype (ActiveV I U)] (x : ↥(⋃ i ∈ I, U i)) :
    ActiveV I U →₀ ℝ := by
  classical
  exact Finsupp.onFinset Finset.univ
    (fun j ↦ rawWeight I U j x.val / rawTotalWeight I U x.val) (fun _ _ ↦ Finset.mem_univ _)

private lemma rawNerveFinsupp_mem_realization [Fintype (ActiveV I U)]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (x : ↥(⋃ i ∈ I, U i)) :
    rawNerveFinsupp I U x ∈ (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have htot := rawTotalWeight_pos_of_mem_biUnion I U hU_closed x.property
  have hsum : (rawNerveFinsupp I U x).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    change ∑ j : ActiveV I U, rawWeight I U j x.val / rawTotalWeight I U x.val = 1
    rw [← Finset.sum_div]
    exact div_self htot.ne'
  have hsupp_ne : (rawNerveFinsupp I U x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [h0, Finsupp.sum_zero_index] at hsum
    norm_num at hsum
  have hsupp_mem : (rawNerveFinsupp I U x).support ∈ finsetNerveComplex I U := by
    refine mem_finsetNerveComplex_iff.mpr ⟨hsupp_ne, ?_⟩
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨j, hj, hlt⟩ := exists_lt_infDist_of_empty_iInter I U hU_closed hsupp_ne hempty x.val
    have hj_w : rawWeight I U j x.val = 0 := by rw [rawWeight, max_eq_left (by linarith)]
    exact (Finsupp.mem_support_iff.mp hj) (by
      change rawWeight I U j x.val / rawTotalWeight I U x.val = 0
      simp [hj_w])
  refine mem_realization_iff.mpr ⟨(rawNerveFinsupp I U x).support, hsupp_mem, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr
    ⟨fun j ↦ div_nonneg (le_max_left 0 _) htot.le, hsum, Subset.rfl⟩
  convert hsim using 2
  convert Finset.coe_image

private def rawClosedConvexNerveMap [Fintype (ActiveV I U)]
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) :
    C(↥(⋃ i ∈ I, U i), Realization (finsetNerveComplex I U)) where
  toFun x := ⟨rawNerveFinsupp I U x, rawNerveFinsupp_mem_realization I U hU_closed x⟩
  continuous_toFun := by
    refine continuous_to_realization_of_finite_faces (finite_faces_finsetNerveComplex I U)
      fun j ↦ ?_
    have hcw (k : ActiveV I U) : Continuous (rawWeight I U k) :=
      continuous_const.max
        ((continuous_coverGapRadius I U).sub (Metric.continuous_infDist_pt (U k.val)))
    exact ((hcw j).comp continuous_subtypeVal).div
      ((continuous_finsetSum _ fun k _ ↦ hcw k).comp continuous_subtypeVal)
      fun x ↦ (rawTotalWeight_pos_of_mem_biUnion I U hU_closed x.property).ne'

end DistanceMap

section NerveMapSection

variable {ι V : Type*} [SeminormedAddCommGroup V]

/-- Canonical distance-threshold barycentric map from `⋃ i ∈ I, U i` to `Realization
(finsetNerveComplex I U)` for a finite closed family `{U i}_{i ∈ I}` in `V`. -/
def closedConvexNerveMap (I : Finset ι) (U : ι → Set V) (hU_closed : ∀ i ∈ I, IsClosed (U i)) :
    C(↥(⋃ i ∈ I, U i), Realization (finsetNerveComplex I U)) := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  exact rawClosedConvexNerveMap I U hU_closed

/-- Every barycentric coordinate of `closedConvexNerveMap I U hU_closed x` is nonnegative. -/
theorem closedConvexNerveMap_apply_nonneg (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (x : ↥(⋃ i ∈ I, U i))
    (j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    0 ≤ (closedConvexNerveMap I U hU_closed x).val j := Realization.nonneg _ _ _

/-- At `x ∈ ⋃ i ∈ I, U i`, any vertex `j` with `x ∈ U j.1` maximizes the coordinates of
`closedConvexNerveMap I U hU_closed x`. -/
theorem closedConvexNerveMap_apply_le_of_mem (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (x : ↥(⋃ i ∈ I, U i))
    {j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hj : x.val ∈ U j.val)
    (w : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    (closedConvexNerveMap I U hU_closed x).val w ≤
        (closedConvexNerveMap I U hU_closed x).val j := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  change rawWeight I U w x.val / rawTotalWeight I U x.val ≤
    rawWeight I U j x.val / rawTotalWeight I U x.val
  refine div_le_div_of_nonneg_right ?_
      (rawTotalWeight_pos_of_mem_biUnion I U hU_closed x.property).le
  rw [rawWeight, rawWeight, Metric.infDist_zero_of_mem hj, sub_zero,
    max_eq_right (coverGapRadius_pos I U hU_closed x.val).le]
  exact max_le (coverGapRadius_pos I U hU_closed x.val).le (sub_le_self _ Metric.infDist_nonneg)

/-- At `x ∈ ⋃ i ∈ I, U i`, any vertex `j` with `x ∈ U j.1` strictly beats any `w` with
`x ∉ U w.1` in `closedConvexNerveMap I U hU_closed x`. -/
theorem closedConvexNerveMap_apply_lt_of_notMem (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (x : ↥(⋃ i ∈ I, U i))
    {j w : (PreAbstractSimplicialComplex.finsetNerve I U).vertices}
    (hj : x.val ∈ U j.val) (hw : x.val ∉ U w.val) :
    (closedConvexNerveMap I U hU_closed x).val w <
        (closedConvexNerveMap I U hU_closed x).val j := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  change rawWeight I U w x.val / rawTotalWeight I U x.val <
    rawWeight I U j x.val / rawTotalWeight I U x.val
  refine div_lt_div_of_pos_right ?_ (rawTotalWeight_pos_of_mem_biUnion I U hU_closed x.property)
  have hw_mem := mem_vertices_finsetNerve_iff.mp w.property
  have hpos := ((hU_closed w.val hw_mem.1).notMem_iff_infDist_pos hw_mem.2).mp hw
  have hrad := coverGapRadius_pos I U hU_closed x.val
  rw [rawWeight, rawWeight, Metric.infDist_zero_of_mem hj, sub_zero, max_eq_right hrad.le]
  exact max_lt hrad (by linarith)

/-- Every active vertex `j` with `x.1 ∈ U j.1` lies in the support of
`closedConvexNerveMap I U hU_closed x`. -/
theorem mem_support_closedConvexNerveMap_of_mem (I : Finset ι) (U : ι → Set V)
    (hU_closed : ∀ i ∈ I, IsClosed (U i)) (x : ↥(⋃ i ∈ I, U i))
    {j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hj : x.val ∈ U j.val) :
    j ∈ (closedConvexNerveMap I U hU_closed x).val.support := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff]
  change rawWeight I U j x.val / rawTotalWeight I U x.val ≠ 0
  have hrad := coverGapRadius_pos I U hU_closed x.val
  have htot := rawTotalWeight_pos_of_mem_biUnion I U hU_closed x.property
  rw [rawWeight, Metric.infDist_zero_of_mem hj, sub_zero, max_eq_right hrad.le]
  exact (div_pos hrad htot).ne'

end NerveMapSection

end AbstractSimplicialComplex
