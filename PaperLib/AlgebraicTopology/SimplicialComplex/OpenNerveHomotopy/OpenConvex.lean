/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ClosedConvexNerve.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Homotopy.Equiv

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Order.Chain

/-!
# Homotopy Nerve Theorem for Open Convex Covers

Constructs the canonical distance-to-complement barycentric nerve map
`PaperLib.AbstractSimplicialComplex.openConvexNerveMap` for finite families of open sets in a
pseudometric space, proves that for open convex sets in a real seminormed vector space it is a
homotopy equivalence (`openConvexNerveHomotopyEquiv`, `nerveOpenConvexHomotopyEquiv`) natural under
cover inclusions (`openConvexNerve_functorial`, `nerve_openConvex_functorial`), and transfers
singular homology isomorphisms to the realized nerve.

## Main declarations

- `PaperLib.AbstractSimplicialComplex.continuous_to_realization_of_finite_faces`,
  `PaperLib.AbstractSimplicialComplex.continuous_lineMap_realization`,
  `PaperLib.AbstractSimplicialComplex.lineMap_realization_mem_of_subset`: realization continuity
  and affine straight-line interpolation helpers.
- `PaperLib.AbstractSimplicialComplex.openConvexNerveMap`,
  `PaperLib.AbstractSimplicialComplex.openConvexNerveMap_apply_nonneg`,
  `PaperLib.AbstractSimplicialComplex.mem_support_openConvexNerveMap_iff`,
  `PaperLib.AbstractSimplicialComplex.mem_support_openConvexNerveMap_of_mem`: distance-to-complement
  barycentric nerve map for finite open covers.
- `PaperLib.AbstractSimplicialComplex.openConvexNerveHomotopyEquiv`,
  `PaperLib.AbstractSimplicialComplex.openConvexNerve_functorial`,
  `PaperLib.AbstractSimplicialComplex.nerveOpenConvexMap`,
  `PaperLib.AbstractSimplicialComplex.nerveOpenConvexHomotopyEquiv`,
  `PaperLib.AbstractSimplicialComplex.nerve_openConvex_functorial_le`,
  `PaperLib.AbstractSimplicialComplex.nerve_openConvex_functorial`: homotopy nerve equivalences and
  naturality for `finsetNerveComplex` and `AbstractSimplicialComplex.nerve`.
- `PaperLib.AbstractSimplicialComplex.openConvexNerveHomologyIso`,
  `PaperLib.AbstractSimplicialComplex.openConvexNerveHomologyIso_hom_naturality`,
  `PaperLib.AbstractSimplicialComplex.nerveOpenConvexHomologyIso`,
  `PaperLib.AbstractSimplicialComplex.nerveOpenConvexHomologyIso_hom_naturality`:
  naturality on singular homology.
- `PaperLib.AbstractSimplicialComplex`: homology isomorphism transfer lemmas
  (`isIso_singularHomology_map_nerveInclusion_of_openConvex_isIso`,
  `isIso_singularHomology_map_nerveInclusion_of_openConvex_homotopyEquiv`).

## References

* Yuliy Baryshnikov, Joseph Root, *A Topological Proof of The Gibbard-Satterthwaite Theorem*,
  arXiv:2309.03123 (2023) (source licensed under CC BY 4.0).
-/
public section

noncomputable section

open CategoryTheory ContinuousMap Limits Set TauCeti TauCeti.SetLike
open _root_.AbstractSimplicialComplex
open scoped Topology

namespace PaperLib.AbstractSimplicialComplex

/-! ### 1. Distance-to-Complement Open Convex Nerve Map -/

section OpenDistanceMap

/-- A map into the realization of a simplicial complex with finitely many faces is continuous
whenever all of its barycentric coordinate functions are continuous. -/
lemma continuous_to_realization_of_finite_faces {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) {g : P → Realization K}
    (hg : ∀ a : α, Continuous fun p ↦ (g p).val a) : Continuous g :=
  (K.isClosedEmbedding_realization_coe hfin).isEmbedding.continuous_iff.mpr (continuous_pi hg)

/-- Continuity of the straight-line homotopy between two continuous maps into the realization of
a finite-face simplicial complex, provided every convex combination remains in the realization. -/
lemma continuous_lineMap_realization {P α : Type*} [TopologicalSpace P]
    {K : AbstractSimplicialComplex α} (hfin : K.faces.Finite) (a b : P → Realization K)
    (ha : Continuous a) (hb : Continuous b) (hmem : ∀ p : unitInterval × P,
      (1 - (p.1 : ℝ)) • (a p.2).val +
          (p.1 : ℝ) • (b p.2).val ∈ (standardGeometricComplex K).space) :
    Continuous fun p : unitInterval × P ↦
      (⟨(1 - (p.1 : ℝ)) • (a p.2).val + (p.1 : ℝ) • (b p.2).val, hmem p⟩ : Realization K) := by
  refine continuous_to_realization_of_finite_faces hfin fun v ↦ ?_
  have ht : Continuous (fun p : unitInterval × P ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have ha' : Continuous fun p : unitInterval × P ↦ (a p.2).val v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (ha.comp continuous_snd)
  have hb' : Continuous fun p : unitInterval × P ↦ (b p.2).val v :=
    ((continuous_apply v).comp (continuous_realization_coe K)).comp (hb.comp continuous_snd)
  exact ((((continuous_const (y := (1 : ℝ))).sub ht).mul ha').add (ht.mul hb')).congr fun _ ↦ by
    simp only [add_apply, smul_apply, smul_eq_mul]; rfl

/-- Any affine combination of two points of `Realization K` whose supports both lie in a common
simplex `σ ∈ K` remains inside `Realization K`. -/
lemma lineMap_realization_mem_of_subset {α : Type*} (K : AbstractSimplicialComplex α)
    {a b : Realization K} {σ : Finset α} (hσ : σ ∈ K)
    (ha : a.val.support ⊆ σ) (hb : b.val.support ⊆ σ) (t : unitInterval) :
    (1 - (t : ℝ)) • a.val + (t : ℝ) • b.val ∈ (standardGeometricComplex K).space := by
  classical
  have ha' : a.val ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K a, Realization.sum_eq_one K a, ha⟩
  have hb' : b.val ∈ convexHull ℝ (σ.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (α →₀ ℝ)) := by
    simpa only [Finset.coe_image] using
      mem_standardSimplex_iff.mpr ⟨Realization.nonneg K b, Realization.sum_eq_one K b, hb⟩
  exact mem_realization_iff.mpr ⟨σ, hσ,
    (convex_convexHull ℝ _) ha' hb' (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

variable {ι V : Type*} [PseudoMetricSpace V] (I : Finset ι) (U : ι → Set V)

private abbrev ActiveVert := (PreAbstractSimplicialComplex.finsetNerve I U).vertices

private def openWeight (j : ActiveVert I U) (x : V) : ℝ := by
  classical
  exact if (U j.val)ᶜ.Nonempty then Metric.infDist x (U j.val)ᶜ else 1

private lemma continuous_openWeight (j : ActiveVert I U) : Continuous (openWeight I U j) := by
  classical
  unfold openWeight
  split_ifs
  · exact Metric.continuous_infDist_pt _
  · exact continuous_const

private lemma openWeight_nonneg (j : ActiveVert I U) (x : V) : 0 ≤ openWeight I U j x := by
  classical
  unfold openWeight
  split_ifs
  · exact Metric.infDist_nonneg
  · exact zero_le_one

private lemma openWeight_pos_iff (hU_open : ∀ i ∈ I, IsOpen (U i))
    (j : ActiveVert I U) (x : V) : 0 < openWeight I U j x ↔ x ∈ U j.val := by
  classical
  have hjI : j.val ∈ I := (mem_vertices_finsetNerve_iff.mp j.property).1
  have hclosed : IsClosed (U j.val)ᶜ := (hU_open j.val hjI).isClosed_compl
  unfold openWeight
  split_ifs with hne
  · rw [← Set.notMem_compl_iff]
    exact (hclosed.notMem_iff_infDist_pos hne).symm
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
    simp [hne]

private def openTotalWeight [Fintype (ActiveVert I U)] (x : V) : ℝ :=
  ∑ j : ActiveVert I U, openWeight I U j x

private lemma openTotalWeight_pos_of_mem_biUnion [Fintype (ActiveVert I U)]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) {x : V} (hx : x ∈ ⋃ i ∈ I, U i) :
    0 < openTotalWeight I U x := by
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨i, hiI, hxi⟩ := hx
  let j : ActiveVert I U := ⟨i, mem_vertices_finsetNerve_iff.mpr ⟨hiI, ⟨x, hxi⟩⟩⟩
  exact Finset.sum_pos' (fun k _ ↦ openWeight_nonneg I U k x)
    ⟨j, Finset.mem_univ j, (openWeight_pos_iff I U hU_open j x).mpr hxi⟩

private def openNerveFinsupp [Fintype (ActiveVert I U)] (x : ↥(⋃ i ∈ I, U i)) :
    ActiveVert I U →₀ ℝ := by
  classical
  exact Finsupp.onFinset Finset.univ
    (fun j ↦ openWeight I U j x.val / openTotalWeight I U x.val) (fun _ _ ↦ Finset.mem_univ _)

private lemma openNerveFinsupp_mem_realization [Fintype (ActiveVert I U)]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (x : ↥(⋃ i ∈ I, U i)) :
    openNerveFinsupp I U x ∈ (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have htot := openTotalWeight_pos_of_mem_biUnion I U hU_open x.property
  have hsum : (openNerveFinsupp I U x).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    change ∑ j : ActiveVert I U, openWeight I U j x.val / openTotalWeight I U x.val = 1
    rw [← Finset.sum_div]
    exact div_self htot.ne'
  have hsupp_ne : (openNerveFinsupp I U x).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    rw [h0, Finsupp.sum_zero_index] at hsum
    norm_num at hsum
  have hsupp_mem : (openNerveFinsupp I U x).support ∈ finsetNerveComplex I U := by
    refine mem_finsetNerveComplex_iff.mpr ⟨hsupp_ne, x.val, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    rw [Finsupp.mem_support_iff] at hj
    change openWeight I U j x.val / openTotalWeight I U x.val ≠ 0 at hj
    rw [← openWeight_pos_iff I U hU_open j x.val]
    exact (openWeight_nonneg I U j x.val).lt_of_ne' fun h0 ↦ hj (by simp [h0])
  refine mem_realization_iff.mpr ⟨(openNerveFinsupp I U x).support, hsupp_mem, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr
    ⟨fun j ↦ div_nonneg (openWeight_nonneg I U j x.val) htot.le, hsum, Subset.rfl⟩
  convert hsim using 2
  convert Finset.coe_image

private def rawOpenConvexNerveMap [Fintype (ActiveVert I U)]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) :
    C(↥(⋃ i ∈ I, U i), Realization (finsetNerveComplex I U)) where
  toFun x := ⟨openNerveFinsupp I U x, openNerveFinsupp_mem_realization I U hU_open x⟩
  continuous_toFun := by
    refine continuous_to_realization_of_finite_faces (finite_faces_finsetNerveComplex I U)
      fun j ↦ ?_
    exact (((continuous_openWeight I U j).comp continuous_subtypeVal).div
      ((continuous_finsetSum _ fun k _ ↦ continuous_openWeight I U k).comp continuous_subtypeVal)
      fun x ↦ (openTotalWeight_pos_of_mem_biUnion I U hU_open x.property).ne')

end OpenDistanceMap

section OpenNerveMapAPI

variable {ι V : Type*} [PseudoMetricSpace V]

/-- Canonical distance-to-complement barycentric nerve map from `⋃ i ∈ I, U i` to
`Realization (finsetNerveComplex I U)` for a finite open family `{U i}_{i ∈ I}` in `V`. -/
def openConvexNerveMap (I : Finset ι) (U : ι → Set V) (hU_open : ∀ i ∈ I, IsOpen (U i)) :
    C(↥(⋃ i ∈ I, U i), Realization (finsetNerveComplex I U)) := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  exact rawOpenConvexNerveMap I U hU_open

/-- Every barycentric coordinate of `openConvexNerveMap I U hU_open x` is nonnegative. -/
theorem openConvexNerveMap_apply_nonneg (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (x : ↥(⋃ i ∈ I, U i))
    (j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    0 ≤ (openConvexNerveMap I U hU_open x).val j := Realization.nonneg _ _ _

/-- An active vertex `j` lies in the support of `openConvexNerveMap I U hU_open x` if and only if
`x.1 ∈ U j.1`. -/
@[grind =]
theorem mem_support_openConvexNerveMap_iff (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (x : ↥(⋃ i ∈ I, U i))
    (j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices) :
    j ∈ (openConvexNerveMap I U hU_open x).val.support ↔ x.val ∈ U j.val := by
  have : Finite (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    finite_finsetNerve_vertices I U
  let : Fintype (PreAbstractSimplicialComplex.finsetNerve I U).vertices := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff]
  change openWeight I U j x.val / openTotalWeight I U x.val ≠ 0 ↔ x.val ∈ U j.val
  have htot := openTotalWeight_pos_of_mem_biUnion I U hU_open x.property
  rw [div_ne_zero_iff, and_iff_left htot.ne', ← openWeight_pos_iff I U hU_open j x.val]
  exact ⟨fun h ↦ (openWeight_nonneg I U j x.val).lt_of_ne' h, fun h ↦ h.ne'⟩

/-- Every active vertex `j` with `x.1 ∈ U j.1` lies in the support of
`openConvexNerveMap I U hU_open x`. -/
theorem mem_support_openConvexNerveMap_of_mem (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (x : ↥(⋃ i ∈ I, U i))
    {j : (PreAbstractSimplicialComplex.finsetNerve I U).vertices} (hj : x.val ∈ U j.val) :
    j ∈ (openConvexNerveMap I U hU_open x).val.support :=
  (mem_support_openConvexNerveMap_iff I U hU_open x j).mpr hj

end OpenNerveMapAPI

/-! ### 2. Open Convex Cover Homotopy Equivalence, Functoriality, and Homology -/

section OpenConvexNerveEquiv

section SubdivisionWeights

private lemma sum_chain_diff_eq {γ : Type*} [PartialOrder γ]
    [DecidableRel (α := γ) (· ≤ ·)] [DecidableRel (α := γ) (· < ·)]
    (S : Finset γ) (hS : S.Nonempty) (hchain : IsChain (· ≤ ·) (S : Set γ))
    (w : γ → ℝ) (f : ℝ → ℝ) :
    ∑ σ ∈ S, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) - f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
      f (∑ τ ∈ S, w τ) - f 0 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨M, hMS, hMmax⟩ := hchain.exists_isGreatest S.finite_toSet hS
    rw [← Finset.add_sum_erase S _ hMS]
    have hM_le : (∑ τ ∈ S, if τ ≤ M then w τ else 0) = ∑ τ ∈ S, w τ :=
      Finset.sum_congr rfl fun τ hτ ↦ by simp [hMmax hτ]
    have hM_lt : (∑ τ ∈ S, if τ < M then w τ else 0) = ∑ τ ∈ S.erase M, w τ := by
      rw [← Finset.sum_erase_add S _ hMS]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun τ hτ ↦ by
        have hlt : τ < M := (hMmax (Finset.mem_erase.mp hτ).2).lt_of_ne (Finset.mem_erase.mp hτ).1
        simp only [hlt, ↓reduceIte]
    have hrest :
        ∑ σ ∈ S.erase M, (f (∑ τ ∈ S, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S, if τ < σ then w τ else 0)) =
          ∑ σ ∈ S.erase M, (f (∑ τ ∈ S.erase M, if τ ≤ σ then w τ else 0) -
            f (∑ τ ∈ S.erase M, if τ < σ then w τ else 0)) := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hσlt : σ < M := (hMmax (Finset.mem_erase.mp hσ).2).lt_of_ne (Finset.mem_erase.mp hσ).1
      have hle : ¬ M ≤ σ := not_le_of_gt hσlt
      have hlt : ¬ M < σ := not_lt_of_gt hσlt
      rw [← Finset.sum_erase_add S (fun τ ↦ if τ ≤ σ then w τ else 0) hMS,
        ← Finset.sum_erase_add S (fun τ ↦ if τ < σ then w τ else 0) hMS]
      simp only [hle, hlt, ↓reduceIte, add_zero]
    rw [hM_le, hM_lt, hrest]
    rcases (S.erase M).eq_empty_or_nonempty with hempty | hS'
    · simp [hempty]
    · rw [ih (S.erase M).card (hn ▸ Finset.card_erase_lt_of_mem hMS) (S.erase M) hS'
        (hchain.mono (Finset.erase_subset M S)) rfl]
      ring

private abbrev SdReal {α : Type*} (K : AbstractSimplicialComplex α) :=
  Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex)

variable {α : Type*} (K : AbstractSimplicialComplex α)

private def lowerMass (z' : SdReal K) (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.val.support, if τ < σ then z'.val τ else 0

private def leMass (z' : SdReal K) (σ : Face K) : ℝ := by
  classical
  exact ∑ τ ∈ z'.val.support, if τ ≤ σ then z'.val τ else 0

private def dWeight (z' : SdReal K) (σ : Face K) : ℝ :=
  2 * (min (1 / 2 : ℝ) (leMass K z' σ) - min (1 / 2 : ℝ) (lowerMass K z' σ))

private def cWeight (z' : SdReal K) (σ : Face K) : ℝ :=
  2 * (max (1 / 2 : ℝ) (leMass K z' σ) - max (1 / 2 : ℝ) (lowerMass K z' σ))

private lemma continuous_mass_sum [Finite (Face K)] (r : Face K → Face K → Prop)
    [DecidableRel r] (σ : Face K) :
    Continuous fun z' : SdReal K ↦ ∑ τ ∈ z'.val.support, if r τ σ then z'.val τ else 0 := by
  let : Fintype (Face K) := Fintype.ofFinite _
  have heq : (fun z' : SdReal K ↦ ∑ τ ∈ z'.val.support, if r τ σ then z'.val τ else 0) =
      fun z' : SdReal K ↦ ∑ τ : Face K, if r τ σ then z'.val τ else 0 := by
    funext z'
    exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
      simp [Finsupp.notMem_support_iff.mp hτ]
  rw [heq]
  refine continuous_finsetSum _ fun τ _ ↦ ?_
  by_cases h : r τ σ
  · have hc : Continuous fun z' : SdReal K ↦ z'.val τ :=
      (continuous_apply τ).comp (continuous_realization_coe _)
    simpa only [h, ↓reduceIte] using hc
  · simp only [h, ↓reduceIte]
    exact continuous_const

private lemma continuous_cWeight [Finite (Face K)] (σ : Face K) :
    Continuous fun z' ↦ cWeight K z' σ := by
  classical
  unfold cWeight leMass lowerMass
  exact continuous_const.mul ((continuous_const.max (continuous_mass_sum K (· ≤ ·) σ)).sub
    (continuous_const.max (continuous_mass_sum K (· < ·) σ)))

private lemma continuous_dWeight [Finite (Face K)] (σ : Face K) :
    Continuous fun z' ↦ dWeight K z' σ := by
  classical
  unfold dWeight leMass lowerMass
  exact continuous_const.mul ((continuous_const.min (continuous_mass_sum K (· ≤ ·) σ)).sub
    (continuous_const.min (continuous_mass_sum K (· < ·) σ)))

private lemma lowerMass_le_leMass (z' : SdReal K) (σ : Face K) :
    lowerMass K z' σ ≤ leMass K z' σ := by
  classical
  refine Finset.sum_le_sum fun τ _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 h1.le)
  · exact Realization.nonneg _ z' τ
  · exact le_rfl

private lemma dWeight_nonneg (z' : SdReal K) (σ : Face K) : 0 ≤ dWeight K z' σ := by
  have := min_le_min_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold dWeight
  linarith

private lemma cWeight_nonneg (z' : SdReal K) (σ : Face K) : 0 ≤ cWeight K z' σ := by
  have := max_le_max_left (1 / 2 : ℝ) (lowerMass_le_leMass K z' σ)
  unfold cWeight
  linarith

private lemma dWeight_add_cWeight (z' : SdReal K) (σ : Face K) :
    dWeight K z' σ + cWeight K z' σ = 2 * z'.val σ := by
  classical
  have hdiff : leMass K z' σ - lowerMass K z' σ = z'.val σ := by
    rw [leMass, lowerMass, ← Finset.sum_sub_distrib]
    by_cases hσ : σ ∈ z'.val.support
    · refine (Finset.sum_eq_single σ (fun τ _ hτσ ↦ ?_) (fun h ↦ absurd hσ h)).trans
        (by simp only [le_refl, lt_irrefl, ↓reduceIte, sub_zero])
      by_cases hlt : τ < σ
      · simp [hlt, hlt.le]
      · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hτσ)
        simp [hlt, hle]
    · rw [Finsupp.notMem_support_iff.mp hσ]
      exact Finset.sum_eq_zero fun τ hτ ↦ by
        have hne : τ ≠ σ := fun h ↦ hσ (h ▸ hτ)
        by_cases hlt : τ < σ
        · simp [hlt, hlt.le]
        · have hle : ¬ τ ≤ σ := fun h ↦ hlt (h.lt_of_ne hne)
          simp [hlt, hle]
  have ha := min_add_max (1 / 2 : ℝ) (lowerMass K z' σ)
  have hb := min_add_max (1 / 2 : ℝ) (leMass K z' σ)
  unfold dWeight cWeight
  linarith

private lemma weights_eq_zero_of_notMem_support (z' : SdReal K) {σ : Face K}
    (hσ : σ ∉ z'.val.support) : dWeight K z' σ = 0 ∧ cWeight K z' σ = 0 := by
  have hle := dWeight_add_cWeight K z' σ
  rw [Finsupp.notMem_support_iff.mp hσ, mul_zero] at hle
  exact ⟨by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ],
    by linarith [dWeight_nonneg K z' σ, cWeight_nonneg K z' σ]⟩

private lemma sum_dWeight_eq_one (z' : SdReal K) :
    ∑ σ ∈ z'.val.support, dWeight K z' σ = 1 := by
  classical
  obtain ⟨hne, hchain⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  have hsum_one : ∑ τ ∈ z'.val.support, z'.val τ = 1 := by
    simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
  calc ∑ σ ∈ z'.val.support, dWeight K z' σ
      = 2 * ∑ σ ∈ z'.val.support,
          (min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, if τ ≤ σ then z'.val τ else 0) -
            min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, if τ < σ then z'.val τ else 0)) := by
        rw [Finset.mul_sum]
        rfl
    _ = 2 * (min (1 / 2 : ℝ) (∑ τ ∈ z'.val.support, z'.val τ) - min (1 / 2 : ℝ) 0) := by
        rw [sum_chain_diff_eq z'.val.support hne hchain z'.val (min (1 / 2 : ℝ))]
    _ = 1 := by rw [hsum_one]; norm_num

private lemma sum_cWeight_eq_one (z' : SdReal K) :
    ∑ σ ∈ z'.val.support, cWeight K z' σ = 1 := by
  have htot : ∑ σ ∈ z'.val.support, (dWeight K z' σ + cWeight K z' σ) = 2 := by
    simp_rw [dWeight_add_cWeight, ← Finset.mul_sum]
    have h1 : ∑ σ ∈ z'.val.support, z'.val σ = 1 := by
      simpa [Finsupp.sum] using Realization.sum_eq_one _ z'
    rw [h1, mul_one]
  rw [Finset.sum_add_distrib, sum_dWeight_eq_one] at htot
  linarith

private lemma exists_dWeight_pos (z' : SdReal K) : ∃ τ : Face K, 0 < dWeight K z' τ := by
  by_contra hnone
  push Not at hnone
  linarith [sum_dWeight_eq_one K z', Finset.sum_eq_zero (s := z'.val.support)
    (f := fun τ ↦ dWeight K z' τ) fun τ _ ↦ le_antisymm (hnone τ) (dWeight_nonneg K z' τ)]

private lemma le_of_dWeight_pos_of_cWeight_pos (z' : SdReal K) {τ σ : Face K}
    (hτ : 0 < dWeight K z' τ) (hσ : 0 < cWeight K z' σ) : τ ≤ σ := by
  classical
  have hτ_supp : τ ∈ z'.val.support := by
    by_contra hnot
    exact hτ.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hσ_supp : σ ∈ z'.val.support := by
    by_contra hnot
    exact hσ.ne' (weights_eq_zero_of_notMem_support K z' hnot).2
  have ha : lowerMass K z' τ < 1 / 2 := by
    by_contra hge
    push Not at hge
    have h0 : dWeight K z' τ = 0 := by
      rw [dWeight, min_eq_left hge, min_eq_left (hge.trans (lowerMass_le_leMass K z' τ)),
        sub_self, mul_zero]
    linarith
  have hb : 1 / 2 < leMass K z' σ := by
    by_contra hle
    push Not at hle
    have h0 : cWeight K z' σ = 0 := by
      rw [cWeight, max_eq_left ((lowerMass_le_leMass K z' σ).trans hle), max_eq_left hle,
        sub_self, mul_zero]
    linarith
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2
  rcases hchain.total hτ_supp hσ_supp with h | h
  · exact h
  · rcases h.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hle_lower : leMass K z' σ ≤ lowerMass K z' τ := by
        rw [leMass, lowerMass]
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (h1.trans_lt hlt))
        · exact Realization.nonneg _ z' ρ
        · exact le_rfl
      linarith

private lemma mem_support_barycentricSubdivisionRealizationMap (z' : SdReal K)
    {τ : Face K} (hτ : τ ∈ z'.val.support) {v : α} (hv : v ∈ τ.val) :
    v ∈ (barycentricSubdivisionRealizationMap K z').val.support := by
  classical
  rw [Finsupp.mem_support_iff, barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_apply]
  have hle : ∀ σ ∈ z'.val.support,
      0 ≤ z'.val σ * (if v ∈ σ.val then (σ.val.card : ℝ)⁻¹ else 0) := fun σ _ ↦ by
    refine mul_nonneg (Realization.nonneg _ z' σ) ?_
    split_ifs <;> positivity
  have hpos : 0 < z'.val τ * (if v ∈ τ.val then (τ.val.card : ℝ)⁻¹ else 0) := by
    rw [ite_eq_left hv]
    have hcard : 0 < τ.val.card := Finset.card_pos.mpr ⟨v, hv⟩
    exact mul_pos (Realization.pos_of_mem_support _ z' hτ) (by positivity)
  exact (lt_of_lt_of_le hpos (Finset.single_le_sum hle hτ)).ne'

private lemma barycentricSubdivisionRealizationMap_comp_map {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f) (z' : SdReal K) :
    barycentricSubdivisionRealizationMap L
        ((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
          f).realizationMap z') =
      f.realizationMap (barycentricSubdivisionRealizationMap K z') := by
  classical
  apply Subtype.ext
  rw [barycentricSubdivisionRealizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    barycentricSubdivisionRealizationMap_val,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap,
    barycentricSubdivisionLinearMap_eq_linearCombination,
    barycentricSubdivisionLinearMap_eq_linearCombination]
  change Finsupp.linearCombination ℝ (faceBarycenter L)
      (Finsupp.mapDomain
        (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f) z'.val) =
    (Finsupp.lmapDomain ℝ ℝ f) (Finsupp.linearCombination ℝ (faceBarycenter K) z'.val)
  rw [Finsupp.linearCombination_mapDomain, LinearMap.map_finsupp_linearCombination]
  congr 1
  ext τ w
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    Finsupp.linearCombination_single, one_smul, Finsupp.lmapDomain_apply, faceBarycenter_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  by_cases hw : w ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hw
    rw [Finsupp.mapDomain_apply_of_injective hf, faceBarycenter_apply,
      Finset.card_image_of_injective _ hf]
    simp only [hf.mem_finset_image]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
    simp only [ite_eq_right_iff, Finset.mem_image]
    rintro ⟨u, _, hu⟩
    exact absurd ⟨u, hu⟩ hw

private lemma dWeight_mapDomain_of_injective {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f) (z' : SdReal K) (τ : Face K) :
    dWeight L
        ((TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
          f).realizationMap z')
        (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ) =
      dWeight K z' τ := by
  classical
  let g := TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f
  let wL := (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
    f).realizationMap z'
  have hg_inj : Function.Injective g := fun σ₁ σ₂ h ↦ Subtype.ext (Finset.image_injective hf
    (by simpa [g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] using
      congrArg Subtype.val h))
  have hg_le (σ₁ σ₂ : Face K) : g σ₁ ≤ g σ₂ ↔ σ₁ ≤ σ₂ := by
    change (g σ₁).val ⊆ (g σ₂).val ↔ σ₁.val ⊆ σ₂.val
    simp [g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
      Finset.image_subset_image_iff hf]
  have hg_lt (σ₁ σ₂ : Face K) : g σ₁ < g σ₂ ↔ σ₁ < σ₂ := by simp only [lt_iff_le_not_ge, hg_le]
  have hval_img (σ : Face K) : wL.val (g σ) = z'.val σ := by
    dsimp only [wL]
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap]
    exact Finsupp.mapDomain_apply_of_injective hg_inj z'.val σ
  have hwL_supp : wL.val.support = z'.val.support.image g := by
    simp [wL, g, TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_barycentricSubdivisionMap]
  have hlower : lowerMass L wL (g τ) = lowerMass K z' τ := by
    rw [lowerMass, lowerMass, hwL_supp, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [hg_lt σ τ, hval_img σ]
  have hle : leMass L wL (g τ) = leMass K z' τ := by
    rw [leMass, leMass, hwL_supp, Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [hg_le σ τ, hval_img σ]
  dsimp only [wL, g] at hlower hle
  rw [dWeight, dWeight, hlower, hle]

end SubdivisionWeights

section OpenHalfWeight

private def openHalfWeightFinsupp {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) : ActiveVert I U →₀ ℝ :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ τ ∈ z'.val.support, dWeight _ z' τ • faceBarycenter (finsetNerveComplex I U) τ

private lemma openHalfWeightFinsupp_apply {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) (j : ActiveVert I U) :
    let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
    openHalfWeightFinsupp I U y j =
      ∑ τ ∈ z'.val.support, dWeight _ z' τ * faceBarycenter (finsetNerveComplex I U) τ j := by
  simp only [openHalfWeightFinsupp, sum_apply, smul_apply, smul_eq_mul]

private lemma openHalfWeightFinsupp_mem_realization {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (y : Realization (finsetNerveComplex I U)) :
    openHalfWeightFinsupp I U y ∈ (standardGeometricComplex (finsetNerveComplex I U)).space := by
  classical
  have : Finite (ActiveVert I U) := finite_finsetNerve_vertices I U
  let : Fintype (ActiveVert I U) := Fintype.ofFinite _
  let K := finsetNerveComplex I U
  let z' := (barycentricSubdivisionRealizationHomeomorph K).symm y
  let D : Finset (Face K) := z'.val.support.filter fun τ ↦ 0 < dWeight K z' τ
  obtain ⟨τ₀, hτ₀⟩ := exists_dWeight_pos K z'
  have hτ₀_supp : τ₀ ∈ z'.val.support := by
    by_contra hnot
    exact hτ₀.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
  have hDne : D.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨hτ₀_supp, hτ₀⟩⟩
  have hDsub : D ⊆ z'.val.support := Finset.filter_subset _ _
  have hchain := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')).2.mono (Finset.coe_subset.mpr hDsub)
  obtain ⟨τ_max, _, hτ_max⟩ := hchain.exists_isGreatest D.finite_toSet hDne
  have hnonneg : ∀ j, 0 ≤ openHalfWeightFinsupp I U y j := fun j ↦ by
    rw [openHalfWeightFinsupp_apply]
    refine Finset.sum_nonneg fun τ _ ↦ mul_nonneg (dWeight_nonneg K z' τ) ?_
    rw [faceBarycenter_apply]
    split_ifs <;> positivity
  have hsum : (openHalfWeightFinsupp I U y).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    simp_rw [openHalfWeightFinsupp_apply]
    rw [Finset.sum_comm]
    have hface (τ : Face K) : ∑ j : ActiveVert I U, faceBarycenter K τ j = 1 := by
      simp_rw [faceBarycenter_apply]
      rw [@Finset.sum_ite_mem _ ℝ _ (Classical.decEq _) Finset.univ τ.val,
        @Finset.univ_inter _ _ (Classical.decEq _) _, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
        (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem τ.property)).ne')
    calc ∑ τ ∈ z'.val.support, ∑ j, dWeight K z' τ * faceBarycenter K τ j
        = ∑ τ ∈ z'.val.support, dWeight K z' τ * ∑ j, faceBarycenter K τ j :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ τ ∈ z'.val.support, dWeight K z' τ := by simp_rw [hface, mul_one]
      _ = 1 := sum_dWeight_eq_one K z'
  have hsupp_sub : (openHalfWeightFinsupp I U y).support ⊆ τ_max.val := fun j hj ↦ by
    rw [Finsupp.mem_support_iff, openHalfWeightFinsupp_apply] at hj
    by_contra hjnot
    apply hj
    refine Finset.sum_eq_zero fun τ hτsupp ↦ ?_
    by_cases hτD : τ ∈ D
    · simp [faceBarycenter_apply, show j ∉ τ.val from fun hm ↦ hjnot ((hτ_max hτD) hm)]
    · rw [le_antisymm (not_lt.mp fun hc ↦ hτD (Finset.mem_filter.mpr ⟨hτsupp, hc⟩))
        (dWeight_nonneg K z' τ), zero_mul]
  refine mem_realization_iff.mpr ⟨τ_max.val, τ_max.property, ?_⟩
  have hsim := mem_standardSimplex_iff.mpr ⟨hnonneg, hsum, hsupp_sub⟩
  convert hsim using 2
  convert Finset.coe_image

private def openHalfWeightMap {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] :
    C(Realization (finsetNerveComplex I U), Realization (finsetNerveComplex I U)) where
  toFun y := ⟨openHalfWeightFinsupp I U y, openHalfWeightFinsupp_mem_realization I U y⟩
  continuous_toFun := by
    let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
    refine continuous_to_realization_of_finite_faces (finite_faces_finsetNerveComplex I U)
      fun j ↦ ?_
    have heq : (fun y ↦ (openHalfWeightFinsupp I U y) j) = fun y ↦
        ∑ τ : Face (finsetNerveComplex I U), dWeight _
          ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ *
            faceBarycenter (finsetNerveComplex I U) τ j := by
      funext y
      rw [openHalfWeightFinsupp_apply]
      exact Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ by
        rw [(weights_eq_zero_of_notMem_support _ _ hτ).1, zero_mul]
    rw [heq]
    exact continuous_finsetSum _ fun τ _ ↦ ((continuous_dWeight (finsetNerveComplex I U) τ).comp
      (barycentricSubdivisionRealizationHomeomorph
        (finsetNerveComplex I U)).symm.continuous).mul continuous_const

private lemma support_openHalfWeightMap_subset_self {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    [Finite (Face (finsetNerveComplex I U))] (y : Realization (finsetNerveComplex I U)) :
    (openHalfWeightMap I U y).val.support ⊆ y.val.support := by
  classical
  let K := finsetNerveComplex I U
  let h := barycentricSubdivisionRealizationHomeomorph K
  let z' := h.symm y
  have hsupp := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
    (support_mem _ z')
  obtain ⟨σ_max, hσ_max_supp, hσ_max⟩ :=
    hsupp.2.exists_isGreatest z'.val.support.finite_toSet hsupp.1
  have hysupp : y.val.support = σ_max.val := by
    have heq : barycentricSubdivisionRealizationMap K z' = y := by
      rw [← barycentricSubdivisionRealizationHomeomorph_apply, h.apply_symm_apply y]
    rw [← heq, barycentricSubdivisionRealizationMap_val]
    exact support_barycentricSubdivisionLinearMap_eq_greatest K (Realization.nonneg _ z')
      hσ_max_supp hσ_max
  rw [hysupp]
  intro j hj
  rw [Finsupp.mem_support_iff] at hj
  change openHalfWeightFinsupp I U y j ≠ 0 at hj
  rw [openHalfWeightFinsupp_apply] at hj
  by_contra hjnot
  apply hj
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  simp [faceBarycenter_apply, show j ∉ τ.val from fun hm ↦ hjnot ((hσ_max hτ) hm)]

end OpenHalfWeight

section OpenInverse

private def openFaceWitness {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U)) : V :=
  Classical.choose (mem_finsetNerveComplex_iff.mp σ.property).2

private lemma openFaceWitness_mem {ι V : Type*} (I : Finset ι) (U : ι → Set V)
    (σ : Face (finsetNerveComplex I U))
    {j : ActiveVert I U} (hj : j ∈ σ.val) : openFaceWitness I U σ ∈ U j.val :=
  Set.mem_iInter₂.mp (Classical.choose_spec (mem_finsetNerveComplex_iff.mp σ.property).2) j hj

variable {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (I : Finset ι) (U : ι → Set V)

private def openInverseAmbient (y : Realization (finsetNerveComplex I U)) : V :=
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  ∑ σ ∈ z'.val.support, cWeight _ z' σ • openFaceWitness I U σ

private lemma continuous_openInverseAmbient
    [Finite (Face (finsetNerveComplex I U))] : Continuous (openInverseAmbient I U) := by
  let : Fintype (Face (finsetNerveComplex I U)) := Fintype.ofFinite _
  have heq : openInverseAmbient I U = fun y ↦ ∑ σ : Face (finsetNerveComplex I U),
      cWeight _ ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) σ •
        openFaceWitness I U σ := by
    funext y
    exact Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ ↦ by
      rw [(weights_eq_zero_of_notMem_support _ _ hσ).2, zero_smul]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦ ((continuous_cWeight (finsetNerveComplex I U) σ).comp
    (barycentricSubdivisionRealizationHomeomorph
      (finsetNerveComplex I U)).symm.continuous).smul continuous_const

private lemma openInverseAmbient_mem_iInter_of_dWeight_pos
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) (y : Realization (finsetNerveComplex I U))
    {τ : Face (finsetNerveComplex I U)} (hτ : 0 < dWeight _
      ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ)
    {j : ActiveVert I U} (hj : j ∈ τ.val) : openInverseAmbient I U y ∈ U j.val := by
  classical
  let z' := (barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y
  let S : Finset (Face (finsetNerveComplex I U)) := z'.val.support.filter fun σ ↦ 0 < cWeight _ z' σ
  have hzero_c {σ} (hσ : σ ∉ S) (hsupp : σ ∈ z'.val.support) : cWeight _ z' σ = 0 :=
    le_antisymm (not_lt.mp (fun hc ↦ hσ (Finset.mem_filter.mpr ⟨hsupp, hc⟩)))
      (cWeight_nonneg _ z' σ)
  have hrewrite : openInverseAmbient I U y = ∑ σ ∈ S, cWeight _ z' σ • openFaceWitness I U σ := by
    rw [openInverseAmbient]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ by
      rw [hzero_c hσ hsupp, zero_smul]).symm
  have hsum : ∑ σ ∈ S, cWeight _ z' σ = 1 := by
    rw [← sum_cWeight_eq_one (finsetNerveComplex I U) z']
    exact Finset.sum_subset (Finset.filter_subset _ _) fun σ hsupp hσ ↦ hzero_c hσ hsupp
  rw [hrewrite]
  exact (hU_conv j.val (mem_vertices_finsetNerve_iff.mp j.property).1).sum_mem
    (fun σ _ ↦ cWeight_nonneg _ z' σ) hsum fun σ hσ ↦ openFaceWitness_mem I U σ
      (le_of_dWeight_pos_of_cWeight_pos _ z' hτ (Finset.mem_filter.mp hσ).2 hj)

private lemma openInverseAmbient_mem_biUnion (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (y : Realization (finsetNerveComplex I U)) : openInverseAmbient I U y ∈ ⋃ i ∈ I, U i := by
  obtain ⟨τ, hτ⟩ := exists_dWeight_pos (finsetNerveComplex I U)
    ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y)
  obtain ⟨j, hj⟩ := (mem_finsetNerveComplex_iff.mp τ.property).1
  exact Set.mem_biUnion (mem_vertices_finsetNerve_iff.mp j.property).1
    (openInverseAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ hj)

private def openInverseNerveMap [Finite (Face (finsetNerveComplex I U))]
    (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    C(Realization (finsetNerveComplex I U), ↥(⋃ i ∈ I, U i)) where
  toFun y := ⟨openInverseAmbient I U y, openInverseAmbient_mem_biUnion I U hU_conv y⟩
  continuous_toFun := (continuous_openInverseAmbient I U).subtype_mk _

private lemma support_openHalfWeightMap_subset_openConvexNerveMap
    [Finite (Face (finsetNerveComplex I U))]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (y : Realization (finsetNerveComplex I U)) :
    (openHalfWeightMap I U y).val.support ⊆
      (openConvexNerveMap I U hU_open (openInverseNerveMap I U hU_conv y)).val.support := by
  intro j hj
  rw [Finsupp.mem_support_iff] at hj
  change openHalfWeightFinsupp I U y j ≠ 0 at hj
  rw [openHalfWeightFinsupp_apply] at hj
  have hex : ∃ τ : Face (finsetNerveComplex I U), 0 < dWeight _
      ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ ∧
        j ∈ τ.val := by
    by_contra hnone
    push Not at hnone
    apply hj
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    by_cases hτ : 0 < dWeight _
        ((barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)).symm y) τ
    · simp [faceBarycenter_apply, hnone τ hτ]
    · rw [le_antisymm (not_lt.mp hτ) (dWeight_nonneg _ _ τ), zero_mul]
  obtain ⟨τ, hτ, hjτ⟩ := hex
  exact mem_support_openConvexNerveMap_of_mem I U hU_open (openInverseNerveMap I U hU_conv y)
    (openInverseAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ hjτ)

private lemma openHomotopyInverseLeft [Finite (Face (finsetNerveComplex I U))]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ((openInverseNerveMap I U hU_conv).comp (openConvexNerveMap I U hU_open)).Homotopic
      (ContinuousMap.id ↥(⋃ i ∈ I, U i)) := by
  refine ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (openInverseNerveMap I U hU_conv
        (openConvexNerveMap I U hU_open p.2)).val + (p.1 : ℝ) • p.2.val, by
      let K := finsetNerveComplex I U
      let h := barycentricSubdivisionRealizationHomeomorph K
      let y := openConvexNerveMap I U hU_open p.2
      let z' := h.symm y
      obtain ⟨τ, hτ⟩ := exists_dWeight_pos K z'
      have hτ_supp : τ ∈ z'.val.support := by
        by_contra hnot
        exact hτ.ne' (weights_eq_zero_of_notMem_support K z' hnot).1
      obtain ⟨j, hj⟩ := (mem_finsetNerveComplex_iff.mp τ.property).1
      have hinv := openInverseAmbient_mem_iInter_of_dWeight_pos I U hU_conv y hτ hj
      have hj_supp : j ∈ y.val.support := by
        have heq : barycentricSubdivisionRealizationMap K z' = y := by
          rw [← barycentricSubdivisionRealizationHomeomorph_apply, h.apply_symm_apply y]
        rw [← heq]
        exact mem_support_barycentricSubdivisionRealizationMap K z' hτ_supp hj
      have hxp := (mem_support_openConvexNerveMap_iff I U hU_open p.2 j).mp hj_supp
      have hjI := (mem_vertices_finsetNerve_iff.mp j.property).1
      exact Set.mem_biUnion hjI
        (hU_conv j.val hjI hinv hxp (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring))⟩
    continuous_toFun := by
      have ht : Continuous (fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ (p.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hf := (continuous_openInverseAmbient I U).comp
        ((openConvexNerveMap I U hU_open).continuous.comp
          (continuous_snd : Continuous fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ p.2))
      have hx : Continuous (fun p : unitInterval × ↥(⋃ i ∈ I, U i) ↦ (p.2 : V)) :=
        continuous_subtypeVal.comp continuous_snd
      exact (((continuous_const.sub ht).smul hf).add (ht.smul hx)).subtype_mk _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp)
  }⟩

private lemma openHomotopyInverseRight [Finite (Face (finsetNerveComplex I U))]
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ((openConvexNerveMap I U hU_open).comp (openInverseNerveMap I U hU_conv)).Homotopic
      (ContinuousMap.id (Realization (finsetNerveComplex I U))) := by
  let K := finsetNerveComplex I U
  let hfin := finite_faces_finsetNerveComplex I U
  let h1 : ((openConvexNerveMap I U hU_open).comp (openInverseNerveMap I U hU_conv)).Homotopic
      (openHalfWeightMap I U) := ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) •
        (openConvexNerveMap I U hU_open (openInverseNerveMap I U hU_conv p.2)).val +
        (p.1 : ℝ) • (openHalfWeightMap I U p.2).val,
      lineMap_realization_mem_of_subset K (support_mem K _) Subset.rfl
        (support_openHalfWeightMap_subset_openConvexNerveMap I U hU_open hU_conv p.2) p.1⟩
    continuous_toFun := continuous_lineMap_realization hfin
      ((openConvexNerveMap I U hU_open).comp (openInverseNerveMap I U hU_conv))
      (openHalfWeightMap I U)
      ((openConvexNerveMap I U hU_open).continuous.comp
        (openInverseNerveMap I U hU_conv).continuous)
      (openHalfWeightMap I U).continuous _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp)
  }⟩
  let h2 : (openHalfWeightMap I U).Homotopic (ContinuousMap.id (Realization K)) := ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (openHalfWeightMap I U p.2).val + (p.1 : ℝ) • p.2.val,
      lineMap_realization_mem_of_subset K (support_mem K p.2)
        (support_openHalfWeightMap_subset_self I U p.2) Subset.rfl p.1⟩
    continuous_toFun := continuous_lineMap_realization hfin
      (openHalfWeightMap I U) (ContinuousMap.id (Realization K))
      (openHalfWeightMap I U).continuous continuous_id _
    map_zero_left := fun _ ↦ Subtype.ext (by simp)
    map_one_left := fun _ ↦ Subtype.ext (by simp; rfl)
  }⟩
  exact h1.trans h2

end OpenInverse

section FinsetOpenTheorems

variable {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The Open Convex Cover Homotopy Nerve Theorem.** For any finite family `{U i}_{i ∈ I}` of
open convex subsets of a real seminormed vector space `V` (allowing empty and unbounded members),
`openConvexNerveMap I U hU_open` is a homotopy equivalence between `⋃ i ∈ I, U i` and
`Realization (finsetNerveComplex I U)`. -/
def openConvexNerveHomotopyEquiv (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(⋃ i ∈ I, U i) (Realization (finsetNerveComplex I U)) := by
  have : Finite (Face (finsetNerveComplex I U)) := (finite_faces_finsetNerveComplex I U).to_subtype
  exact
    { toFun := openConvexNerveMap I U hU_open
      invFun := openInverseNerveMap I U hU_conv
      left_inv := openHomotopyInverseLeft I U hU_open hU_conv
      right_inv := openHomotopyInverseRight I U hU_open hU_conv }

/-- The forward map of `openConvexNerveHomotopyEquiv` is `openConvexNerveMap`. -/
@[simp]
theorem openConvexNerveHomotopyEquiv_toFun (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i)) :
    (openConvexNerveHomotopyEquiv I U hU_open hU_conv).toFun =
      openConvexNerveMap I U hU_open :=
  DFunLike.ext _ _ fun _ ↦ rfl

/-- **Functoriality of the Open Convex Cover Nerve Theorem.** Whenever `I ⊆ J` and `U i ⊆ W i` for
all `i ∈ I`, where `{U i}_{i ∈ I}` and `{W j}_{j ∈ J}` are finite open convex families in `V`, the
diagram formed by `openConvexNerveMap`, the subspace inclusion `⋃ i ∈ I, U i ↪ ⋃ j ∈ J, W j`, and
the realized nerve inclusion commutes up to homotopy. -/
theorem openConvexNerve_functorial [DecidableEq ι] {I J : Finset ι} {U W : ι → Set V}
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_open : ∀ j ∈ J, IsOpen (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) :
    ((finsetNerveComplexInclusion hIJ hUW).realizationMap.comp
        (openConvexNerveMap I U hU_open)).Homotopic
      ((openConvexNerveMap J W hW_open).comp (ContinuousMap.inclusion (Set.iUnion₂_subset
        fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))) := by
  have : Finite (Face (finsetNerveComplex I U)) := (finite_faces_finsetNerveComplex I U).to_subtype
  have : Finite (Face (finsetNerveComplex J W)) := (finite_faces_finsetNerveComplex J W).to_subtype
  let ρU := openConvexNerveMap I U hU_open
  let ρW := openConvexNerveMap J W hW_open
  let φU := openInverseNerveMap I U hU_conv
  let φW := openInverseNerveMap J W hW_conv
  let inclXY := ContinuousMap.inclusion
    (Set.iUnion₂_subset fun i hi ↦ (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi)))
  let f := finsetNerveComplexInclusion hIJ hUW
  let inclNerve := f.realizationMap
  have hphi_comm : (inclXY.comp φU).Homotopic (φW.comp inclNerve) := by
    refine ⟨{
      toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • (inclXY (φU p.2)).val +
          (p.1 : ℝ) • (φW (inclNerve p.2)).val, by
        let hU := barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex I U)
        let hW := barycentricSubdivisionRealizationHomeomorph (finsetNerveComplex J W)
        let z' := hU.symm p.2
        obtain ⟨τ₀, hτ₀⟩ := exists_dWeight_pos (finsetNerveComplex I U) z'
        obtain ⟨i₀, hi₀⟩ := (mem_finsetNerveComplex_iff.mp τ₀.property).1
        have hi₀I := (mem_vertices_finsetNerve_iff.mp i₀.property).1
        have hW_mem1 : (inclXY (φU p.2)).val ∈ W i₀.val := hUW i₀.val hi₀I
          (openInverseAmbient_mem_iInter_of_dWeight_pos I U hU_conv p.2 hτ₀ hi₀)
        have hzW : hW.symm (inclNerve p.2) =
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.barycentricSubdivisionMap
              f).realizationMap z' := by
          apply hW.injective
          have h1 : hW (hW.symm (inclNerve p.2)) = inclNerve p.2 := hW.apply_symm_apply _
          have h2 : hU z' = p.2 := hU.apply_symm_apply _
          rw [h1, barycentricSubdivisionRealizationHomeomorph_apply,
            barycentricSubdivisionRealizationMap_comp_map f
              (finsetNerveComplexInclusion_injective hIJ hUW) z',
            ← barycentricSubdivisionRealizationHomeomorph_apply, h2]
        have hτ₀W : 0 < dWeight _ (hW.symm (inclNerve p.2))
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ₀) := by
          rw [hzW, dWeight_mapDomain_of_injective f (finsetNerveComplexInclusion_injective hIJ hUW)]
          exact hτ₀
        have hi₀W : f i₀ ∈
            (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.faceOrderHom f τ₀).val := by
          rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
          exact Finset.mem_image_of_mem f hi₀
        have hW_mem2 : (φW (inclNerve p.2)).val ∈ W i₀.val := by
          dsimp only [φW, f, openInverseNerveMap]
          rw [← finsetNerveComplexInclusion_apply_val hIJ hUW i₀]
          exact openInverseAmbient_mem_iInter_of_dWeight_pos J W hW_conv (inclNerve p.2) hτ₀W hi₀W
        exact Set.mem_biUnion (hIJ hi₀I)
          (hW_conv i₀.val (hIJ hi₀I) hW_mem1 hW_mem2
              (sub_nonneg.mpr p.1.property.2) p.1.property.1 (by ring))⟩
      continuous_toFun := by
        have ht : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (p.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
        have ha : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (inclXY (φU p.2) : V)) :=
          (continuous_subtypeVal.comp (inclXY.comp φU).continuous).comp continuous_snd
        have hb : Continuous (fun p : unitInterval × Realization (finsetNerveComplex I U) ↦
            (φW (inclNerve p.2) : V)) :=
          (continuous_subtypeVal.comp (φW.comp inclNerve).continuous).comp continuous_snd
        exact (((continuous_const.sub ht).smul ha).add (ht.smul hb)).subtype_mk _
      map_zero_left := fun _ ↦ Subtype.ext (by simp)
      map_one_left := fun _ ↦ Subtype.ext (by simp)
    }⟩
  have h1 : (inclNerve.comp ρU).Homotopic ((ρW.comp φW).comp (inclNerve.comp ρU)) := by
    simpa only [ContinuousMap.id_comp] using
      (openHomotopyInverseRight J W hW_open hW_conv).symm.comp
        (ContinuousMap.Homotopic.refl (inclNerve.comp ρU))
  have h2 : ((ρW.comp φW).comp (inclNerve.comp ρU)).Homotopic
      ((ρW.comp inclXY).comp (φU.comp ρU)) := by
    simpa only [ContinuousMap.comp_assoc] using (ContinuousMap.Homotopic.refl ρW).comp
      (hphi_comm.symm.comp (ContinuousMap.Homotopic.refl ρU))
  have h3 : ((ρW.comp inclXY).comp (φU.comp ρU)).Homotopic (ρW.comp inclXY) := by
    simpa only [ContinuousMap.comp_id] using (ContinuousMap.Homotopic.refl (ρW.comp inclXY)).comp
      (openHomotopyInverseLeft I U hU_open hU_conv)
  exact (h1.trans h2).trans h3

end FinsetOpenTheorems

section FiniteNerveOpen

section NerveOpenMap

variable {ι V : Type*} [PseudoMetricSpace V]

/-- Canonical distance-to-complement nerve map `↥(⋃ i, U i) → Realization (nerve U hU)` for a
finite family `U : ι → Set V` of nonempty open subsets. -/
def nerveOpenConvexMap [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_open : ∀ i, IsOpen (U i)) : C(↥(⋃ i, U i), Realization (nerve U hU)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let e := finsetNerveComplexUnivHomeomorph U hU
  exact (ContinuousMap.mk e e.continuous).comp
    ((openConvexNerveMap Finset.univ U fun i _ ↦ hU_open i).comp
      (ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp : (⋃ i ∈ (Finset.univ : Finset ι),
        U i) = ⋃ i, U i)).symm (Homeomorph.setCongr _).symm.continuous))

/-- Every barycentric coordinate of `nerveOpenConvexMap U hU hU_open x` is nonnegative. -/
theorem nerveOpenConvexMap_apply_nonneg [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_open : ∀ i, IsOpen (U i)) (x : ↥(⋃ i, U i)) (i : ι) :
    0 ≤ (nerveOpenConvexMap U hU hU_open x).val i :=
  Realization.nonneg _ _ _

/-- An index `i` lies in the support of `nerveOpenConvexMap U hU hU_open x` if and only if
`x.1 ∈ U i`. -/
@[grind =]
theorem mem_support_nerveOpenConvexMap_iff [Finite ι] (U : ι → Set V)
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (x : ↥(⋃ i, U i)) (i : ι) :
    i ∈ (nerveOpenConvexMap U hU hU_open x).val.support ↔ x.val ∈ U i := by
  let : Fintype ι := Fintype.ofFinite ι
  have hi_vert : i ∈ (PreAbstractSimplicialComplex.finsetNerve Finset.univ U).vertices :=
    PreAbstractSimplicialComplex.mem_vertices.mpr
      (PreAbstractSimplicialComplex.mem_finsetNerve_iff.mpr ⟨Finset.singleton_nonempty i,
        Finset.subset_univ _,
        let ⟨z, hz⟩ := hU i
        ⟨z, mem_iInter₂.mpr fun _ hj ↦ (Finset.mem_singleton.mp hj) ▸ hz⟩⟩)
  let j : (PreAbstractSimplicialComplex.finsetNerve Finset.univ U).vertices := ⟨i, hi_vert⟩
  let hEq : (⋃ i ∈ (Finset.univ : Finset ι), U i) = ⋃ i, U i := by ext z; simp
  let x' : ↥(⋃ i ∈ (Finset.univ : Finset ι), U i) := (Homeomorph.setCongr hEq).symm x
  have hx' : x'.val = x.val := rfl
  let y := openConvexNerveMap Finset.univ U (fun i _ ↦ hU_open i) x'
  have hy : (nerveOpenConvexMap U hU hU_open x).val = Finsupp.mapDomain Subtype.val y.val := by
    rw [nerveOpenConvexMap]
    dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact finsetNerveComplexUnivHomeomorph_apply_val U hU _
  have hcoord : (Finsupp.mapDomain Subtype.val y.val) j.val = y.val j :=
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective y.val j
  rw [Finsupp.mem_support_iff, hy]
  change (Finsupp.mapDomain Subtype.val y.val) j.val ≠ 0 ↔ x.val ∈ U i
  rw [hcoord, ← Finsupp.mem_support_iff, mem_support_openConvexNerveMap_iff, hx']

/-- The `i`-th barycentric coordinate of `nerveOpenConvexMap U hU hU_open x` is strictly positive
if and only if `x.1 ∈ U i`. -/
theorem nerveOpenConvexMap_apply_pos_iff [Finite ι] (U : ι → Set V)
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (x : ↥(⋃ i, U i)) (i : ι) :
    0 < (nerveOpenConvexMap U hU hU_open x).val i ↔ x.val ∈ U i := by
  rw [← mem_support_nerveOpenConvexMap_iff U hU hU_open x i, Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.ne', fun h ↦ (nerveOpenConvexMap_apply_nonneg U hU hU_open x i).lt_of_ne' h⟩

end NerveOpenMap

variable {ι V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Open Convex Cover Nerve Theorem for `AbstractSimplicialComplex.nerve`.** -/
def nerveOpenConvexHomotopyEquiv [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i)) :
    ContinuousMap.HomotopyEquiv ↥(⋃ i, U i) (Realization (nerve U hU)) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact (Homeomorph.setCongr (by ext x; simp : (⋃ i ∈ (Finset.univ : Finset ι),
      U i) = ⋃ i, U i)).symm.toHomotopyEquiv.trans
    ((openConvexNerveHomotopyEquiv Finset.univ U (fun i _ ↦ hU_open i)
      (fun i _ ↦ hU_conv i)).trans (finsetNerveComplexUnivHomeomorph U hU).toHomotopyEquiv)

@[simp]
theorem nerveOpenConvexHomotopyEquiv_toFun [Finite ι] (U : ι → Set V)
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i))
    (hU_conv : ∀ i, Convex ℝ (U i)) :
    (nerveOpenConvexHomotopyEquiv U hU hU_open hU_conv).toFun =
      nerveOpenConvexMap U hU hU_open := by
  rw [nerveOpenConvexHomotopyEquiv, nerveOpenConvexMap]
  ext x
  dsimp only [ContinuousMap.HomotopyEquiv.trans, Homeomorph.toHomotopyEquiv]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap,
    openConvexNerveHomotopyEquiv_toFun]

/-- **Functoriality for `AbstractSimplicialComplex.nerve` (order-level inclusion).** -/
theorem nerve_openConvex_functorial_le [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) :
    ((ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp
        (nerveOpenConvexMap U hU hU_open)).Homotopic
      ((nerveOpenConvexMap W hW hW_open).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hbase := openConvexNerve_functorial (I := (Finset.univ : Finset ι)) (J := Finset.univ)
    (fun i _ ↦ hU_open i) (fun i _ ↦ hU_conv i)
    (fun i _ ↦ hW_open i) (fun i _ ↦ hW_conv i) Subset.rfl (fun i _ ↦ hUW i)
  let hU_univ : C(↥(⋃ i, U i), ↥(⋃ i ∈ (Finset.univ : Finset ι), U i)) :=
    ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp)).symm
      (Homeomorph.setCongr _).symm.continuous
  let hW_univ : C(↥(⋃ i, W i), ↥(⋃ i ∈ (Finset.univ : Finset ι), W i)) :=
    ContinuousMap.mk (Homeomorph.setCongr (by ext x; simp)).symm
      (Homeomorph.setCongr _).symm.continuous
  let eU := ContinuousMap.mk (finsetNerveComplexUnivHomeomorph U hU)
    (finsetNerveComplexUnivHomeomorph U hU).continuous
  let eW := ContinuousMap.mk (finsetNerveComplexUnivHomeomorph W hW)
    (finsetNerveComplexUnivHomeomorph W hW).continuous
  have h1 : (ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp eU =
      eW.comp (finsetNerveComplexInclusion (Subset.rfl : Finset.univ ⊆ Finset.univ)
        (fun i _ ↦ hUW i)).realizationMap := by
    apply ContinuousMap.ext
    intro x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.coe_mk, ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion
        (nerve_mono hU hW hUW)]
    exact finsetNerveComplexUnivHomeomorph_naturality hU hW hUW x
  have hlhs : ((ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _)).comp
        (nerveOpenConvexMap U hU hU_open)) =
      eW.comp (((finsetNerveComplexInclusion (Subset.rfl : Finset.univ ⊆ Finset.univ)
        (fun i _ ↦ hUW i)).realizationMap.comp
          (openConvexNerveMap Finset.univ U fun i _ ↦ hU_open i)).comp hU_univ) := by
    rw [nerveOpenConvexMap, ← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc]
    erw [h1]
    simp only [ContinuousMap.comp_assoc]
    rfl
  have hrhs : (nerveOpenConvexMap W hW hW_open).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW)) =
      eW.comp ((openConvexNerveMap Finset.univ W fun i _ ↦ hW_open i).comp
        ((ContinuousMap.inclusion (Set.iUnion₂_subset fun i _ ↦
          (hUW i).trans (Set.subset_biUnion_of_mem (Finset.mem_univ i)))).comp hU_univ)) := by
    rw [nerveOpenConvexMap, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]
    rfl
  rw [hlhs, hrhs]
  exact (ContinuousMap.Homotopic.refl eW).comp (hbase.comp (ContinuousMap.Homotopic.refl hU_univ))

/-- **Functoriality for `AbstractSimplicialComplex.nerve` (`nerveInclusion`).** -/
theorem nerve_openConvex_functorial [DecidableEq ι] [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) :
    ((nerveInclusion hU hW hUW).realizationMap.comp
        (nerveOpenConvexMap U hU hU_open)).Homotopic
      ((nerveOpenConvexMap W hW hW_open).comp
        (ContinuousMap.inclusion (Set.iUnion_mono hUW))) := by
  have heq : (nerveInclusion hU hW hUW).realizationMap =
      ContinuousMap.mk (AbstractSimplicialComplex.realizationMap (nerve_mono hU hW hUW))
        (AbstractSimplicialComplex.continuous_realizationMap _) := by
    apply ContinuousMap.ext
    intro x
    exact congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion
      (nerve_mono hU hW hUW)) x
  rw [heq]
  exact nerve_openConvex_functorial_le hU hU_open hU_conv hW hW_open hW_conv hUW

end FiniteNerveOpen

section OpenSingularHomology

universe u v w

variable {ι V : Type u} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Homological Open Convex Cover Nerve Theorem.** `openConvexNerveMap I U hU_open` induces
an isomorphism on degree-`n` singular homology with coefficients in `R : C`. -/
def openConvexNerveHomologyIso (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(⋃ i ∈ I, U i)) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (Realization (finsetNerveComplex I U))) :=
  (openConvexNerveHomotopyEquiv I U hU_open hU_conv).singularHomologyIso R n

@[simp]
theorem openConvexNerveHomologyIso_hom (I : Finset ι) (U : ι → Set V)
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    (openConvexNerveHomologyIso I U hU_open hU_conv C R n).hom =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (openConvexNerveMap I U hU_open)) := by
  rw [openConvexNerveHomologyIso, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    openConvexNerveHomotopyEquiv_toFun]

/-- **Naturality of `openConvexNerveHomologyIso`** under `I ⊆ J` and `∀ i ∈ I, U i ⊆ W i`. -/
@[reassoc]
theorem openConvexNerveHomologyIso_hom_naturality [DecidableEq ι]
    {I J : Finset ι} {U W : ι → Set V}
    (hU_open : ∀ i ∈ I, IsOpen (U i)) (hU_conv : ∀ i ∈ I, Convex ℝ (U i))
    (hW_open : ∀ j ∈ J, IsOpen (W j)) (hW_conv : ∀ j ∈ J, Convex ℝ (W j))
    (hIJ : I ⊆ J) (hUW : ∀ i ∈ I, U i ⊆ W i) (C : Type w) [Category.{v} C] [HasCoproducts.{u} C]
    [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.iUnion₂_subset fun i hi ↦
            (hUW i hi).trans (Set.subset_biUnion_of_mem (hIJ hi))))) ≫
        (openConvexNerveHomologyIso J W hW_open hW_conv C R n).hom =
      (openConvexNerveHomologyIso I U hU_open hU_conv C R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (finsetNerveComplexInclusion hIJ hUW).realizationMap) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C n).obj R
  rw [openConvexNerveHomologyIso_hom, openConvexNerveHomologyIso_hom,
    ← F.map_comp, ← F.map_comp]
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (openConvexNerve_functorial hU_open hU_conv hW_open hW_conv hIJ hUW).some R n).symm

/-- **Homological Nerve Isomorphism for `AbstractSimplicialComplex.nerve`** (open convex
families). -/
def nerveOpenConvexHomologyIso [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj (TopCat.of ↥(⋃ i, U i)) ≅
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj
        (TopCat.of (Realization (nerve U hU))) :=
  (nerveOpenConvexHomotopyEquiv U hU hU_open hU_conv).singularHomologyIso R n

@[simp]
theorem nerveOpenConvexHomologyIso_hom [Finite ι] (U : ι → Set V) (hU : ∀ i, (U i).Nonempty)
    (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    (nerveOpenConvexHomologyIso U hU hU_open hU_conv C R n).hom =
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (nerveOpenConvexMap U hU hU_open)) := by
  rw [nerveOpenConvexHomologyIso, ContinuousMap.HomotopyEquiv.singularHomologyIso_hom,
    nerveOpenConvexHomotopyEquiv_toFun]

/-- **Naturality of `nerveOpenConvexHomologyIso` under pointwise inclusions `U i ⊆ W i`.** -/
@[reassoc]
theorem nerveOpenConvexHomologyIso_hom_naturality [DecidableEq ι] [Finite ι]
    {U W : ι → Set V} (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i))
    (hU_conv : ∀ i, Convex ℝ (U i)) (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i))
    (hW_conv : ∀ i, Convex ℝ (W i)) (hUW : ∀ i, U i ⊆ W i) (C : Type w) [Category.{v} C]
    [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.iUnion_mono hUW))) ≫
        (nerveOpenConvexHomologyIso W hW hW_open hW_conv C R n).hom =
      (nerveOpenConvexHomologyIso U hU hU_open hU_conv C R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
          (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap) := by
  let F := (AlgebraicTopology.singularHomologyFunctor C n).obj R
  rw [nerveOpenConvexHomologyIso_hom, nerveOpenConvexHomologyIso_hom,
    ← F.map_comp, ← F.map_comp]
  exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (nerve_openConvex_functorial hU hU_open hU_conv hW hW_open hW_conv hUW).some R n).symm

/-- If `⋃ i, U i ↪ ⋃ i, W i` induces a degree-`n` homology isomorphism for finite nonempty open
convex families, then so does `(nerveInclusion hU hW hUW).realizationMap`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_openConvex_isIso
    [DecidableEq ι] [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i) (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (R : C) (n : ℕ)
    [IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (ContinuousMap.inclusion (Set.iUnion_mono hUW))))] :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap)) := by
  have : IsIso ((nerveOpenConvexHomologyIso U hU hU_open hU_conv C R n).hom ≫
      ((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
        (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap)) := by
    rw [← nerveOpenConvexHomologyIso_hom_naturality
      hU hU_open hU_conv hW hW_open hW_conv hUW C R n]
    infer_instance
  exact IsIso.of_isIso_comp_left (nerveOpenConvexHomologyIso U hU hU_open hU_conv C R n).hom _

/-- If `⋃ i, U i ↪ ⋃ i, W i` is a homotopy equivalence for finite nonempty open convex families,
then `(nerveInclusion hU hW hUW).realizationMap` induces an isomorphism on degree-`n` singular
homology. -/
theorem isIso_singularHomology_map_nerveInclusion_of_openConvex_homotopyEquiv
    [DecidableEq ι] [Finite ι] {U W : ι → Set V}
    (hU : ∀ i, (U i).Nonempty) (hU_open : ∀ i, IsOpen (U i)) (hU_conv : ∀ i, Convex ℝ (U i))
    (hW : ∀ i, (W i).Nonempty) (hW_open : ∀ i, IsOpen (W i)) (hW_conv : ∀ i, Convex ℝ (W i))
    (hUW : ∀ i, U i ⊆ W i)
    (e : ContinuousMap.HomotopyEquiv ↥(⋃ i, U i) ↥(⋃ i, W i))
    (he : e.toFun = ContinuousMap.inclusion (Set.iUnion_mono hUW))
    (C : Type w) [Category.{v} C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
    (R : C) (n : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map
      (TopCat.ofHom (nerveInclusion hU hW hUW).realizationMap)) := by
  have : IsIso (((AlgebraicTopology.singularHomologyFunctor C n).obj R).map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.iUnion_mono hUW)))) := by
    rw [← he, ← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
    infer_instance
  exact isIso_singularHomology_map_nerveInclusion_of_openConvex_isIso
    hU hU_open hU_conv hW hW_open hW_conv hUW C R n

end OpenSingularHomology

end OpenConvexNerveEquiv

end PaperLib.AbstractSimplicialComplex
