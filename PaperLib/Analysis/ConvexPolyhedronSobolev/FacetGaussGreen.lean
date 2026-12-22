module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.BochnerReilly
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetStratification

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Facet-by-Facet Gauss--Green Divergence, Green's Identity, and Rellich--Pohozaev Formula

This module establishes the facet-by-facet Gauss--Green divergence theorem on presented open convex
polyhedra $\Omega(\nu, c)$ with pairwise distinct unit outer normals, first for compactly supported
$C^1$ vector and scalar fields on arbitrary (possibly unbounded or empty) open convex polyhedra and
then for arbitrary $C^1$ vector and scalar fields on bounded open convex polyhedra, and deduces
polyhedral Green's first identity together with the polyhedral Rellich--Pohozaev radial multiplier
identity and its homogeneous Dirichlet facet nonnegativity.

## Main declarations

* `TauCeti.integrableOn_polyhedronFacet_inner_of_hasCompactSupport`,
  `TauCeti.setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport`,
  `TauCeti.setIntegral_openPolyhedron_fderiv_apply_of_hasCompactSupport`: facet-by-facet
  Gauss--Green divergence theorem and directional derivative formula for compactly supported $C^1$
  fields on arbitrary open convex polyhedra with pairwise distinct unit outer normals.
* `TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top`,
  `TauCeti.euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum`,
  `TauCeti.setIntegral_openPolyhedron_trace_fderiv`,
  `TauCeti.setIntegral_openPolyhedron_fderiv_apply`: finite $(n - 1)$-dimensional Hausdorff surface
  area of bounded open convex polyhedra and facet-by-facet Gauss--Green theorem for arbitrary $C^1$
  fields.
* `TauCeti.setIntegral_openPolyhedron_green_first`: facet-by-facet Green's first identity
  $\int_\Omega (v \Delta u + \langle \nabla u, \nabla v \rangle)
  = \sum_i \int_{\Gamma_i} v \langle \nabla u, \nu_i \rangle\,\mathrm{d}\mathcal{H}^{n-1}$.
* `TauCeti.setIntegral_openPolyhedron_rellich_pohozaev`,
  `TauCeti.setIntegral_openPolyhedron_rellich_pohozaev_of_eq_zero_on_facets`,
  `TauCeti.nonneg_rellich_pohozaev_boundary_of_mem_closedPolyhedron`: polyhedral Rellich--Pohozaev
  multiplier identity, simplified normal-derivative form under facet vanishing, and nonnegativity
  for anchors $x_0 \in P(\nu, c)$.

## References

* Xinliang Liu, Lei Zhang, Shengxin Zhu, *Generalized Rough Polyharmonic Splines for Multiscale
  PDEs with Rough Coefficients*, arXiv:2103.01788 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TauCeti
  TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti

section FacetGaussGreen

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ι : Type*}

/-- Finite intersection of open half-spaces has perimeter in `U` bounded by the sum of the
hyperplane Hausdorff measures in `U`. -/
private lemma perimeter_openPolyhedron_le_sum [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (c : ι → ℝ)
    (U : Opens F) :
    perimeter volume U (openPolyhedron ν c) ≤
      ∑ i : ι, μHE[finrank ℝ F - 1] ((U : Set F) ∩ polyhedronHyperplane ν c i) := by
  classical
  have hsub : ∀ s : Finset ι, NullMeasurableSet (⋂ i ∈ s, {x : F | ⟪x, ν i⟫ < c i})
      (volume.restrict U) ∧
      perimeter volume U (⋂ i ∈ s, {x : F | ⟪x, ν i⟫ < c i}) ≤
        ∑ i ∈ s, μHE[finrank ℝ F - 1] ((U : Set F) ∩ polyhedronHyperplane ν c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert k s hk ih =>
      have hk_meas : MeasurableSet {x : F | ⟪x, ν k⟫ < c k} :=
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
      have heq : (⋂ i ∈ insert k s, {x : F | ⟪x, ν i⟫ < c i}) =
          {x : F | ⟪x, ν k⟫ < c k} ∩ ⋂ i ∈ s, {x : F | ⟪x, ν i⟫ < c i} := by
        ext x; simp
      rw [heq, Finset.sum_insert hk]
      refine ⟨hk_meas.nullMeasurableSet.inter ih.1, ?_⟩
      calc perimeter volume U ({x : F | ⟪x, ν k⟫ < c k} ∩ ⋂ i ∈ s, {x : F | ⟪x, ν i⟫ < c i})
          ≤ perimeter volume U {x : F | ⟪x, ν k⟫ < c k} +
              perimeter volume U (⋂ i ∈ s, {x : F | ⟪x, ν i⟫ < c i}) :=
            perimeter_inter_le hk_meas.nullMeasurableSet ih.1
        _ ≤ μHE[finrank ℝ F - 1] ((U : Set F) ∩ polyhedronHyperplane ν c k) +
              ∑ i ∈ s, μHE[finrank ℝ F - 1] ((U : Set F) ∩ polyhedronHyperplane ν c i) := by
            rw [perimeter_setOf_inner_lt (hν k) (c k) U]
            exact add_le_add le_rfl ih.2
  have huniv : openPolyhedron ν c = ⋂ i ∈ (Finset.univ : Finset ι), {x : F | ⟪x, ν i⟫ < c i} := by
    ext x; simp
  rw [huniv]
  exact (hsub Finset.univ).2

/-- On a bounded set `S`, each hyperplane slice `S ∩ H_i` has finite `(n - 1)`-dimensional
Euclidean Hausdorff measure. -/
private lemma euclideanHausdorffMeasure_inter_polyhedronHyperplane_lt_top {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ) {S : Set F} (hS : IsBounded S) (i : ι) :
    μHE[finrank ℝ F - 1] (S ∩ polyhedronHyperplane ν c i) < (∞ : ℝ≥0∞) := by
  obtain ⟨R, hSR⟩ := hS.subset_closedBall 0
  have hsub : S ∩ polyhedronHyperplane ν c i ⊆ closedBall 0 R ∩ {x : F | ⟪x, ν i⟫ = c i} :=
    inter_subset_inter_left _ hSR
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  have hmeas : MeasurableSet {x : F | ⟪x, ν i⟫ = c i} :=
    (isClosed_polyhedronHyperplane ν c i).measurableSet
  rw [← Measure.restrict_apply' hmeas, euclideanHausdorffMeasure_restrict_setOf_inner_eq (hν i),
    Measure.map_apply (isometry_smul_add_coe (c i)).continuous.measurable measurableSet_closedBall]
  have hcomp : IsCompact ((fun y : (ℝ ∙ ν i)ᗮ => c i • ν i + (y : F)) ⁻¹' closedBall 0 R) :=
    (isometry_smul_add_coe (ν := ν i) (c i)).isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall 0 R)
  exact hcomp.measure_lt_top

/-- Every open convex polyhedron `openPolyhedron ν c` has locally finite perimeter on `⊤`. -/
private lemma locallyFinitePerimeter_openPolyhedron [Finite ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (c : ι → ℝ) :
    LocallyIntegrableOn ((openPolyhedron ν c).indicator (1 : F → ℝ)) (⊤ : Opens F) volume ∧
      ∀ K, IsCompact K → K ⊆ (⊤ : Opens F) →
        ∃ U : Opens F, K ⊆ (U : Set F) ∧
          totalVariationOn volume U ((openPolyhedron ν c).indicator 1) ≠ (∞ : ℝ≥0∞) := by
  refine ⟨?_, fun K hK _ => ?_⟩
  · exact locallyIntegrableOn_indicator_const
      (isOpen_openPolyhedron ν c).measurableSet.nullMeasurableSet 1
  · let _ : Fintype ι := Fintype.ofFinite ι
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
    refine ⟨⟨ball 0 R, isOpen_ball⟩, hKR, ?_⟩
    rw [← perimeter_def]
    refine ne_top_of_le_ne_top ?_ (perimeter_openPolyhedron_le_sum hν c ⟨ball 0 R, isOpen_ball⟩)
    exact (ENNReal.sum_lt_top.2 fun i _ =>
      euclideanHausdorffMeasure_inter_polyhedronHyperplane_lt_top hν c isBounded_ball i).ne

/-- A closed set `E₀ ⊆ F` whose intersection with every hyperplane `H_i` is
`μHE[finrank ℝ F - 1]`-null has zero variation measure `|Dχ_Ω|`. -/
private lemma variationMeasure_openPolyhedron_null_of_hyperplane_null [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (c : ι → ℝ) {E₀ : Set F} (hclosed : IsClosed E₀)
    (hnull : ∀ i, μHE[finrank ℝ F - 1] (E₀ ∩ polyhedronHyperplane ν c i) = 0) :
    variationMeasure volume (⊤ : Opens F) ((openPolyhedron ν c).indicator 1)
      (((↑) : (⊤ : Opens F) → F) ⁻¹' E₀) = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hu, hfin⟩ := locallyFinitePerimeter_openPolyhedron hν c
  have hcov : (((↑) : (⊤ : Opens F) → F) ⁻¹' E₀) =
      ⋃ m : ℕ, ((↑) : (⊤ : Opens F) → F) ⁻¹' (E₀ ∩ closedBall 0 m) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨fun hx => ⟨⌈‖(x : F)‖⌉₊, hx, Nat.le_ceil _⟩, fun ⟨_, hx, _⟩ => hx⟩
  rw [hcov, measure_iUnion_null_iff]
  intro m
  set K : Set F := E₀ ∩ closedBall 0 m
  have hK : IsCompact K := (isCompact_closedBall 0 m).inter_left hclosed
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  by_cases hI : IsEmpty ι
  · have hΩ_univ : openPolyhedron ν c = univ := by
      ext x
      exact ⟨fun _ => mem_univ x, fun _ i => hI.elim i⟩
    have hvar0 : variationMeasure volume (⊤ : Opens F) ((univ : Set F).indicator 1) = 0 := by
      have hu_univ : LocallyIntegrableOn ((univ : Set F).indicator (1 : F → ℝ)) (⊤ : Opens F)
          volume := locallyIntegrableOn_indicator_const MeasurableSet.univ.nullMeasurableSet 1
      have hfin_univ : ∀ C, IsCompact C → C ⊆ (⊤ : Opens F) →
          ∃ U : Opens F, C ⊆ (U : Set F) ∧
            totalVariationOn volume U ((univ : Set F).indicator 1) ≠ (∞ : ℝ≥0∞) :=
        fun C _ hC => ⟨⊤, hC, by rw [← perimeter_def, perimeter_univ]; simp⟩
      have htop : variationMeasure volume (⊤ : Opens F) ((univ : Set F).indicator 1) univ = 0 := by
        rw [variationMeasure_univ hu_univ hfin_univ, ← perimeter_def, perimeter_univ]
      exact Measure.measure_univ_eq_zero.1 htop
    rw [hΩ_univ, hvar0]
    simp
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 (not_isEmpty_iff.1 hI)
  set η : ℝ≥0∞ := ε / Fintype.card ι
  have hη : 0 < η := ENNReal.div_pos hε.ne' (ENNReal.natCast_ne_top _)
  have hex_open : ∀ i : ι, ∃ O : Set F, IsOpen O ∧ K ⊆ O ∧
      μHE[finrank ℝ F - 1] (O ∩ polyhedronHyperplane ν c i) ≤ η := by
    intro i
    let ι_map : (ℝ ∙ ν i)ᗮ → F := fun y => c i • ν i + (y : F)
    have hι_iso : Isometry ι_map := isometry_smul_add_coe (c i)
    have hpre_null : (volume : Measure (ℝ ∙ ν i)ᗮ) (ι_map ⁻¹' K) = 0 := by
      have hmap := congrArg (fun μ : Measure F => μ K)
        (euclideanHausdorffMeasure_restrict_setOf_inner_eq (hν i) (c i))
      rw [Measure.restrict_apply hK.measurableSet,
        Measure.map_apply hι_iso.continuous.measurable hK.measurableSet] at hmap
      exact hmap.symm.trans (measure_mono_null (inter_subset_inter_left _ inter_subset_left)
        (hnull i))
    obtain ⟨W, hKW, hW_open, hW_lt⟩ :=
      (ι_map ⁻¹' K).exists_isOpen_lt_of_lt η (by rw [hpre_null]; exact hη)
    let P_orth : F → (ℝ ∙ ν i)ᗮ := (ℝ ∙ ν i)ᗮ.orthogonalProjectionOnto
    have hP_cont : Continuous P_orth := (ℝ ∙ ν i)ᗮ.orthogonalProjectionOnto.continuous
    let O : Set F := P_orth ⁻¹' W ∪ (polyhedronHyperplane ν c i)ᶜ
    have hO_open : IsOpen O := (hW_open.preimage hP_cont).union
      (isClosed_polyhedronHyperplane ν c i).isOpen_compl
    have hPι : ∀ y : (ℝ ∙ ν i)ᗮ, P_orth (ι_map y) = y := by
      intro y
      simp only [P_orth, ι_map, map_add, map_smul]
      have h0 : (ℝ ∙ ν i)ᗮ.orthogonalProjectionOnto (ν i) = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
        exact Submodule.mem_span_singleton_self (ν i)
      rw [h0, smul_zero, zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]
    have hKO : K ⊆ O := by
      intro x hxK
      by_cases hxi : x ∈ polyhedronHyperplane ν c i
      · refine Or.inl ?_
        have hy_mem : x - c i • ν i ∈ (ℝ ∙ ν i)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hν i, hxi.out]
          ring
        let y : (ℝ ∙ ν i)ᗮ := ⟨x - c i • ν i, hy_mem⟩
        have hx_eq : ι_map y = x := by simp [ι_map, y]
        have hyK : y ∈ ι_map ⁻¹' K := by simpa [hx_eq] using hxK
        have hyW : y ∈ W := hKW hyK
        have hPy : P_orth x = y := hx_eq ▸ hPι y
        change P_orth x ∈ W
        rwa [hPy]
      · exact Or.inr hxi
    have hO_meas : μHE[finrank ℝ F - 1] (O ∩ polyhedronHyperplane ν c i) ≤ η := by
      have hmeas_O : MeasurableSet O := hO_open.measurableSet
      rw [← Measure.restrict_apply hmeas_O, polyhedronHyperplane_def,
        euclideanHausdorffMeasure_restrict_setOf_inner_eq (hν i),
        Measure.map_apply hι_iso.continuous.measurable hmeas_O]
      have hpre_eq : ι_map ⁻¹' O = W := by
        ext y
        have hι_mem : ι_map y ∈ polyhedronHyperplane ν c i := by
          have hy0 : ⟪(y : F), ν i⟫ = 0 :=
              Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property
          simp [ι_map, inner_add_left, real_inner_smul_left, hν i, hy0]
        simp [O, hι_mem, hPι y]
      rw [hpre_eq]
      exact hW_lt.le
    exact ⟨O, hO_open, hKO, hO_meas⟩
  choose O hO_open hKO hO_meas using hex_open
  let V : Opens F := ⟨⋂ i : ι, O i, isOpen_iInter_of_finite hO_open⟩
  have hKV : K ⊆ (V : Set F) := subset_iInter hKO
  calc variationMeasure volume (⊤ : Opens F) ((openPolyhedron ν c).indicator 1)
        (((↑) : (⊤ : Opens F) → F) ⁻¹' K)
      ≤ variationMeasure volume (⊤ : Opens F) ((openPolyhedron ν c).indicator 1)
          (((↑) : (⊤ : Opens F) → F) ⁻¹' (V : Set F)) :=
        measure_mono (preimage_mono hKV)
    _ = perimeter volume V (openPolyhedron ν c) := by
        rw [variationMeasure_preimage_coe hu hfin (le_top : V ≤ ⊤), perimeter_def]
    _ ≤ ∑ i : ι, μHE[finrank ℝ F - 1] ((V : Set F) ∩ polyhedronHyperplane ν c i) :=
        perimeter_openPolyhedron_le_sum hν c V
    _ ≤ ∑ _i : ι, η := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (measure_mono (inter_subset_inter_left _ (iInter_subset O i))).trans (hO_meas i)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hcard_pos.ne')
          (ENNReal.natCast_ne_top _)

/-- Every continuous compactly supported vector field has `μHE[finrank ℝ F - 1]`-integrable normal
component `x ↦ ⟪Φ x, ν i⟫` on each facet `polyhedronFacet ν c i`. -/
theorem integrableOn_polyhedronFacet_inner_of_hasCompactSupport {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (c : ι → ℝ) {Φ : F → F} (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) (i : ι) :
    IntegrableOn (fun x => ⟪Φ x, ν i⟫) (polyhedronFacet ν c i) μHE[finrank ℝ F - 1] := by
  have hg : Continuous fun x : F => ⟪Φ x, ν i⟫ := hΦ.inner continuous_const
  have hgc : HasCompactSupport fun x : F => ⟪Φ x, ν i⟫ :=
    hΦc.comp_left (g := fun w => ⟪w, ν i⟫) (inner_zero_left _)
  exact (integrableOn_setOf_inner_eq (hν i) (c i) hg hgc).mono_set inter_subset_right

/-- **Facet-by-facet Gauss--Green divergence theorem on open convex polyhedra (compactly supported
`C¹` vector fields).** Let `(ν, c)` be a finite unit-normal half-space presentation on `F` with
pairwise distinct outer normals (`ν i ≠ ν j` for `i ≠ j`). For every `Φ ∈ C¹_c(F; F)`,
`∫_{openPolyhedron ν c} tr(DΦ) =
∑ i, ∫_{polyhedronFacet ν c i} ⟪Φ x, ν i⟫ dμHE[finrank ℝ F - 1]`. -/
theorem setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ)
    {Φ : F → F} (hΦ : ContDiff ℝ 1 Φ) (hΦc : HasCompactSupport Φ) :
    ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
  classical
  rcases eq_empty_or_nonempty (openPolyhedron ν c) with hempty | hne
  · have hfr : ∀ i, polyhedronFacet ν c i = ∅ := fun i => by simp [polyhedronFacet_def, hempty]
    simp [hempty, hfr]
  obtain ⟨hu, hfin⟩ := locallyFinitePerimeter_openPolyhedron hν c
  let U_none : Set F := (frontier (openPolyhedron ν c))ᶜ
  let U_facet : ι → Set F := fun i => ⋂ (j : ι) (_ : j ≠ i), {z : F | ⟪z, ν j⟫ < c j}
  have hUnone_open : IsOpen U_none := isClosed_frontier.isOpen_compl
  have hUfacet_open : ∀ i, IsOpen (U_facet i) := fun i => by
    have heq : U_facet i = ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} := by
      ext z; simp [U_facet]
    rw [heq]
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hcover_compl : U_none ∪ (⋃ i, U_facet i) = (polyhedronRidgeLocus ν c)ᶜ := by
    ext x
    constructor
    · rintro (hx_not_fr | hx_uf)
      · intro hxr
        obtain ⟨i, j, -, ⟨hx_fr, -⟩, -⟩ := mem_polyhedronRidgeLocus_iff.1 hxr
        exact hx_not_fr hx_fr
      · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx_uf
        intro hxr
        obtain ⟨k, j, hjk, ⟨-, hxk⟩, hxj⟩ := mem_polyhedronRidgeLocus_iff.1 hxr
        by_cases hki : k = i
        · subst hki
          exact (mem_iInter₂.1 hxi j hjk).ne hxj
        · exact (mem_iInter₂.1 hxi k hki).ne hxk
    · intro hnot_r
      by_cases hx_fr : x ∈ frontier (openPolyhedron ν c)
      · rcases (frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus
            ν c).subset hx_fr with hx_open | hxr
        · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx_open
          exact Or.inr (mem_iUnion.2 ⟨i, mem_iInter₂.2 hxi.2.2⟩)
        · exact absurd hxr hnot_r
      · exact Or.inl hx_fr
  have hridge_closed : IsClosed (polyhedronRidgeLocus ν c) := by
    rw [← isOpen_compl_iff, ← hcover_compl]
    exact hUnone_open.union (isOpen_iUnion hUfacet_open)
  set lam : Measure (⊤ : Opens F) :=
    variationMeasure volume (⊤ : Opens F) ((openPolyhedron ν c).indicator 1)
  have hlam_ridge : lam (((↑) : (⊤ : Opens F) → F) ⁻¹' polyhedronRidgeLocus ν c) = 0 := by
    refine variationMeasure_openPolyhedron_null_of_hyperplane_null hν c hridge_closed fun i => ?_
    exact measure_mono_null inter_subset_left
      (euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c)
  -- `tsupport Ψ` avoids `polyhedronRidgeLocus ν c`, via smooth partition of unity over `Option ι`!
  have hvalid_off_ridge : ∀ Ψ : F → F, ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
      tsupport Ψ ⊆ (polyhedronRidgeLocus ν c)ᶜ →
      ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) =
        ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Ψ x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
    intro Ψ hΨ hΨc hΨ_supp
    let cover : Option ι → Set F
      | none => U_none
      | some i => U_facet i
    have hcover_open : ∀ o, IsOpen (cover o) := by
      rintro (_ | i)
      · exact hUnone_open
      · exact hUfacet_open i
    have hΨ_cov : tsupport Ψ ⊆ ⋃ o : Option ι, cover o := by
      refine hΨ_supp.trans ?_
      rw [← hcover_compl]
      intro x hx
      rcases hx with h1 | h2
      · exact mem_iUnion.2 ⟨none, h1⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        exact mem_iUnion.2 ⟨some i, hi⟩
    obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, F)
      (isClosed_tsupport Ψ) cover hcover_open hΨ_cov
    let θ : Option ι → F → F := fun o x => ρ o x • Ψ x
    have hθ_c1 : ∀ o, ContDiff ℝ 1 (θ o) := fun o =>
      ((ρ o).contMDiff.contDiff.of_le (by simp)).smul hΨ
    have hθ_cpt : ∀ o, HasCompactSupport (θ o) := fun _ => hΨc.smul_left
    have hθ_supp : ∀ o, tsupport (θ o) ⊆ cover o := fun o =>
      (tsupport_smul_subset_left _ _).trans (hρ_sub o)
    have hΨ_sum : Ψ = ∑ o : Option ι, θ o := by
      ext x
      rw [Finset.sum_apply]
      by_cases hx : x ∈ tsupport Ψ
      · have hsum1 : ∑ o : Option ι, ρ o x = 1 := by
          simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
        simp only [θ, ← Finset.sum_smul, hsum1, one_smul]
      · simp [θ, image_eq_zero_of_notMem_tsupport hx]
    have hpiece : ∀ o : Option ι,
        ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F) =
          ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪θ o x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
      rintro (_ | i)
      · have hrhs0 : ∑ i : ι, ∫ x in polyhedronFacet ν c i,
            ⟪θ none x, ν i⟫ ∂μHE[finrank ℝ F - 1] = 0 := by
          refine Finset.sum_eq_zero fun i _ => setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
          have hnot : x ∉ tsupport (θ none) := fun hts => hθ_supp none hts hx.1
          rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left]
        have hlhs0 : ∫ x in openPolyhedron ν c,
            LinearMap.trace ℝ F (fderiv ℝ (θ none) x : F →ₗ[ℝ] F) = 0 := by
          have hgg := integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
            hu hfin (hθ_c1 none) (hθ_cpt none) (subset_univ _)
          have hind : ∫ x, LinearMap.trace ℝ F (fderiv ℝ (θ none) x : F →ₗ[ℝ] F) *
              (openPolyhedron ν c).indicator 1 x =
              ∫ x in openPolyhedron ν c,
                LinearMap.trace ℝ F (fderiv ℝ (θ none) x : F →ₗ[ℝ] F) := by
            rw [← integral_indicator (isOpen_openPolyhedron ν c).measurableSet]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ openPolyhedron ν c <;> simp [hx]
          rw [← hind, hgg]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [ae_mem_reducedBoundary] with y hy
          have hy_fr : (y : F) ∈ frontier (openPolyhedron ν c) :=
            reducedBoundary_subset_frontier hy
          have hnot : (y : F) ∉ tsupport (θ none) := fun hts => hθ_supp none hts hy_fr
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [hlhs0, hrhs0]
      · have hlhs_eq : ∫ x in openPolyhedron ν c,
            LinearMap.trace ℝ F (fderiv ℝ (θ (some i)) x : F →ₗ[ℝ] F) =
            ∫ x in {x : F | ⟪x, ν i⟫ < c i},
              LinearMap.trace ℝ F (fderiv ℝ (θ (some i)) x : F →ₗ[ℝ] F) := by
          have hm_hi : MeasurableSet {x : F | ⟪x, ν i⟫ < c i} :=
            measurableSet_lt (by fun_prop) measurable_const
          rw [← integral_indicator (isOpen_openPolyhedron ν c).measurableSet,
            ← integral_indicator hm_hi]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hts : x ∈ tsupport (θ (some i))
          · have hxU : x ∈ U_facet i := hθ_supp (some i) hts
            have heqv : x ∈ openPolyhedron ν c ↔ x ∈ {z : F | ⟪z, ν i⟫ < c i} := by
              simp only [mem_openPolyhedron_iff, mem_ofPred_eq]
              refine ⟨fun h => h i, fun hi j => ?_⟩
              by_cases hji : j = i
              · subst hji; exact hi
              · exact mem_iInter₂.1 hxU j hji
            by_cases hx : x ∈ openPolyhedron ν c
            · rw [indicator_of_mem hx, indicator_of_mem (heqv.1 hx)]
            · rw [indicator_of_notMem hx, indicator_of_notMem (mt heqv.2 hx)]
          · have hfd0 : LinearMap.trace ℝ F (fderiv ℝ (θ (some i)) x : F →ₗ[ℝ] F) = 0 := by
              rw [fderiv_of_notMem_tsupport ℝ hts, ContinuousLinearMap.toLinearMap_zero, map_zero]
            by_cases hx1 : x ∈ openPolyhedron ν c <;>
              by_cases hx2 : x ∈ {x : F | ⟪x, ν i⟫ < c i} <;>
              simp [hx1, hx2, hfd0]
        rw [hlhs_eq, setIntegral_setOf_inner_lt_trace_fderiv (hν i) (c i) (hθ_c1 (some i))
          (hθ_cpt (some i))]
        have hrhs_i : ∫ x in polyhedronFacet ν c i,
              ⟪θ (some i) x, ν i⟫ ∂μHE[finrank ℝ F - 1] =
            ∫ x in {x : F | ⟪x, ν i⟫ = c i}, ⟪θ (some i) x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
          have hm_eq : MeasurableSet {x : F | ⟪x, ν i⟫ = c i} :=
            (isClosed_polyhedronHyperplane ν c i).measurableSet
          rw [← integral_indicator (measurableSet_polyhedronFacet ν c i),
            ← integral_indicator hm_eq]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hts : x ∈ tsupport (θ (some i))
          · have hxU : x ∈ U_facet i := hθ_supp (some i) hts
            have heqv : x ∈ polyhedronFacet ν c i ↔ ⟪x, ν i⟫ = c i := by
              refine ⟨fun h => h.2, fun hxi => ?_⟩
              have hx_open : x ∈ openPolyhedronFacet ν c i := by
                rw [openPolyhedronFacet_eq_of_nonempty hne]
                exact ⟨hxi, fun j hji => mem_iInter₂.1 hxU j hji⟩
              exact ⟨hx_open.1, hxi⟩
            by_cases hxi : ⟪x, ν i⟫ = c i
            · rw [indicator_of_mem (heqv.2 hxi), indicator_of_mem hxi]
            · rw [indicator_of_notMem (mt heqv.1 hxi), indicator_of_notMem hxi]
          · have hval0 : ⟪θ (some i) x, ν i⟫ = 0 := by
              rw [image_eq_zero_of_notMem_tsupport hts, inner_zero_left]
            by_cases hx1 : x ∈ polyhedronFacet ν c i <;>
              by_cases hx2 : x ∈ {x : F | ⟪x, ν i⟫ = c i} <;>
              simp [hx1, hx2, hval0]
        have hrhs_other : ∀ j : ι, j ≠ i →
            ∫ x in polyhedronFacet ν c j, ⟪θ (some i) x, ν j⟫ ∂μHE[finrank ℝ F - 1] = 0 := by
          intro j hji
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
          have hnot : x ∉ tsupport (θ (some i)) := by
            intro hts
            exact (mem_iInter₂.1 (hθ_supp (some i) hts) j hji).ne hx.2
          simp [image_eq_zero_of_notMem_tsupport hnot]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrhs_i,
          Finset.sum_eq_zero fun j hj => hrhs_other j (Finset.ne_of_mem_erase hj), add_zero]
    have htr_sum : ∀ x : F, LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) =
        ∑ o : Option ι, LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F) := by
      intro x
      have hfd : HasFDerivAt Ψ (∑ o : Option ι, fderiv ℝ (θ o) x) x := by
        rw [hΨ_sum]
        exact HasFDerivAt.sum fun o _ => ((hθ_c1 o).differentiable one_ne_zero x).hasFDerivAt
      rw [hfd.fderiv, ContinuousLinearMap.toLinearMap_sum, map_sum]
    have hint_tr : ∀ o : Option ι, IntegrableOn
        (fun x => LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F)) (openPolyhedron ν c) := by
      intro o
      let b := stdOrthonormalBasis ℝ F
      have hcont : Continuous fun x : F =>
          LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F) := by
        have heq : (fun x : F => LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F)) =
            fun x => ∑ k, ⟪b k, fderiv ℝ (θ o) x (b k)⟫ := by
          ext x; exact LinearMap.trace_eq_sum_inner _ b
        rw [heq]
        have hf_cont : Continuous (fderiv ℝ (θ o)) := (hθ_c1 o).continuous_fderiv one_ne_zero
        fun_prop
      have hcpt : HasCompactSupport fun x : F =>
          LinearMap.trace ℝ F (fderiv ℝ (θ o) x : F →ₗ[ℝ] F) := by
        refine HasCompactSupport.of_support_subset_isCompact (hθ_cpt o).isCompact fun x hx => ?_
        by_contra hnot
        exact hx (by simp [fderiv_of_notMem_tsupport ℝ hnot])
      exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn
    simp_rw [htr_sum]
    rw [integral_finsetSum _ fun o _ => hint_tr o]
    simp_rw [hpiece]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_finsetSum _ fun o _ =>
      integrableOn_polyhedronFacet_inner_of_hasCompactSupport hν c
        (hθ_c1 o).continuous (hθ_cpt o) i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hΨ_sum, Finset.sum_apply, sum_inner]
  set K_ridge : Set F := tsupport Φ ∩ polyhedronRidgeLocus ν c
  have hKridge_cpt : IsCompact K_ridge := hΦc.isCompact.inter_right hridge_closed
  let W : ℕ → Set F := fun k => thickening (1 / ((k : ℝ) + 1)) K_ridge
  have hW_open : ∀ k, IsOpen (W k) := fun _ => isOpen_thickening
  have hKW : ∀ k, K_ridge ⊆ W k := fun k => self_subset_thickening (by positivity) K_ridge
  choose χ hχ_smooth hχ01 hχ_one hχ_cpt hχ_supp using
    fun k => hKridge_cpt.exists_contDiff_cutoff (hW_open k) (hKW k)
  -- Each `(1 - χ k) • Φ` has support disjoint from `Σ(ν, c)`, so `hvalid_off_ridge` applies.
  let Φ_off : ℕ → F → F := fun k x => (1 - χ k x) • Φ x
  let Φ_on : ℕ → F → F := fun k x => χ k x • Φ x
  have hΦ_split : ∀ k, Φ = Φ_off k + Φ_on k := by
    intro k; ext x; simp [Φ_off, Φ_on, sub_smul, one_smul]
  have hΦoff_c1 : ∀ k, ContDiff ℝ 1 (Φ_off k) := fun k =>
    (contDiff_const.sub ((hχ_smooth k).of_le (by simp))).smul hΦ
  have hΦon_c1 : ∀ k, ContDiff ℝ 1 (Φ_on k) := fun k =>
    ((hχ_smooth k).of_le (by simp)).smul hΦ
  have hΦoff_cpt : ∀ k, HasCompactSupport (Φ_off k) := fun _ => hΦc.smul_left
  have hΦon_cpt : ∀ k, HasCompactSupport (Φ_on k) := fun _ => hΦc.smul_left
  have hΦoff_supp : ∀ k, tsupport (Φ_off k) ⊆ (polyhedronRidgeLocus ν c)ᶜ := by
    intro k x hx hxr
    have hxΦ : x ∈ tsupport Φ := tsupport_smul_subset_right _ _ hx
    have hx_int : x ∈ interior (χ k ⁻¹' {1}) := hχ_one k ⟨hxΦ, hxr⟩
    have hzero_nhds : ∀ᶠ y in 𝓝 x, Φ_off k y = 0 := by
      filter_upwards [isOpen_interior.mem_nhds hx_int] with y hy
      have hχ1 : χ k y = 1 := interior_subset hy
      simp [Φ_off, hχ1]
    exact notMem_tsupport_iff_eventuallyEq.2 hzero_nhds hx
  have h_eq_k : ∀ k : ℕ,
      (∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F)) -
        ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] =
      (∫ y : (⊤ : Opens F), ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫
          ∂lam) -
        ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
    intro k
    have hoff := hvalid_off_ridge (Φ_off k) (hΦoff_c1 k) (hΦoff_cpt k) (hΦoff_supp k)
    have hint_div : ∀ (Ψ : F → F), ContDiff ℝ 1 Ψ → HasCompactSupport Ψ →
        IntegrableOn (fun x => LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F))
          (openPolyhedron ν c) := by
      intro Ψ hΨ hΨc
      let b := stdOrthonormalBasis ℝ F
      have hcont : Continuous fun x : F => LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) := by
        have heq : (fun x : F => LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F)) =
            fun x => ∑ m, ⟪b m, fderiv ℝ Ψ x (b m)⟫ := by
          ext x; exact LinearMap.trace_eq_sum_inner _ b
        rw [heq]
        have hf_cont : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
        fun_prop
      have hcpt : HasCompactSupport fun x : F =>
          LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) := by
        refine HasCompactSupport.of_support_subset_isCompact hΨc.isCompact fun x hx => ?_
        by_contra hnot
        exact hx (by
          dsimp only
          rw [fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.toLinearMap_zero, map_zero])
      exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn
    have hbulk_split : ∫ x in openPolyhedron ν c,
          LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
        (∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ (Φ_off k) x : F →ₗ[ℝ] F)) +
        (∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ (Φ_on k) x : F →ₗ[ℝ] F)) := by
      rw [← integral_add (hint_div _ (hΦoff_c1 k) (hΦoff_cpt k))
        (hint_div _ (hΦon_c1 k) (hΦon_cpt k))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hfd := (((hΦoff_c1 k).differentiable one_ne_zero x).hasFDerivAt.add
        ((hΦon_c1 k).differentiable one_ne_zero x).hasFDerivAt)
      have hfn : Φ = Φ_off k + Φ_on k := hΦ_split k
      dsimp only
      rw [hfn, hfd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
    have hgg_on : ∫ x in openPolyhedron ν c,
          LinearMap.trace ℝ F (fderiv ℝ (Φ_on k) x : F →ₗ[ℝ] F) =
        ∫ y : (⊤ : Opens F), ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫
          ∂lam := by
      rw [← integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
        hu hfin (hΦon_c1 k) (hΦon_cpt k) (subset_univ _),
        ← integral_indicator (isOpen_openPolyhedron ν c).measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ openPolyhedron ν c <;> simp [hx]
    have hfacet_split : ∀ i : ι,
        ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] =
        (∫ x in polyhedronFacet ν c i, ⟪Φ_off k x, ν i⟫ ∂μHE[finrank ℝ F - 1]) +
        (∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1]) := by
      intro i
      rw [← integral_add
        (integrableOn_polyhedronFacet_inner_of_hasCompactSupport hν c (hΦoff_c1 k).continuous
          (hΦoff_cpt k) i)
        (integrableOn_polyhedronFacet_inner_of_hasCompactSupport hν c (hΦon_c1 k).continuous
          (hΦon_cpt k) i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      conv_lhs => rw [hΦ_split k]
      simp [inner_add_left]
    rw [hbulk_split, hoff, hgg_on, Finset.sum_congr rfl fun i _ => hfacet_split i,
      Finset.sum_add_distrib]
    ring
  have hχ_lim : ∀ x : F, x ∉ K_ridge → Tendsto (fun k => χ k x) atTop (𝓝 0) := by
    intro x hx_not
    refine tendsto_const_nhds.congr' ?_
    by_cases hne_K : K_ridge.Nonempty
    · have hpos : 0 < Metric.infDist x K_ridge :=
        (hKridge_cpt.isClosed.notMem_iff_infDist_pos hne_K).1 hx_not
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      filter_upwards [eventually_ge_atTop N] with k hk
      have hx_not_W : x ∉ W k := by
        rw [mem_thickening_iff_infDist_lt hne_K]
        exact not_lt.2 ((Nat.one_div_le_one_div hk).trans hN.le)
      have hx_not_supp : x ∉ tsupport (χ k) := fun h => hx_not_W (hχ_supp k h)
      exact (image_eq_zero_of_notMem_tsupport hx_not_supp).symm
    · rw [not_nonempty_iff_eq_empty] at hne_K
      filter_upwards with k
      have hWk : W k = ∅ := by simp [W, hne_K]
      have hx_not_supp : x ∉ tsupport (χ k) := fun h => by
        have := hχ_supp k h
        rwa [hWk] at this
      exact (image_eq_zero_of_notMem_tsupport hx_not_supp).symm
  have hχ_le1 : ∀ k x, |χ k x| ≤ 1 := by
    intro k x
    have h01 : χ k x ∈ Icc 0 1 := hχ01 k (mem_range_self x)
    rw [abs_of_nonneg h01.1]
    exact h01.2
  have hlim_lam : Tendsto
      (fun k => ∫ y : (⊤ : Opens F),
        ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫ ∂lam)
      atTop (𝓝 0) := by
    have hdom : Integrable (fun y : (⊤ : Opens F) => ‖Φ y‖) lam := by
      let K_Φ := ((↑) : (⊤ : Opens F) → F) ⁻¹' tsupport Φ
      have hKΦ : IsCompact K_Φ :=
        (⊤ : Opens F).isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage'
          hΦc.isCompact (by simp)
      obtain ⟨M, hM⟩ := hΦc.exists_bound_of_continuous hΦ.continuous
      refine (integrableOn_iff_integrable_of_support_subset (s := K_Φ) ?_).1 ?_
      · intro y hy
        by_contra hyK
        exact hy (by simp [image_eq_zero_of_notMem_tsupport hyK])
      · exact Measure.integrableOn_of_bounded hKΦ.measure_lt_top.ne
          (hΦ.continuous.comp continuous_subtypeVal).norm.aestronglyMeasurable
          (Eventually.of_forall fun y => by simpa using hM y)
    have hae_lim : ∀ᵐ y : (⊤ : Opens F) ∂lam,
        Tendsto (fun k => ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫)
          atTop (𝓝 0) := by
      have hKridge_null : lam (((↑) : (⊤ : Opens F) → F) ⁻¹' K_ridge) = 0 :=
        measure_mono_null (preimage_mono inter_subset_right) hlam_ridge
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hKridge_null] with y hy_not
      have h0 := (hχ_lim (y : F) hy_not).mul_const
        ⟪Φ y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫
      simpa [Φ_on, real_inner_smul_left] using h0
    have hbound : ∀ k : ℕ, ∀ᵐ y : (⊤ : Opens F) ∂lam,
        ‖⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫‖ ≤ ‖Φ y‖ := by
      intro k
      filter_upwards [ae_mem_reducedBoundary] with y hy
      have hn1 : ‖outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y‖ = 1 :=
        norm_outerNormal hy
      calc ‖⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫‖
          ≤ ‖Φ_on k y‖ * ‖outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y‖ :=
            norm_inner_le_norm _ _
        _ = |χ k y| * ‖Φ y‖ := by simp [Φ_on, norm_smul, hn1, Real.norm_eq_abs]
        _ ≤ 1 * ‖Φ y‖ := mul_le_mul_of_nonneg_right (hχ_le1 k y) (norm_nonneg _)
        _ = ‖Φ y‖ := one_mul _
    have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
        (fun y : (⊤ : Opens F) =>
          ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫) lam := by
      intro k
      exact (integrable_inner_polarDensity (μ := volume) (Ω := ⊤)
        (u := (openPolyhedron ν c).indicator 1) (hΦon_c1 k).continuous (hΦon_cpt k)
        (subset_univ _)).neg.aestronglyMeasurable.congr
        (ae_outerNormal_eq.mono fun y hy => by dsimp only [Pi.neg_apply]; rw [hy, inner_neg_right])
    simpa using tendsto_integral_of_dominated_convergence (fun y : (⊤ : Opens F) => ‖Φ y‖)
      hmeas_k hdom hbound hae_lim
  have hlim_facet : ∀ i : ι, Tendsto
      (fun k => ∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1])
      atTop (𝓝 0) := by
    intro i
    set μ_i := μHE[finrank ℝ F - 1].restrict (polyhedronFacet ν c i)
    have hdom_i : Integrable (fun x : F => ‖Φ x‖) μ_i := by
      have hg : Continuous fun x : F => ‖Φ x‖ := hΦ.continuous.norm
      have hgc : HasCompactSupport fun x : F => ‖Φ x‖ := hΦc.norm
      exact (integrableOn_setOf_inner_eq (hν i) (c i) hg hgc).mono_set inter_subset_right
    have hae_i : ∀ᵐ x : F ∂μ_i, Tendsto (fun k => ⟪Φ_on k x, ν i⟫) atTop (𝓝 0) := by
      have hnull_i : μ_i K_ridge = 0 := by
        rw [Measure.restrict_apply hKridge_cpt.measurableSet]
        exact measure_mono_null (inter_subset_left.trans inter_subset_right)
          (euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull_i] with x hx_not
      have h0 := (hχ_lim x hx_not).mul_const ⟪Φ x, ν i⟫
      simpa [Φ_on, real_inner_smul_left] using h0
    have hbound_i : ∀ k : ℕ, ∀ᵐ x : F ∂μ_i, ‖⟪Φ_on k x, ν i⟫‖ ≤ ‖Φ x‖ := by
      intro k
      refine Eventually.of_forall fun x => ?_
      calc ‖⟪Φ_on k x, ν i⟫‖ ≤ ‖Φ_on k x‖ * ‖ν i‖ := norm_inner_le_norm _ _
        _ = |χ k x| * ‖Φ x‖ := by simp [Φ_on, norm_smul, hν i, Real.norm_eq_abs]
        _ ≤ 1 * ‖Φ x‖ := mul_le_mul_of_nonneg_right (hχ_le1 k x) (norm_nonneg _)
        _ = ‖Φ x‖ := one_mul _
    have hmeas_i : ∀ k : ℕ, AEStronglyMeasurable (fun x : F => ⟪Φ_on k x, ν i⟫) μ_i :=
      fun k => ((hΦon_c1 k).continuous.inner continuous_const).aestronglyMeasurable
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖Φ x‖) hmeas_i hdom_i
      hbound_i hae_i
  have hlim_diff : Tendsto
      (fun k => (∫ y : (⊤ : Opens F),
          ⟪Φ_on k y, outerNormal volume (⊤ : Opens F) (openPolyhedron ν c) y⟫ ∂lam) -
        ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1])
      atTop (𝓝 0) := by
    have hlim_sum : Tendsto
        (fun k => ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1])
        atTop (𝓝 0) := by
      have hfin_sum : ∀ s : Finset ι, Tendsto
          (fun k => ∑ i ∈ s, ∫ x in polyhedronFacet ν c i, ⟪Φ_on k x, ν i⟫ ∂μHE[finrank ℝ F - 1])
          atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          simp_rw [Finset.sum_insert hj]
          simpa using (hlim_facet j).add ih
      exact hfin_sum Finset.univ
    simpa using hlim_lam.sub hlim_sum
  have hconst_lim : Tendsto
      (fun _ : ℕ => (∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F)) -
        ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1])
      atTop (𝓝 0) :=
    hlim_diff.congr fun k => (h_eq_k k).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hconst_lim)

/-- **Scalar directional Gauss--Green formula on open convex polyhedra (compactly supported `C¹`
functions).** For `g ∈ C¹_c(F; ℝ)` and `v ∈ F`,
`∫_{openPolyhedron ν c} Dg(x)(v) = ∑ i, ⟪v, ν i⟫ * ∫_{polyhedronFacet ν c i} g dμHE[n - 1]`. -/
theorem setIntegral_openPolyhedron_fderiv_apply_of_hasCompactSupport [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ)
    {g : F → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : F) :
    ∫ x in openPolyhedron ν c, fderiv ℝ g x v =
      ∑ i : ι, ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i, g x ∂μHE[finrank ℝ F - 1] := by
  let Φ : F → F := fun x => g x • v
  have hΦ : ContDiff ℝ 1 Φ := hg.smul contDiff_const
  have hΦc : HasCompactSupport Φ := hgc.smul_right
  have hdiv := setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport hν hdist c hΦ hΦc
  have hlhs : ∀ x : F, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) = fderiv ℝ g x v := by
    intro x
    let b := stdOrthonormalBasis ℝ F
    have hd : HasFDerivAt Φ ((fderiv ℝ g x).smulRight v) x :=
      (hg.differentiable one_ne_zero x).hasFDerivAt.smul_const v
    rw [hd.fderiv, LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, inner_smul_right]
    conv_rhs => rw [← b.sum_repr' v, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hlhs] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Φ, real_inner_smul_left, mul_comm _ ⟪v, ν i⟫, integral_const_mul]

/-! ### Bounded open convex polyhedra, Green's identity, and Rellich--Pohozaev formula -/

/-- Each boundary facet of a bounded open convex polyhedron has finite `(n - 1)`-dimensional
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_polyhedronFacet_lt_top {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c)) (i : ι) :
    μHE[finrank ℝ F - 1] (polyhedronFacet ν c i) < (∞ : ℝ≥0∞) := by
  have hsub : polyhedronFacet ν c i ⊆ closure (openPolyhedron ν c) ∩ polyhedronHyperplane ν c i :=
    inter_subset_inter_left _ frontier_subset_closure
  exact lt_of_le_of_lt (measure_mono hsub)
    (euclideanHausdorffMeasure_inter_polyhedronHyperplane_lt_top hν c hbdd.closure i)

/-- Under pairwise distinct unit outer normals, the `(n - 1)`-dimensional Euclidean Hausdorff
measure of the frontier of a bounded open convex polyhedron equals the sum of its facet areas and
is finite. -/
theorem euclideanHausdorffMeasure_frontier_openPolyhedron_eq_sum [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) :
    μHE[finrank ℝ F - 1] (frontier (openPolyhedron ν c)) =
      ∑ i : ι, μHE[finrank ℝ F - 1] (polyhedronFacet ν c i) := by
  classical
  rw [frontier_openPolyhedron_eq_iUnion_openPolyhedronFacet_union_ridgeLocus]
  have hnull_r := euclideanHausdorffMeasure_polyhedronRidgeLocus_eq_zero hν hdist c
  have hmeas_open : ∀ i, MeasurableSet (openPolyhedronFacet ν c i) := fun i => by
    have heq : openPolyhedronFacet ν c i =
        polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} := by
      ext z
      simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff, mem_iInter,
        mem_ofPred_eq, Subtype.forall, and_assoc]
    rw [heq]
    exact (measurableSet_polyhedronFacet ν c i).inter (MeasurableSet.iInter fun _ =>
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
  have hunion_null : ∀ (A B : Set F), μHE[finrank ℝ F - 1] B = 0 →
      μHE[finrank ℝ F - 1] (A ∪ B) = μHE[finrank ℝ F - 1] A := fun A B hB =>
    le_antisymm ((measure_union_le A B).trans (by simp [hB])) (measure_mono subset_union_left)
  rw [hunion_null _ _ hnull_r,
    measure_iUnion (pairwise_disjoint_openPolyhedronFacet ν c) hmeas_open, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx => ⟨hx.1, hx.2.1⟩
  have hdiff := euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
  rw [← union_sdiff_cancel hsub, hunion_null _ _ hdiff]

/-- **Facet-by-facet Gauss--Green divergence theorem on bounded open convex polyhedra.** Let
`(ν, c)` have pairwise distinct unit outer normals and suppose `openPolyhedron ν c` is bounded.
Then for every `Φ ∈ C¹(F; F)` (not necessarily compactly supported),
`∫_{openPolyhedron ν c} tr(DΦ) =
∑ i, ∫_{polyhedronFacet ν c i} ⟪Φ x, ν i⟫ dμHE[finrank ℝ F - 1]`. -/
theorem setIntegral_openPolyhedron_trace_fderiv [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {Φ : F → F} (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
  have hK : IsCompact (closure (openPolyhedron ν c)) := hbdd.isCompact_closure
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let Ψ : F → F := fun x => χ x • Φ x
  have hΨ : ContDiff ℝ 1 Ψ := (hχ.of_le (by simp)).smul hΦ
  have hΨc : HasCompactSupport Ψ := hχc.smul_right
  have hgg := setIntegral_openPolyhedron_trace_fderiv_of_hasCompactSupport hν hdist c hΨ hΨc
  have hlhs : ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Ψ x : F →ₗ[ℝ] F) =
      ∫ x in openPolyhedron ν c, LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) := by
    refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx => ?_
    have hev : Ψ =ᶠ[𝓝 x] Φ := by
      filter_upwards [hχ1 x (subset_closure hx)] with y hy
      simp [Ψ, hy]
    rw [hev.fderiv_eq]
  have hrhs : ∀ i : ι,
      ∫ x in polyhedronFacet ν c i, ⟪Ψ x, ν i⟫ ∂μHE[finrank ℝ F - 1] =
        ∫ x in polyhedronFacet ν c i, ⟪Φ x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
    intro i
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx => ?_
    have h1 : χ x = 1 := (hχ1 x (frontier_subset_closure hx.1)).self_of_nhds
    simp [Ψ, h1]
  rw [← hlhs, hgg]
  exact Finset.sum_congr rfl fun i _ => hrhs i

/-- **Scalar directional Gauss--Green formula on bounded open convex polyhedra.** For any
`g ∈ C¹(F; ℝ)` and `v ∈ F` on a bounded open convex polyhedron with pairwise distinct unit outer
normals,
`∫_{openPolyhedron ν c} Dg(x)(v) = ∑ i, ⟪v, ν i⟫ * ∫_{polyhedronFacet ν c i} g dμHE[n - 1]`. -/
theorem setIntegral_openPolyhedron_fderiv_apply [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {g : F → ℝ} (hg : ContDiff ℝ 1 g) (v : F) :
    ∫ x in openPolyhedron ν c, fderiv ℝ g x v =
      ∑ i : ι, ⟪v, ν i⟫ * ∫ x in polyhedronFacet ν c i, g x ∂μHE[finrank ℝ F - 1] := by
  have hK : IsCompact (closure (openPolyhedron ν c)) := hbdd.isCompact_closure
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let h : F → ℝ := fun x => χ x * g x
  have hh : ContDiff ℝ 1 h := (hχ.of_le (by simp)).mul hg
  have hhc : HasCompactSupport h := hχc.mul_right
  have hgg := setIntegral_openPolyhedron_fderiv_apply_of_hasCompactSupport hν hdist c hh hhc v
  have hlhs : ∫ x in openPolyhedron ν c, fderiv ℝ h x v =
      ∫ x in openPolyhedron ν c, fderiv ℝ g x v := by
    refine setIntegral_congr_fun (isOpen_openPolyhedron ν c).measurableSet fun x hx => ?_
    have hev : h =ᶠ[𝓝 x] g := by
      filter_upwards [hχ1 x (subset_closure hx)] with y hy
      simp [h, hy]
    rw [hev.fderiv_eq]
  have hrhs : ∀ i : ι,
      ∫ x in polyhedronFacet ν c i, h x ∂μHE[finrank ℝ F - 1] =
        ∫ x in polyhedronFacet ν c i, g x ∂μHE[finrank ℝ F - 1] := by
    intro i
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx => ?_
    have h1 : χ x = 1 := (hχ1 x (frontier_subset_closure hx.1)).self_of_nhds
    simp [h, h1]
  rw [← hlhs, hgg]
  exact Finset.sum_congr rfl fun i _ => by rw [hrhs i]

/-- **Facet-by-facet Green's first identity on bounded open convex polyhedra.** For `u ∈ C²(F; ℝ)`
and `v ∈ C¹(F; ℝ)`,
`∫_Ω (v Δu + ⟪∇u, ∇v⟫) = ∑ i, ∫_{Γ_i} v ⟪∇u, ν_i⟫ dμHE[finrank ℝ F - 1]`. -/
theorem setIntegral_openPolyhedron_green_first [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {u v : F → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v) :
    ∫ x in openPolyhedron ν c, (v x * Δ u x + ⟪∇ u x, ∇ v x⟫) =
      ∑ i : ι, ∫ x in polyhedronFacet ν c i, v x * ⟪∇ u x, ν i⟫ ∂μHE[finrank ℝ F - 1] := by
  have hgrad_u : ContDiff ℝ 1 (∇ u) :=
    contDiff_iff_contDiffAt.2 fun x => by
      have h0 :=
        contDiffAt_iteratedGradientChain (x := x) (m := 1) (j := 0) hu.contDiffAt (by norm_num)
      rwa [iteratedGradientChain_zero] at h0
  let Φ : F → F := fun x => v x • ∇ u x
  have hΦ : ContDiff ℝ 1 Φ := hv.smul hgrad_u
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd hΦ
  have hlhs : ∀ x : F,
      LinearMap.trace ℝ F (fderiv ℝ Φ x : F →ₗ[ℝ] F) = v x * Δ u x + ⟪∇ u x, ∇ v x⟫ := by
    intro x
    let b := stdOrthonormalBasis ℝ F
    have hdv : HasFDerivAt v (toDual ℝ F (∇ v x)) x :=
      (hv.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have hdgu : HasFDerivAt (∇ u) (iteratedGradientChain u 1 x) x := by
      have hd : DifferentiableAt ℝ (∇ u) x := hgrad_u.differentiable one_ne_zero x
      have heq : iteratedGradientChain u 1 x = fderiv ℝ (∇ u) x := by
        rw [iteratedGradientChain_succ, iteratedGradientChain_zero]
      exact heq ▸ hd.hasFDerivAt
    have hdΦ : HasFDerivAt Φ
        (v x • iteratedGradientChain u 1 x + (toDual ℝ F (∇ v x)).smulRight (∇ u x)) x :=
      hdv.smul hdgu
    rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
    have h1 : LinearMap.trace ℝ F ((v x • iteratedGradientChain u 1 x : F →L[ℝ] F) : F →ₗ[ℝ] F) =
        v x * Δ u x := by
      rw [laplacian_eq_trace_iteratedGradientChain_one]
      change LinearMap.trace ℝ F (v x • (iteratedGradientChain u 1 x : F →ₗ[ℝ] F)) = _
      exact map_smul _ _ _
    have h2 : LinearMap.trace ℝ F (((toDual ℝ F (∇ v x)).smulRight (∇ u x) : F →L[ℝ] F) :
        F →ₗ[ℝ] F) = ⟪∇ u x, ∇ v x⟫ := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
        toDual_apply_apply, inner_smul_right]
      have hcomm : ∑ k, ⟪∇ v x, b k⟫ * ⟪b k, ∇ u x⟫ = ∑ k, ⟪∇ u x, b k⟫ * ⟪b k, ∇ v x⟫ :=
        Finset.sum_congr rfl fun k _ => by
          rw [real_inner_comm (∇ v x), real_inner_comm (∇ u x), mul_comm]
      rw [hcomm, b.sum_inner_mul_inner]
    rw [h1, h2]
  simp_rw [hlhs] at hgg
  rw [hgg]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x _ => ?_
  simp [Φ, real_inner_smul_left]

/-- **Polyhedral Rellich--Pohozaev identity.** Let `(ν, c)` have pairwise distinct unit outer
normals cutting out a bounded open convex polyhedron `Ω = openPolyhedron ν c` with facets
`Γ_i = polyhedronFacet ν c i`. For every `u ∈ C²(F; ℝ)` and every anchor `x₀ ∈ F`,
`∫_Ω ⟪x - x₀, ∇u(x)⟫ Δu(x) = ((finrank ℝ F - 2) / 2) ∫_Ω ‖∇u(x)‖^2 +
∑ i, ∫_{Γ_i} (⟪x - x₀, ∇u(x)⟫ ⟪∇u(x), ν_i⟫ - ((c_i - ⟪x₀, ν_i⟫) / 2) ‖∇u(x)‖^2) dμHE[n - 1]`. -/
theorem setIntegral_openPolyhedron_rellich_pohozaev [Fintype ι] {ν : ι → F} (hν : ∀ i, ‖ν i‖ = 1)
    (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ) (hbdd : IsBounded (openPolyhedron ν c))
    {u : F → ℝ} (hu : ContDiff ℝ 2 u) (x₀ : F) :
    ∫ x in openPolyhedron ν c, ⟪x - x₀, ∇ u x⟫ * Δ u x =
      ((finrank ℝ F : ℝ) - 2) / 2 * (∫ x in openPolyhedron ν c, ‖∇ u x‖ ^ 2) +
      ∑ i : ι, ∫ x in polyhedronFacet ν c i,
        (⟪x - x₀, ∇ u x⟫ * ⟪∇ u x, ν i⟫ - (c i - ⟪x₀, ν i⟫) / 2 * ‖∇ u x‖ ^ 2)
          ∂μHE[finrank ℝ F - 1] := by
  have hgg := setIntegral_openPolyhedron_trace_fderiv hν hdist c hbdd
    (contDiff_rellichVectorField hu x₀)
  have hlhs_pt : ∀ x : F,
      LinearMap.trace ℝ F (fderiv ℝ (rellichVectorField u x₀) x : F →ₗ[ℝ] F) =
        ⟪x - x₀, ∇ u x⟫ * Δ u x - ((finrank ℝ F : ℝ) - 2) / 2 * ‖∇ u x‖ ^ 2 :=
    fun x => trace_fderiv_rellichVectorField hu.contDiffAt x₀
  simp_rw [hlhs_pt] at hgg
  have hgrad_cont : Continuous (∇ u) :=
    (contDiff_iff_contDiffAt.2 fun x => by
      have h0 :=
        contDiffAt_iteratedGradientChain (x := x) (m := 1) (j := 0) hu.contDiffAt (by norm_num)
      rwa [iteratedGradientChain_zero] at h0 : ContDiff ℝ 1 (∇ u)).continuous
  have hΔ_cont : Continuous (Δ u) := by
    let b := stdOrthonormalBasis ℝ F
    have hH_cont : Continuous (iteratedGradientChain u 1) :=
      (contDiff_iff_contDiffAt.2 fun x =>
        contDiffAt_iteratedGradientChain (x := x) (m := 0) (j := 1) hu.contDiffAt
          (by norm_num) : ContDiff ℝ 0 (iteratedGradientChain u 1)).continuous
    have heq : Δ u = fun x => ∑ k, ⟪b k, iteratedGradientChain u 1 x (b k)⟫ := by
      ext x
      rw [laplacian_eq_trace_iteratedGradientChain_one, LinearMap.trace_eq_sum_inner _ b]
      rfl
    rw [heq]
    fun_prop
  have hint_On : ∀ {f : F → ℝ}, Continuous f → IntegrableOn f (openPolyhedron ν c) := by
    intro f hf
    exact (hf.continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
  have hint1 : IntegrableOn (fun x => ⟪x - x₀, ∇ u x⟫ * Δ u x) (openPolyhedron ν c) :=
    hint_On (((continuous_id.sub continuous_const).inner hgrad_cont).mul hΔ_cont)
  have hint2 : IntegrableOn (fun x => ((finrank ℝ F : ℝ) - 2) / 2 * ‖∇ u x‖ ^ 2)
      (openPolyhedron ν c) :=
    hint_On (continuous_const.mul (hgrad_cont.norm.pow 2))
  rw [integral_sub hint1 hint2, integral_const_mul] at hgg
  have hrhs_congr : ∀ i : ι,
      ∫ x in polyhedronFacet ν c i, ⟪rellichVectorField u x₀ x, ν i⟫ ∂μHE[finrank ℝ F - 1] =
        ∫ x in polyhedronFacet ν c i,
          (⟪x - x₀, ∇ u x⟫ * ⟪∇ u x, ν i⟫ - (c i - ⟪x₀, ν i⟫) / 2 * ‖∇ u x‖ ^ 2)
            ∂μHE[finrank ℝ F - 1] := by
    intro i
    refine setIntegral_congr_fun (measurableSet_polyhedronFacet ν c i) fun x hx => ?_
    have hx_nu : ⟪x - x₀, ν i⟫ = c i - ⟪x₀, ν i⟫ := by rw [inner_sub_left, hx.2]
    rw [rellichVectorField_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hx_nu]
    ring
  simp_rw [hrhs_congr] at hgg
  linarith

/-- **Polyhedral Rellich--Pohozaev identity under homogeneous Dirichlet boundary values.** If
`u ∈ C²(F; ℝ)` vanishes on every facet `polyhedronFacet ν c i`, then
`∫_Ω ⟪x - x₀, ∇u(x)⟫ Δu(x) - ((finrank ℝ F - 2) / 2) ∫_Ω ‖∇u(x)‖^2 =
(1 / 2) * ∑ i, (c i - ⟪x₀, ν i⟫) * ∫_{Γ_i} ⟪∇u(x), ν_i⟫^2 dμHE[finrank ℝ F - 1]`. -/
theorem setIntegral_openPolyhedron_rellich_pohozaev_of_eq_zero_on_facets [Fintype ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ i, ∀ x ∈ polyhedronFacet ν c i, u x = 0) (x₀ : F) :
    (∫ x in openPolyhedron ν c, ⟪x - x₀, ∇ u x⟫ * Δ u x) -
        ((finrank ℝ F : ℝ) - 2) / 2 * (∫ x in openPolyhedron ν c, ‖∇ u x‖ ^ 2) =
      1 / 2 * ∑ i : ι, (c i - ⟪x₀, ν i⟫) *
        ∫ x in polyhedronFacet ν c i, ⟪∇ u x, ν i⟫ ^ 2 ∂μHE[finrank ℝ F - 1] := by
  have hbase := setIntegral_openPolyhedron_rellich_pohozaev hν hdist c hbdd hu x₀
  have hfacet_eq : ∀ i : ι,
      ∫ x in polyhedronFacet ν c i,
          (⟪x - x₀, ∇ u x⟫ * ⟪∇ u x, ν i⟫ - (c i - ⟪x₀, ν i⟫) / 2 * ‖∇ u x‖ ^ 2)
            ∂μHE[finrank ℝ F - 1] =
        1 / 2 * ((c i - ⟪x₀, ν i⟫) *
          ∫ x in polyhedronFacet ν c i, ⟪∇ u x, ν i⟫ ^ 2 ∂μHE[finrank ℝ F - 1]) := by
    intro i
    have hdiff := euclideanHausdorffMeasure_polyhedronFacet_diff_open_eq_zero hν hdist c i
    have hmeas_open : MeasurableSet (openPolyhedronFacet ν c i) := by
      have heq : openPolyhedronFacet ν c i =
          polyhedronFacet ν c i ∩ ⋂ j : {j : ι // j ≠ i}, {z : F | ⟪z, ν j.val⟫ < c j.val} := by
        ext z
        simp only [mem_openPolyhedronFacet_iff, mem_inter_iff, mem_polyhedronFacet_iff, mem_iInter,
          mem_ofPred_eq, Subtype.forall, and_assoc]
      rw [heq]
      exact (measurableSet_polyhedronFacet ν c i).inter (MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
    have hsub : openPolyhedronFacet ν c i ⊆ polyhedronFacet ν c i := fun x hx => ⟨hx.1, hx.2.1⟩
    have hae_eq : ∀ x ∈ openPolyhedronFacet ν c i,
        ⟪x - x₀, ∇ u x⟫ * ⟪∇ u x, ν i⟫ - (c i - ⟪x₀, ν i⟫) / 2 * ‖∇ u x‖ ^ 2 =
          1 / 2 * ((c i - ⟪x₀, ν i⟫) * ⟪∇ u x, ν i⟫ ^ 2) := by
      intro x hx
      obtain ⟨δ, hδ, -, hfr_ball⟩ := exists_ball_inter_openPolyhedron_eq_halfSpace hν c hx
      have hconst_ball : ∀ z ∈ ball x δ ∩ {z : F | ⟪z, ν i⟫ = c i}, u z = u x := by
        intro z hz
        have hz_fr : z ∈ frontier (openPolyhedron ν c) ∩ ball x δ :=
          hfr_ball.symm.subset ⟨hz.2, hz.1⟩
        rw [hu0 i z ⟨hz_fr.1, hz.2⟩, hu0 i x ⟨hx.1, hx.2.1⟩]
      have hrel := inner_rellichVectorField_eq_on_hyperplane_of_const (x₀ := x₀) (hν i) isOpen_ball
        (mem_ball_self hδ) hx.2.1 ((hu.of_le one_le_two).differentiable one_ne_zero x) hconst_ball
      have hx_nu : ⟪x - x₀, ν i⟫ = c i - ⟪x₀, ν i⟫ := by rw [inner_sub_left, hx.2.1]
      rw [rellichVectorField_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        hx_nu] at hrel
      linarith
    have h1 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_polyhedronFacet ν c i).nullMeasurableSet hsub
      (measure_eq_zero_iff_ae_notMem.1 hdiff |>.mono fun x hx hxs => absurd hxs hx)
      (f := fun x => ⟪x - x₀, ∇ u x⟫ * ⟪∇ u x, ν i⟫ - (c i - ⟪x₀, ν i⟫) / 2 * ‖∇ u x‖ ^ 2)
    have h2 := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_polyhedronFacet ν c i).nullMeasurableSet hsub
      (measure_eq_zero_iff_ae_notMem.1 hdiff |>.mono fun x hx hxs => absurd hxs hx)
      (f := fun x => ⟪∇ u x, ν i⟫ ^ 2)
    rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun hmeas_open hae_eq
  rw [hbase, add_sub_cancel_left]
  simp_rw [hfacet_eq, ← Finset.mul_sum]

/-- When the anchor `x₀` belongs to `closedPolyhedron ν c`, the Rellich--Pohozaev boundary term
for a `C²` function vanishing on all facets is nonnegative. -/
theorem nonneg_rellich_pohozaev_boundary_of_mem_closedPolyhedron [Finite ι] {ν : ι → F}
    (hν : ∀ i, ‖ν i‖ = 1) (hdist : Pairwise fun i j => ν i ≠ ν j) (c : ι → ℝ)
    (hbdd : IsBounded (openPolyhedron ν c)) {u : F → ℝ} (hu : ContDiff ℝ 2 u)
    (hu0 : ∀ i, ∀ x ∈ polyhedronFacet ν c i, u x = 0) {x₀ : F}
    (hx₀ : x₀ ∈ closedPolyhedron ν c) :
    0 ≤ (∫ x in openPolyhedron ν c, ⟪x - x₀, ∇ u x⟫ * Δ u x) -
        ((finrank ℝ F : ℝ) - 2) / 2 * (∫ x in openPolyhedron ν c, ‖∇ u x‖ ^ 2) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [setIntegral_openPolyhedron_rellich_pohozaev_of_eq_zero_on_facets hν hdist c hbdd hu hu0 x₀]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg (sub_nonneg.2 (hx₀ i)) (integral_nonneg fun _ => sq_nonneg _)

end FacetGaussGreen

end TauCeti

end
