/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import PaperLib.Analysis.BoundedVariation.EuclideanZeroExtension
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# General-`p` Euclidean Frontier Trace, Lattice Truncations, and `BV` Zero-Extension

Under standard Lean axioms, this module develops general-exponent boundary trace theory
(`1 ≤ p < ∞`), global Sobolev extension and Rellich–Kondrachov compactness (`1 ≤ p ≤ ∞`),
Stampacchia lattice and shifted-truncation boundary formulas, and zero-extension into `BV(ℝᵐ)` on
bounded Lipschitz domains `Ω : Opens (EuclideanSpace ℝ (Fin m))`:

1. **Separated Lipschitz domain unions, global Sobolev extension, smooth density, and
   Rellich–Kondrachov compactness**:
   - `SobolevTrace.frontier_union_of_disjoint_closure`,
     `MeasureTheory.IsBoundedLipschitzDomain.union_of_disjoint_closure`, and
     `SobolevTrace.isBoundedLipschitzDomain_ball_union_ball`: closure of bounded Lipschitz domains
     under unions with disjoint closures, and separated two-ball domains in `ℝᵐ` (`m ≥ 2`).
   - `SobolevTrace.exists_extensionL_of_isBoundedLipschitzDomain`: global bounded linear extension
     `W1p volume Ω p →L[ℝ] W1p volume ⊤ p` for all `1 ≤ p ≤ ∞` (including `p = 1` and `p = ∞`).
   - `SobolevTrace.denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain` and
     `SobolevTrace.dense_setOf_exists_continuous_value_ae_eq_lp`: density of whole-space smooth
     compactly supported restrictions and continuous-up-to-boundary functions in `W1p volume Ω p`
     (`1 ≤ p < ∞`).
   - `SobolevTrace.isCompactOperator_valueL_of_isBoundedLipschitzDomain_lp`,
     `SobolevTrace.exists_isCompactOperator_of_isBoundedLipschitzDomain_lp`, and
     `SobolevTrace.exists_eLpNorm_value_sub_setAverage_le_of_isBoundedLipschitzDomain`: general-`p`
     and subcritical Rellich–Kondrachov compact embeddings plus the `L^p` Poincaré–Wirtinger
     inequality on preconnected bounded Lipschitz domains.
2. **General-`p` Euclidean frontier trace (`1 ≤ p < ∞`)**:
   - Definition (`SobolevTrace.euclideanLipTraceLp`), continuous-up-to-boundary evaluation
     (`SobolevTrace.euclideanLipTraceLp_ae_eq_of_continuousOn`), uniqueness
     (`SobolevTrace.eq_euclideanLipTraceLp`), smooth density evaluation
     (`SobolevTrace.euclideanLipTraceLp_restrictL_ofTestFunctionₗ_ae`), evaluation on constants
     (`SobolevTrace.constW1pLp`, `SobolevTrace.euclideanLipTraceLp_const_ae`,
     `SobolevTrace.euclideanLipTraceLp_constW1pLp`,
     `SobolevTrace.euclideanLipTraceLp_constW1pLp_ae`), smooth cutoff multiplication
     (`SobolevTrace.euclideanLipTraceLp_contDiffSMul_ae`), and kernel equivalences
     (`SobolevTrace.mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero`,
     `SobolevTrace.euclideanLipTraceLp_eq_zero_iff`,
     `SobolevTrace.sub_mem_w1p0Submodule_iff_euclideanLipTraceLp_eq`,
     `SobolevTrace.ker_euclideanLipTraceLp`).
3. **Banach lattice and shifted Stampacchia truncation compatibility (`1 ≤ p < ∞`)**:
   - `SobolevTrace.euclideanLipTraceLp_posPart`, `SobolevTrace.euclideanLipTraceLp_posPart_ae`,
     `SobolevTrace.euclideanLipTraceLp_abs`, `SobolevTrace.euclideanLipTraceLp_abs_ae`,
     `SobolevTrace.euclideanLipTraceLp_nonneg_ae`, `SobolevTrace.euclideanLipTraceLp_mono_ae`,
     and `SobolevTrace.euclideanLipTraceLp_posPartAbove_ae`.
4. **Zero-extension into `BV(ℝᵐ)` (`1 ≤ p < ∞`)**:
   - `SobolevTrace.euclideanHausdorffMeasure_le_hausdorffMeasure`: normalization bound
     `μHE[k] ≤ μH[k]` for every `k : ℕ`.
   - `SobolevTrace.memBV_indicator_w1p_euclidean`,
     `SobolevTrace.totalVariationOn_indicator_w1p_euclideanSurfaceMeasure_le`,
     `SobolevTrace.totalVariationOn_indicator_w1p_euclideanHausdorffMeasure_le`, and
     `SobolevTrace.totalVariationOn_indicator_w1p_euclidean_le`.
5. **Unit-ball sharpness and sign-changing boundary witnesses**:
   - `SobolevTrace.exists_unitBall_euclideanLipTraceLp_bv_sharp` and
     `SobolevTrace.exists_planarDisc_signChanging_and_dirichlet_witnesses`.

## References

* Vincenzo Amato, Andrea Gentile, Alba Lia Masiello, *Comparison results for solutions to
  p-Laplace equations with Robin boundary conditions*, arXiv:2101.08099 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

namespace SobolevTrace

/-! ### 1. Coordinate-Split Helpers, Global Extension, Density, and Rellich–Kondrachov -/

private lemma dim_pos_of_isBoundedLipschitzDomain {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω) : 0 < m :=
  (hasLipschitzBoundary_iff.mp (isBoundedLipschitzDomain_iff.mp hΩ).2.choose_spec.choose_spec).1

private def euclideanSplitOpens {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) :=
  ⟨euclideanSplitEquiv hm '' (Ω : Set (EuclideanSpace ℝ (Fin m))),
    (euclideanSplitEquiv hm).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma euclideanSplitOpens_preimage_eq {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (Ω : Set (EuclideanSpace ℝ (Fin m))) =
      (euclideanSplitEquiv hm).toAffineIsometryEquiv ⁻¹'
        (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) :=
  ((euclideanSplitEquiv hm).injective.preimage_image _).symm

private lemma euclideanSplitOpens_eq_preimage {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) =
      (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  (euclideanSplitEquiv hm).toEquiv.image_eq_preimage_symm _

private lemma measurePreserving_euclideanSplitEquiv_restrict {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (volume.restrict (euclideanSplitOpens hm Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))) := by
  have hpre := euclideanSplitOpens_preimage_eq hm Ω
  change (Ω : Set _) = (euclideanSplitEquiv hm) ⁻¹' (euclideanSplitOpens hm Ω : Set _) at hpre
  rw [hpre]
  exact (measurePreserving_euclideanSplitEquiv hm).restrict_preimage
    (euclideanSplitOpens hm Ω).isOpen.measurableSet

private lemma measurePreserving_euclideanSplitEquiv_symm_restrict {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm).symm
      (volume.restrict (euclideanSplitOpens hm Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hpre := euclideanSplitOpens_eq_preimage hm Ω
  change (euclideanSplitOpens hm Ω : Set _) = (euclideanSplitEquiv hm).symm ⁻¹' (Ω : Set _) at hpre
  rw [hpre]
  exact (euclideanSplitEquiv hm).symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet

private lemma measurePreserving_euclideanSplitEquiv_surface {m : ℕ} (hm : 0 < m)
    (Ω : Opens (EuclideanSpace ℝ (Fin m))) :
    MeasurePreserving (euclideanSplitEquiv hm)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))).restrict
        (frontier
          (euclideanSplitOpens hm Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hm)
      (μHE[m - 1] : Measure (EuclideanSpace ℝ (Fin m)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) := by
    refine ⟨(euclideanSplitEquiv hm).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hm).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hm ⁻¹' s = (euclideanSplitEquiv hm).symm '' s :=
      ((euclideanSplitEquiv hm).symm.toEquiv.image_eq_preimage_symm s).symm
    rw [hpre]
    exact (euclideanSplitEquiv hm).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : euclideanSplitEquiv hm ⁻¹' frontier (euclideanSplitOpens hm Ω : Set _) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    change euclideanSplitEquiv hm ⁻¹'
        frontier ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _)) = _
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hm).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private lemma euclideanSurfaceMeasure_ball_pos_of_mem_frontier {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω)
    {z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ frontier Ω) {δ : ℝ} (hδ : 0 < δ) :
    0 < euclideanSurfaceMeasure Ω (ball z δ) := by
  rw [euclideanSurfaceMeasure_apply Ω isOpen_ball.measurableSet,
    pos_iff_ne_zero, ne_eq, Measure.euclideanHausdorffMeasure_eq_zero_iff,
    ← ne_eq, ← pos_iff_ne_zero]
  rcases isBoundedLipschitzDomain_iff.mp hΩ with ⟨_, r₀, M, hL⟩
  rcases hasLipschitzBoundary_iff.mp hL with ⟨hd, hr₀, hM, _, hcharts⟩
  obtain ⟨C, hcent, hC0, hClip, hCmatch⟩ := hcharts z hz
  let r₁ : ℝ := min (r₀ / 2) (δ / (2 * (1 + M)))
  have hr₁ : 0 < r₁ := by positivity
  have hpos_b : 0 < μH[(m - 1 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r₁) := by
    rw [pos_iff_ne_zero]; intro h0
    rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m - 1)] at h0
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (m - 1))) hr₁).ne' h0
  let proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m - 1)) :=
    fun w ↦ tangentialCoord (C.toCoord w)
  have hproj_lip : LipschitzWith 1 proj := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hrot : C.toCoord a - C.toCoord b = C.rotation (a - b) := by
      rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, ← map_sub,
        sub_sub_sub_cancel_right]
    have hsub : proj a - proj b = tangentialCoord (C.rotation (a - b)) := by
      rw [← hrot]; ext i; simp [proj]
    rw [hsub]; exact (norm_tangentialCoord_le _).trans_eq (C.rotation.norm_map _)
  have hball_sub : ball (0 : EuclideanSpace ℝ (Fin (m - 1))) r₁ ⊆
      proj '' (ball z δ ∩ frontier Ω) := by
    intro y' hy'; rw [mem_ball_zero_iff] at hy'
    let w : EuclideanSpace ℝ (Fin m) := C.fromCoord (@euclideanSplitJoin m y' (C.profile y'))
    have hy'_r0 : ‖y'‖ < r₀ := hy'.trans_le ((min_le_left _ _).trans (half_le_self hr₀.le))
    have hw_fr : w ∈ frontier Ω :=
      C.graphPoint_mem_frontier hd hr₀ hM.le hC0 hClip hCmatch hy'_r0
    have hw_ball : w ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, ← hcent]
      dsimp only [w]
      rw [BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left, C.rotation.symm.norm_map]
      have hsq := norm_sq_euclideanSplitJoin hd y' (C.profile y')
      have hp_le : |C.profile y'| ≤ M * ‖y'‖ := by
        simpa [hC0, sub_zero, dist_zero_right] using hClip y' 0
      have hp_sq : (C.profile y') ^ 2 ≤ (M * ‖y'‖) ^ 2 := by
        rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hp_le
      have hnorm_le : ‖@euclideanSplitJoin m y' (C.profile y')‖ ≤ (1 + M) * ‖y'‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]; nlinarith [norm_nonneg y']
      have hy'_δ : (1 + M) * ‖y'‖ < δ := by
        have hlt : ‖y'‖ < δ / (2 * (1 + M)) := hy'.trans_le (min_le_right _ _)
        have h1 : (1 + M) * ‖y'‖ < δ / 2 := by
          calc (1 + M) * ‖y'‖ < (1 + M) * (δ / (2 * (1 + M))) :=
                mul_lt_mul_of_pos_left hlt (by positivity)
            _ = δ / 2 := by field_simp
        linarith
      exact hnorm_le.trans_lt hy'_δ
    exact ⟨w, ⟨hw_ball, hw_fr⟩, by simp [proj, w]⟩
  have hle := (measure_mono (μ := μH[(m - 1 : ℕ)]) hball_sub).trans
    (hproj_lip.hausdorffMeasure_image_le (Nat.cast_nonneg (m - 1)) (ball z δ ∩ frontier Ω))
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
  exact hpos_b.trans_le hle

private lemma eqOn_frontier_of_continuousOn_of_ae_eq {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsBoundedLipschitzDomain Ω)
    {f g : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (frontier Ω)) (hg : ContinuousOn g (frontier Ω))
    (hfg : f =ᵐ[euclideanSurfaceMeasure Ω] g) :
    EqOn f g (frontier Ω) := by
  intro z hz
  by_contra hne
  have hnhds : ∀ᶠ x in 𝓝[frontier Ω] z, f x - g x ≠ 0 :=
    ((hf z hz).sub (hg z hz)).eventually_ne (sub_ne_zero.mpr hne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ, hδ_prop⟩ := hnhds
  have hpos : 0 < euclideanSurfaceMeasure Ω (ball z δ) :=
    euclideanSurfaceMeasure_ball_pos_of_mem_frontier hΩ hz hδ
  have hfr_ae : ∀ᵐ x ∂euclideanSurfaceMeasure Ω, x ∈ frontier Ω := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  have hbot : ∃ x ∈ ball z δ, x ∈ frontier Ω ∧ f x = g x := by
    by_contra hnone
    have hsub : ball z δ ⊆ {x | ¬ (x ∈ frontier Ω ∧ f x = g x)} :=
      fun x hx hx' ↦ hnone ⟨x, hx, hx'⟩
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp (hfr_ae.and hfg)))
  obtain ⟨x, hxb, hxfr, hxeq⟩ := hbot
  exact hδ_prop hxb hxfr (sub_eq_zero.mpr hxeq)

/-- For open sets `Ω₁, Ω₂` with disjoint closures, the topological frontier of `Ω₁ ∪ Ω₂` equals
`frontier Ω₁ ∪ frontier Ω₂`. -/
theorem frontier_union_of_disjoint_closure {X : Type*} [TopologicalSpace X]
    {Ω₁ Ω₂ : Set X} (ho₁ : IsOpen Ω₁) (ho₂ : IsOpen Ω₂)
    (hdisj : Disjoint (closure Ω₁) (closure Ω₂)) :
    frontier (Ω₁ ∪ Ω₂) = frontier Ω₁ ∪ frontier Ω₂ := by
  refine Subset.antisymm
    ((frontier_union_subset Ω₁ Ω₂).trans (union_subset_union inter_subset_left inter_subset_right))
    ?_
  rintro x (hx₁ | hx₂)
  · rw [frontier, (ho₁.union ho₂).interior_eq]; rw [frontier, ho₁.interior_eq] at hx₁
    refine ⟨closure_mono subset_union_left hx₁.1, fun hm ↦ hm.elim hx₁.2 fun hm₂ ↦
      hdisj.le_bot ⟨hx₁.1, subset_closure hm₂⟩⟩
  · rw [frontier, (ho₁.union ho₂).interior_eq]; rw [frontier, ho₂.interior_eq] at hx₂
    refine ⟨closure_mono subset_union_right hx₂.1, fun hm ↦ hm.elim (fun hm₁ ↦
      hdisj.le_bot ⟨subset_closure hm₁, hx₂.1⟩) hx₂.2⟩

private lemma exists_pos_ball_disjoint_of_compact_closed {X : Type*} [PseudoMetricSpace X]
    {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hd : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, Disjoint (ball x δ) F := by
  refine IsCompact.induction_on hK ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ h x (hst hx)⟩)
    (fun s t ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩ ↦ ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ hx.elim
      (fun hs ↦ (h₁ x hs).mono_left (ball_subset_ball (min_le_left _ _)))
      (fun ht ↦ (h₂ x ht).mono_left (ball_subset_ball (min_le_right _ _)))⟩)
    fun x hxK ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl x fun hxF ↦ hd.le_bot ⟨hxK, hxF⟩
  refine ⟨ball x (r / 2), nhdsWithin_le_nhds (ball_mem_nhds x (half_pos hr)),
    r / 2, half_pos hr, fun y hy ↦ disjoint_left.mpr fun w hw hwF ↦ hball ?_ hwF⟩
  rw [mem_ball] at hy hw ⊢
  calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
    _ < r / 2 + r / 2 := add_lt_add hw hy
    _ = r := add_halves r

private lemma matchesCylinder_union_of_disjoint {m : ℕ} {C : BoundaryGraphChart m}
    {r₀ M r₁ M₁ δ : ℝ} {A B : Set (EuclideanSpace ℝ (Fin m))}
    (hm : 0 < m) (hr₀ : 0 < r₀) (hM : 0 < M) (hM₁ : 0 < M₁) (hM_le : M₁ ≤ M)
    (hMr : (2 * M + 2) * r₀ ≤ (2 * M₁ + 2) * r₁) (hδ : (2 * M + 3) * r₀ ≤ δ)
    (hdisj_ball : Disjoint (ball C.center δ) (closure B))
    (hopen₁ : IsOpen A) (hopen₂ : IsOpen B) (hdisj_cl : Disjoint (closure A) (closure B))
    (hmatch : C.MatchesCylinder r₁ M₁ A) :
    C.MatchesCylinder r₀ M (A ∪ B) := by
  have hr_le : r₀ ≤ r₁ := by nlinarith
  have hcyl_sub : boundaryCylinder m r₀ M ⊆ boundaryCylinder m r₁ M₁ := fun y hy ↦ by
    rw [mem_boundaryCylinder] at hy ⊢; exact ⟨hy.1.trans_le hr_le, hy.2.trans_le hMr⟩
  have hδ_pos : 0 < δ := (mul_pos (by positivity) hr₀).trans_le hδ
  have hnot_clos : ∀ y ∈ boundaryCylinder m r₀ M, C.fromCoord y ∉ closure B := by
    intro y hy hcl; apply hdisj_ball.le_bot ⟨?_, hcl⟩
    rw [mem_boundaryCylinder] at hy
    rw [mem_ball, dist_eq_norm, BoundaryGraphChart.fromCoord_apply, add_sub_cancel_left,
      C.rotation.symm.norm_map]
    have hsq : ‖y‖ ^ 2 = ‖tangentialCoord y‖ ^ 2 + (verticalCoord y) ^ 2 := by
      have h := norm_sq_euclideanSplitJoin hm (tangentialCoord y) (verticalCoord y)
      rwa [euclideanSplitJoin_tangentialCoord_verticalCoord] at h
    have hv_sq : (verticalCoord y) ^ 2 < ((2 * M + 2) * r₀) ^ 2 :=
      (sq_abs (verticalCoord y)).symm ▸ (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr hy.2
    have ht_sq : ‖tangentialCoord y‖ ^ 2 < r₀ ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hr₀.le).mpr hy.1
    have hδ_sq : ((2 * M + 3) * r₀) ^ 2 ≤ δ ^ 2 := (sq_le_sq₀ (by positivity) hδ_pos.le).mpr hδ
    have hy_sq : ‖y‖ ^ 2 < δ ^ 2 := by nlinarith [mul_pos hM hr₀, sq_pos_of_pos hr₀]
    exact (sq_lt_sq₀ (norm_nonneg _) hδ_pos.le).mp hy_sq
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch ⊢
  refine ⟨?_, ?_⟩
  · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_union, mem_ofPred_eq]
    refine ⟨fun ⟨hab, hy⟩ ↦ ?_, fun ⟨hy, hlt⟩ ↦ ?_⟩
    · have hm1 : y ∈ C.toCoord '' A ∩ boundaryCylinder m r₁ M₁ :=
        ⟨C.mem_image_toCoord.mpr (hab.resolve_right fun hb ↦ hnot_clos y hy (subset_closure hb)),
          hcyl_sub hy⟩
      rw [hmatch.1, mem_ofPred_eq] at hm1; exact ⟨hy, hm1.2⟩
    · have hm1 : y ∈ {v | v ∈ boundaryCylinder m r₁ M₁ ∧
          C.profile (tangentialCoord v) < verticalCoord v} := ⟨hcyl_sub hy, hlt⟩
      rw [← hmatch.1, mem_inter_iff, C.mem_image_toCoord] at hm1; exact ⟨Or.inl hm1.1, hy⟩
  · rw [frontier_union_of_disjoint_closure hopen₁ hopen₂ hdisj_cl]
    ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_union, mem_ofPred_eq]
    refine ⟨fun ⟨hab, hy⟩ ↦ ?_, fun ⟨hy, heq⟩ ↦ ?_⟩
    · have hm2 : y ∈ C.toCoord '' frontier A ∩ boundaryCylinder m r₁ M₁ :=
        ⟨C.mem_image_toCoord.mpr
          (hab.resolve_right fun hb ↦ hnot_clos y hy (frontier_subset_closure hb)), hcyl_sub hy⟩
      rw [hmatch.2, mem_ofPred_eq] at hm2; exact ⟨hy, hm2.2⟩
    · have hm2 : y ∈ {v | v ∈ boundaryCylinder m r₁ M₁ ∧
          verticalCoord v = C.profile (tangentialCoord v)} := ⟨hcyl_sub hy, heq⟩
      rw [← hmatch.2, mem_inter_iff, C.mem_image_toCoord] at hm2; exact ⟨Or.inl hm2.1, hy⟩

end SobolevTrace

namespace MeasureTheory

open Bornology Filter Metric Set TauCeti.PDE SobolevTrace

/-- **Union of bounded Lipschitz domains with disjoint closures.** If `Ω₁, Ω₂ ⊆ ℝᵐ` are bounded
Lipschitz domains such that `Disjoint (closure Ω₁) (closure Ω₂)`, then `Ω₁ ∪ Ω₂` is a bounded
Lipschitz domain. -/
theorem IsBoundedLipschitzDomain.union_of_disjoint_closure {m : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin m))}
    (h₁ : IsBoundedLipschitzDomain Ω₁) (h₂ : IsBoundedLipschitzDomain Ω₂)
    (hdisj : Disjoint (closure Ω₁) (closure Ω₂)) :
    IsBoundedLipschitzDomain (Ω₁ ∪ Ω₂) := by
  rcases isBoundedLipschitzDomain_iff.mp h₁ with ⟨hb₁, r₁, M₁, hL₁⟩
  rcases isBoundedLipschitzDomain_iff.mp h₂ with ⟨hb₂, r₂, M₂, hL₂⟩
  rcases hasLipschitzBoundary_iff.mp hL₁ with ⟨hm, hr₁, hM₁, ho₁, hcharts₁⟩
  rcases hasLipschitzBoundary_iff.mp hL₂ with ⟨_, hr₂, hM₂, ho₂, hcharts₂⟩
  obtain ⟨δ, hδ, hsep₁⟩ := exists_pos_ball_disjoint_of_compact_closed
    hb₁.isCompact_closure isClosed_closure hdisj
  let M : ℝ := max M₁ M₂
  have hM : 0 < M := lt_max_of_lt_left hM₁
  let r₀ : ℝ := min (min ((2 * M₁ + 2) * r₁ / (2 * M + 2))
    ((2 * M₂ + 2) * r₂ / (2 * M + 2))) (δ / (2 * M + 3))
  have hr₀ : 0 < r₀ := by positivity
  have hMr₁ : (2 * M + 2) * r₀ ≤ (2 * M₁ + 2) * r₁ :=
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hMr₂ : (2 * M + 2) * r₀ ≤ (2 * M₂ + 2) * r₂ :=
    (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _))
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hδ_le : (2 * M + 3) * r₀ ≤ δ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hb₁.union hb₂, r₀, M, hasLipschitzBoundary_iff.mpr ⟨hm, hr₀, hM, ho₁.union ho₂, ?_⟩⟩
  intro z hz
  rw [frontier_union_of_disjoint_closure ho₁ ho₂ hdisj] at hz
  rcases hz with hz₁ | hz₂
  · obtain ⟨C, hcent, h0, hlip₁, hmatch₁⟩ := hcharts₁ z hz₁
    refine ⟨C, hcent, h0, fun a b ↦ (hlip₁ a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) (norm_nonneg _)),
      matchesCylinder_union_of_disjoint hm hr₀ hM hM₁ (le_max_left M₁ M₂) hMr₁ hδ_le
        (hcent ▸ hsep₁ z (frontier_subset_closure hz₁)) ho₁ ho₂ hdisj hmatch₁⟩
  · obtain ⟨C, hcent, h0, hlip₂, hmatch₂⟩ := hcharts₂ z hz₂
    refine ⟨C, hcent, h0, fun a b ↦ (hlip₂ a b).trans
      (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) (norm_nonneg _)), ?_⟩
    have hdisj_z : Disjoint (ball C.center δ) (closure Ω₁) := by
      rw [hcent, disjoint_left]; intro w hw hw₁; rw [mem_ball, dist_comm] at hw
      exact (hsep₁ w hw₁).le_bot ⟨hw, frontier_subset_closure hz₂⟩
    rw [union_comm]
    exact matchesCylinder_union_of_disjoint hm hr₀ hM hM₂ (le_max_right M₁ M₂) hMr₂ hδ_le
      hdisj_z ho₂ ho₁ hdisj.symm hmatch₂

end MeasureTheory

namespace SobolevTrace

/-- **Separated two-ball Lipschitz domain.** For `m ≥ 2`, centers `c₁, c₂ ∈ ℝᵐ`, and radii
`r₁, r₂ > 0` satisfying `r₁ + r₂ < dist c₁ c₂`, the union `ball c₁ r₁ ∪ ball c₂ r₂` is a bounded
Lipschitz domain in `ℝᵐ`. -/
theorem isBoundedLipschitzDomain_ball_union_ball {m : ℕ} (hm : 2 ≤ m)
    (c₁ c₂ : EuclideanSpace ℝ (Fin m)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdist : r₁ + r₂ < dist c₁ c₂) :
    IsBoundedLipschitzDomain (ball c₁ r₁ ∪ ball c₂ r₂) := by
  have h₁ :=
    (isBoundedCkHolderDomain_ball hm le_rfl le_rfl zero_le_one hr₁ c₁).isBoundedLipschitzDomain
  have h₂ :=
    (isBoundedCkHolderDomain_ball hm le_rfl le_rfl zero_le_one hr₂ c₂).isBoundedLipschitzDomain
  refine h₁.union_of_disjoint_closure h₂ ?_
  rw [closure_ball c₁ hr₁.ne', closure_ball c₂ hr₂.ne', disjoint_left]; intro x hx₁ hx₂
  rw [mem_closedBall] at hx₁ hx₂
  have htri : dist c₁ c₂ ≤ dist x c₁ + dist x c₂ := dist_comm x c₁ ▸ dist_triangle c₁ x c₂
  linarith

section ExtensionAndCompactness

variable {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Global bounded linear Sobolev extension on Euclidean bounded Lipschitz domains.**
For every `1 ≤ p ≤ ∞` (including both endpoint exponents `p = 1` and `p = ∞`) and every bounded
Lipschitz domain `Ω : Opens (EuclideanSpace ℝ (Fin m))`, there exists a continuous linear
extension operator `T : W1p volume Ω p →L[ℝ] W1p volume ⊤ p` satisfying
`(W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p)`. -/
theorem exists_extensionL_of_isBoundedLipschitzDomain {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin m))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨_, hLD, hb'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  obtain ⟨T₀, hT₀⟩ :=
    W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := euclideanSplitOpens hm Ω) (p := p) hLD hb'
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pushΩ : W1p volume Ω p →L[ℝ] W1p volume (euclideanSplitOpens hm Ω) p :=
    W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω)
  have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin m))) : Set _) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) : Set _) := by simp
  let pullTop : W1p volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))) p →L[ℝ]
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin m))) p :=
    W1p.compAffineIsometryEquivL e htop_pre
  refine ⟨pullTop.comp (T₀.comp pushΩ), ContinuousLinearMap.ext fun u ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  apply W1p.ext_value; apply Lp.ext
  have h1 := W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (pullTop (T₀ (pushΩ u)))
  have h2 : W1p.value (pullTop (T₀ (pushΩ u))) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ W1p.value (T₀ (pushΩ u)) (e x) :=
    ae_restrict_of_ae_restrict_of_subset (subset_univ (Ω : Set (EuclideanSpace ℝ (Fin m))))
      (W1p.value_compAffineIsometryEquivL_ae e htop_pre (T₀ (pushΩ u)))
  have hT₀_app : W1p.restrictL (le_top : euclideanSplitOpens hm Ω ≤ ⊤) (T₀ (pushΩ u)) =
      pushΩ u := DFunLike.congr_fun hT₀.1 (pushΩ u)
  have h3_split : W1p.value (T₀ (pushΩ u)) =ᵐ[volume.restrict (euclideanSplitOpens hm Ω : Set _)]
      fun z ↦ W1p.value u (e.symm z) :=
    ((W1p.value_restrictL_ae (le_top : euclideanSplitOpens hm Ω ≤ ⊤) (T₀ (pushΩ u))).symm.trans
      (Filter.EventuallyEq.of_eq (congrArg (fun w ↦ ⇑(W1p.value w)) hT₀_app))).trans
      (W1p.value_compAffineIsometryEquivL_ae e.symm (euclideanSplitOpens_eq_preimage hm Ω) u)
  have h3 : (fun x ↦ W1p.value (T₀ (pushΩ u)) (e x)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u :=
    ((measurePreserving_euclideanSplitEquiv_restrict hm Ω).quasiMeasurePreserving.ae
      h3_split).mono fun x hx ↦
      (hx : W1p.value (T₀ (pushΩ u)) (e x) = W1p.value u (e.symm (e x))).trans
        (congrArg (W1p.value u) (e.symm_apply_apply x))
  exact Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans h2 h3)

/-- **Density of smooth compactly supported whole-space restrictions** in `W^{1,p}(Ω)` (`1 ≤ p < ∞`)
on a bounded Lipschitz domain `Ω ⊆ ℝᵐ`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ) := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isBoundedLipschitzDomain (p := p) hΩ
  have hsurj : Function.Surjective (W1p.restrictL (mu := volume) (p := p) (le_top : Ω ≤ ⊤)) :=
    fun u ↦ ⟨T u, DFunLike.congr_fun hT u⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top hp)
    (W1p.restrictL le_top).continuous

/-- **Density of functions continuous up to the boundary** in `W^{1,p}(Ω)` (`1 ≤ p < ∞`) on a
bounded Lipschitz domain `Ω ⊆ ℝᵐ`. -/
theorem dense_setOf_exists_continuous_value_ae_eq_lp (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    Dense {u : W1p volume Ω p | ∃ f : EuclideanSpace ℝ (Fin m) → ℝ,
      Continuous f ∧ W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f} := by
  refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hp hΩ).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, φ.contDiff.continuous, W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ⟩

/-- **Rellich–Kondrachov compactness (`W^{1,p}(Ω) ↪ L^p(Ω)`)** on a bounded Lipschitz domain
`Ω ⊆ ℝᵐ` for every `1 ≤ p ≤ ∞` (including `p = 1` and `p = ∞`). -/
theorem isCompactOperator_valueL_of_isBoundedLipschitzDomain_lp
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := p)) := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isBoundedLipschitzDomain (p := p) hΩ
  have hK : IsCompactOperator
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (W1p.restrictL le_top)) :=
    W1p.isCompactOperator_value_restrictL
      (isBoundedLipschitzDomain_iff.mp hΩ).1.isCompact_closure (subset_univ _)
  have heq : W1p.value (mu := volume) (Omega := Ω) (p := p) =
      ((W1p.value (mu := volume) (Omega := Ω) (p := p)).comp (W1p.restrictL le_top)).comp T := by
    rw [ContinuousLinearMap.comp_assoc, hT, ContinuousLinearMap.comp_id]
  rw [heq]; exact hK.comp_clm T

/-- **Subcritical Rellich–Kondrachov compactness (`W^{1,p}(Ω) ↪ L^q(Ω)`)** on a bounded Lipschitz
domain `Ω ⊆ ℝᵐ` for `1 ≤ p ≤ ∞` and `1 ≤ q < ∞` satisfying `p⁻¹ < q⁻¹ + (m : ℝ≥0∞)⁻¹`. -/
theorem exists_isCompactOperator_of_isBoundedLipschitzDomain_lp {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hpq : p⁻¹ < q⁻¹ + (m : ℝ≥0∞)⁻¹)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    ∃ T : W1p volume Ω p →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))),
      IsCompactOperator T ∧
      ∀ u : W1p volume Ω p,
        ⇑(T u) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  obtain ⟨_, hLD, hb'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm
  have hdim : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) = m := by
    rw [← (euclideanSplitEquiv hm).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have hpq' : p⁻¹ < q⁻¹ +
      (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))) : ℝ≥0∞)⁻¹ := by
    rwa [hdim]
  obtain ⟨S₀, hS₀_cpt, hS₀_ae⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomain
    (mu := volume) (U := euclideanSplitOpens hm Ω) (p := p) hq hpq' hLD.isLipschitzDomain hb'
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pushΩ : W1p volume Ω p →L[ℝ] W1p volume (euclideanSplitOpens hm Ω) p :=
    W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω)
  let pullLq := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := q) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_restrict hm Ω)).toContinuousLinearMap
  refine ⟨pullLq.comp (S₀.comp pushΩ), (hS₀_cpt.comp_clm pushΩ).clm_comp pullLq, fun u ↦ ?_⟩
  have hmp := measurePreserving_euclideanSplitEquiv_restrict hm Ω
  refine (Lp.coeFn_compMeasurePreserving (S₀ (pushΩ u)) hmp).trans ?_
  have hmid := (hS₀_ae (pushΩ u)).trans
    (W1p.value_compAffineIsometryEquivL_ae e.symm (euclideanSplitOpens_eq_preimage hm Ω) u)
  filter_upwards [hmp.quasiMeasurePreserving.ae hmid] with x hx
  change S₀ (pushΩ u) (e x) = W1p.value u (e.symm (e x)) at hx
  rwa [e.symm_apply_apply] at hx

/-- **`L^p` Poincaré–Wirtinger inequality** on a preconnected bounded Lipschitz domain `Ω ⊆ ℝᵐ`
(`1 ≤ p ≤ ∞`) relative to any positive-measure subset `S ⊆ Ω`. -/
theorem exists_eLpNorm_value_sub_setAverage_le_of_isBoundedLipschitzDomain
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {S : Set (EuclideanSpace ℝ (Fin m))} (hS : S ⊆ Ω) (hS0 : volume S ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y) p
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) ≤
        ENNReal.ofReal C * ‖W1p.gradient u‖ₑ :=
  W1p.exists_eLpNorm_value_sub_setAverage_le_of_isCompactOperator
    (isCompactOperator_valueL_of_isBoundedLipschitzDomain_lp hΩ) hconn
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne hS hS0

end ExtensionAndCompactness

/-! ### 2. General-`p` Euclidean Frontier Trace Operator (`1 ≤ p < ∞`) -/

section FrontierTraceLp

variable {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **General-`p` Euclidean frontier trace operator** `W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ_Ω)`
(`1 ≤ p < ∞`) on a bounded Lipschitz domain `Ω : Opens (EuclideanSpace ℝ (Fin m))`,
obtained by conjugating `TauCeti.W1p.frontierTrace` along `euclideanSplitEquiv`. -/
def euclideanLipTraceLp {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hp : p ≠ ∞) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let Ω' := euclideanSplitOpens hm Ω
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let pullL := W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω)
  let tr' := W1p.frontierTrace (Ω := Ω') (p := p) hp hLD.1 hLD.2
  let pushL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)).toContinuousLinearMap
  pushL.comp (tr'.comp pullL)

/-- **Classical boundary trace evaluation** for `u ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) agreeing a.e. on
`Ω` with a function `f` continuous on `closure Ω`. -/
theorem euclideanLipTraceLp_ae_eq_of_continuousOn {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hp : p ≠ ∞)
    {u : W1p volume Ω p} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] f) :
    euclideanLipTraceLp hΩ hp u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] f := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let Ω' := euclideanSplitOpens hm Ω
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let hmp_surf := measurePreserving_euclideanSplitEquiv_surface hm Ω
  let hmp_vol := measurePreserving_euclideanSplitEquiv_symm_restrict hm Ω
  let u' := W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω) u
  have hcl : MapsTo e.symm (closure (Ω' : Set _)) (closure (Ω : Set _)) := fun y hy ↦ by
    change y ∈ closure ((euclideanSplitEquiv hm).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hm).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hsymm : e.symm ((euclideanSplitEquiv hm).toHomeomorph x) = x :=
      (euclideanSplitEquiv hm).symm_apply_apply x
    rwa [hsymm]
  have hu' : W1p.value u' =ᵐ[volume.restrict (Ω' : Set _)] fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (euclideanSplitOpens_eq_preimage hm Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := Ω') hp hLD.1 hLD.2
    (hf.comp e.symm.continuous.continuousOn hcl) hu'
  refine (Lp.coeFn_compMeasurePreserving _ hmp_surf).trans ?_
  filter_upwards [hmp_surf.quasiMeasurePreserving.ae htr'] with x hx
  dsimp only [Function.comp_apply] at hx ⊢
  have hsymm : e.symm (euclideanSplitEquiv hm x) = x := (euclideanSplitEquiv hm).symm_apply_apply x
  rwa [hsymm] at hx

/-- Characterization of `W^{1,p}_0(Ω)` (`1 ≤ p < ∞`) as the kernel of `euclideanLipTraceLp`. -/
theorem mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (hp : p ≠ ∞)
    (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ euclideanLipTraceLp hΩ hp u = 0 := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let Ω' := euclideanSplitOpens hm Ω
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := Ω') hp hLD.1 hLD.2 e (euclideanSplitOpens_eq_preimage hm Ω) u]
  let pushL := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hm)
    (measurePreserving_euclideanSplitEquiv_surface hm Ω)
  change W1p.frontierTrace hp hLD.1 hLD.2 _ = 0 ↔ pushL (W1p.frontierTrace hp hLD.1 hLD.2 _) = 0
  exact (pushL.toLinearMap.map_eq_zero_iff pushL.injective).symm

/-- For any whole-space test function `φ ∈ 𝓓(⊤, ℝ)`, `euclideanLipTraceLp` of its restriction
to `Ω` agrees `euclideanSurfaceMeasure`-a.e. with `φ`. -/
theorem euclideanLipTraceLp_restrictL_ofTestFunctionₗ_ae (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    euclideanLipTraceLp hΩ hp
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] φ :=
  euclideanLipTraceLp_ae_eq_of_continuousOn hΩ hp φ.contDiff.continuous.continuousOn
    (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)

/-- **Uniqueness of `euclideanLipTraceLp`.** Any continuous linear operator
`T : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, euclideanSurfaceMeasure Ω)` (`1 ≤ p < ∞`) that evaluates restrictions
of whole-space test functions `φ ∈ 𝓓(⊤, ℝ)` to `φ` almost everywhere on `∂Ω` equals
`euclideanLipTraceLp hΩ hp`. -/
theorem eq_euclideanLipTraceLp (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (T : W1p volume Ω p →L[ℝ]
      Lp ℝ p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))))
    (hT : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ),
      T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)) =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] φ) :
    T = euclideanLipTraceLp hΩ hp := by
  ext u : 1
  refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hp hΩ).induction_on
    u (isClosed_eq T.continuous (euclideanLipTraceLp hΩ hp).continuous) fun φ ↦ ?_
  exact Lp.ext ((hT φ).trans (euclideanLipTraceLp_restrictL_ofTestFunctionₗ_ae hp hΩ φ).symm)

/-- The constant function `x ↦ c` as an element of `W^{1,p}(Ω)` on a bounded open set `Ω ⊆ ℝᵐ`. -/
def constW1pLp (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) : W1p volume Ω p :=
  let _ := @isFiniteMeasure_restrict (EuclideanSpace ℝ (Fin m)) _ volume Ω |>.2
    hb.measure_lt_top.ne
  W1p.const c

/-- Definitional unfolding of `constW1pLp`. -/
theorem constW1pLp_def (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    constW1pLp (p := p) Ω hb c =
      (let _ := @isFiniteMeasure_restrict (EuclideanSpace ℝ (Fin m)) _ volume Ω |>.2
        hb.measure_lt_top.ne
      W1p.const c) := by
  rfl

/-- The value of `constW1pLp Ω hb c` is `c` almost everywhere on `Ω`. -/
theorem value_constW1pLp_ae (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    W1p.value (constW1pLp (p := p) Ω hb c) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] Function.const _ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rw [constW1pLp, W1p.value_const]
  exact Lp.coeFn_const _ _ c

/-- The weak gradient of `constW1pLp Ω hb c` is `0`. -/
@[simp, grind =]
theorem gradient_constW1pLp (Ω : Opens (EuclideanSpace ℝ (Fin m)))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    W1p.gradient (constW1pLp (p := p) Ω hb c) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rw [constW1pLp, W1p.gradient_const]

/-- Boundary trace of `W1p.const c` is `c` almost everywhere on `∂Ω`. -/
theorem euclideanLipTraceLp_const_ae (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    euclideanLipTraceLp hΩ hp (W1p.const c) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] Function.const _ c := by
  refine euclideanLipTraceLp_ae_eq_of_continuousOn hΩ hp continuousOn_const ?_
  rw [W1p.value_const]
  exact Lp.coeFn_const _ _ c

/-- Boundary trace of `constW1pLp Ω hb c` is `c` almost everywhere on `∂Ω` without auxiliary
`IsFiniteMeasure` typeclass assumptions. -/
theorem euclideanLipTraceLp_constW1pLp_ae (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    euclideanLipTraceLp hΩ hp (constW1pLp (p := p) Ω hb c) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] Function.const _ c :=
  euclideanLipTraceLp_ae_eq_of_continuousOn hΩ hp continuousOn_const (value_constW1pLp_ae Ω hb c)

/-- Boundary trace of `constW1pLp Ω hb c` equals `Lp.const p (euclideanSurfaceMeasure Ω) c`. -/
@[simp, grind =]
theorem euclideanLipTraceLp_constW1pLp (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    [IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))))]
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin m)))) (c : ℝ) :
    euclideanLipTraceLp hΩ hp (constW1pLp (p := p) Ω hb c) =
      Lp.const p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))) c :=
  Lp.ext ((euclideanLipTraceLp_constW1pLp_ae hp hΩ hb c).trans (Lp.coeFn_const _ _ c).symm)

open scoped ContDiff in
/-- **Smooth multiplier rule for `euclideanLipTraceLp`.** Multiplication of `u ∈ W^{1,p}(Ω)`
by a smooth function `ψ` with bounded value and gradient on `Ω` multiplies its boundary trace by
`ψ` almost everywhere on `∂Ω`. -/
theorem euclideanLipTraceLp_contDiffSMul_ae (hp : p ≠ (∞ : ℝ≥0∞))
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ ψ x * euclideanLipTraceLp hΩ hp u x := by
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  have hae_fr : ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
    change ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin m)))
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  have hB : MemLp ψ (∞ : ℝ≥0∞) σ :=
    memLp_top_of_bound hψ.continuous.aestronglyMeasurable M <|
      hae_fr.mono fun x hx ↦ closure_minimal (s := (Ω : Set (EuclideanSpace ℝ (Fin m))))
        (t := {y | ‖ψ y‖ ≤ M}) (fun y hy ↦ (Real.norm_eq_abs _).trans_le (hψM y hy))
        (isClosed_le hψ.continuous.norm continuous_const) (frontier_subset_closure hx)
  let Mψ : Lp ℝ p σ →L[ℝ] Lp ℝ p σ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ (∞ : ℝ≥0∞) p p (hB.toLp ψ)
  have hMψ (f : Lp ℝ p σ) : Mψ f =ᵐ[σ] fun x ↦ ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := p) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [Mψ, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  have heq : euclideanLipTraceLp hΩ hp (W1p.contDiffSMul ψ hψ hM hψM hgM u) =
      Mψ (euclideanLipTraceLp hΩ hp u) := by
    refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hp hΩ).induction_on
      u (isClosed_eq ?_ (Mψ.continuous.comp (euclideanLipTraceLp hΩ hp).continuous)) fun φ ↦ ?_
    · exact ((euclideanLipTraceLp hΩ hp).continuous.comp
        (W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v ↦
          congrArg _ (W1p.contDiffSMulL_apply hψ hM hψM hgM v)
    let uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
    have huφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
    have hlhs : euclideanLipTraceLp hΩ hp (W1p.contDiffSMul ψ hψ hM hψM hgM uφ) =ᵐ[σ]
        fun x ↦ ψ x * φ x := by
      refine euclideanLipTraceLp_ae_eq_of_continuousOn hΩ hp
        (hψ.continuous.mul φ.contDiff.continuous).continuousOn ?_
      filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM uφ, huφ] with x h1 h2
      rw [h1, h2, smul_eq_mul]
    have hrhs : Mψ (euclideanLipTraceLp hΩ hp uφ) =ᵐ[σ] fun x ↦ ψ x * φ x :=
      (hMψ (euclideanLipTraceLp hΩ hp uφ)).trans <|
        (euclideanLipTraceLp_restrictL_ofTestFunctionₗ_ae hp hΩ φ).mono fun x hx ↦
          congrArg (ψ x * ·) hx
    exact Lp.ext (hlhs.trans hrhs.symm)
  rw [heq]; exact hMψ _

/-- Vanishing of `euclideanLipTraceLp` characterizes membership in `W^{1,p}_0(Ω)` (`1 ≤ p < ∞`). -/
@[simp, grind =]
theorem euclideanLipTraceLp_eq_zero_iff (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp u = 0 ↔ u ∈ w1p0Submodule volume Ω p :=
  (mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero hΩ hp u).symm

/-- Two functions `u, v ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) satisfy `u - v ∈ W^{1,p}_0(Ω)` if and only if
their boundary traces in `L^p(∂Ω, euclideanSurfaceMeasure Ω)` coincide. -/
theorem sub_mem_w1p0Submodule_iff_euclideanLipTraceLp_eq (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u v : W1p volume Ω p) :
    u - v ∈ w1p0Submodule volume Ω p ↔
      euclideanLipTraceLp hΩ hp u = euclideanLipTraceLp hΩ hp v := by
  rw [mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero hΩ hp (u - v), map_sub, sub_eq_zero]

/-- The linear kernel of `euclideanLipTraceLp hΩ hp` equals
`(w1p0Submodule volume Ω p).toSubmodule`. -/
theorem ker_euclideanLipTraceLp (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) :
    LinearMap.ker (euclideanLipTraceLp hΩ hp).toLinearMap =
      (w1p0Submodule volume Ω p).toSubmodule := by
  ext u; exact (mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero hΩ hp u).symm

end FrontierTraceLp

/-! ### 3. Lattice and Shifted Stampacchia Truncation Compatibility (`1 ≤ p < ∞`) -/

section LatticeAndTruncation

variable {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Positive-part commutation for `euclideanLipTraceLp`.** -/
@[simp, grind =]
theorem euclideanLipTraceLp_posPart (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.posPart hp u) =
      Lp.posPart (euclideanLipTraceLp hΩ hp u) := by
  refine (denseRange_restrictL_ofTestFunctionₗ_top_of_isBoundedLipschitzDomain hp hΩ).induction_on
    u (isClosed_eq ((euclideanLipTraceLp hΩ hp).continuous.comp (W1p.continuous_posPart hp))
      (Lp.continuous_posPart.comp (euclideanLipTraceLp hΩ hp).continuous)) fun φ ↦ ?_
  set uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
  have huφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := p) (le_top : Ω ≤ ⊤) φ
  have hlhs : euclideanLipTraceLp hΩ hp (W1p.posPart hp uφ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun x ↦ max (φ x) 0 := by
    refine euclideanLipTraceLp_ae_eq_of_continuousOn hΩ hp
      (φ.contDiff.continuous.max continuous_const).continuousOn ?_
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value uφ), huφ] with x h1 h2
    exact h1.trans (congrArg (max · 0) h2)
  have hrhs : Lp.posPart (euclideanLipTraceLp hΩ hp uφ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))] fun x ↦ max (φ x) 0 := by
    filter_upwards [Lp.coeFn_posPart (euclideanLipTraceLp hΩ hp uφ),
      euclideanLipTraceLp_restrictL_ofTestFunctionₗ_ae hp hΩ φ] with x h1 h2
    exact h1.trans (congrArg (max · 0) h2)
  exact Lp.ext (hlhs.trans hrhs.symm)

/-- Pointwise a.e. positive-part trace formula on `∂Ω`. -/
theorem euclideanLipTraceLp_posPart_ae (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.posPart hp u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ max (euclideanLipTraceLp hΩ hp u x) 0 := by
  rw [euclideanLipTraceLp_posPart]; exact Lp.coeFn_posPart _

/-- **Stampacchia modulus commutation for `euclideanLipTraceLp`.** -/
@[simp, grind =]
theorem euclideanLipTraceLp_abs (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.abs hp u) = |euclideanLipTraceLp hΩ hp u| := by
  rw [W1p.abs_def, W1p.negPart_def, map_add, euclideanLipTraceLp_posPart,
    euclideanLipTraceLp_posPart, map_neg]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (Lp.posPart (euclideanLipTraceLp hΩ hp u))
      (Lp.posPart (-euclideanLipTraceLp hΩ hp u)),
    Lp.coeFn_posPart (euclideanLipTraceLp hΩ hp u),
    Lp.coeFn_posPart (-euclideanLipTraceLp hΩ hp u),
    Lp.coeFn_neg (euclideanLipTraceLp hΩ hp u),
    Lp.coeFn_abs (euclideanLipTraceLp hΩ hp u)] with x hadd hp1 hp2 hneg habs
  simp only [hadd, Pi.add_apply, hp1, hp2, hneg, Pi.neg_apply, habs]
  rcases le_total 0 (euclideanLipTraceLp hΩ hp u x) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), add_zero, abs_of_nonneg h0]
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_add, abs_of_nonpos h0]

/-- **Pointwise a.e. absolute-value trace formula on `∂Ω`.** -/
theorem euclideanLipTraceLp_abs_ae (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.abs hp u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ |euclideanLipTraceLp hΩ hp u x| := by
  rw [euclideanLipTraceLp_abs]; exact Lp.coeFn_abs _

/-- **Nonnegativity preservation of `euclideanLipTraceLp`.** If `0 ≤ W1p.value u` almost
everywhere on `Ω`, then `0 ≤ euclideanLipTraceLp hΩ hp u` almost everywhere with respect to
`euclideanSurfaceMeasure Ω`. -/
theorem euclideanLipTraceLp_nonneg_ae (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) {u : W1p volume Ω p}
    (hu : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value u) :
    0 ≤ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      euclideanLipTraceLp hΩ hp u := by
  have hpos_eq : W1p.posPart hp u = u := by
    apply W1p.ext_value; apply Lp.ext; rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value u), hu] with x h1 h2
    simpa only [Pi.sup_apply, Pi.zero_apply] using h1.trans (max_eq_left h2)
  have htr : euclideanLipTraceLp hΩ hp u = Lp.posPart (euclideanLipTraceLp hΩ hp u) := by
    nth_rw 1 [← hpos_eq]; exact euclideanLipTraceLp_posPart hp hΩ u
  rw [htr]
  filter_upwards [Lp.coeFn_posPart (euclideanLipTraceLp hΩ hp u)] with x hx
  simpa only [Pi.zero_apply, hx, Pi.sup_apply] using le_max_right _ 0

/-- **Order monotonicity of `euclideanLipTraceLp`.** If `W1p.value u ≤ W1p.value v` almost
everywhere on `Ω`, then `euclideanLipTraceLp hΩ hp u ≤ euclideanLipTraceLp hΩ hp v`
almost everywhere with respect to `euclideanSurfaceMeasure Ω`. -/
theorem euclideanLipTraceLp_mono_ae (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m)))) {u v : W1p volume Ω p}
    (huv : W1p.value u ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value v) :
    euclideanLipTraceLp hΩ hp u ≤ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      euclideanLipTraceLp hΩ hp v := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin m)))] W1p.value (v - u) := by
    filter_upwards [W1p.value_sub_ae v u, huv] with x hsub hx
    simp only [Pi.zero_apply, hsub, Pi.sub_apply, sub_nonneg, hx]
  filter_upwards [euclideanLipTraceLp_nonneg_ae hp hΩ hnonneg,
    Lp.coeFn_sub (euclideanLipTraceLp hΩ hp v) (euclideanLipTraceLp hΩ hp u)] with x hx hsub
  rw [map_sub] at hx
  change 0 ≤ (euclideanLipTraceLp hΩ hp v - euclideanLipTraceLp hΩ hp u) x at hx
  rw [hsub, Pi.sub_apply, sub_nonneg] at hx; exact hx

/-- **Shifted positive-part truncation trace (`(u - t)⁺`, `t ≥ 0`) on `∂Ω`.** -/
theorem euclideanLipTraceLp_posPartAbove_ae (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    {t : ℝ} (ht : 0 ≤ t) (u : W1p volume Ω p) :
    euclideanLipTraceLp hΩ hp (W1p.posPartAbove hp ht u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ max (euclideanLipTraceLp hΩ hp u x - t) 0 := by
  have h_eq : W1p.posPartAbove hp ht u =
      W1p.posPart hp (u - constW1pLp Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t) := by
    apply W1p.ext_value; apply Lp.ext; rw [W1p.value_posPart]
    filter_upwards [W1p.value_posPartAbove_ae hp ht u,
      Lp.coeFn_posPart (W1p.value (u - constW1pLp Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t)),
      W1p.value_sub_ae u (constW1pLp Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t),
      value_constW1pLp_ae (p := p) Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t] with x h1 h2 h3 h4
    simp only [h1, h2, h3, Pi.sub_apply, h4, Function.const_apply]
  rw [h_eq]
  filter_upwards [euclideanLipTraceLp_posPart_ae hp hΩ
      (u - constW1pLp Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t),
    Lp.coeFn_sub (euclideanLipTraceLp hΩ hp u)
      (euclideanLipTraceLp hΩ hp (constW1pLp Ω (isBoundedLipschitzDomain_iff.mp hΩ).1 t)),
    euclideanLipTraceLp_constW1pLp_ae hp hΩ (isBoundedLipschitzDomain_iff.mp hΩ).1 t]
    with x h1 h2 h3
  rw [h1, map_sub, h2, Pi.sub_apply, h3, Function.const_apply]

end LatticeAndTruncation

/-! ### 4. Zero-Extension into `BV(ℝᵐ)` and Boundary Variation Bounds -/

section BVZeroExtension

/-- **Comparison between normalized Euclidean Hausdorff measure and raw Hausdorff measure.**
Because the unit ball `B(0, 1) ⊆ ℝᵏ` is contained in the cube `[-1, 1]ᵏ` of volume `2ᵏ`, the
normalization factor `ω_k / 2ᵏ` satisfies `ω_k / 2ᵏ ≤ 1`, and hence `μHE[k] ≤ μH[k]` on every
extended metric Borel space for every `k : ℕ`. -/
theorem euclideanHausdorffMeasure_le_hausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (μHE[k] : Measure X) ≤ μH[k] := by
  rw [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure k]
  refine Measure.le_iff'.2 fun s ↦ ?_; rw [smul_apply, smul_eq_mul]
  have hball_le : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≤ (2 : ℝ≥0∞) ^ k := by
    let box : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Icc (-1 : ℝ) 1
    have hsub : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ WithLp.ofLp ⁻¹' box := fun x hx i _ ↦
      abs_le.mp <| (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans
        (mem_ball_zero_iff.1 hx).le
    calc volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
        ≤ volume (WithLp.ofLp ⁻¹' box) := measure_mono hsub
      _ = volume box := (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
          ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet)
      _ = (2 : ℝ≥0∞) ^ k := by rw [volume_pi, Measure.pi_pi]; simp [Real.volume_Icc]; norm_num
  have hdiv_le : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / (2 : ℝ≥0∞) ^ k ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa only [one_mul] using hball_le)
  calc (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) / (2 : ℝ≥0∞) ^ k) * μH[k] s
      ≤ 1 * μH[k] s := by gcongr
    _ = μH[k] s := one_mul _

variable {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma indicator_comp_euclideanSplitEquiv_ae {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hm : 0 < m) (u : W1p volume Ω p) :
    ((euclideanSplitOpens hm Ω : Set _).indicator
      (W1p.value (W1p.compAffineIsometryEquivL
        (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
        (euclideanSplitOpens_eq_preimage hm Ω) u)) ∘ euclideanSplitEquiv hm) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u) := by
  let Ω' := euclideanSplitOpens hm Ω
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let u' := W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω) u
  have hind_split : (Ω' : Set _).indicator (W1p.value u') =ᵐ[volume]
      (Ω' : Set _).indicator (fun z ↦ W1p.value u (e.symm z)) :=
    (ae_eq_restrict_iff_indicator_ae_eq Ω'.isOpen.measurableSet).1
      (W1p.value_compAffineIsometryEquivL_ae e.symm (euclideanSplitOpens_eq_preimage hm Ω) u)
  filter_upwards [(measurePreserving_euclideanSplitEquiv hm).quasiMeasurePreserving.ae
    hind_split] with x hx
  change (Ω' : Set _).indicator (W1p.value u') (euclideanSplitEquiv hm x) = _; rw [hx]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin m)))
  · rw [indicator_of_mem (⟨x, hxΩ, rfl⟩ : euclideanSplitEquiv hm x ∈ (Ω' : Set _)),
      indicator_of_mem hxΩ]
    exact congrArg (W1p.value u) (e.symm_apply_apply x)
  · have hxΩ' : euclideanSplitEquiv hm x ∉ (Ω' : Set _) := fun ⟨y, hyΩ, hy⟩ ↦
      hxΩ ((euclideanSplitEquiv hm).injective hy ▸ hyΩ)
    rw [indicator_of_notMem hxΩ', indicator_of_notMem hxΩ]

private lemma totalVariationOn_indicator_comp_euclideanSplitEquiv
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
    totalVariationOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
        ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) =
      totalVariationOn volume (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1)))))
        ((euclideanSplitOpens hm Ω : Set _).indicator
          (W1p.value (W1p.compAffineIsometryEquivL
            (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
            (euclideanSplitOpens_eq_preimage hm Ω) u))) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  rw [← totalVariationOn_congr_ae (ae_restrict_of_ae (indicator_comp_euclideanSplitEquiv_ae hm u))]
  exact (euclideanSplitEquiv hm).totalVariationOn_comp (measurePreserving_euclideanSplitEquiv hm)
    (euclideanSplitEquiv hm).symm.continuous.measurable (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)

private lemma lintegral_enorm_gradient_comp_euclideanSplitEquiv
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
    ∫⁻ z in (euclideanSplitOpens hm Ω : Set _),
        ‖W1p.gradient (W1p.compAffineIsometryEquivL
          (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
          (euclideanSplitOpens_eq_preimage hm Ω) u) z‖ₑ =
      ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let Ω' := euclideanSplitOpens hm Ω
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let u' : W1p volume Ω' p :=
    W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω) u
  have hgrad_ae : (fun z ↦ ‖W1p.gradient u' z‖ₑ) =ᵐ[volume.restrict (Ω' : Set _)]
      fun z ↦ ‖W1p.gradient u ((euclideanSplitEquiv hm).symm z)‖ₑ := by
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.symm
      (euclideanSplitOpens_eq_preimage hm Ω) u] with z hz
    change ‖W1p.gradient u' z‖ₑ = ‖W1p.gradient u (e.symm z)‖ₑ
    rw [hz, eNorm_eq_nnNorm, eNorm_eq_nnNorm, SemilinearIsometryClass.nnNorm_map]
  change ∫⁻ z in (Ω' : Set _), ‖W1p.gradient u' z‖ₑ =
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ
  rw [lintegral_congr_ae hgrad_ae]
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ ‖W1p.gradient u x‖ₑ :=
    (Lp.stronglyMeasurable (W1p.gradient u)).measurable.eNorm
  have hcomp := (measurePreserving_euclideanSplitEquiv_restrict hm Ω).lintegral_comp
    (f := fun z ↦ ‖W1p.gradient u ((euclideanSplitEquiv hm).symm z)‖ₑ)
    (hmeas.comp (euclideanSplitEquiv hm).symm.continuous.measurable)
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hcomp.symm

private lemma lintegral_enorm_frontierTrace_euclideanSplitEquiv (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
    let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
    let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
    ∫⁻ z in frontier (euclideanSplitOpens hm Ω : Set _),
        ‖W1p.frontierTrace (Ω := euclideanSplitOpens hm Ω) hp hLD.1 hLD.2
          (W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω) u) z‖ₑ
          ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] =
      ∫⁻ x, ‖euclideanLipTraceLp hΩ hp u x‖ₑ
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let Ω' := euclideanSplitOpens hm Ω
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let e := (euclideanSplitEquiv hm).toAffineIsometryEquiv
  let u' : W1p volume Ω' p :=
    W1p.compAffineIsometryEquivL e.symm (euclideanSplitOpens_eq_preimage hm Ω) u
  have hmp_surf := measurePreserving_euclideanSplitEquiv_surface hm Ω
  have hcoe : (fun x ↦ ‖euclideanLipTraceLp hΩ hp u x‖ₑ) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))]
      fun x ↦ ‖W1p.frontierTrace (Ω := Ω') hp hLD.1 hLD.2 u' (euclideanSplitEquiv hm x)‖ₑ :=
    (Lp.coeFn_compMeasurePreserving (W1p.frontierTrace (Ω := Ω') hp hLD.1 hLD.2 u')
      hmp_surf).mono fun _ hx ↦ congrArg eNorm hx
  change ∫⁻ z in frontier (Ω' : Set _),
      ‖W1p.frontierTrace (Ω := Ω') hp hLD.1 hLD.2 u' z‖ₑ
        ∂μHE[finrank ℝ (EuclideanSpace ℝ (Fin (m - 1)))] =
    ∫⁻ x, ‖euclideanLipTraceLp hΩ hp u x‖ₑ
      ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m)))
  rw [lintegral_congr_ae hcoe]
  exact (hmp_surf.lintegral_comp
    (Lp.stronglyMeasurable (W1p.frontierTrace (Ω := Ω') hp hLD.1 hLD.2 u')).measurable.eNorm).symm

/-- **Sharp Euclidean surface-measure total variation bound for `W^{1,p}(Ω)` zero-extension.**
For `1 ≤ p < ∞`, a bounded Lipschitz domain `Ω : Opens (EuclideanSpace ℝ (Fin m))`, and
`u ∈ W^{1,p}(Ω)`, the total variation on `ℝᵐ` of `(Ω : Set _).indicator (W1p.value u)` is bounded
by the bulk gradient `L¹` norm plus the `euclideanSurfaceMeasure` `L¹` norm of
`euclideanLipTraceLp hΩ hp u`. -/
theorem totalVariationOn_indicator_w1p_euclideanSurfaceMeasure_le (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    totalVariationOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
        ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) ≤
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ) +
        ∫⁻ x, ‖euclideanLipTraceLp hΩ hp u x‖ₑ
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin m))) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  rw [totalVariationOn_indicator_comp_euclideanSplitEquiv hΩ u,
    ← lintegral_enorm_gradient_comp_euclideanSplitEquiv hΩ u,
    ← lintegral_enorm_frontierTrace_euclideanSplitEquiv hp hΩ u]
  exact BoundedVariation.totalVariationOn_indicator_w1p_lipschitz_le
    (Ω := euclideanSplitOpens hm Ω) hp hLD.1 hLD.2
    (W1p.compAffineIsometryEquivL (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
      (euclideanSplitOpens_eq_preimage hm Ω) u)

/-- **Normalized Euclidean Hausdorff frontier variation bound for `W^{1,p}(Ω)` zero-extension.** -/
theorem totalVariationOn_indicator_w1p_euclideanHausdorffMeasure_le (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    totalVariationOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
        ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) ≤
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ) +
        ∫⁻ x in frontier (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ‖euclideanLipTraceLp hΩ hp u x‖ₑ ∂μHE[m - 1] := by
  rw [← euclideanSurfaceMeasure_def]
  exact totalVariationOn_indicator_w1p_euclideanSurfaceMeasure_le hp hΩ u

/-- **Unnormalized Hausdorff frontier variation bound (`μH[m - 1]`) for `W^{1,p}(Ω)`
zero-extension.** -/
theorem totalVariationOn_indicator_w1p_euclidean_le (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    totalVariationOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
        ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) ≤
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ) +
        ∫⁻ x in frontier (Ω : Set (EuclideanSpace ℝ (Fin m))),
          ‖euclideanLipTraceLp hΩ hp u x‖ₑ ∂μH[m - 1] := by
  have hm : 1 ≤ m := dim_pos_of_isBoundedLipschitzDomain hΩ
  have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hm, Nat.cast_one]
  refine (totalVariationOn_indicator_w1p_euclideanHausdorffMeasure_le hp hΩ u).trans ?_
  rw [hcast]
  exact add_le_add le_rfl (lintegral_mono' (Measure.restrict_mono subset_rfl
    (euclideanHausdorffMeasure_le_hausdorffMeasure (X := EuclideanSpace ℝ (Fin m)) (m - 1))) le_rfl)

/-- **Zero-extension membership in `BV(ℝᵐ)`.** For `1 ≤ p < ∞`, every `u ∈ W^{1,p}(Ω)` on a
bounded Lipschitz domain `Ω : Opens (EuclideanSpace ℝ (Fin m))` extends by zero outside `Ω` to an
element of `BV(ℝᵐ)`. -/
theorem memBV_indicator_w1p_euclidean (hp : p ≠ ∞) {Ω : Opens (EuclideanSpace ℝ (Fin m))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin m))))
    (u : W1p volume Ω p) :
    MemBV volume (⊤ : Opens (EuclideanSpace ℝ (Fin m)))
      ((Ω : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) := by
  let hm := dim_pos_of_isBoundedLipschitzDomain hΩ
  let hLD := (IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hm).choose_spec
  let Ω' := euclideanSplitOpens hm Ω
  let u' : W1p volume Ω' p :=
    W1p.compAffineIsometryEquivL (euclideanSplitEquiv hm).toAffineIsometryEquiv.symm
      (euclideanSplitOpens_eq_preimage hm Ω) u
  have hbv' := BoundedVariation.memBV_indicator_w1p_lipschitz (Ω := Ω') hp hLD.1 hLD.2 u'
  rw [← memBV_congr_ae (ae_restrict_of_ae (indicator_comp_euclideanSplitEquiv_ae hm u)), memBV_iff]
  refine ⟨?_, ?_⟩
  · have hint' : Integrable ((Ω' : Set _).indicator (W1p.value u')) volume := by
      simpa only [IntegrableOn, Opens.coe_top, Measure.restrict_univ] using hbv'.integrableOn
    have hint := ((measurePreserving_euclideanSplitEquiv hm).integrable_comp_emb
      (euclideanSplitEquiv hm).toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hint'
    simpa only [IntegrableOn, Opens.coe_top, Measure.restrict_univ] using hint
  · rw [(euclideanSplitEquiv hm).totalVariationOn_comp
      (Ω := (⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (m - 1))))))
      (V := (⊤ : Opens (EuclideanSpace ℝ (Fin m))))
      (measurePreserving_euclideanSplitEquiv hm)
      (euclideanSplitEquiv hm).symm.continuous.measurable (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)]
    exact hbv'.totalVariationOn_lt_top

end BVZeroExtension

/-! ### 5. Unit-Ball Sharpness and Sign-Changing Boundary Trace Witnesses -/

section Witnesses

private lemma exists_mem_of_measure_pos_and_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {P : X → Prop} (hs : 0 < μ s) (hP : ∀ᵐ x ∂μ, P x) : ∃ x ∈ s, P x := by
  by_contra hnone
  exact hs.ne' (measure_mono_null (show s ⊆ {x | ¬ P x} from fun x hx hPx ↦ hnone ⟨x, hx, hPx⟩)
    (ae_iff.mp hP))

/-- **Unit-ball non-vacuity and sharpness witness (`m ≥ 2`, `1 ≤ p < ∞`).**
On the open unit ball `B = B(0, 1) ⊂ ℝᵐ` (`m ≥ 2`), the constant Sobolev function `u = 1` has
boundary trace equal a.e. to `1` with strictly positive `L^p(∂B, σ_B)` norm, belongs under
zero-extension to `BV(ℝᵐ)`, and achieves **exact equality** in the Euclidean surface-measure
variation bound (`= perimeter volume ⊤ (ball 0 1) = μHE[m - 1] (sphere 0 1) ∈ (0, ∞)`). -/
theorem exists_unitBall_euclideanLipTraceLp_bv_sharp {m : ℕ} (hm : 2 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    let B : Opens (EuclideanSpace ℝ (Fin m)) := ⟨ball 0 1, isOpen_ball⟩
    let hB : IsBoundedLipschitzDomain (B : Set (EuclideanSpace ℝ (Fin m))) :=
      (isBoundedCkHolderDomain_ball hm le_rfl le_rfl zero_le_one one_pos 0).isBoundedLipschitzDomain
    let u : W1p volume B p := constW1pLp B isBounded_ball 1
    (euclideanLipTraceLp hB hp u =ᵐ[
      euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin m)))] Function.const _ (1 : ℝ)) ∧
    0 < ‖euclideanLipTraceLp hB hp u‖ ∧
    MemBV volume ⊤ ((B : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) ∧
    totalVariationOn volume ⊤ ((B : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u)) =
      perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
    (∫⁻ x in (B : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ) +
        (∫⁻ x, ‖euclideanLipTraceLp hB hp u x‖ₑ
          ∂euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin m)))) =
      μHE[m - 1] (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
    perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) =
      μHE[m - 1] (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
    0 < perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) ∧
    perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) < ∞ := by
  intro B hB u
  let σ := euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin m)))
  have hσ_pos : 0 < σ univ := by
    rw [euclideanSurfaceMeasure_univ, ← inter_self (frontier (B : Set (EuclideanSpace ℝ (Fin m)))),
      ← euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
    exact euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hB
      ⟨0, mem_ball_self one_pos⟩
  have htr_ae : euclideanLipTraceLp hB hp u =ᵐ[σ] Function.const _ (1 : ℝ) :=
    euclideanLipTraceLp_constW1pLp_ae hp hB isBounded_ball 1
  have hnorm_pos : 0 < ‖euclideanLipTraceLp hB hp u‖ := norm_pos_iff.2 fun h0 ↦
    let ⟨_, _, hfalse⟩ := exists_mem_of_measure_pos_and_ae hσ_pos
      (htr_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℝ p σ))
    one_ne_zero hfalse
  have hu_ind : (B : Set (EuclideanSpace ℝ (Fin m))).indicator (W1p.value u) =ᵐ[volume]
      (ball (0 : EuclideanSpace ℝ (Fin m)) 1).indicator 1 :=
    (ae_eq_restrict_iff_indicator_ae_eq isOpen_ball.measurableSet).1
      (value_constW1pLp_ae B isBounded_ball 1)
  have hgrad_zero : ∫⁻ x in (B : Set (EuclideanSpace ℝ (Fin m))), ‖W1p.gradient u x‖ₑ = 0 := by
    rw [gradient_constW1pLp]
    let μB := volume.restrict (B : Set (EuclideanSpace ℝ (Fin m)))
    have h0 : (fun x ↦ ‖(0 : Lp (EuclideanSpace ℝ (Fin m)) p μB) x‖ₑ) =ᵐ[μB] 0 :=
      (Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) p μB).mono fun x hx ↦ by
        change ‖(0 : Lp (EuclideanSpace ℝ (Fin m)) p μB) x‖ₑ = 0
        rw [hx, Pi.zero_apply, eNorm_zero]
    exact (lintegral_congr_ae h0).trans lintegral_zero
  have htr_lint : ∫⁻ x, ‖euclideanLipTraceLp hB hp u x‖ₑ ∂σ =
      μHE[m - 1] (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    have h1e : (fun x ↦ ‖euclideanLipTraceLp hB hp u x‖ₑ) =ᵐ[σ] fun _ ↦ (1 : ℝ≥0∞) :=
      htr_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; simp
    rw [lintegral_congr_ae h1e, lintegral_one, euclideanSurfaceMeasure_univ]
    simp [B, frontier_ball _ one_ne_zero]
  have hperim_eq : perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) =
      μHE[m - 1] (sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
      ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, by omega⟩) h⟩⟩
    have hs := euclideanHausdorffMeasure_sphere (0 : EuclideanSpace ℝ (Fin m)) one_pos
    rw [finrank_euclideanSpace_fin] at hs
    rw [perimeter_ball one_pos, finrank_euclideanSpace_fin, hs]; simp
  have hperim_pos : 0 < perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    rw [hperim_eq, ← frontier_ball (0 : EuclideanSpace ℝ (Fin m)) one_ne_zero,
      ← euclideanSurfaceMeasure_univ]; exact hσ_pos
  have hperim_lt : perimeter volume ⊤ (ball (0 : EuclideanSpace ℝ (Fin m)) 1) < ∞ := by
    rw [hperim_eq, ← frontier_ball (0 : EuclideanSpace ℝ (Fin m)) one_ne_zero]
    change μHE[m - 1] (frontier (B : Set (EuclideanSpace ℝ (Fin m)))) < ∞
    rw [← inter_self (frontier (B : Set (EuclideanSpace ℝ (Fin m)))),
      ← euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet]
    exact euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hB
  refine ⟨htr_ae, hnorm_pos, memBV_indicator_w1p_euclidean hp hB u, ?_, ?_,
    hperim_eq, hperim_pos, hperim_lt⟩
  · rw [totalVariationOn_congr_ae (ae_restrict_of_ae hu_ind), ← perimeter_def]
  · rw [hgrad_zero, zero_add, htr_lint]

/-- **Planar unit-disc sign-changing truncation witness and radial Dirichlet kernel witness
(`1 ≤ p < ∞`).**
On `B = B(0, 1) ⊂ ℝ²`:
1. There exists `u ∈ W^{1,p}(B)` agreeing a.e. on `B` with the first coordinate `x ↦ x 0` such
   that `0 < ‖W1p.gradient u‖`, `u ∉ W^{1,p}_0(B)`, `euclideanLipTraceLp hB hp (W1p.abs hp u)`
   equals `x ↦ |x 0|` a.e. on `∂B`, and `euclideanLipTraceLp hB hp (W1p.posPartAbove hp _ u)`
   at threshold `1 / 2` equals `x ↦ max (x 0 - 1 / 2) 0` a.e. on `∂B`.
2. There exists a nonzero radial function `v ∈ W^{1,p}(B)` agreeing a.e. on `B` with
   `x ↦ 1 - ‖x‖ ^ 2` such that `v ∈ W^{1,p}_0(B)` and `v ≠ 0`. -/
theorem exists_planarDisc_signChanging_and_dirichlet_witnesses
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hB : IsBoundedLipschitzDomain (B : Set (EuclideanSpace ℝ (Fin 2))) :=
      (isBoundedCkHolderDomain_ball (le_refl 2) le_rfl le_rfl zero_le_one one_pos
        0).isBoundedLipschitzDomain
    (∃ u : W1p volume B p,
      (W1p.value u =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ x 0) ∧
      0 < ‖W1p.gradient u‖ ∧
      u ∉ w1p0Submodule volume B p ∧
      (euclideanLipTraceLp hB hp (W1p.abs hp u) =ᵐ[
        euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2)))] fun x ↦ |x 0|) ∧
      (euclideanLipTraceLp hB hp
        (W1p.posPartAbove hp (show (0 : ℝ) ≤ 1 / 2 by norm_num) u) =ᵐ[
          euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ max (x 0 - 1 / 2) 0)) ∧
    (∃ v : W1p volume B p,
      (W1p.value v =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ 1 - ‖x‖ ^ 2) ∧
      v ∈ w1p0Submodule volume B p ∧
      v ≠ 0) := by
  dsimp only
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let hB : IsBoundedLipschitzDomain (B : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isBoundedCkHolderDomain_ball (le_refl 2) le_rfl le_rfl zero_le_one one_pos
      0).isBoundedLipschitzDomain
  let σ := euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨χ, hχ_smooth, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_contDiff_cutoff
      isOpen_univ (subset_univ _)
  have hcoord0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hcoord1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  let φ₀ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
    ⟨fun x ↦ x 0 * χ x, hcoord0.mul hχ_smooth, hχ_cpt.mul_left, subset_univ _⟩
  let u₀ : W1p volume B p := W1p.restrictL (le_top : B ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ₀)
  have hχ_eq_one_clos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, χ x = 1 :=
    fun x hx ↦ interior_subset (hχ_one hx)
  have hu₀_val : W1p.value u₀ =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ x 0 := by
    refine (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ₀).trans ?_
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hxB
    change x 0 * χ x = x 0; rw [hχ_eq_one_clos x (ball_subset_closedBall hxB), mul_one]
  have htr_u₀ : euclideanLipTraceLp hB hp u₀ =ᵐ[σ] fun x ↦ x 0 :=
    euclideanLipTraceLp_ae_eq_of_continuousOn hB hp hcoord0.continuous.continuousOn hu₀_val
  have hfr_ae : ∀ᵐ x ∂σ, x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    change ∀ᵐ x ∂euclideanSurfaceMeasure (B : Set (EuclideanSpace ℝ (Fin 2))),
      x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin 2)))
    rw [euclideanSurfaceMeasure_def]; exact ae_restrict_mem isClosed_frontier.measurableSet
  refine ⟨⟨u₀, hu₀_val, ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_contra hle
    have hgrad0 : W1p.gradient u₀ = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    obtain ⟨C, _, hC⟩ :=
      exists_eLpNorm_value_sub_setAverage_le_of_isBoundedLipschitzDomain (p := p) hB
        (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected subset_rfl
        (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
    have hsub0 : eLpNorm
        (fun x ↦ W1p.value u₀ x - ⨍ y in (B : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u₀ y) p
        (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) = 0 :=
      nonpos_iff_eq_zero.mp ((hC u₀).trans (by rw [hgrad0, eNorm_zero, mul_zero]))
    set a := ⨍ y in (B : Set (EuclideanSpace ℝ (Fin 2))), W1p.value u₀ y
    have hx0_const : (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) =ᵐ[
        volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] Function.const _ a :=
      hu₀_val.symm.trans <|
        ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').mp hsub0).mono
          fun x hx ↦ sub_eq_zero.mp hx
    have hsub_ball (c : ℝ) (hc : ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) :
        ball (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) (1 / 4) ⊆
          (B : Set (EuclideanSpace ℝ (Fin 2))) := fun z hz ↦ by
      change z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1; rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ +
          dist z (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) := by
        simpa [dist_eq_norm] using norm_le_norm_add_norm_sub' z
          (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))
      linarith [mem_ball.1 hz]
    have hpos_ball (c : ℝ) (hc : ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2) :
        0 < (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
          (ball (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
      rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_eq_left.mpr (hsub_ball c hc)]
      exact measure_ball_pos volume _ (by norm_num)
    have hcoord_dist (c : ℝ) (z : EuclideanSpace ℝ (Fin 2))
        (hz : z ∈ ball (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) (1 / 4)) :
        |z 0 - c| < 1 / 4 := by
      have hp0 : (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) 0 = c := by simp
      rw [← hp0]
      calc |z 0 - (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2)) 0| =
            ‖(z - (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))).ofLp 0‖ := by
              rw [Real.norm_eq_abs]; rfl
        _ ≤ ‖z - (EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ := PiLp.norm_apply_le _ 0
        _ < 1 / 4 := by simpa [dist_eq_norm] using hz
    have hns (c : ℝ) (hc : c ^ 2 ≤ (1 / 2) ^ 2) :
        ‖(EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa using hc
    obtain ⟨z₁, hz₁_b, hz₁_eq⟩ :=
      exists_mem_of_measure_pos_and_ae (hpos_ball (1 / 2) (hns _ (by norm_num))) hx0_const
    obtain ⟨z₂, hz₂_b, hz₂_eq⟩ :=
      exists_mem_of_measure_pos_and_ae (hpos_ball (-1 / 2) (hns _ (by norm_num))) hx0_const
    change z₁ 0 = a at hz₁_eq; change z₂ 0 = a at hz₂_eq
    linarith [(abs_lt.mp (hcoord_dist (1 / 2) z₁ hz₁_b)).1,
      (abs_lt.mp (hcoord_dist (-1 / 2) z₂ hz₂_b)).2]
  · rw [mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero hB hp]
    intro htr0
    have heq_fr := eqOn_frontier_of_continuousOn_of_ae_eq hB
      hcoord0.continuous.continuousOn continuousOn_const
      (htr_u₀.symm.trans (by rw [htr0]; exact Lp.coeFn_zero ℝ p σ))
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_fr : e₀ ∈ frontier (B : Set (EuclideanSpace ℝ (Fin 2))) := by
      change e₀ ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; simp [e₀]
    have h10 : e₀ 0 = 0 := heq_fr he₀_fr
    simp [e₀] at h10
  · exact (euclideanLipTraceLp_abs_ae hp hB u₀).trans (htr_u₀.mono fun x hx ↦ congrArg abs hx)
  · exact (euclideanLipTraceLp_posPartAbove_ae hp hB (by norm_num) u₀).trans
      (htr_u₀.mono fun x hx ↦ congrArg (fun y ↦ max (y - 1 / 2) 0) hx)
  · have hrad_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - (x 0 ^ 2 + x 1 ^ 2)) :=
      contDiff_const.sub ((hcoord0.pow 2).add (hcoord1.pow 2))
    let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ) :=
      ⟨fun x ↦ (1 - (x 0 ^ 2 + x 1 ^ 2)) * χ x, hrad_smooth.mul hχ_smooth,
        hχ_cpt.mul_left, subset_univ _⟩
    let v : W1p volume B p := W1p.restrictL (le_top : B ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p ψ)
    have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hv_val : W1p.value v =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ 1 - ‖x‖ ^ 2 := by
      refine (W1p.value_restrictL_ofTestFunctionₗ_ae le_top ψ).trans ?_
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with x hxB
      change (1 - (x 0 ^ 2 + x 1 ^ 2)) * χ x = 1 - ‖x‖ ^ 2
      rw [hχ_eq_one_clos x (ball_subset_closedBall hxB), mul_one, hnorm_sq]
    have hv_tr : euclideanLipTraceLp hB hp v = 0 := by
      apply Lp.ext
      have htr_psi := euclideanLipTraceLp_ae_eq_of_continuousOn hB hp
        (continuous_const.sub (continuous_norm.pow 2)).continuousOn hv_val
      have hv0_fr : (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) =ᵐ[σ]
          (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := hfr_ae.mono fun x hxfr ↦ by
        change x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) at hxfr
        rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hxfr; simp [hxfr]
      exact htr_psi.trans (hv0_fr.trans (Lp.coeFn_zero ℝ p σ).symm)
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hv0_ae : W1p.value v =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
        rw [hv0, map_zero]; exact Lp.coeFn_zero ℝ p _
      have hpos : 0 < (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
          (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
        rw [Measure.restrict_apply isOpen_ball.measurableSet]
        change 0 < volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ ball 0 1)
        rw [inter_eq_left.mpr (ball_subset_ball (by norm_num))]
        exact measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)
      obtain ⟨x, hxb, h0⟩ := exists_mem_of_measure_pos_and_ae hpos (hv_val.symm.trans hv0_ae)
      change 1 - ‖x‖ ^ 2 = 0 at h0; rw [mem_ball_zero_iff] at hxb; nlinarith [norm_nonneg x]
    exact ⟨v, hv_val, (mem_w1p0Submodule_iff_euclideanLipTraceLp_eq_zero hB hp v).2 hv_tr, hv_ne⟩

end Witnesses

end SobolevTrace

end
