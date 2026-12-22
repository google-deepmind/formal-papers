module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.ParallelNormalSteiner
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.HausdorffSymmDiff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Polytope Normal-Cone Decomposition and Steiner Polynomial

This module establishes the normal-cone face-prism decomposition of parallel bodies `P + r • ball`
of convex polytopes `P` and derives the Steiner polynomial for volume and curvature centroids in
arbitrary finite-dimensional real inner product spaces with an additive Haar measure:

- `Convex.facePrism`, `Convex.facePrism_def`, `Convex.convex_facePrism`,
  `Convex.isClosed_facePrism`, `Convex.facePrism_subset_parallel`, and
  `Convex.iUnion_facePrism_eq_parallel`: normal-cone prism `F + (normalCone P F ∩ closedBall 0 r)`
  and exact union covering `P + r • Metric.closedBall 0 1` (`r ≥ 0`).
- `Convex.facePrism_volumeReal_and_setIntegral`: homogeneous volume and nearest-point first-moment
  formulas on each nonempty face prism with respect to canonical Euclidean Hausdorff measure.
- `Convex.exists_polytope_steiner_and_curvature_centroids_canon` and
  `Convex.exists_polytope_steiner_and_curvature_centroids`: Steiner volume polynomial and curvature
  centroid convex-combination expansion for polytopal convex bodies `P`.

## Main declarations

- `Convex.facePrism`, `Convex.facePrism_def`, `Convex.convex_facePrism`,
  `Convex.isClosed_facePrism`, `Convex.facePrism_subset_parallel`,
  `Convex.iUnion_facePrism_eq_parallel`
- `Convex.facePrism_volumeReal_and_setIntegral`
- `Convex.exists_polytope_steiner_and_curvature_centroids_canon`
- `Convex.exists_polytope_steiner_and_curvature_centroids`

Textbook reference: R. Schneider (2014), *Convex Bodies: The Brunn-Minkowski Theory*, 2nd ed.,
Cambridge University Press, Sections 1.2, 4.2, and 5.4.

- module overview.
- `Convex.facePrism`, `Convex.facePrism_def`,
  `Convex.convex_facePrism`, `Convex.isClosed_facePrism`, `Convex.facePrism_subset_parallel`,
  `Convex.iUnion_facePrism_eq_parallel`.
-
  `Convex.facePrism_volumeReal_and_setIntegral`.
-
  `Convex.exists_polytope_steiner_and_curvature_centroids_canon`,
  `Convex.exists_polytope_steiner_and_curvature_centroids`.

## References

* Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, et
  al., *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*, arXiv:2106.04819
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

section Helpers

private lemma isCompact_closedBall_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (r : ℝ) : IsCompact (Metric.closedBall x r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]; exact isCompact_empty
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [Metric.closedBall_zero]; exact isCompact_singleton
    · exact (isConvexBody_closedBall x hrpos).isCompact

private lemma isConvexBody_parallel_of_body {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsConvexBody K) (r : ℝ) :
    IsConvexBody (K + r • Metric.closedBall (0 : E) 1) :=
  hK.add_of_convex_isCompact_nonempty ((convex_closedBall (0 : E) 1).smul r)
    ((isCompact_closedBall_finDim (0 : E) 1).smul r)
    ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)

private lemma volumeReal_pos_of_isConvexBody {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {K : Set E} (hK : IsConvexBody K) :
    0 < volume.real K :=
  ENNReal.toReal_pos (((isOpen_interior.measure_pos volume hK.nonempty_interior).trans_le
    (measure_mono interior_subset)).ne') hK.isCompact.measure_lt_top.ne

private lemma hausdorffDist_add_smul_closedBall_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist (K + r • Metric.closedBall (0 : E) 1) K ≤ r := by
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩; dsimp only
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
    rw [Metric.mem_closedBall, dist_zero_right] at hu; nlinarith
  · intro x hx
    exact ⟨x, ⟨x, hx, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, by dsimp; exact smul_zero r⟩,
      by dsimp; rw [add_zero]⟩, by rw [dist_self]; exact hr⟩

private lemma hausdorffDist_inv_smul_zero_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hKne : K.Nonempty) {RK : ℝ}
    (hRK : K ⊆ Metric.closedBall (0 : E) RK) (n : ℕ) :
    Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K) {(0 : E)} ≤ (n + 1 : ℝ)⁻¹ * max RK 0 := by
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨0, Set.mem_singleton 0, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((by simpa [dist_zero_right] using hRK hx : ‖x‖ ≤ RK).trans (le_max_left RK 0))
      (by positivity)
  · rintro _ rfl; obtain ⟨x, hx⟩ := hKne
    refine ⟨(n + 1 : ℝ)⁻¹ • x, Set.smul_mem_smul_set hx, ?_⟩
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((by simpa [dist_zero_right] using hRK hx : ‖x‖ ≤ RK).trans (le_max_left RK 0))
      (by positivity)

private lemma hausdorffDist_add_right_le {E : Type*} [NormedAddCommGroup E]
    {K₁ K₂ L : Set E} (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₂ : IsCompact K₂)
    (hK₂ne : K₂.Nonempty) :
    Metric.hausdorffDist (K₁ + L) (K₂ + L) ≤ Metric.hausdorffDist K₁ K₂ := by
  have h1 := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hK₁ne hK₂ne hK₁.isBounded hK₂.isBounded
  have h2 := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hK₂ne hK₁ne hK₂.isBounded hK₁.isBounded
  refine Metric.hausdorffDist_le_of_mem_dist Metric.hausdorffDist_nonneg ?_ ?_
  · rintro _ ⟨x₁, hx₁, y, hy, rfl⟩
    obtain ⟨x₂, hx₂, hdist⟩ := hK₂.exists_infDist_eq_dist hK₂ne x₁
    exact ⟨x₂ + y, Set.add_mem_add hx₂ hy, by
      rw [dist_add_right, ← hdist]; exact Metric.infDist_le_hausdorffDist_of_mem hx₁ h1⟩
  · rintro _ ⟨x₂, hx₂, y, hy, rfl⟩
    obtain ⟨x₁, hx₁, hdist⟩ := hK₁.exists_infDist_eq_dist hK₁ne x₂
    exact ⟨x₁ + y, Set.add_mem_add hx₁ hy, by
      rw [dist_add_right, ← hdist, Metric.hausdorffDist_comm]
      exact Metric.infDist_le_hausdorffDist_of_mem hx₂ h2⟩

private lemma tendsto_inv_nat_add_one : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_eq_single {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    {f : ι → α → M} {v : M} (hf₀ : Tendsto (f i₀) l (𝓝 v))
    (hrest : ∀ i ∈ s, i ≠ i₀ → Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 v) := by
  classical
  simpa [Finset.sum_ite_eq', hi₀] using
    tendsto_finset_sum' s (a := fun i ↦ if i = i₀ then v else 0) fun i hi ↦ by
      by_cases h : i = i₀
      · subst h; simpa using hf₀
      · simpa [h] using hrest i hi h

private lemma tendsto_setIntegral_id_of_tendsto_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : IsConvexBody K) {A : ℕ → Set E}
    (hA_ev : ∀ᶠ n in atTop, Convex ℝ (A n) ∧ IsCompact (A n) ∧ (A n).Nonempty)
    (hA_bdd : ∃ R : ℝ, K ⊆ Metric.closedBall (0 : E) R ∧ ∀ n, A n ⊆ Metric.closedBall (0 : E) R)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (A n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in A n, x) atTop (𝓝 (∫ x in K, x)) := by
  obtain ⟨R, hKR, hAR⟩ := hA_bdd
  have hsymm := (tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK hA_ev htend).2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by simpa using hsymm.const_mul (max R 0))
  filter_upwards [hA_ev] with n hn
  have hAn_meas : MeasurableSet (A n) := hn.2.1.isClosed.measurableSet
  have hK_meas : MeasurableSet K := hK.measurableSet
  have hsplit1 : ∫ x in A n, x = (∫ x in A n ∩ K, x) + ∫ x in A n \ K, x := by
    have h := (integral_add_compl hK_meas (continuous_id.continuousOn.integrableOn_compact hn.2.1 :
        Integrable (fun x : E ↦ x) (volume.restrict (A n)))).symm
    rwa [Measure.restrict_restrict hK_meas, Set.inter_comm K (A n),
      Measure.restrict_restrict hK_meas.compl, Set.inter_comm Kᶜ (A n), ← Set.sdiff_eq] at h
  have hsplit2 : ∫ x in K, x = (∫ x in A n ∩ K, x) + ∫ x in K \ A n, x := by
    have h := (integral_add_compl hAn_meas (continuous_id.continuousOn.integrableOn_compact
      hK.isCompact : Integrable (fun x : E ↦ x) (volume.restrict K))).symm
    rwa [Measure.restrict_restrict hAn_meas,
      Measure.restrict_restrict hAn_meas.compl, Set.inter_comm (A n)ᶜ K, ← Set.sdiff_eq] at h
  rw [Real.norm_of_nonneg (norm_nonneg _), show (∫ x in A n, x) - ∫ x in K, x =
    (∫ x in A n \ K, x) - ∫ x in K \ A n, x by rw [hsplit1, hsplit2]; abel]
  have hfin1 : volume (A n \ K) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt hn.2.1.measure_lt_top
  have hfin2 : volume (K \ A n) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt hK.isCompact.measure_lt_top
  have h1 : ‖∫ x in A n \ K, x‖ ≤ max R 0 * volume.real (A n \ K) :=
    (norm_setIntegral_le_of_norm_le_const (C := max R 0) (hs := hfin1) fun x hx ↦
      (by simpa [dist_zero_right] using hAR n hx.1 : ‖x‖ ≤ R).trans
        (le_max_left R 0)).trans_eq (by ring)
  have h2 : ‖∫ x in K \ A n, x‖ ≤ max R 0 * volume.real (K \ A n) :=
    (norm_setIntegral_le_of_norm_le_const (C := max R 0) (hs := hfin2) fun x hx ↦
      (by simpa [dist_zero_right] using hKR hx.1 : ‖x‖ ≤ R).trans
        (le_max_left R 0)).trans_eq (by ring)
  have hunion : volume.real (A n \ K) + volume.real (K \ A n) = volume.real (symmDiff (A n) K) := by
    rw [Set.symmDiff_def, measureReal_def, measureReal_def, measureReal_def,
      measure_union (Set.disjoint_left.mpr fun (x : E) (hx₁ : x ∈ A n \ K) (hx₂ : x ∈ K \ A n) ↦
        hx₁.2 hx₂.1) (hK_meas.diff hAn_meas), ENNReal.toReal_add hfin1.ne hfin2.ne]
  calc ‖(∫ x in A n \ K, x) - ∫ x in K \ A n, x‖ ≤ ‖∫ x in A n \ K, x‖ + ‖∫ x in K \ A n, x‖ :=
        norm_sub_le _ _
    _ ≤ max R 0 * volume.real (A n \ K) + max R 0 * volume.real (K \ A n) := add_le_add h1 h2
    _ = max R 0 * volume.real (symmDiff (A n) K) := by rw [← mul_add, hunion]

end Helpers

/-! ### 1. Face prisms and normal-cone covering of parallel bodies -/

section FacePrism

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **face prism** associated to a face `F` of a polytope `P` at parallel radius `r`:
`F + (normalCone P F ∩ Metric.closedBall 0 r)`. -/
@[expose] def facePrism (P F : Set E) (r : ℝ) : Set E :=
  F + (normalCone P F ∩ Metric.closedBall (0 : E) r)

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `Convex.facePrism`. -/
theorem facePrism_def (P F : Set E) (r : ℝ) :
    facePrism P F r = F + (normalCone P F ∩ Metric.closedBall (0 : E) r) := rfl

omit [FiniteDimensional ℝ E] in
/-- Every face prism of a convex set is convex. -/
theorem convex_facePrism {P F : Set E} (hP : Convex ℝ P) (hF : IsFace P F) (r : ℝ) :
    Convex ℝ (facePrism P F r) :=
  (hF.convex hP).add ((convex_normalCone P F).inter (convex_closedBall (0 : E) r))

/-- Every face prism of a compact set is closed. -/
theorem isClosed_facePrism {P F : Set E} (hP : IsCompact P) (hF : IsFace P F) (r : ℝ) :
    IsClosed (facePrism P F r) :=
  ((hF.isCompact hP).add
    ((isCompact_closedBall_finDim (0 : E) r).inter_left (isClosed_normalCone P F))).isClosed

omit [FiniteDimensional ℝ E] in
/-- For `F ⊆ P` and `r ≥ 0`, `facePrism P F r` lies inside `P + r • Metric.closedBall 0 1`. -/
theorem facePrism_subset_parallel {P F : Set E} (hFP : F ⊆ P) {r : ℝ} (hr : 0 ≤ r) :
    facePrism P F r ⊆ P + r • Metric.closedBall (0 : E) 1 := by
  rintro _ ⟨p, hp, v, ⟨_, hv_ball⟩, rfl⟩; refine ⟨p, hFP hp, v, ?_, rfl⟩
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · rw [Metric.closedBall_zero, Set.mem_singleton_iff] at hv_ball
    exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hv_ball]⟩
  · refine ⟨r⁻¹ • v, ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv_ball ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
    calc r⁻¹ * ‖v‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hv_ball (inv_nonneg.mpr hr)
      _ = 1 := inv_mul_cancel₀ hrpos.ne'

/-- **Normal-cone covering of parallel bodies**: if `P` is a polytopal convex body and `ℱ`
enumerates the nonempty faces of `P`, then for all `r ≥ 0`,
`P + r • Metric.closedBall 0 1 = ⋃ F ∈ ℱ, facePrism P F r`. -/
theorem iUnion_facePrism_eq_parallel {P : Set E} (hP : IsConvexBody P)
    (hP_poly : IsPolytope P) (ℱ : Finset (Set E))
    (hℱ : ∀ F, F ∈ ℱ ↔ IsFace P F ∧ F.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    P + r • Metric.closedBall (0 : E) 1 = ⋃ F ∈ ℱ, facePrism P F r := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (Set.iUnion₂_subset fun F hF ↦ facePrism_subset_parallel ((hℱ F).mp hF).1.subset hr)
  let p := Metric.nearestPointProj P x
  obtain ⟨hpP, hp_in⟩ := nearestPointProj_mem_and_inner_le_zero hP.nonempty hP.isCompact hP.convex x
  let F := minimalFace P p; have hF_face : IsFace P F := isFace_minimalFace hP_poly hpP
  refine Set.mem_iUnion₂.mpr ⟨F, (hℱ F).mpr ⟨hF_face, minimalFace_nonempty P p⟩, p,
    mem_minimalFace P p, x - p, ⟨?_, ?_⟩, add_sub_cancel p x⟩
  · rw [mem_normalCone_iff_forall hF_face.subset]; intro y hyF q hqP
    have hp_ri := (TauCeti.mem_intrinsicInterior_iff_eventually).mp
      (mem_intrinsicInterior_minimalFace hP_poly hpP)
    have hline_tend : Tendsto (fun t : ℝ ↦ p - t • (y - p)) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have hc : ContinuousAt (fun t : ℝ ↦ p - t • (y - p)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht_pos, ht_F⟩ :=
      @Filter.Eventually.exists _ _ _ (nhdsWithin_Ioi_neBot (le_rfl : (0 : ℝ) ≤ 0))
        (Filter.Eventually.and self_mem_nhdsWithin (hline_tend.eventually hp_ri.2))
    have hzt_aff : p - t • (y - p) ∈ affineSpan ℝ F := by
      convert AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ F) (-t)
        (subset_affineSpan ℝ F hyF) hp_ri.1 hp_ri.1 using 1
      rw [vsub_eq_sub, vadd_eq_add, neg_smul]; abel
    have hle1 : ⟪x - p, (p - t • (y - p)) - p⟫ ≤ 0 := hp_in _ (hF_face.subset (ht_F hzt_aff))
    rw [show (p - t • (y - p)) - p = (-t) • (y - p) by rw [sub_sub_cancel_left, neg_smul],
      real_inner_smul_right, neg_mul, neg_nonpos] at hle1
    have heq0 : ⟪x - p, y - p⟫ = 0 := le_antisymm (hp_in y (hF_face.subset hyF))
      (nonneg_of_mul_nonneg_right hle1 (mem_Ioi.mp ht_pos))
    have hq_le : ⟪x - p, q - p⟫ ≤ 0 := hp_in q hqP; rw [inner_sub_right] at hq_le heq0
    linarith [real_inner_comm (x - p) q, real_inner_comm (x - p) y]
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le hP.nonempty hP.isCompact
      hP.convex hr x).mp hx

private lemma nearestPointProj_eq_of_mem_facePrism {P F : Set E} (hP : IsConvexBody P)
    (hF : IsFace P F) {p v : E} (hp : p ∈ F) (hv : v ∈ normalCone P F) :
    Metric.nearestPointProj P (p + v) = p := by
  refine (Metric.eq_nearestPointProj_of_mem_unpSet
    ((Metric.unpSet_eq_univ_of_isClosed_convex hP.nonempty hP.isCompact.isClosed
      hP.convex).symm ▸ Set.mem_univ _) ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hP.convex]; refine ⟨hF.subset hp, fun q hqP ↦ ?_⟩
  rw [add_sub_cancel_left, inner_sub_right, real_inner_comm q v, real_inner_comm p v]
  exact sub_nonpos.mpr (((mem_normalCone_iff_forall hF.subset).mp hv p hp) q hqP)

omit [FiniteDimensional ℝ E] in
private lemma mem_intrinsicInterior_of_add_mem_interior_facePrism {P F : Set E}
    {p v : E} (hp : p ∈ F) (hv : v ∈ normalCone P F) (r : ℝ)
    (hint : p + v ∈ interior (facePrism P F r)) : p ∈ intrinsicInterior ℝ F := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]; refine ⟨subset_affineSpan ℝ F hp, ?_⟩
  filter_upwards [(continuous_id.add continuous_const).continuousAt.tendsto
    (mem_interior_iff_mem_nhds.mp hint)] with z ⟨p', hp'F, v', ⟨hv'N, _⟩, hpv_eq⟩ hzaff
  simp only [Pi.add_apply, id_eq] at hpv_eq
  have hdiff_eq : p' - z = v - v' := by
    calc p' - z = (p' + v') - z - v' := by abel
      _ = (z + v) - z - v' := by rw [hpv_eq]
      _ = v - v' := by abel
  have hmem_V : p' - z ∈ vectorSpan ℝ F := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hp'F) hzaff
  have hmem_orth : v - v' ∈ (vectorSpan ℝ F)ᗮ :=
    (vectorSpan ℝ F)ᗮ.sub_mem (normalCone_subset_orthogonal_vectorSpan P F hv)
      (normalCone_subset_orthogonal_vectorSpan P F hv'N)
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp ((congrArg (inner ℝ (p' - z)) hdiff_eq).trans
      ((Submodule.mem_orthogonal (vectorSpan ℝ F) (v - v')).mp hmem_orth (p' - z) hmem_V)))).symm ▸
    hp'F

private lemma pairwise_disjoint_interior_facePrism {P : Set E} (hP : IsConvexBody P)
    (hP_poly : IsPolytope P) (ℱ : Finset (Set E))
    (hℱ : ∀ F, F ∈ ℱ ↔ IsFace P F ∧ F.Nonempty) (r : ℝ) :
    (ℱ : Set (Set E)).Pairwise fun F₁ F₂ ↦
      Disjoint (interior (facePrism P F₁ r)) (interior (facePrism P F₂ r)) := by
  intro F₁ hF₁ F₂ hF₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨p₁, hp₁, v₁, ⟨hv₁, _⟩, hx_eq₁⟩ := interior_subset hx₁
  obtain ⟨p₂, hp₂, v₂, ⟨hv₂, _⟩, hx_eq₂⟩ := interior_subset hx₂; dsimp only at hx_eq₁ hx_eq₂
  have hF₁_face := ((hℱ F₁).mp (Finset.mem_coe.mp hF₁)).1
  have hF₂_face := ((hℱ F₂).mp (Finset.mem_coe.mp hF₂)).1; have hp_eq : p₁ = p₂ :=
    (hx_eq₁ ▸ nearestPointProj_eq_of_mem_facePrism hP hF₁_face hp₁ hv₁).symm.trans
      (hx_eq₂ ▸ nearestPointProj_eq_of_mem_facePrism hP hF₂_face hp₂ hv₂)
  exact hne (((eq_minimalFace_iff_mem_intrinsicInterior hP_poly hF₁_face (hF₁_face.subset hp₁)).mpr
      (mem_intrinsicInterior_of_add_mem_interior_facePrism hp₁ hv₁ r (by rwa [hx_eq₁]))).trans
    (hp_eq ▸ ((eq_minimalFace_iff_mem_intrinsicInterior hP_poly hF₂_face (hF₂_face.subset hp₂)).mpr
      (mem_intrinsicInterior_of_add_mem_interior_facePrism hp₂ hv₂ r (by rwa [hx_eq₂]))).symm))

end FacePrism

/-! ### 2. Orthogonal face-prism integration and canonical Hausdorff Steiner theorem -/

section CanonPolytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_biUnion_finset_of_aedisjoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (t : Finset ι) {s : ι → Set E} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hdisj : (t : Set ι).Pairwise fun i j ↦ AEDisjoint volume (s i) (s j)) {f : E → F}
    (hf : ∀ i ∈ t, IntegrableOn f (s i) volume) :
    ∫ x in ⋃ i ∈ t, s i, f x = ∑ i ∈ t, ∫ x in s i, f x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at hs hf hdisj ⊢
    have hdisj_union : AEDisjoint volume (s a) (⋃ i ∈ u, s i) := by
      change volume (s a ∩ ⋃ i ∈ u, s i) = 0
      rw [show (s a ∩ ⋃ i ∈ u, s i) = ⋃ i ∈ (u : Set ι), (s a ∩ s i) by ext; simp,
        measure_biUnion_null_iff u.countable_toSet]
      exact fun i hi ↦ (hdisj.2 i hi (ne_of_mem_of_not_mem (Finset.mem_coe.mp hi) ha).symm).1
    rw [setIntegral_union₀ hdisj_union (Finset.measurableSet_biUnion u hs.2).nullMeasurableSet
      hf.1 (integrableOn_finset_iUnion.mpr hf.2), Finset.sum_insert ha, ih hs.2 hdisj.1 hf.2]

private lemma facePrism_volumeReal_and_setIntegral_aux
    {P F : Set E} (hP : IsConvexBody P) (hF : IsFace P F) (hFne : F.Nonempty) :
    ∃ (wF : ℝ) (cF : E), 0 ≤ wF ∧ cF ∈ F ∧ ∀ {r : ℝ}, 0 < r → volume.real (facePrism P F r) =
        wF * r ^ (Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ F)) ∧
      ∫ x in facePrism P F r, Metric.nearestPointProj P x =
        (wF * r ^ (Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ F))) • cF := by
  let p₀ : E := hFne.some; have hp₀ : p₀ ∈ F := hFne.some_mem
  let V : Submodule ℝ E := vectorSpan ℝ F; let FV : Set V := {u : V | (u : E) + p₀ ∈ F}
  let NV : Set Vᗮ := {w : Vᗮ | (w : E) ∈ normalCone P F ∧ ‖(w : E)‖ ≤ 1}
  have hFV_conv : Convex ℝ FV := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    change ((a • u₁ + b • u₂ : V) : E) + p₀ ∈ F
    have heq : ((a • u₁ + b • u₂ : V) : E) + p₀ = a • ((u₁ : E) + p₀) + b • ((u₂ : E) + p₀) := by
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, smul_add]
      calc a • (u₁ : E) + b • (u₂ : E) + p₀ = a • (u₁ : E) + b • (u₂ : E) + (a + b) • p₀ := by
              rw [hab, one_smul]
        _ = a • (u₁ : E) + a • p₀ + (b • (u₂ : E) + b • p₀) := by rw [add_smul]; abel
    rw [heq]; exact hF.convex hP.convex hu₁ hu₂ ha hb hab
  have hFV_comp : IsCompact FV := by
    obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall (0 : E)
    have hsub : FV ⊆ Metric.closedBall (0 : V) (R + ‖p₀‖) := fun u hu ↦ by
      have h1 : ‖(u : E) + p₀‖ ≤ R := by simpa [dist_zero_right] using hR (hF.subset hu)
      have h2 : ‖u‖ ≤ ‖(u : E) + p₀‖ + ‖p₀‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le ((u : E) + p₀) p₀
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    exact (Set.inter_eq_right.mpr hsub) ▸
      (isCompact_closedBall_finDim (0 : V) (R + ‖p₀‖)).inter_right
        ((hF.isClosed hP.isCompact.isClosed).preimage (continuous_subtypeVal.add continuous_const))
  have hNV_comp : IsCompact NV := by
    have hclosed : IsClosed NV := by
      rw [show NV = Subtype.val ⁻¹' (normalCone P F ∩ Metric.closedBall (0 : E) 1) by
        ext w; simp [NV, dist_zero_right]]
      exact ((isClosed_normalCone P F).inter isClosed_closedBall).preimage continuous_subtypeVal
    exact (Set.inter_eq_right.mpr fun (w : Vᗮ) (hw : w ∈ NV) ↦
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2) ▸
      (isCompact_closedBall_finDim (0 : Vᗮ) 1).inter_right hclosed
  let e : E ≃ᵐ V × Vᗮ := V.measurableEquivProd p₀
  have he_mp : MeasurePreserving e volume (volume.prod volume) := by
    have h1 := V.measurePreserving_measurableEquivProd p₀
    rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h1
  let wF : ℝ := volume.real FV * volume.real NV
  let cF : E := if 0 < volume.real FV then (volume.real FV)⁻¹ • ∫ u in FV, ((u : E) + p₀) else p₀
  refine ⟨wF, cF, mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_, ?_⟩
  · dsimp only [cF]; split_ifs with hpos
    · have hcent_mem : centroid (E := V) FV ∈ FV := interior_subset (centroid_mem_interior
        hFV_conv hFV_comp ((hFV_conv.addHaar_pos_iff_interior_nonempty).mp
          (ENNReal.toReal_pos_iff.mp hpos).1))
      have heq_cent : (volume.real FV)⁻¹ • ∫ u in FV, ((u : E) + p₀) =
          (centroid (E := V) FV : E) + p₀ := by
        rw [integral_add (continuous_subtypeVal.continuousOn.integrableOn_compact hFV_comp)
            (integrableOn_const hFV_comp.measure_lt_top.ne), setIntegral_const, smul_add,
          smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, centroid_def, Submodule.coe_smul_of_tower]
        exact congrArg (fun z : E ↦ (volume.real FV)⁻¹ • z + p₀) (V.subtypeL.integral_comp_comm
          ((continuous_id (X := V)).continuousOn.integrableOn_compact (μ := volume) hFV_comp))
      rwa [heq_cent]
    · exact hp₀
  · intro r hr
    have hpre : e ⁻¹' (FV ×ˢ (r • NV)) = facePrism P F r := by
      ext x; simp only [Set.mem_preimage, Set.mem_prod, FV, Set.mem_smul_set, NV, facePrism,
        Set.mem_add, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨hu, w, ⟨hwN, hw1⟩, hweq⟩
        have hcoe : ((e x).2 : E) = r • (w : E) := by rw [← hweq]; rfl
        refine ⟨((e x).1 : E) + p₀, hu, ((e x).2 : E), ⟨?_, ?_⟩,
          Submodule.measurableEquivProd_fst_add_add_snd V p₀ x⟩
        · rw [hcoe]; exact smul_mem_normalCone hr.le hwN
        · rw [hcoe, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith
      · rintro ⟨p, hpF, v, ⟨hvN, hvr⟩, rfl⟩
        have he_val : e (p + v) =
            (⟨p - p₀, vsub_mem_vectorSpan ℝ hpF hp₀⟩,
             ⟨v, normalCone_subset_orthogonal_vectorSpan P F hvN⟩) := e.symm.injective (by
          rw [e.symm_apply_apply]; simp only [e, Submodule.measurableEquivProd_symm_apply,
            vadd_eq_add]; abel)
        rw [he_val]; refine ⟨by change (p - p₀) + p₀ ∈ F; rwa [sub_add_cancel],
          ⟨r⁻¹ • v, (Vᗮ).smul_mem r⁻¹ (normalCone_subset_orthogonal_vectorSpan P F hvN)⟩,
          ⟨smul_mem_normalCone (inv_nonneg.mpr hr.le) hvN, ?_⟩,
          by ext; simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
        change ‖r⁻¹ • v‖ ≤ 1; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (mul_le_mul_of_nonneg_left hvr (inv_nonneg.mpr hr.le)).trans_eq
          (inv_mul_cancel₀ hr.ne')
    have hrank : Module.finrank ℝ Vᗮ = Module.finrank ℝ E - Module.finrank ℝ V := by
      have hadd := Submodule.finrank_add_finrank_orthogonal V; omega
    have hvol_smul : volume.real (r • NV) =
        r ^ (Module.finrank ℝ E - Module.finrank ℝ V) * volume.real NV := by
      rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr.le NV, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hr.le _), hrank, measureReal_def]
    refine ⟨?_, ?_⟩
    · rw [← hpre, measureReal_def, he_mp.measure_preimage ((hFV_comp.isClosed.measurableSet.prod
          ((hNV_comp.smul r).isClosed.measurableSet)).nullMeasurableSet),
        Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hvol_smul]
      dsimp only [wF]; ring
    · have hint_prod : IntegrableOn (fun z : V × Vᗮ ↦ Metric.nearestPointProj P (e.symm z))
          (FV ×ˢ (r • NV)) (volume.prod volume) :=
        ((continuous_nearestPointProj hP.nonempty hP.isCompact hP.convex).comp (by
          have : (e.symm : V × Vᗮ → E) = fun z ↦ ((z.1 : E) + (z.2 : E)) + p₀ := funext fun z ↦ by
            simp [e, Submodule.measurableEquivProd_symm_apply, vadd_eq_add]
          rw [this]; fun_prop)).continuousOn.integrableOn_compact
          (hFV_comp.prod (hNV_comp.smul r))
      rw [← hpre, show (fun x : E ↦ Metric.nearestPointProj P x) =
            fun x : E ↦ Metric.nearestPointProj P (e.symm (e x)) from
            funext fun x ↦ by rw [e.symm_apply_apply],
          he_mp.setIntegral_preimage_emb e.measurableEmbedding
            (fun z : V × Vᗮ ↦ Metric.nearestPointProj P (e.symm z)) (FV ×ˢ (r • NV)),
          MeasureTheory.setIntegral_prod _ hint_prod,
          setIntegral_congr_fun hFV_comp.isClosed.measurableSet fun (u : V) (hu : u ∈ FV) ↦ by
            have hcongr : Set.EqOn (fun w' : Vᗮ ↦ Metric.nearestPointProj P (e.symm (u, w')))
                (fun _ : Vᗮ ↦ (u : E) + p₀) (r • NV) := by
              rintro w' ⟨w, ⟨hwN, _⟩, rfl⟩; dsimp only
              rw [show e.symm (u, r • w) = ((u : E) + p₀) + r • (w : E) by
                simp only [e, Submodule.measurableEquivProd_symm_apply, vadd_eq_add,
                  Submodule.coe_smul_of_tower]; abel]
              exact nearestPointProj_eq_of_mem_facePrism hP hF hu (smul_mem_normalCone hr.le hwN)
            rw [setIntegral_congr_fun ((hNV_comp.smul r).isClosed.measurableSet) hcongr,
              setIntegral_const],
          integral_smul (volume.real (r • NV)) (fun u : V ↦ (u : E) + p₀), hvol_smul]
      dsimp only [cF, wF]; split_ifs with hpos
      · rw [smul_smul]; congr 1; dsimp only [V]; field_simp [hpos.ne']
      · have heq0 : volume.real FV = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        rw [Measure.restrict_eq_zero.mpr
            (((ENNReal.toReal_eq_zero_iff (volume FV)).mp heq0).resolve_right
              hFV_comp.measure_lt_top.ne),
          integral_zero_measure, smul_zero, heq0, zero_mul, zero_mul, zero_smul]

/-- **Homogeneous face-prism measure and first moment**: for a convex body `P` and nonempty face
`F`, there exist `wF ≥ 0` and `cF ∈ F` such that `μHE[d].real (facePrism P F r)` and the integral
of `Metric.nearestPointProj P` over `facePrism P F r` scale as `r ^ (d - dim F)` (`r > 0`). -/
theorem facePrism_volumeReal_and_setIntegral
    {P F : Set E} (hP : IsConvexBody P) (hF : IsFace P F) (hFne : F.Nonempty) :
    ∃ (wF : ℝ) (cF : E), 0 ≤ wF ∧ cF ∈ F ∧ ∀ {r : ℝ}, 0 < r →
      (μHE[Module.finrank ℝ E] : Measure E).real (facePrism P F r) =
        wF * r ^ (Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ F)) ∧
      ∫ x in facePrism P F r, Metric.nearestPointProj P x ∂μHE[Module.finrank ℝ E] =
        (wF * r ^ (Module.finrank ℝ E - Module.finrank ℝ (vectorSpan ℝ F))) • cF := by
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
    facePrism_volumeReal_and_setIntegral_aux hP hF hFne

private lemma steiner_endpoints_of_pos_formula
    {K : Set E} (hK : IsConvexBody K)
    {a : Fin (Module.finrank ℝ E + 1) → ℝ} {c : Fin (Module.finrank ℝ E + 1) → E}
    (ha_nn : ∀ i, 0 ≤ a i) (hc_mem : ∀ i, c i ∈ K)
    (hpos : ∀ {r : ℝ}, 0 < r → volume.real (K + r • Metric.closedBall (0 : E) 1) =
        ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ) ∧
      ∫ x in K + r • Metric.closedBall (0 : E) 1, x =
        ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) :
    (∀ i, 0 ≤ a i) ∧ a 0 = volume.real K ∧ 0 < a 0 ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = volume.real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ K) ∧ c 0 = centroid K ∧
      (∀ r : ℝ, 0 ≤ r → volume.real (K + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 ≤ r → ∫ x in K + r • Metric.closedBall (0 : E) 1, x =
          ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  let d : ℕ := Module.finrank ℝ E
  have hseq_ev : ∀ᶠ n : ℕ in atTop, Convex ℝ (K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1) ∧
      IsCompact (K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1) ∧
      (K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1).Nonempty :=
    Filter.Eventually.of_forall fun n ↦
      ⟨hK.convex.add ((convex_closedBall (0 : E) 1).smul _),
       hK.isCompact.add ((isCompact_closedBall_finDim (0 : E) 1).smul _),
       hK.nonempty.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)⟩
  have hseq_hd : Tendsto
      (fun n : ℕ ↦ Metric.hausdorffDist (K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1) K)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun _ ↦ hausdorffDist_add_smul_closedBall_le (by positivity)) tendsto_inv_nat_add_one
  have hpoly_a0 : Tendsto (fun n : ℕ ↦ ∑ i : Fin (d + 1), a i * ((n + 1 : ℝ)⁻¹) ^ (i : ℕ))
      atTop (𝓝 (a 0)) :=
    tendsto_sum_eq_single Finset.univ 0 (Finset.mem_univ 0) (by simp) fun i _ hi ↦ by
      simpa [(Fin.pos_of_ne_zero hi).ne'] using
        tendsto_const_nhds.mul (tendsto_inv_nat_add_one.pow (i : ℕ))
  have ha0 : a 0 = volume.real K := tendsto_nhds_unique hpoly_a0
    ((Convex.tendsto_volume_real_of_tendsto_hausdorffDist hK hseq_ev hseq_hd).congr fun n ↦
      (hpos (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)).1)
  have ha0_pos : 0 < a 0 := ha0 ▸ volumeReal_pos_of_isConvexBody hK
  have hc0 : c 0 = centroid K := by
    obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hbdd : ∃ R : ℝ, K ⊆ Metric.closedBall (0 : E) R ∧
        ∀ n : ℕ, K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1 ⊆ Metric.closedBall (0 : E) R := by
      refine ⟨max RK 0 + 1, fun x hx ↦ ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (by simpa [dist_zero_right] using hRK hx : ‖x‖ ≤ RK).trans
          (by linarith [le_max_left RK 0])
      · rintro n _ ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩; dsimp only
        have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hns : ‖(n + 1 : ℝ)⁻¹ • u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          nlinarith [(by simpa [dist_zero_right] using hu : ‖u‖ ≤ 1), norm_nonneg u]
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_add_le _ _).trans (by
          linarith [(by simpa [dist_zero_right] using hRK hx : ‖x‖ ≤ RK), le_max_left RK 0])
    have hpoly_int : Tendsto
        (fun n : ℕ ↦ ∑ i : Fin (d + 1), (a i * ((n + 1 : ℝ)⁻¹) ^ (i : ℕ)) • c i)
        atTop (𝓝 (a 0 • c 0)) :=
      tendsto_sum_eq_single Finset.univ 0 (Finset.mem_univ 0) (by simp) fun i _ hi ↦ by
        simpa [(Fin.pos_of_ne_zero hi).ne'] using
          (tendsto_const_nhds.mul (tendsto_inv_nat_add_one.pow (i : ℕ))).smul_const (c i)
    have heq_int : a 0 • c 0 = ∫ x in K, x := tendsto_nhds_unique hpoly_int
      ((tendsto_setIntegral_id_of_tendsto_hausdorffDist hK hseq_ev hbdd hseq_hd).congr fun n ↦
        (hpos (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)).2)
    rw [centroid_def, ← ha0, ← heq_int, smul_smul, inv_mul_cancel₀ ha0_pos.ne', one_smul]
  let idxD : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have had : a idxD = volume.real (Metric.closedBall (0 : E) 1) := by
    let B : Set E := Metric.closedBall (0 : E) 1
    let S : ℕ → Set E := fun n ↦ (n + 1 : ℝ)⁻¹ • K + B
    have hB_body : IsConvexBody B := isConvexBody_closedBall (0 : E) zero_lt_one
    have hS_ev : ∀ᶠ n : ℕ in atTop, Convex ℝ (S n) ∧ IsCompact (S n) ∧ (S n).Nonempty :=
      Filter.Eventually.of_forall fun n ↦ ⟨(hK.convex.smul _).add hB_body.convex,
        (hK.isCompact.smul _).add hB_body.isCompact, (hK.nonempty.smul_set).add hB_body.nonempty⟩
    have hS_hd : Tendsto (fun n ↦ Metric.hausdorffDist (S n) B) atTop (𝓝 0) := by
      obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : E)
      refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_)
        (by simpa using tendsto_inv_nat_add_one.mul_const (max RK 0))
      calc Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K + B) B
          = Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K + B) ({(0 : E)} + B) := by
            rw [show ({(0 : E)} + B : Set E) = B by ext; simp]
        _ ≤ Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K) {(0 : E)} := hausdorffDist_add_right_le
              (hK.isCompact.smul _) (hK.nonempty.smul_set) isCompact_singleton ⟨0, rfl⟩
        _ ≤ (n + 1 : ℝ)⁻¹ * max RK 0 := hausdorffDist_inv_smul_zero_le hK.nonempty hRK n
    have hS_vol (n : ℕ) :
        volume.real (S n) = ∑ i : Fin (d + 1), a i * ((n + 1 : ℝ)⁻¹) ^ (d - (i : ℕ)) := by
      have hpos_n : (0 : ℝ) < n + 1 := by positivity
      have hsmul_set : S n = (n + 1 : ℝ)⁻¹ • (K + (n + 1 : ℝ) • B) := by
        ext x; simp only [S, Set.mem_add, Set.mem_smul_set]
        exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, b, hb, hx⟩ ↦
          ⟨p + (n + 1 : ℝ) • b, ⟨p, hp, (n + 1 : ℝ) • b, ⟨b, hb, rfl⟩, rfl⟩,
            by rw [← hx, smul_add, smul_smul, inv_mul_cancel₀ hpos_n.ne', one_smul]⟩,
          fun ⟨_, ⟨p, hp, _, ⟨b, hb, rfl⟩, rfl⟩, hx⟩ ↦ ⟨(n + 1 : ℝ)⁻¹ • p, ⟨p, hp, rfl⟩, b, hb,
            by rw [← hx, smul_add, smul_smul, inv_mul_cancel₀ hpos_n.ne', one_smul]⟩⟩
      rw [hsmul_set, measureReal_def,
        Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hpos_n.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hpos_n.le) _),
        ← measureReal_def, (hpos hpos_n).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc ((n + 1 : ℝ)⁻¹) ^ d * (a i * (n + 1 : ℝ) ^ (i : ℕ))
          = a i * (((n + 1 : ℝ)⁻¹) ^ ((d - (i : ℕ)) + (i : ℕ)) * (n + 1 : ℝ) ^ (i : ℕ)) := by
            rw [Nat.sub_add_cancel (Nat.lt_succ_iff.mp i.isLt)]; ring
        _ = a i * ((n + 1 : ℝ)⁻¹) ^ (d - (i : ℕ)) := by
            rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hpos_n.ne', one_pow, mul_one]
    have hpoly_ad : Tendsto (fun n : ℕ ↦ ∑ i : Fin (d + 1), a i * ((n + 1 : ℝ)⁻¹) ^ (d - (i : ℕ)))
          atTop (𝓝 (a idxD)) :=
      tendsto_sum_eq_single Finset.univ idxD (Finset.mem_univ idxD) (by simp [idxD])
        fun i _ hi ↦ by
          have hsub_pos : 0 < d - (i : ℕ) := by
            have hlt : (i : ℕ) < d :=
              Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hi (Fin.ext h)); omega
          simpa [hsub_pos.ne'] using
            tendsto_const_nhds.mul (tendsto_inv_nat_add_one.pow (d - (i : ℕ)))
    exact tendsto_nhds_unique hpoly_ad
      ((Convex.tendsto_volume_real_of_tendsto_hausdorffDist hB_body hS_ev hS_hd).congr hS_vol)
  have had_pos : 0 < a idxD :=
    had ▸ volumeReal_pos_of_isConvexBody (isConvexBody_closedBall 0 zero_lt_one)
  have hsum0_d : ∑ i : Fin (d + 1), a i * (0 : ℝ) ^ (i : ℕ) = a 0 :=
    (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [(Fin.pos_of_ne_zero hi).ne'])
      (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
  have hsum0_n : ∑ i : Fin (d + 1), (a i * (0 : ℝ) ^ (i : ℕ)) • c i = a 0 • c 0 :=
    (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [(Fin.pos_of_ne_zero hi).ne'])
      (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
  refine ⟨ha_nn, ha0, ha0_pos, had, had_pos, hc_mem, hc0, ?_, ?_⟩
  · intro r hr; rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one), add_zero, hsum0_d, ha0]
    · exact (hpos hrpos).1
  · intro r hr; rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one), add_zero, hsum0_n, hc0,
        ha0, centroid_def, smul_smul, mul_inv_cancel₀ (volumeReal_pos_of_isConvexBody hK).ne',
        one_smul]
    · exact (hpos hrpos).2

private lemma exists_polytope_steiner_aux {P : Set E} (hP : IsConvexBody P)
    (hP_poly : IsPolytope P) :
    ∃ (a : Fin (Module.finrank ℝ E + 1) → ℝ) (c : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ a i) ∧ a 0 = volume.real P ∧ 0 < a 0 ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = volume.real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ P) ∧ c 0 = centroid P ∧
      (∀ r : ℝ, 0 ≤ r → volume.real (P + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 ≤ r → ∫ x in P + r • Metric.closedBall (0 : E) 1, x =
          ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let ℱ : Finset (Set E) := {F ∈ hP_poly.finite_faces.toFinset | F.Nonempty}
  have hℱ (F : Set E) : F ∈ ℱ ↔ IsFace P F ∧ F.Nonempty := by simp [ℱ]
  let codimF (F : Set E) : Fin (d + 1) := ⟨d - Module.finrank ℝ (vectorSpan ℝ F), by omega⟩
  have hex (F : Set E) (hF : F ∈ ℱ) :=
    facePrism_volumeReal_and_setIntegral_aux hP ((hℱ F).mp hF).1 ((hℱ F).mp hF).2
  let wF (F : Set E) : ℝ := if h : F ∈ ℱ then (hex F h).choose else 0
  let cF (F : Set E) : E := if h : F ∈ ℱ then (hex F h).choose_spec.choose else hP.nonempty.some
  have hwF_nn (F : Set E) (hF : F ∈ ℱ) : 0 ≤ wF F := by
    simp only [wF, hF, ↓reduceDIte]; exact (hex F hF).choose_spec.choose_spec.1
  have hcF_mem (F : Set E) (hF : F ∈ ℱ) : cF F ∈ P := by
    simp only [cF, hF, ↓reduceDIte]
    exact ((hℱ F).mp hF).1.subset (hex F hF).choose_spec.choose_spec.2.1
  have hprism_eq (F : Set E) (hF : F ∈ ℱ) {r : ℝ} (hr : 0 < r) :
      volume.real (facePrism P F r) = wF F * r ^ (codimF F : ℕ) ∧
      ∫ x in facePrism P F r, Metric.nearestPointProj P x = (wF F * r ^ (codimF F : ℕ)) • cF F := by
    simp only [wF, cF, hF, ↓reduceDIte, codimF, d]; exact (hex F hF).choose_spec.choose_spec.2.2 hr
  let a : Fin (d + 1) → ℝ := fun i ↦ ∑ F ∈ ℱ with codimF F = i, wF F
  let c : Fin (d + 1) → E := fun i ↦
    if 0 < a i then (a i)⁻¹ • ∑ F ∈ ℱ with codimF F = i, wF F • cF F else hP.nonempty.some
  have ha_nn (i : Fin (d + 1)) : 0 ≤ a i :=
    Finset.sum_nonneg fun F hF ↦ hwF_nn F (Finset.mem_filter.mp hF).1
  have hc_mem (i : Fin (d + 1)) : c i ∈ P := by
    dsimp only [c]; split_ifs with hpos
    · rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact hP.convex.sum_mem
        (fun F hF ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hwF_nn F (Finset.mem_filter.mp hF).1))
        (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne')
        (fun F hF ↦ hcF_mem F (Finset.mem_filter.mp hF).1)
    · exact hP.nonempty.some_mem
  refine ⟨a, c, steiner_endpoints_of_pos_formula hP ha_nn hc_mem fun {r} hr ↦ ?_⟩
  have hunion := iUnion_facePrism_eq_parallel hP hP_poly ℱ hℱ hr.le
  have hdisj_int := pairwise_disjoint_interior_facePrism hP hP_poly ℱ hℱ r
  have hprism_comp (F : Set E) (hF : F ∈ ℱ) : IsCompact (facePrism P F r) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_facePrism hP.isCompact ((hℱ F).mp hF).1 r)
      ((hP.isBounded.add ((isCompact_closedBall_finDim (0 : E) 1).smul r).isBounded).subset
        (facePrism_subset_parallel ((hℱ F).mp hF).1.subset hr.le))
  refine ⟨?_, ?_⟩
  · have htsum : volume (⋃ F : ↥ℱ, facePrism P F.val r) =
      ∑ F : ↥ℱ, volume (facePrism P F.val r) := by
      rw [TauCeti.addHaar_iUnion_of_convex
        (fun F : ↥ℱ ↦ convex_facePrism hP.convex ((hℱ F.val).mp F.property).1 r)
        (fun F₁ F₂ hne ↦ hdisj_int F₁.property F₂.property
            (Subtype.coe_ne_coe.mpr hne)), tsum_fintype]
    rw [hunion, show (⋃ F ∈ ℱ, facePrism P F r) = ⋃ F : ↥ℱ, facePrism P F.val r by ext; simp,
      measureReal_def, htsum, Finset.sum_coe_sort ℱ (fun F ↦ volume (facePrism P F r)),
      ENNReal.toReal_sum fun F hF ↦ (hprism_comp F hF).measure_lt_top.ne,
      ← Finset.sum_fiberwise_of_maps_to (g := codimF) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [a]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun F hF ↦ by
      rw [← measureReal_def, (hprism_eq F (Finset.mem_filter.mp hF).1 hr).1,
        (Finset.mem_filter.mp hF).2]
  · rw [setIntegral_eq_setIntegral_nearestPointProj hP.nonempty hP.isCompact hP.convex hr.le,
      hunion, setIntegral_biUnion_finset_of_aedisjoint ℱ
        (fun F hF ↦ (hprism_comp F hF).isClosed.measurableSet)
        (fun F₁ hF₁ F₂ hF₂ hne ↦ (convex_facePrism hP.convex
          ((hℱ F₁).mp (Finset.mem_coe.mp hF₁)).1 r).aedisjoint_of_disjoint_interior
          (convex_facePrism hP.convex ((hℱ F₂).mp (Finset.mem_coe.mp hF₂)).1 r)
          (hdisj_int hF₁ hF₂ hne))
        (fun F hF ↦ (continuous_nearestPointProj hP.nonempty hP.isCompact
          hP.convex).continuousOn.integrableOn_compact (hprism_comp F hF)),
      ← Finset.sum_fiberwise_of_maps_to (g := codimF) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∑ F ∈ ℱ with codimF F = i, ∫ x in facePrism P F r, Metric.nearestPointProj P x =
        (r ^ (i : ℕ)) • ∑ F ∈ ℱ with codimF F = i, wF F • cF F := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun F hF ↦ by
        rw [(hprism_eq F (Finset.mem_filter.mp hF).1 hr).2, (Finset.mem_filter.mp hF).2,
          mul_comm, smul_smul]
    rw [hterm]; dsimp only [c]; split_ifs with hpos
    · rw [smul_smul]; congr 1; field_simp [hpos.ne']
    · have heq0 : a i = 0 := le_antisymm (not_lt.mp hpos) (ha_nn i)
      have hall0 : ∀ F ∈ ℱ.filter (fun F ↦ codimF F = i), wF F = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun F hF ↦ hwF_nn F (Finset.mem_filter.mp hF).1).mp heq0
      rw [Finset.sum_eq_zero fun F hF ↦ by rw [hall0 F hF, zero_smul],
        smul_zero, heq0, zero_mul, zero_smul]

/-- **Canonical polytope Steiner polynomial and curvature centroids**: for any polytopal convex
body `P` in `E`, there exist `a i ≥ 0` and curvature centroids `c i ∈ P` giving the Steiner volume
and first-moment polynomials of `P + r • Metric.closedBall 0 1` (`r ≥ 0`) with respect to canonical
Euclidean Hausdorff measure `μHE[Module.finrank ℝ E]`. -/
theorem exists_polytope_steiner_and_curvature_centroids_canon
    {P : Set E} (hP : IsConvexBody P) (hP_poly : IsPolytope P) :
    ∃ (a : Fin (Module.finrank ℝ E + 1) → ℝ) (c : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ a i) ∧ a 0 = (μHE[Module.finrank ℝ E] : Measure E).real P ∧ 0 < a 0 ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ =
        (μHE[Module.finrank ℝ E] : Measure E).real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ P) ∧
      c 0 = ((μHE[Module.finrank ℝ E] : Measure E).real P)⁻¹ •
        ∫ x in P, x ∂μHE[Module.finrank ℝ E] ∧
      (∀ r : ℝ, 0 ≤ r →
        (μHE[Module.finrank ℝ E] : Measure E).real (P + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 ≤ r →
        ∫ x in P + r • Metric.closedBall (0 : E) 1, x ∂μHE[Module.finrank ℝ E] =
          ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  simpa only [centroid_def, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
    exists_polytope_steiner_aux hP hP_poly

end CanonPolytope

/-! ### 3. Arbitrary Haar-measure polytope Steiner theorem -/

section ArbitraryHaarPolytope

/-- **Polytope Steiner polynomial and curvature centroids**: for any polytopal convex body `P` in
a finite-dimensional real inner product space `E` with an additive Haar measure, there exist
nonnegative coefficients `a i ≥ 0` and curvature centroids `c i ∈ P` (`c 0 = centroid P`) expanding
both `volume.real (P + r • Metric.closedBall 0 1)` and `curvaturePath P r` for all `r ≥ 0`. -/
theorem exists_polytope_steiner_and_curvature_centroids
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {P : Set E} (hP : IsConvexBody P) (hP_poly : IsPolytope P) :
    ∃ (a : Fin (Module.finrank ℝ E + 1) → ℝ) (c : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ a i) ∧ a 0 = volume.real P ∧ 0 < a 0 ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = volume.real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ P) ∧ c 0 = centroid P ∧
      (∀ r : ℝ, 0 ≤ r → volume.real (P + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 ≤ r → curvaturePath P r =
          (∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ))⁻¹ •
            ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨ac, c, hac_nn, hac0, hac0_pos, hacd, hacd_pos, hc_mem, hc0, hvol_c, hint_c⟩ :=
    exists_polytope_steiner_and_curvature_centroids_canon hP hP_poly
  let μ₀ : Measure E := (μHE[d] : Measure E)
  let c₀ : NNReal := Measure.addHaarScalarFactor (volume : Measure E) μ₀
  let κ : ℝ := (c₀ : ℝ)
  have hvol_smul : (volume : Measure E) = c₀ • μ₀ :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure E) μ₀
  have hreal_eq (S : Set E) : volume.real S = κ * μ₀.real S := by
    rw [measureReal_def, hvol_smul, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]
  have hκ_pos : 0 < κ := by
    have hB_pos := volumeReal_pos_of_isConvexBody (isConvexBody_closedBall (0 : E) zero_lt_one)
    rw [hreal_eq] at hB_pos; exact pos_of_mul_pos_left hB_pos ENNReal.toReal_nonneg
  have hint_eq (S : Set E) : ∫ x in S, x = κ • ∫ x in S, x ∂μ₀ := by
    rw [hvol_smul, Measure.restrict_smul, integral_smul_nnreal_measure]; rfl
  have hcent_eq (S : Set E) : centroid S = (μ₀.real S)⁻¹ • ∫ x in S, x ∂μ₀ := by
    rw [centroid_def, hreal_eq, hint_eq, mul_inv, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hκ_pos.ne', one_mul]
  refine ⟨fun i ↦ κ * ac i, c, fun i ↦ mul_nonneg hκ_pos.le (hac_nn i),
    by rw [hreal_eq]; exact congrArg (κ * ·) hac0, mul_pos hκ_pos hac0_pos,
    by rw [hreal_eq]; exact congrArg (κ * ·) hacd, mul_pos hκ_pos hacd_pos,
    hc_mem, by rw [hc0, hcent_eq P],
    fun r hr ↦ (hreal_eq _).trans ((congrArg (κ * ·) (hvol_c r hr)).trans
      (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)),
    fun r hr ↦ ?_⟩
  rw [curvaturePath_def, hcent_eq, hvol_c r hr, hint_c r hr]
  have hden : (∑ i : Fin (d + 1), (κ * ac i) * r ^ (i : ℕ)) =
      κ * ∑ i : Fin (d + 1), ac i * r ^ (i : ℕ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnum : (∑ i : Fin (d + 1), ((κ * ac i) * r ^ (i : ℕ)) • c i) =
      κ • ∑ i : Fin (d + 1), (ac i * r ^ (i : ℕ)) • c i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
  rw [hden, hnum, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hκ_pos.ne', one_mul]

end ArbitraryHaarPolytope

end Convex
