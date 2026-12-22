module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.ParallelNormalSteiner
public import PaperLib.Geometry.Convex.Polytope.SteinerPolynomial
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.HausdorffSymmDiff
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.Measure

/-!
# Steiner Polynomial, Curvature Centroids, and Membership of the Curvature Path

This module extends the polytope Steiner polynomial and curvature-centroid expansion from
`PaperLib.Geometry.Convex.Polytope.SteinerPolynomial` to arbitrary full-dimensional convex bodies
and general nonempty compact convex sets in finite-dimensional real inner product spaces equipped
with an additive Haar measure:

- `Convex.exists_steiner_polynomial_and_curvature_centroids`: Steiner polynomial for
  `volume.real (K + r • Metric.closedBall 0 1)` and rational convex-combination expansion of
  `curvaturePath K r` (`r ≥ 0`) with coefficients `a i ≥ 0` (`a 0 = volume.real K > 0`,
  `a d = volume.real (Metric.closedBall 0 1) > 0`) and curvature centroids `c i ∈ K`
  (`c 0 = centroid K`), proved via inscribed polytope approximation and Vandermonde interpolation.
- `Convex.curvaturePath_mem` and `Convex.curvaturePath_mem_interior`:
  `curvaturePath K r ∈ interior K` (and hence `∈ K`) for every convex body `K` and `r ≥ 0`.
- `Convex.exists_steiner_polynomial_and_curvature_centroids_of_pos` and
  `Convex.curvaturePath_mem_of_pos`: extension to arbitrary nonempty compact convex sets `K` at all
  strictly positive radii `r > 0`, via positive-node Vandermonde interpolation on
  `K + (n + 1)⁻¹ • Metric.closedBall 0 1`.

## Main declarations

- `Convex.exists_steiner_polynomial_and_curvature_centroids`
- `Convex.curvaturePath_mem`
- `Convex.curvaturePath_mem_interior`
- `Convex.exists_steiner_polynomial_and_curvature_centroids_of_pos`
- `Convex.curvaturePath_mem_of_pos`

Textbook reference: R. Schneider (2014), *Convex Bodies: The Brunn-Minkowski Theory*, 2nd ed.,
Cambridge University Press, Sections 4.2 and 5.4.

- module overview.
-
  `Convex.exists_steiner_polynomial_and_curvature_centroids`.
- `Convex.curvaturePath_mem`,
  `Convex.curvaturePath_mem_interior`.
-
  `Convex.exists_steiner_polynomial_and_curvature_centroids_of_pos`,
  `Convex.curvaturePath_mem_of_pos`.

## References

* Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, et
  al., *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*, arXiv:2106.04819
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

section CanonSymmDiff

private lemma tendsto_hausdorffMeasure_symmDiff_of_tendsto_hausdorffDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hK : IsConvexBody K) {A : ℕ → Set E}
    (hA_ev : ∀ᶠ n in atTop, Convex ℝ (A n) ∧ IsCompact (A n) ∧ (A n).Nonempty)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (A n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μHE[Module.finrank ℝ E] : Measure E).real (symmDiff (A n) K))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (μHE[Module.finrank ℝ E] : Measure E).real (A n)) atTop
        (𝓝 ((μHE[Module.finrank ℝ E] : Measure E).real K)) := by
  simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
    ⟨(Convex.tendsto_volume_real_symmDiff_of_tendsto_hausdorffDist hK hA_ev htend).2,
     Convex.tendsto_volume_real_of_tendsto_hausdorffDist hK hA_ev htend⟩

end CanonSymmDiff

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isCompact_closedBall_finDim (x : E) (r : ℝ) : IsCompact (Metric.closedBall x r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]; exact isCompact_empty
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [Metric.closedBall_zero]; exact isCompact_singleton
    · exact (isConvexBody_closedBall x hrpos).isCompact

private lemma isConvexBody_parallel_of_body {K : Set E} (hK : IsConvexBody K) (r : ℝ) :
    IsConvexBody (K + r • Metric.closedBall (0 : E) 1) :=
  hK.add_of_convex_isCompact_nonempty ((convex_closedBall (0 : E) 1).smul r)
    ((isCompact_closedBall_finDim (0 : E) 1).smul r)
    ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)

private lemma isConvexBody_parallel_of_pos {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    IsConvexBody (K + r • Metric.closedBall (0 : E) 1) := by
  have h := ((isConvexBody_closedBall (0 : E) one_pos).smul hr.ne').add_of_convex_isCompact_nonempty
    hKc hKcp hKne
  rwa [add_comm] at h

omit [FiniteDimensional ℝ E] in
private lemma volumeReal_pos_of_isConvexBody [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {K : Set E} (hK : IsConvexBody K) :
    0 < volume.real K :=
  ENNReal.toReal_pos (((isOpen_interior.measure_pos volume hK.nonempty_interior).trans_le
    (measure_mono interior_subset)).ne') hK.isCompact.measure_lt_top.ne

private lemma tendsto_inv_nat_add_one : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

omit [FiniteDimensional ℝ E] in
private lemma hausdorffDist_add_smul_closedBall_le {K : Set E} {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist (K + r • Metric.closedBall (0 : E) 1) K ≤ r := by
  refine Metric.hausdorffDist_le_of_mem_dist hr ?_ ?_
  · rintro _ ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩; dsimp only
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
    rw [Metric.mem_closedBall, dist_zero_right] at hu; nlinarith
  · intro x hx
    exact ⟨x, ⟨x, hx, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, by dsimp; exact smul_zero r⟩,
      by dsimp; rw [add_zero]⟩, by rw [dist_self]; exact hr⟩

omit [FiniteDimensional ℝ E] in
private lemma hausdorffDist_inv_smul_zero_le {K : Set E} (hKne : K.Nonempty) {RK : ℝ}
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

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hausdorffDist_add_right_le {K₁ K₂ L : Set E}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty) (hK₂ : IsCompact K₂) (hK₂ne : K₂.Nonempty) :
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

private lemma tendsto_volume_real_of_tendsto_hausdorffDist_haar
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {K : Set E} (hK : IsConvexBody K) {A : ℕ → Set E}
    (hA_ev : ∀ᶠ n in atTop, Convex ℝ (A n) ∧ IsCompact (A n) ∧ (A n).Nonempty)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (A n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (symmDiff (A n) K)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ volume.real (A n)) atTop (𝓝 (volume.real K)) := by
  let μ₀ : Measure E := μHE[Module.finrank ℝ E]
  let c₀ : NNReal := Measure.addHaarScalarFactor (volume : Measure E) μ₀
  let κ : ℝ := (c₀ : ℝ)
  have hvol_smul : (volume : Measure E) = c₀ • μ₀ :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure E) μ₀
  have hreal_eq (S : Set E) : volume.real S = κ * μ₀.real S := by
    rw [measureReal_def, hvol_smul, FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]
  obtain ⟨hsymm, hvol⟩ := tendsto_hausdorffMeasure_symmDiff_of_tendsto_hausdorffDist hK hA_ev htend
  refine ⟨?_, ?_⟩
  · simpa [hreal_eq] using hsymm.const_mul κ
  · simpa [hreal_eq] using hvol.const_mul κ

private lemma tendsto_setIntegral_id_of_tendsto_hausdorffDist_haar
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {K : Set E} (hK : IsConvexBody K) {A : ℕ → Set E}
    (hA_ev : ∀ᶠ n in atTop, Convex ℝ (A n) ∧ IsCompact (A n) ∧ (A n).Nonempty)
    (hA_bdd : ∃ R : ℝ, K ⊆ Metric.closedBall (0 : E) R ∧ ∀ n, A n ⊆ Metric.closedBall (0 : E) R)
    (htend : Tendsto (fun n ↦ Metric.hausdorffDist (A n) K) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in A n, x) atTop (𝓝 (∫ x in K, x)) := by
  obtain ⟨R, hKR, hAR⟩ := hA_bdd
  have hsymm := (tendsto_volume_real_of_tendsto_hausdorffDist_haar hK hA_ev htend).1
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

private lemma exists_inscribed_polytope_seq {K : Set E} (hK : IsConvexBody K) : ∃ P : ℕ → Set E,
      (∀ n, IsConvexBody (P n)) ∧ (∀ n, IsPolytope (P n)) ∧
      (∀ n, P n ⊆ K) ∧ Tendsto (fun n ↦ Metric.hausdorffDist (P n) K) atTop (𝓝 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  obtain ⟨b, hb_int, hb_sub⟩ := exists_mem_interior_convexHull_affineBasis
    (mem_interior_iff_mem_nhds.mp hx₀)
  let V₀ : Finset E := Finset.univ.image b
  have hV₀_sub : (V₀ : Set E) ⊆ K := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact (subset_convexHull ℝ (Set.range b)).trans hb_sub
  have hcov (n : ℕ) : ∃ U : Finset E, (U : Set E) ⊆ K ∧
      K ⊆ ⋃ u ∈ U, Metric.ball u ((n + 1 : ℝ)⁻¹) := by
    obtain ⟨U, hUK, hU_fin, hUcov⟩ := hK.isCompact.elim_finite_subcover_image
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_iUnion₂.mpr
        ⟨x, hx, Metric.mem_ball_self (inv_pos.mpr (by positivity : (0 : ℝ) < n + 1))⟩)
    exact ⟨hU_fin.toFinset, by simpa using hUK, by simpa using hUcov⟩
  let P : ℕ → Set E := fun n ↦ convexHull ℝ ((V₀ ∪ (hcov n).choose : Finset E) : Set E)
  refine ⟨P, fun n ↦ ?_, fun n ↦ ⟨V₀ ∪ (hcov n).choose, rfl⟩, fun n ↦ ?_, ?_⟩
  · have hP_poly : IsPolytope (P n) := ⟨V₀ ∪ (hcov n).choose, rfl⟩
    refine ⟨hP_poly.convex, hP_poly.isCompact, ⟨x₀, interior_mono
      (convexHull_mono (by simp [V₀] : Set.range b ⊆ (V₀ ∪ (hcov n).choose : Finset E))) hb_int⟩⟩
  · refine convexHull_min (fun x hx ↦ ?_) hK.convex
    simp only [Finset.coe_union, Set.mem_union] at hx
    exact hx.elim (fun h ↦ hV₀_sub h) (fun h ↦ (hcov n).choose_spec.1 h)
  · refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_) tendsto_inv_nat_add_one
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      refine ⟨x, convexHull_min (fun y hy ↦ ?_) hK.convex hx, by rw [dist_self]; positivity⟩
      simp only [Finset.coe_union, Set.mem_union] at hy
      exact hy.elim (fun h ↦ hV₀_sub h) (fun h ↦ (hcov n).choose_spec.1 h)
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp ((hcov n).choose_spec.2 hx)
      exact ⟨u, subset_convexHull ℝ _ (by simp [hu]), (Metric.mem_ball.mp hxu).le⟩

omit [FiniteDimensional ℝ E] in
private lemma convex_combo_mem_interior {K : Set E} (hKc : Convex ℝ K) {c y : E}
    (hc : c ∈ interior K) (hy : y ∈ K) {θ φ : ℝ} (hθ : 0 < θ) (hφ : 0 ≤ φ) (hsum : θ + φ = 1) :
    θ • c + φ • y ∈ interior K := by
  obtain ⟨U, hUK, hUopen, hcU⟩ := mem_interior.mp hc
  let f : E → E := fun z ↦ θ⁻¹ • (z - φ • y)
  have hf_cont : Continuous f :=
    continuous_const.smul (continuous_id.sub continuous_const)
  refine mem_interior.mpr ⟨f ⁻¹' U, fun z hz ↦ ?_, hUopen.preimage hf_cont, ?_⟩
  · have hzeq : z = θ • f z + φ • y := by
      dsimp only [f]; rw [smul_smul, mul_inv_cancel₀ hθ.ne', one_smul, sub_add_cancel]
    rw [hzeq]; exact hKc (hUK hz) hy hθ.le hφ hsum
  · change θ⁻¹ • ((θ • c + φ • y) - φ • y) ∈ U
    rwa [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]

end Helpers

/-! ### 1. Steiner polynomial and curvature centroids for full-dimensional convex bodies -/

section GeneralBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Steiner polynomial and curvature centroids** (Schneider 2014, Sections 4.2 & 5.4).
For any convex body `K` in a `d`-dimensional real inner product space `E`, there exist nonnegative
coefficients `a i ≥ 0` (`0 ≤ i ≤ d`, with `a 0 = volume.real K > 0` and
`a d = volume.real (Metric.closedBall 0 1) > 0`) and curvature centroids `c i ∈ K`
(`c 0 = centroid K`) such that for all `r ≥ 0`,
`volume.real (K + r • Metric.closedBall 0 1) = ∑ i, a i * r ^ i` and
`curvaturePath K r` is the corresponding convex combination of `c 0, ..., c d`. -/
theorem exists_steiner_polynomial_and_curvature_centroids {K : Set E} (hK : IsConvexBody K) :
    ∃ (a : Fin (Module.finrank ℝ E + 1) → ℝ) (c : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ a i) ∧ a 0 = volume.real K ∧ 0 < a 0 ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = volume.real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ K) ∧ c 0 = centroid K ∧
      (∀ r : ℝ, 0 ≤ r → volume.real (K + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 ≤ r → curvaturePath K r =
          (∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ))⁻¹ •
            ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨P, hP_body, hP_poly, hP_sub, hP_hd⟩ := exists_inscribed_polytope_seq hK
  choose an cn han_nn han_0 _ han_d _ hcn_mem' hcn_0 han_vol hcurv_n using
    fun n ↦ exists_polytope_steiner_and_curvature_centroids (hP_body n) (hP_poly n)
  have hcn_mem (n : ℕ) (i : Fin (d + 1)) : cn n i ∈ K := hP_sub n (hcn_mem' n i)
  have hcn_int (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : ∫ x in P n + r • Metric.closedBall (0 : E) 1, x =
        ∑ i : Fin (d + 1), (an n i * r ^ (i : ℕ)) • cn n i := by
    have hcurv := hcurv_n n r hr; rw [curvaturePath_def, centroid_def, han_vol n r hr] at hcurv
    exact smul_right_injective E (inv_ne_zero ((han_vol n r hr) ▸
      volumeReal_pos_of_isConvexBody (isConvexBody_parallel_of_body (hP_body n) r)).ne') hcurv
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.vandermonde (fun j : Fin (d + 1) ↦ (j : ℝ))
  have hV_det : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h ↦ Fin.ext (Nat.cast_injective h)
  have hrow (i k : Fin (d + 1)) :
      (∑ j : Fin (d + 1), V⁻¹ i j * V j k) = if i = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.nonsing_inv_mul V hV_det.isUnit) i) k
  have hvand_real (z : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
      ∑ j : Fin (d + 1), V⁻¹ i j * ∑ k : Fin (d + 1), V j k * z k = z i := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hrow i, ite_mul, one_mul, zero_mul]; simp
  have hvand_vec (z : Fin (d + 1) → E) (i : Fin (d + 1)) :
      ∑ j : Fin (d + 1), V⁻¹ i j • ∑ k : Fin (d + 1), V j k • z k = z i := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrow i, ite_smul, one_smul, zero_smul]; simp
  have hpar_tend (r : ℝ) (hr : 0 ≤ r) :
      Tendsto (fun n ↦ volume.real (P n + r • Metric.closedBall (0 : E) 1)) atTop
        (𝓝 (volume.real (K + r • Metric.closedBall (0 : E) 1))) ∧
      Tendsto (fun n ↦ ∫ x in P n + r • Metric.closedBall (0 : E) 1, x) atTop
        (𝓝 (∫ x in K + r • Metric.closedBall (0 : E) 1, x)) := by
    let B : Set E := r • Metric.closedBall (0 : E) 1
    have hKB : IsConvexBody (K + B) := isConvexBody_parallel_of_body hK r
    have hev : ∀ᶠ n : ℕ in atTop, Convex ℝ (P n + B) ∧ IsCompact (P n + B) ∧ (P n + B).Nonempty :=
      Filter.Eventually.of_forall fun n ↦
        ⟨(hP_body n).convex.add ((convex_closedBall (0 : E) 1).smul r),
         (hP_body n).isCompact.add ((isCompact_closedBall_finDim (0 : E) 1).smul r),
         (hP_body n).nonempty.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)⟩
    have hhd : Tendsto (fun n ↦ Metric.hausdorffDist (P n + B) (K + B)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
        (fun n ↦ hausdorffDist_add_right_le (hP_body n).isCompact (hP_body n).nonempty
          hK.isCompact hK.nonempty) hP_hd
    obtain ⟨RKB, hRKB⟩ := hKB.isBounded.subset_closedBall (0 : E)
    exact ⟨(tendsto_volume_real_of_tendsto_hausdorffDist_haar hKB hev hhd).2,
      tendsto_setIntegral_id_of_tendsto_hausdorffDist_haar hKB hev
        ⟨RKB, hRKB, fun n ↦ (Set.add_subset_add_right (hP_sub n)).trans hRKB⟩ hhd⟩
  let a : Fin (d + 1) → ℝ := fun i ↦
    ∑ j : Fin (d + 1), V⁻¹ i j * volume.real (K + (j : ℝ) • Metric.closedBall (0 : E) 1)
  let m : Fin (d + 1) → E := fun i ↦
    ∑ j : Fin (d + 1), V⁻¹ i j • ∫ x in K + (j : ℝ) • Metric.closedBall (0 : E) 1, x
  let c : Fin (d + 1) → E := fun i ↦ if 0 < a i then (a i)⁻¹ • m i else centroid K
  have han_tend (i : Fin (d + 1)) : Tendsto (fun n ↦ an n i) atTop (𝓝 (a i)) := by
    have heq (n : ℕ) : an n i =
        ∑ j : Fin (d + 1), V⁻¹ i j * volume.real (P n + (j : ℝ) • Metric.closedBall (0 : E) 1) := by
      rw [← hvand_real (an n) i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [han_vol n _ (Nat.cast_nonneg _)]; simp only [V, Matrix.vandermonde_apply]
      exact congrArg (V⁻¹ i j * ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    simp_rw [heq]; exact tendsto_finset_sum' Finset.univ fun j _ ↦
      tendsto_const_nhds.mul (hpar_tend (j : ℝ) (Nat.cast_nonneg _)).1
  have hmn_tend (i : Fin (d + 1)) : Tendsto (fun n ↦ an n i • cn n i) atTop (𝓝 (m i)) := by
    have heq (n : ℕ) : an n i • cn n i =
        ∑ j : Fin (d + 1), V⁻¹ i j • ∫ x in P n + (j : ℝ) • Metric.closedBall (0 : E) 1, x := by
      rw [← hvand_vec (fun k ↦ an n k • cn n k) i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcn_int n (Nat.cast_nonneg _)]; simp [V, Matrix.vandermonde_apply, ← mul_smul, mul_comm]
    simp_rw [heq]; exact tendsto_finset_sum' Finset.univ fun j _ ↦
      (hpar_tend (j : ℝ) (Nat.cast_nonneg _)).2.const_smul (V⁻¹ i j)
  have ha_nn (i : Fin (d + 1)) : 0 ≤ a i := ge_of_tendsto' (han_tend i) fun n ↦ han_nn n i
  have hc_mem (i : Fin (d + 1)) : c i ∈ K := by
    dsimp only [c]; split_ifs with hpos
    · have hev : ∀ᶠ n : ℕ in atTop, 0 < an n i := (han_tend i).eventually (lt_mem_nhds hpos)
      exact hK.isCompact.isClosed.mem_of_tendsto
        ((((han_tend i).inv₀ hpos.ne').smul (hmn_tend i)).congr'
          (by filter_upwards [hev] with n hn; rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul]))
        (Filter.Eventually.of_forall fun n ↦ hcn_mem n i)
    · exact interior_subset (centroid_mem_interior hK.convex hK.isCompact hK.nonempty_interior)
  have ham_eq (i : Fin (d + 1)) : a i • c i = m i := by
    dsimp only [c]; split_ifs with hpos
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have ha_eq0 : a i = 0 := le_antisymm (not_lt.mp hpos) (ha_nn i)
      obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : E)
      have hm0 : m i = 0 := tendsto_nhds_unique (hmn_tend i) (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa [ha_eq0] using (han_tend i).mul_const (max RK 0))
        rw [norm_smul, Real.norm_of_nonneg (han_nn n i)]; exact mul_le_mul_of_nonneg_left
          ((by simpa [dist_zero_right] using hRK (hcn_mem n i) : ‖cn n i‖ ≤ RK).trans
            (le_max_left RK 0)) (han_nn n i))
      rw [ha_eq0, zero_smul, hm0]
  have hvol_eq : ∀ r : ℝ, 0 ≤ r →
      volume.real (K + r • Metric.closedBall (0 : E) 1) =
        ∑ i : Fin (d + 1), a i * r ^ (i : ℕ) := fun r hr ↦
    tendsto_nhds_unique (hpar_tend r hr).1
      ((tendsto_finset_sum' Finset.univ fun i _ ↦ (han_tend i).mul_const _).congr fun n ↦
        (han_vol n r hr).symm)
  have hint_eq : ∀ r : ℝ, 0 ≤ r →
      ∫ x in K + r • Metric.closedBall (0 : E) 1, x =
        ∑ i : Fin (d + 1), (a i * r ^ (i : ℕ)) • c i := fun r hr ↦
    tendsto_nhds_unique (hpar_tend r hr).2 ((tendsto_finset_sum' Finset.univ fun i _ ↦ by
        rw [show (fun n ↦ (an n i * r ^ (i : ℕ)) • cn n i) =
          fun n ↦ (r ^ (i : ℕ)) • (an n i • cn n i) from funext fun n ↦ by rw [mul_comm, smul_smul],
          ← show (r ^ (i : ℕ)) • m i = (a i * r ^ (i : ℕ)) • c i by
            rw [← ham_eq i, ← smul_smul, smul_comm]]
        exact (hmn_tend i).const_smul (r ^ (i : ℕ))).congr fun n ↦ (hcn_int n hr).symm)
  have hsum0_d : ∑ i : Fin (d + 1), a i * (0 : ℝ) ^ (i : ℕ) = a 0 :=
    (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [(Fin.pos_of_ne_zero hi).ne'])
      (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
  have hsum0_n : ∑ i : Fin (d + 1), (a i * (0 : ℝ) ^ (i : ℕ)) • c i = a 0 • c 0 :=
    (Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [(Fin.pos_of_ne_zero hi).ne'])
      (fun h ↦ absurd (Finset.mem_univ 0) h)).trans (by simp)
  have ha0 : a 0 = volume.real K := by
    have h0 := hvol_eq 0 le_rfl
    rwa [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one), add_zero, hsum0_d,
      eq_comm] at h0
  have ha0_pos : 0 < a 0 := ha0 ▸ volumeReal_pos_of_isConvexBody hK
  have hc0 : c 0 = centroid K := by
    have hi0 := hint_eq 0 le_rfl
    rw [Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one), add_zero, hsum0_n] at hi0
    rw [centroid_def, ← ha0, hi0, smul_smul, inv_mul_cancel₀ ha0_pos.ne', one_smul]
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
        ← measureReal_def, hvol_eq _ hpos_n.le, Finset.mul_sum]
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
      ((tendsto_volume_real_of_tendsto_hausdorffDist_haar hB_body hS_ev hS_hd).2.congr hS_vol)
  have had_pos : 0 < a idxD :=
    had ▸ volumeReal_pos_of_isConvexBody (isConvexBody_closedBall 0 zero_lt_one)
  refine ⟨a, c, ha_nn, ha0, ha0_pos, had, had_pos, hc_mem, hc0, hvol_eq, fun r hr ↦ ?_⟩
  rw [curvaturePath_def, centroid_def, hvol_eq r hr, hint_eq r hr]

/-- **Interior membership of the curvature path**: for any full-dimensional convex body `K` and
any radius `r ≥ 0`, `curvaturePath K r ∈ interior K`. -/
theorem curvaturePath_mem_interior {K : Set E} (hK : IsConvexBody K) {r : ℝ} (hr : 0 ≤ r) :
    curvaturePath K r ∈ interior K := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨a, c, ha_nn, _, ha0_pos, _, _, hc_mem, hc0, _, hcurv⟩ :=
    exists_steiner_polynomial_and_curvature_centroids hK
  rw [hcurv r hr]
  let S : ℝ := ∑ i : Fin (d + 1), a i * r ^ (i : ℕ)
  have h0_le : a 0 ≤ S := by
    simpa using Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a i * r ^ (i : ℕ))
      (fun i _ ↦ mul_nonneg (ha_nn i) (pow_nonneg hr _)) (Finset.mem_univ (0 : Fin (d + 1)))
  have hS_pos : 0 < S := lt_of_lt_of_le ha0_pos h0_le
  let T_rem : ℝ := ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), a i * r ^ (i : ℕ)
  have hS_split : S = a 0 + T_rem := by
    dsimp only [S, T_rem]
    rw [← Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) ↦ a i * r ^ (i : ℕ))
      (Finset.mem_univ 0)]
    simp
  have hc0_int : c 0 ∈ interior K :=
    hc0 ▸ centroid_mem_interior hK.convex hK.isCompact hK.nonempty_interior
  have hS_eq : (∑ i : Fin (d + 1), a i * r ^ (i : ℕ)) = S := rfl
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (ha_nn i) (pow_nonneg hr _) : 0 ≤ T_rem) with hrem0 | hrem_pos
  · have hsum_rem0 :
        ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (a i * r ^ (i : ℕ)) • c i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hterm0 : a i * r ^ (i : ℕ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (ha_nn j) (pow_nonneg hr _)).mp hrem0.symm i hi
      rw [hterm0, zero_smul]
    rw [hS_eq, ← Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) ↦ (a i * r ^ (i : ℕ)) • c i)
      (Finset.mem_univ 0), hsum_rem0, add_zero, Fin.val_zero, pow_zero, mul_one,
      hS_split, show T_rem = 0 from hrem0.symm, add_zero]
    simpa [smul_smul, inv_mul_cancel₀ ha0_pos.ne'] using hc0_int
  · let y : E := T_rem⁻¹ • ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (a i * r ^ (i : ℕ)) • c i
    have hy_mem : y ∈ K := by
      dsimp only [y]; rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact hK.convex.sum_mem
        (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hrem_pos.le)
          (mul_nonneg (ha_nn i) (pow_nonneg hr _)))
        (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hrem_pos.ne')
        (fun i _ ↦ hc_mem i)
    have hsplit_vec :
        S⁻¹ • ∑ i : Fin (d + 1), (a i * r ^ (i : ℕ)) • c i =
          (a 0 / S) • c 0 + (T_rem / S) • y := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin (d + 1) ↦ (a i * r ^ (i : ℕ)) • c i)
        (Finset.mem_univ 0), Fin.val_zero, pow_zero, mul_one, smul_add, smul_smul]
      have hy_smul : (T_rem / S) • y =
          S⁻¹ • ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (a i * r ^ (i : ℕ)) • c i := by
        dsimp only [y]; rw [smul_smul, div_eq_mul_inv, mul_comm T_rem S⁻¹, mul_assoc,
          mul_inv_cancel₀ hrem_pos.ne', mul_one]
      rw [hy_smul, div_eq_mul_inv, mul_comm (a 0) S⁻¹]
    rw [hS_eq, hsplit_vec]
    exact convex_combo_mem_interior hK.convex hc0_int hy_mem (div_pos ha0_pos hS_pos)
      (div_nonneg hrem_pos.le hS_pos.le)
      (by rw [← add_div, ← hS_split, div_self hS_pos.ne'])

/-- **Convex-body membership of the curvature path** (Schneider 2014, Section 5.4).
For any convex body `K` and any radius `r ≥ 0`, `curvaturePath K r` lies in `K`. -/
theorem curvaturePath_mem {K : Set E} (hK : IsConvexBody K) {r : ℝ} (hr : 0 ≤ r) :
    curvaturePath K r ∈ K :=
  interior_subset (curvaturePath_mem_interior hK hr)

end GeneralBody

/-! ### 2. Strictly positive radius Steiner expansion for compact convex sets -/

section CompactConvexPositiveRadius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- **Steiner polynomial and curvature centroids at positive radii for compact convex sets**:
for any nonempty compact convex set `K ⊆ E` (possibly lower-dimensional), there exist nonnegative
coefficients `a i ≥ 0` (`a d = volume.real (Metric.closedBall 0 1) > 0`) and points `c i ∈ K`
expanding `volume.real (K + r • Metric.closedBall 0 1)` and `curvaturePath K r` for all `r > 0`. -/
theorem exists_steiner_polynomial_and_curvature_centroids_of_pos {K : Set E} (hKc : Convex ℝ K)
    (hKcp : IsCompact K) (hKne : K.Nonempty) :
    ∃ (a : Fin (Module.finrank ℝ E + 1) → ℝ) (c : Fin (Module.finrank ℝ E + 1) → E),
      (∀ i, 0 ≤ a i) ∧
      a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ = volume.real (Metric.closedBall (0 : E) 1) ∧
      0 < a ⟨Module.finrank ℝ E, Nat.lt_succ_self _⟩ ∧ (∀ i, c i ∈ K) ∧
      (∀ r : ℝ, 0 < r → volume.real (K + r • Metric.closedBall (0 : E) 1) =
          ∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ)) ∧
      (∀ r : ℝ, 0 < r → curvaturePath K r =
          (∑ i : Fin (Module.finrank ℝ E + 1), a i * r ^ (i : ℕ))⁻¹ •
            ∑ i : Fin (Module.finrank ℝ E + 1), (a i * r ^ (i : ℕ)) • c i) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let K_n : ℕ → Set E := fun n ↦ K + (n + 1 : ℝ)⁻¹ • Metric.closedBall (0 : E) 1
  have hKn_body : ∀ n : ℕ, IsConvexBody (K_n n) := fun n ↦
    isConvexBody_parallel_of_pos hKc hKcp hKne (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
  choose an cn han_nn _ _ _ _ hcn_mem _ han_vol hcurv_n using
    fun n ↦ exists_steiner_polynomial_and_curvature_centroids (hKn_body n)
  have hcn_int (n : ℕ) {r : ℝ} (hr : 0 < r) :
      ∫ x in K_n n + r • Metric.closedBall (0 : E) 1, x =
        ∑ i : Fin (d + 1), (an n i * r ^ (i : ℕ)) • cn n i := by
    have hcurv := hcurv_n n r hr.le
    rw [curvaturePath_def, centroid_def, han_vol n r hr.le] at hcurv
    exact smul_right_injective E (inv_ne_zero ((han_vol n r hr.le) ▸
      volumeReal_pos_of_isConvexBody (isConvexBody_parallel_of_body (hKn_body n) r)).ne') hcurv
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.vandermonde (fun j : Fin (d + 1) ↦ (j : ℝ) + 1)
  have hV_det : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun i j h ↦
      Fin.ext (Nat.cast_injective (add_right_cancel h))
  have hrow (i k : Fin (d + 1)) :
      (∑ j : Fin (d + 1), V⁻¹ i j * V j k) = if i = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.nonsing_inv_mul V hV_det.isUnit) i) k
  have hvand_real (z : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
      ∑ j : Fin (d + 1), V⁻¹ i j * ∑ k : Fin (d + 1), V j k * z k = z i := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hrow i, ite_mul, one_mul, zero_mul]; simp
  have hvand_vec (z : Fin (d + 1) → E) (i : Fin (d + 1)) :
      ∑ j : Fin (d + 1), V⁻¹ i j • ∑ k : Fin (d + 1), V j k • z k = z i := by
    simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hrow i, ite_smul, one_smul, zero_smul]; simp
  have hpar_tend (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n ↦ volume.real (K_n n + r • Metric.closedBall (0 : E) 1)) atTop
        (𝓝 (volume.real (K + r • Metric.closedBall (0 : E) 1))) ∧
      Tendsto (fun n ↦ ∫ x in K_n n + r • Metric.closedBall (0 : E) 1, x) atTop
        (𝓝 (∫ x in K + r • Metric.closedBall (0 : E) 1, x)) := by
    let B : Set E := Metric.closedBall (0 : E) 1
    let KB : Set E := K + r • B
    have hKB : IsConvexBody KB := isConvexBody_parallel_of_pos hKc hKcp hKne hr
    have heq_set (n : ℕ) : K_n n + r • B = KB + (n + 1 : ℝ)⁻¹ • B := by
      dsimp only [K_n, KB]; rw [add_right_comm]
    have hev : ∀ᶠ n : ℕ in atTop,
        Convex ℝ (K_n n + r • B) ∧ IsCompact (K_n n + r • B) ∧ (K_n n + r • B).Nonempty :=
      Filter.Eventually.of_forall fun n ↦
        ⟨(hKn_body n).convex.add ((convex_closedBall (0 : E) 1).smul r),
         (hKn_body n).isCompact.add ((isCompact_closedBall_finDim (0 : E) 1).smul r),
         (hKn_body n).nonempty.add ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)⟩
    have hhd : Tendsto (fun n ↦ Metric.hausdorffDist (K_n n + r • B) KB) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
        (fun n ↦ (heq_set n).symm ▸ hausdorffDist_add_smul_closedBall_le (by positivity))
        tendsto_inv_nat_add_one
    obtain ⟨RKB, hRKB⟩ := hKB.isBounded.subset_closedBall (0 : E)
    have hbdd_seq : ∃ R : ℝ, KB ⊆ Metric.closedBall (0 : E) R ∧
        ∀ n : ℕ, K_n n + r • B ⊆ Metric.closedBall (0 : E) R := by
      refine ⟨max RKB 0 + 1, fun x hx ↦ ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (by simpa [dist_zero_right] using hRKB hx : ‖x‖ ≤ RKB).trans
          (by linarith [le_max_left RKB 0])
      · intro n y hy; rw [heq_set n] at hy
        obtain ⟨x, hx, _, ⟨u, hu, rfl⟩, rfl⟩ := hy; dsimp only
        have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hns : ‖(n + 1 : ℝ)⁻¹ • u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          nlinarith [(by simpa [B, Metric.mem_closedBall, dist_zero_right] using hu : ‖u‖ ≤ 1),
            norm_nonneg u]
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_add_le _ _).trans (by
          linarith [(by simpa [dist_zero_right] using hRKB hx : ‖x‖ ≤ RKB), le_max_left RKB 0])
    exact ⟨(tendsto_volume_real_of_tendsto_hausdorffDist_haar hKB hev hhd).2,
      tendsto_setIntegral_id_of_tendsto_hausdorffDist_haar hKB hev hbdd_seq hhd⟩
  let a : Fin (d + 1) → ℝ := fun i ↦
    ∑ j : Fin (d + 1), V⁻¹ i j * volume.real (K + ((j : ℝ) + 1) • Metric.closedBall (0 : E) 1)
  let m : Fin (d + 1) → E := fun i ↦
    ∑ j : Fin (d + 1), V⁻¹ i j • ∫ x in K + ((j : ℝ) + 1) • Metric.closedBall (0 : E) 1, x
  let c : Fin (d + 1) → E := fun i ↦ if 0 < a i then (a i)⁻¹ • m i else hKne.some
  have han_tend (i : Fin (d + 1)) : Tendsto (fun n ↦ an n i) atTop (𝓝 (a i)) := by
    have heq (n : ℕ) : an n i =
        ∑ j : Fin (d + 1),
          V⁻¹ i j * volume.real (K_n n + ((j : ℝ) + 1) • Metric.closedBall (0 : E) 1) := by
      rw [← hvand_real (an n) i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [han_vol n _ (by positivity)]; simp only [V, Matrix.vandermonde_apply]
      exact congrArg (V⁻¹ i j * ·) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)
    simp_rw [heq]; exact tendsto_finset_sum' Finset.univ fun j _ ↦
      tendsto_const_nhds.mul (hpar_tend ((j : ℝ) + 1) (by positivity)).1
  have hmn_tend (i : Fin (d + 1)) : Tendsto (fun n ↦ an n i • cn n i) atTop (𝓝 (m i)) := by
    have heq (n : ℕ) : an n i • cn n i =
        ∑ j : Fin (d + 1),
          V⁻¹ i j • ∫ x in K_n n + ((j : ℝ) + 1) • Metric.closedBall (0 : E) 1, x := by
      rw [← hvand_vec (fun k ↦ an n k • cn n k) i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcn_int n (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
      simp [V, Matrix.vandermonde_apply, ← mul_smul, mul_comm]
    simp_rw [heq]; exact tendsto_finset_sum' Finset.univ fun j _ ↦
      (hpar_tend ((j : ℝ) + 1) (by positivity)).2.const_smul (V⁻¹ i j)
  have ha_nn (i : Fin (d + 1)) : 0 ≤ a i := ge_of_tendsto' (han_tend i) fun n ↦ han_nn n i
  have hc_mem (i : Fin (d + 1)) : c i ∈ K := by
    dsimp only [c]; split_ifs with hpos
    · have hev : ∀ᶠ n : ℕ in atTop, 0 < an n i := (han_tend i).eventually (lt_mem_nhds hpos)
      have hcn_tend : Tendsto (fun n ↦ cn n i) atTop (𝓝 ((a i)⁻¹ • m i)) :=
        (((han_tend i).inv₀ hpos.ne').smul (hmn_tend i)).congr'
          (by filter_upwards [hev] with n hn; rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul])
      choose kn hkn_mem _ hball hkn_eq using fun n ↦ hcn_mem n i
      have hkn_tend : Tendsto kn atTop (𝓝 ((a i)⁻¹ • m i)) := by
        have hdiff : Tendsto (fun n ↦ kn n - cn n i) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) tendsto_inv_nat_add_one
          obtain ⟨u, hu, hu_eq⟩ := hball n; dsimp only at hu_eq
          have hsub : kn n - cn n i = -((n + 1 : ℝ)⁻¹ • u) := by
            dsimp only at hkn_eq hu_eq
            rw [← hkn_eq n, ← hu_eq, sub_add_eq_sub_sub, sub_self, zero_sub]
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)
        simpa using hcn_tend.add hdiff
      exact hKcp.isClosed.mem_of_tendsto hkn_tend (Filter.Eventually.of_forall hkn_mem)
    · exact hKne.some_mem
  have ham_eq (i : Fin (d + 1)) : a i • c i = m i := by
    dsimp only [c]; split_ifs with hpos
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have ha_eq0 : a i = 0 := le_antisymm (not_lt.mp hpos) (ha_nn i)
      obtain ⟨RK, hRK⟩ := hKcp.isBounded.subset_closedBall (0 : E)
      have hm0 : m i = 0 := tendsto_nhds_unique (hmn_tend i) (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (by simpa [ha_eq0] using (han_tend i).mul_const (max RK 0 + 1))
        obtain ⟨k, hk, _, ⟨u, hu, rfl⟩, hck⟩ := hcn_mem n i; dsimp only at hck
        have hck_norm : ‖cn n i‖ ≤ max RK 0 + 1 := by
          have hinv : (n + 1 : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          have hns : ‖(n + 1 : ℝ)⁻¹ • u‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            nlinarith [(by simpa [dist_zero_right] using hu : ‖u‖ ≤ 1), norm_nonneg u]
          rw [← hck]
          exact (norm_add_le _ _).trans (by
            linarith [(by simpa [dist_zero_right] using hRK hk : ‖k‖ ≤ RK), le_max_left RK 0])
        rw [norm_smul, Real.norm_of_nonneg (han_nn n i)]
        exact mul_le_mul_of_nonneg_left hck_norm (han_nn n i))
      rw [ha_eq0, zero_smul, hm0]
  have hvol_eq : ∀ r : ℝ, 0 < r →
      volume.real (K + r • Metric.closedBall (0 : E) 1) =
        ∑ i : Fin (d + 1), a i * r ^ (i : ℕ) := fun r hr ↦
    tendsto_nhds_unique (hpar_tend r hr).1
      ((tendsto_finset_sum' Finset.univ fun i _ ↦ (han_tend i).mul_const _).congr fun n ↦
        (han_vol n r hr.le).symm)
  have hint_eq : ∀ r : ℝ, 0 < r →
      ∫ x in K + r • Metric.closedBall (0 : E) 1, x =
        ∑ i : Fin (d + 1), (a i * r ^ (i : ℕ)) • c i := fun r hr ↦
    tendsto_nhds_unique (hpar_tend r hr).2 ((tendsto_finset_sum' Finset.univ fun i _ ↦ by
        rw [show (fun n ↦ (an n i * r ^ (i : ℕ)) • cn n i) =
          fun n ↦ (r ^ (i : ℕ)) • (an n i • cn n i) from funext fun n ↦ by rw [mul_comm, smul_smul],
          ← show (r ^ (i : ℕ)) • m i = (a i * r ^ (i : ℕ)) • c i by
            rw [← ham_eq i, ← smul_smul, smul_comm]]
        exact (hmn_tend i).const_smul (r ^ (i : ℕ))).congr fun n ↦ (hcn_int n hr).symm)
  let idxD : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have had : a idxD = volume.real (Metric.closedBall (0 : E) 1) := by
    let B : Set E := Metric.closedBall (0 : E) 1
    let S : ℕ → Set E := fun n ↦ (n + 1 : ℝ)⁻¹ • K + B
    have hB_body : IsConvexBody B := isConvexBody_closedBall (0 : E) zero_lt_one
    have hS_ev : ∀ᶠ n : ℕ in atTop, Convex ℝ (S n) ∧ IsCompact (S n) ∧ (S n).Nonempty :=
      Filter.Eventually.of_forall fun n ↦ ⟨(hKc.smul _).add hB_body.convex,
        (hKcp.smul _).add hB_body.isCompact, (hKne.smul_set).add hB_body.nonempty⟩
    have hS_hd : Tendsto (fun n ↦ Metric.hausdorffDist (S n) B) atTop (𝓝 0) := by
      obtain ⟨RK, hRK⟩ := hKcp.isBounded.subset_closedBall (0 : E)
      refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_)
        (by simpa using tendsto_inv_nat_add_one.mul_const (max RK 0))
      calc Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K + B) B
          = Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K + B) ({(0 : E)} + B) := by
            rw [show ({(0 : E)} + B : Set E) = B by ext; simp]
        _ ≤ Metric.hausdorffDist ((n + 1 : ℝ)⁻¹ • K) {(0 : E)} := hausdorffDist_add_right_le
              (hKcp.smul _) (hKne.smul_set) isCompact_singleton ⟨0, rfl⟩
        _ ≤ (n + 1 : ℝ)⁻¹ * max RK 0 := hausdorffDist_inv_smul_zero_le hKne hRK n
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
        ← measureReal_def, hvol_eq _ hpos_n, Finset.mul_sum]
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
      ((tendsto_volume_real_of_tendsto_hausdorffDist_haar hB_body hS_ev hS_hd).2.congr hS_vol)
  have had_pos : 0 < a idxD :=
    had ▸ volumeReal_pos_of_isConvexBody (isConvexBody_closedBall 0 zero_lt_one)
  refine ⟨a, c, ha_nn, had, had_pos, hc_mem, hvol_eq, fun r hr ↦ ?_⟩
  rw [curvaturePath_def, centroid_def, hvol_eq r hr, hint_eq r hr]

/-- **Compact-convex membership of the curvature path at positive radii**: for any nonempty
compact convex set `K` (possibly lower-dimensional) and any `r > 0`, `curvaturePath K r ∈ K`. -/
theorem curvaturePath_mem_of_pos {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    curvaturePath K r ∈ K := by
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨a, c, ha_nn, _, had_pos, hc_mem, _, hcurv⟩ :=
    exists_steiner_polynomial_and_curvature_centroids_of_pos hKc hKcp hKne
  rw [hcurv r hr, Finset.smul_sum]
  let S : ℝ := ∑ i : Fin (d + 1), a i * r ^ (i : ℕ)
  have hd_le : a ⟨d, Nat.lt_succ_self d⟩ * r ^ d ≤ S := by
    simpa using Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ a i * r ^ (i : ℕ))
      (fun i _ ↦ mul_nonneg (ha_nn i) (pow_nonneg hr.le _))
      (Finset.mem_univ ⟨d, Nat.lt_succ_self d⟩)
  have hS_pos : 0 < S := lt_of_lt_of_le (mul_pos had_pos (pow_pos hr d)) hd_le
  simp_rw [smul_smul]
  exact hKc.sum_mem
    (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (mul_nonneg (ha_nn i) (pow_nonneg hr.le _)))
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS_pos.ne') (fun i _ ↦ hc_mem i)

end CompactConvexPositiveRadius

end Convex

