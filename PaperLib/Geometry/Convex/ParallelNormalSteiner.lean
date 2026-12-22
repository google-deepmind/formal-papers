module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Parallel Body Curvature Path and Boundary Normal Cancellation

This module introduces the curvature path `Convex.curvaturePath K r = centroid (K + r • ball)` of
a convex set and proves the Fubini/FTC boundary normal cancellation identity for nearest-point
projections onto nonempty compact convex sets:

- `Convex.curvaturePath`, `Convex.curvaturePath_def`, `Convex.curvaturePath_zero`,
  `Convex.curvaturePath_translate`, `Convex.curvaturePath_translate_of_pos`, and
  `Convex.curvaturePath_singleton`: definition, translation equivariance, and singleton evaluation.
- `Convex.norm_sub_nearestPointProj_le`,
  `Convex.mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le`,
  `Convex.norm_nearestPointProj_sub_le`, and `Convex.continuous_nearestPointProj`: metric
  characterization of parallel bodies via the Hilbert nearest-point projection.
- `Convex.integral_sub_nearestPointProj_eq_zero` and
  `Convex.setIntegral_eq_setIntegral_nearestPointProj`: vanishing of the integral of outward
  normal vectors `x - Metric.nearestPointProj K x` over the parallel body
  `K + r • Metric.closedBall 0 1` (`r ≥ 0`).

## Main declarations

- `Convex.curvaturePath`, `Convex.curvaturePath_def`, `Convex.curvaturePath_zero`,
  `Convex.curvaturePath_translate`, `Convex.curvaturePath_translate_of_pos`,
  `Convex.curvaturePath_singleton`
- `Convex.nearestPointProj_mem_and_inner_le_zero`, `Convex.norm_sub_nearestPointProj_le`,
  `Convex.mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le`,
  `Convex.norm_nearestPointProj_sub_le`, `Convex.continuous_nearestPointProj`
- `Convex.integral_sub_nearestPointProj_eq_zero`,
  `Convex.setIntegral_eq_setIntegral_nearestPointProj`

Textbook reference: R. Schneider (2014), *Convex Bodies: The Brunn-Minkowski Theory*, 2nd ed.,
Cambridge University Press, Sections 1.2, 4.2, and 5.4.

- module overview.
- `Convex.curvaturePath`,
  `Convex.curvaturePath_def`, `Convex.curvaturePath_zero`, `Convex.curvaturePath_translate`,
  `Convex.curvaturePath_translate_of_pos`, `Convex.curvaturePath_singleton`.
-
  `Convex.nearestPointProj_mem_and_inner_le_zero`, `Convex.norm_sub_nearestPointProj_le`,
  `Convex.mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le`,
  `Convex.norm_nearestPointProj_sub_le`, `Convex.continuous_nearestPointProj`.
-
  `Convex.integral_sub_nearestPointProj_eq_zero`,
  `Convex.setIntegral_eq_setIntegral_nearestPointProj`.

## References

* Sreenivas Gollapudi, Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, et
  al., *Contextual Recommendations and Low-Regret Cutting-Plane Algorithms*, arXiv:2106.04819
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Curvature path and basic equivariance -/

section CurvaturePathBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- The **curvature path** of a set `K ⊆ E` at parallel radius `r : ℝ`, defined as the centroid of
the Minkowski parallel set `K + r • Metric.closedBall 0 1`. -/
@[expose] noncomputable def curvaturePath (K : Set E) (r : ℝ) : E :=
  centroid (K + r • Metric.closedBall (0 : E) 1)

/-- Definitional unfolding of `Convex.curvaturePath`. -/
theorem curvaturePath_def (K : Set E) (r : ℝ) :
    curvaturePath K r = centroid (K + r • Metric.closedBall (0 : E) 1) := rfl

/-- At radius `r = 0`, `curvaturePath K 0` coincides with `centroid K`. -/
@[simp, grind =]
theorem curvaturePath_zero (K : Set E) : curvaturePath K 0 = centroid K := by
  have h0 : (0 : ℝ) • Metric.closedBall (0 : E) 1 = {(0 : E)} :=
    Set.zero_smul_set (Metric.nonempty_closedBall.mpr zero_le_one)
  rw [curvaturePath_def, h0, show K + {(0 : E)} = K by ext; simp]

end CurvaturePathBasic

section MeasureHelpers

private lemma map_restrict_image {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (K : Set α) :
    Measure.map e (μ.restrict K) = (Measure.map e μ).restrict (e '' K) := by
  ext s hs
  rw [e.map_apply, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs,
    show e ⁻¹' s ∩ K = e ⁻¹' (s ∩ e '' K) by ext; simp, ← e.map_apply]

private lemma isCompact_closedBall_finDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) (r : ℝ) : IsCompact (Metric.closedBall x r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]; exact isCompact_empty
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [Metric.closedBall_zero]; exact isCompact_singleton
    · exact (isConvexBody_closedBall x hrpos).isCompact

private lemma isConvexBody_parallel_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) {r : ℝ} (hr : 0 < r) :
    IsConvexBody (K + r • Metric.closedBall (0 : E) 1) := by
  have h := ((isConvexBody_closedBall (0 : E) one_pos).smul hr.ne').add_of_convex_isCompact_nonempty
    hKc hKcp hKne
  rwa [add_comm] at h

private lemma volumeReal_pos_of_isConvexBody {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {K : Set E} (hK : IsConvexBody K) :
    0 < volume.real K :=
  ENNReal.toReal_pos (((isOpen_interior.measure_pos volume hK.nonempty_interior).trans_le
    (measure_mono interior_subset)).ne') hK.isCompact.measure_lt_top.ne

end MeasureHelpers

section CurvaturePathTranslate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem curvaturePath_translate_of_body {K : Set E}
    (hKr : ∀ r : ℝ, IsConvexBody (K + r • Metric.closedBall (0 : E) 1)) (a : E) (r : ℝ) :
    curvaturePath (a +ᵥ K) r = a + curvaturePath K r := by
  let Kr : Set E := K + r • Metric.closedBall (0 : E) 1
  have hKr' : IsConvexBody Kr := hKr r
  have hset : (a +ᵥ K) + r • Metric.closedBall (0 : E) 1 = a +ᵥ Kr := by
    ext x; simp only [Kr, Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, z, hz, hx⟩ ↦ ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by rw [← hx]; abel⟩,
      fun ⟨_, ⟨y, hy, z, hz, rfl⟩, hx⟩ ↦ ⟨a + y, ⟨y, hy, rfl⟩, z, hz, by rw [← hx]; abel⟩⟩
  let e := (Homeomorph.addLeft a).toMeasurableEquiv
  have hmap : Measure.map e (volume.restrict Kr) = volume.restrict (a +ᵥ Kr) := by
    rw [map_restrict_image]
    exact congrArg (·.restrict (a +ᵥ Kr)) (measurePreserving_add_left volume a).map_eq
  have hint_vadd : ∫ x in a +ᵥ Kr, x = ∫ x in Kr, (a + x) := by
    rw [← hmap]; exact e.measurableEmbedding.integral_map _
  rw [curvaturePath_def, curvaturePath_def, hset, centroid_def, centroid_def,
    show volume.real (a +ᵥ Kr) = volume.real Kr by simp only [Measure.real, measure_vadd],
    hint_vadd, integral_add (f := fun _ : E ↦ a) (g := fun x : E ↦ x)
      (integrableOn_const hKr'.isCompact.measure_lt_top.ne)
      (continuous_id.continuousOn.integrableOn_compact hKr'.isCompact),
    setIntegral_const, smul_add, smul_smul,
    inv_mul_cancel₀ (volumeReal_pos_of_isConvexBody hKr').ne', one_smul]

/-- Translation equivariance of `Convex.curvaturePath`: for a full-dimensional convex body `K` and
any radius `r : ℝ`, `curvaturePath (a +ᵥ K) r = a + curvaturePath K r`. -/
theorem curvaturePath_translate {K : Set E} (hK : IsConvexBody K) (a : E) (r : ℝ) :
    curvaturePath (a +ᵥ K) r = a + curvaturePath K r :=
  curvaturePath_translate_of_body (fun s ↦
    hK.add_of_convex_isCompact_nonempty ((convex_closedBall (0 : E) 1).smul s)
      ((isCompact_closedBall_finDim (0 : E) 1).smul s)
      ((Metric.nonempty_closedBall.mpr zero_le_one).smul_set)) a r

/-- Translation equivariance of `Convex.curvaturePath` at strictly positive radii `r > 0` for any
nonempty compact convex set `K`. -/
theorem curvaturePath_translate_of_pos {K : Set E} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) (a : E) {r : ℝ} (hr : 0 < r) :
    curvaturePath (a +ᵥ K) r = a + curvaturePath K r := by
  let Kr : Set E := K + r • Metric.closedBall (0 : E) 1
  have hKr : IsConvexBody Kr := isConvexBody_parallel_of_pos hKc hKcp hKne hr
  have hset : (a +ᵥ K) + r • Metric.closedBall (0 : E) 1 = a +ᵥ Kr := by
    ext x; simp only [Kr, Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, z, hz, hx⟩ ↦ ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by rw [← hx]; abel⟩,
      fun ⟨_, ⟨y, hy, z, hz, rfl⟩, hx⟩ ↦ ⟨a + y, ⟨y, hy, rfl⟩, z, hz, by rw [← hx]; abel⟩⟩
  let e := (Homeomorph.addLeft a).toMeasurableEquiv
  have hmap : Measure.map e (volume.restrict Kr) = volume.restrict (a +ᵥ Kr) := by
    rw [map_restrict_image]
    exact congrArg (·.restrict (a +ᵥ Kr)) (measurePreserving_add_left volume a).map_eq
  have hint_vadd : ∫ x in a +ᵥ Kr, x = ∫ x in Kr, (a + x) := by
    rw [← hmap]; exact e.measurableEmbedding.integral_map _
  rw [curvaturePath_def, curvaturePath_def, hset, centroid_def, centroid_def,
    show volume.real (a +ᵥ Kr) = volume.real Kr by simp only [Measure.real, measure_vadd],
    hint_vadd, integral_add (f := fun _ : E ↦ a) (g := fun x : E ↦ x)
      (integrableOn_const hKr.isCompact.measure_lt_top.ne)
      (continuous_id.continuousOn.integrableOn_compact hKr.isCompact),
    setIntegral_const, smul_add, smul_smul,
    inv_mul_cancel₀ (volumeReal_pos_of_isConvexBody hKr).ne', one_smul]

/-- For any singleton `{x₀}` and strictly positive radius `r > 0`, `curvaturePath {x₀} r = x₀`. -/
theorem curvaturePath_singleton (x₀ : E) {r : ℝ} (hr : 0 < r) :
    curvaturePath ({x₀} : Set E) r = x₀ := by
  let B : Set E := Metric.closedBall (0 : E) r
  have hball0 : ({(0 : E)} : Set E) + r • Metric.closedBall (0 : E) 1 = B := by
    ext z
    simp only [B, Set.mem_add, Set.mem_singleton_iff, Set.mem_smul_set, Metric.mem_closedBall,
      dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl, _, ⟨u, hu, rfl⟩, rfl⟩
      rw [zero_add, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hu
    · intro hz
      refine ⟨0, rfl, z, ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr.ne' z⟩, zero_add z⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).mpr hz
  have hint_zero : ∫ x in B, x = 0 := by
    let e := (Homeomorph.neg E).toMeasurableEquiv
    have hmap : Measure.map e (volume.restrict B) = volume.restrict B := by
      rw [map_restrict_image]
      have hneg_set : e '' B = B := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simpa [B, e, Metric.mem_closedBall, dist_zero_right] using hy
        · intro hz; refine ⟨-z, ?_, by simp [e]⟩
          simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
      rw [hneg_set]
      exact congrArg (·.restrict B) (Measure.measurePreserving_neg volume).map_eq
    have heq : ∫ x in B, x = ∫ x in B, -x := by
      conv_lhs => rw [← hmap, e.measurableEmbedding.integral_map _]
      rfl
    have heq' : ∫ x in B, x = -(∫ x in B, x) := heq.trans (integral_neg (fun x : E ↦ x))
    have h2 : (2 : ℝ) • ∫ x in B, x = 0 := by
      rw [two_smul]; nth_rw 2 [heq']; exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcent0 : centroid B = 0 := by rw [centroid_def, hint_zero, smul_zero]
  have htrans : x₀ +ᵥ {(0 : E)} = ({x₀} : Set E) := by ext; simp [vadd_eq_add]
  have h0_eq := curvaturePath_translate_of_pos (convex_singleton (0 : E)) isCompact_singleton
    ⟨0, rfl⟩ x₀ hr
  rw [htrans] at h0_eq
  rw [h0_eq, curvaturePath_def, hball0, hcent0, add_zero]

end CurvaturePathTranslate

/-! ### 2. Boundary normal cancellation via nearest-point projection -/

section BoundaryNormalCancellation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma mem_unpSet_of_compact_convex {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) (x : E) : x ∈ Metric.unpSet K :=
  (Metric.unpSet_eq_univ_of_isClosed_convex hKne hKcp.isClosed hKcv).symm ▸ Set.mem_univ x

/-- Variational characterization of the nearest-point projection onto a nonempty compact convex
set `K`: `Metric.nearestPointProj K x ∈ K` and `⟪x - π x, q - π x⟫ ≤ 0` for all `q ∈ K`. -/
theorem nearestPointProj_mem_and_inner_le_zero {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) (x : E) :
    Metric.nearestPointProj K x ∈ K ∧
      ∀ q ∈ K, ⟪x - Metric.nearestPointProj K x, q - Metric.nearestPointProj K x⟫ ≤ 0 :=
  (Metric.mem_metricProjSet_iff_inner_le_zero hKcv).mp
    (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
      (mem_unpSet_of_compact_convex hKne hKcp hKcv x))

/-- Distance minimality of `Metric.nearestPointProj K x` relative to any point `q ∈ K`. -/
theorem norm_sub_nearestPointProj_le {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) (x : E) {q : E} (hq : q ∈ K) :
    ‖x - Metric.nearestPointProj K x‖ ≤ ‖x - q‖ := by
  rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet
    (mem_unpSet_of_compact_convex hKne hKcp hKcv x), ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hq

/-- Parallel-body membership equivalence: for a nonempty compact convex set `K` and `r ≥ 0`,
`x ∈ K + r • Metric.closedBall 0 1` iff `‖x - Metric.nearestPointProj K x‖ ≤ r`. -/
theorem mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le {K : Set E}
    (hKne : K.Nonempty) (hKcp : IsCompact K) (hKcv : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    x ∈ K + r • Metric.closedBall (0 : E) 1 ↔ ‖x - Metric.nearestPointProj K x‖ ≤ r := by
  obtain ⟨hpK, _⟩ := nearestPointProj_mem_and_inner_le_zero hKne hKcp hKcv x
  constructor
  · rintro ⟨p, hp, _, ⟨u, hu, rfl⟩, rfl⟩
    refine (norm_sub_nearestPointProj_le hKne hKcp hKcv _ hp).trans ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]
    rw [Metric.mem_closedBall, dist_zero_right] at hu; nlinarith
  · intro hle; rcases eq_or_lt_of_le hr with rfl | hrpos
    · rw [sub_eq_zero.mp (norm_le_zero_iff.mp hle)]
      exact ⟨Metric.nearestPointProj K x, hpK, 0,
        ⟨0, Metric.mem_closedBall_self zero_le_one, zero_smul ℝ _⟩, by dsimp only; rw [add_zero]⟩
    · refine ⟨Metric.nearestPointProj K x, hpK, r • (r⁻¹ • (x - Metric.nearestPointProj K x)),
        ⟨r⁻¹ • (x - Metric.nearestPointProj K x), ?_, rfl⟩,
        by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, add_sub_cancel]⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr)]
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hr)).trans_eq (inv_mul_cancel₀ hrpos.ne')

/-- Non-expansiveness (`1`-Lipschitz property) of `Metric.nearestPointProj K` on a nonempty compact
convex set `K`. -/
theorem norm_nearestPointProj_sub_le {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) (x y : E) :
    ‖Metric.nearestPointProj K y - Metric.nearestPointProj K x‖ ≤ ‖y - x‖ := by
  let px := Metric.nearestPointProj K x; let py := Metric.nearestPointProj K y
  obtain ⟨hpxK, hpx_in⟩ := nearestPointProj_mem_and_inner_le_zero hKne hKcp hKcv x
  obtain ⟨hpyK, hpy_in⟩ := nearestPointProj_mem_and_inner_le_zero hKne hKcp hKcv y
  have h1 := hpx_in py hpyK; have h2 := hpy_in px hpxK
  have hinner_eq : ⟪py - px, py - px⟫ =
      ⟪y - x, py - px⟫ + ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ := by
    rw [show px - py = -(py - px) by abel, inner_neg_right]
    nth_rw 1 [show py - px = (y - x) + (x - px) + -(y - py) by abel]
    rw [inner_add_left, inner_add_left, inner_neg_left]
  have hsq : ‖py - px‖ ^ 2 ≤ ‖y - x‖ * ‖py - px‖ := by
    rw [← real_inner_self_eq_norm_sq]; linarith [real_inner_le_norm (y - x) (py - px)]
  rcases eq_or_ne ‖py - px‖ 0 with h0 | hne
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) hne.symm)

/-- Continuity of `Metric.nearestPointProj K` for a nonempty compact convex set `K`. -/
theorem continuous_nearestPointProj {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) : Continuous (Metric.nearestPointProj K) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm] at hy ⊢; exact (norm_nearestPointProj_sub_le hKne hKcp hKcv x y).trans_lt hy⟩

private lemma hasFDerivAt_half_norm_sq_sub_nearestPointProj {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) (x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - Metric.nearestPointProj K z‖ ^ 2)
      (innerSL ℝ (x - Metric.nearestPointProj K x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos zero_lt_two hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; let π := Metric.nearestPointProj K
  obtain ⟨hpxK, _⟩ := nearestPointProj_mem_and_inner_le_zero hKne hKcp hKcv x
  obtain ⟨hpxhK, _⟩ := nearestPointProj_mem_and_inner_le_zero hKne hKcp hKcv (x + h)
  have hsq1 : ‖(x + h) - π (x + h)‖ ^ 2 ≤ ‖x - π x‖ ^ 2 + 2 * ⟪x - π x, h⟫ + ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [show (x - π x) + h = (x + h) - π x by abel]
      exact norm_sub_nearestPointProj_le hKne hKcp hKcv (x + h) hpxK) 2).trans_eq
      (norm_add_sq_real _ _)
  have hsq2 : ‖x - π x‖ ^ 2 ≤
      ‖(x + h) - π (x + h)‖ ^ 2 - 2 * ⟪(x + h) - π (x + h), h⟫ + ‖h‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [show ((x + h) - π (x + h)) - h = x - π (x + h) by abel]
      exact norm_sub_nearestPointProj_le hKne hKcp hKcv x hpxhK) 2).trans_eq (norm_sub_sq_real _ _)
  have hdiff_inner : ⟪(x + h) - π (x + h), h⟫ - ⟪x - π x, h⟫ = ‖h‖ ^ 2 - ⟪π (x + h) - π x, h⟫ := by
    rw [← inner_sub_left, show ((x + h) - π (x + h)) - (x - π x) = h - (π (x + h) - π x) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq]
  have hlip : ⟪π (x + h) - π x, h⟫ ≤ ‖h‖ ^ 2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_nearestPointProj_sub_le hKne hKcp hKcv x (x + h)) (norm_nonneg h)).trans_eq
      (by rw [add_sub_cancel_left, sq]))
  rw [Real.norm_eq_abs, innerSL_apply_apply]
  calc |(1 / 2 : ℝ) * ‖(x + h) - π (x + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖x - π x‖ ^ 2 - ⟪x - π x, h⟫|
      ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := abs_le.mpr ⟨by linarith [sq_nonneg ‖h‖], by linarith⟩
    _ = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)

private lemma line_integral_inner_sub_nearestPointProj_eq_zero {K : Set E} (hKne : K.Nonempty)
    (hKcp : IsCompact K) (hKcv : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) {e : E} (he : ‖e‖ = 1)
    (y : (ℝ ∙ e)ᗮ) :
    ∫ t : ℝ in {t : ℝ | (y : E) + t • e ∈ K + r • Metric.closedBall (0 : E) 1},
      ⟪(y : E) + t • e - Metric.nearestPointProj K ((y : E) + t • e), e⟫ = 0 := by
  let Kr : Set E := K + r • Metric.closedBall (0 : E) 1
  let line : ℝ → E := fun t ↦ (y : E) + t • e; let S : Set ℝ := line ⁻¹' Kr
  have hKr_comp : IsCompact Kr := hKcp.add ((isCompact_closedBall_finDim (0 : E) 1).smul r)
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hS_comp : IsCompact S := by
    obtain ⟨R, hR⟩ := hKr_comp.isBounded.subset_closedBall (0 : E)
    have hsub : S ⊆ Set.Icc (-(R + ‖(y : E)‖)) (R + ‖(y : E)‖) := fun t ht ↦ by
      have hnorm : ‖line t‖ ≤ R := by simpa [dist_zero_right] using hR ht
      have h1 : ‖t • e‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      have h2 : ‖t • e‖ ≤ ‖(y : E) + t • e‖ + ‖(y : E)‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le ((y : E) + t • e) (y : E)
      exact abs_le.mp (by linarith)
    exact (Set.inter_eq_right.mpr hsub) ▸
      isCompact_Icc.inter_right (hKr_comp.isClosed.preimage hline_cont)
  have hS_conv : Convex ℝ S := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    change line (a • t₁ + b • t₂) ∈ Kr
    have hcomb : line (a • t₁ + b • t₂) = a • line t₁ + b • line t₂ := by
      simp only [line, smul_add, add_smul, smul_eq_mul]
      calc (y : E) + ((a * t₁) • e + (b * t₂) • e)
          = (a + b) • (y : E) + (a * t₁) • e + (b * t₂) • e := by rw [hab, one_smul, add_assoc]
        _ = a • (y : E) + a • (t₁ • e) + (b • (y : E) + b • (t₂ • e)) := by
            rw [add_smul, smul_smul, smul_smul]; abel
    rw [hcomb]; exact (hKcv.add ((convex_closedBall (0 : E) 1).smul r)) ht₁ ht₂ ha hb hab
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖line t - Metric.nearestPointProj K (line t)‖ ^ 2
  let φ' : ℝ → ℝ := fun t ↦ ⟪line t - Metric.nearestPointProj K (line t), e⟫
  have hS_iff (t : ℝ) : t ∈ S ↔ φ t ≤ (1 / 2 : ℝ) * r ^ 2 := by
    change line t ∈ Kr ↔ φ t ≤ (1 / 2 : ℝ) * r ^ 2
    rw [mem_add_smul_closedBall_iff_norm_sub_nearestPointProj_le hKne hKcp hKcv hr,
      mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2),
      sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr]
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t :=
    (hasFDerivAt_half_norm_sq_sub_nearestPointProj hKne hKcp hKcv (line t)).comp_hasDerivAt t
      (by simpa [line] using ((hasDerivAt_id t).smul_const e).const_add (y : E))
  have hφ'_cont : Continuous φ' :=
    (hline_cont.sub ((continuous_nearestPointProj hKne hKcp hKcv).comp hline_cont)).inner
      continuous_const
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · change ∫ t in S, φ' t = 0; rw [hSempty, MeasureTheory.setIntegral_empty]
  · let a := sInf S; let b := sSup S
    have haS : a ∈ S := hS_comp.sInf_mem hSne; have hbS : b ∈ S := hS_comp.sSup_mem hSne
    have hab : a ≤ b := csInf_le_csSup hSne hS_comp.bddBelow hS_comp.bddAbove
    have hS_eq : S = Set.Icc a b :=
      Subset.antisymm (fun _ ht ↦ ⟨csInf_le hS_comp.bddBelow ht, le_csSup hS_comp.bddAbove ht⟩)
        (fun _ ht ↦ hS_conv.ordConnected.out haS hbS ht)
    change ∫ t in S, φ' t = 0
    rcases eq_or_lt_of_le hab with hab_eq | hlt
    · rw [hS_eq, hab_eq, MeasureTheory.integral_Icc_eq_integral_Ioc, Set.Ioc_self,
        MeasureTheory.setIntegral_empty]
    · have hbdry {t₀ : ℝ} (dir : ℝ) (hdir : |dir| ≤ 1) (ht₀ : t₀ ∈ S)
          (hout : ∀ δ : ℝ, 0 < δ → t₀ + dir * (δ / 2) ∉ S) : φ t₀ = (1 / 2 : ℝ) * r ^ 2 := by
        refine le_antisymm ((hS_iff t₀).mp ht₀) ?_; by_contra hlt0; push Not at hlt0
        obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp (hφ_deriv t₀).continuousAt
          ((1 / 2 : ℝ) * r ^ 2 - φ t₀) (sub_pos.mpr hlt0)
        refine hout δ hδ ((hS_iff _).mpr ?_)
        have hd := hnear (x := t₀ + dir * (δ / 2)) (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hδ)]; nlinarith)
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
      rw [hS_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (le_of_lt hlt),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hφ_deriv t)
          (hφ'_cont.intervalIntegrable a b),
        hbdry 1 (by norm_num) hbS
          (fun δ hδ hm ↦ by linarith [le_csSup hS_comp.bddAbove hm, half_pos hδ]),
        hbdry (-1) (by norm_num) haS
          (fun δ hδ hm ↦ by linarith [csInf_le hS_comp.bddBelow hm, half_pos hδ]),
        sub_self]

/-- **Boundary normal cancellation on parallel bodies**: for any nonempty compact convex set
`K ⊆ E` and `r ≥ 0`, the integral of `x - Metric.nearestPointProj K x` over the parallel set
`K + r • Metric.closedBall 0 1` vanishes identically. -/
theorem integral_sub_nearestPointProj_eq_zero [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKne : K.Nonempty) (hKcp : IsCompact K) (hKcv : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in K + r • Metric.closedBall (0 : E) 1, (x - Metric.nearestPointProj K x) = 0 := by
  let Kr : Set E := K + r • Metric.closedBall (0 : E) 1
  have hKr_comp : IsCompact Kr := hKcp.add ((isCompact_closedBall_finDim (0 : E) 1).smul r)
  have hKr_meas : MeasurableSet Kr := hKr_comp.isClosed.measurableSet
  have hint_diff : IntegrableOn (fun x : E ↦ x - Metric.nearestPointProj K x) Kr volume :=
    (continuous_id.sub
      (continuous_nearestPointProj hKne hKcp hKcv)).continuousOn.integrableOn_compact hKr_comp
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left, real_inner_comm]
  change (innerSL ℝ w) (∫ x in Kr, (x - Metric.nearestPointProj K x)) = 0
  rw [← (innerSL ℝ w).integral_comp_comm hint_diff]
  change ∫ x in Kr, ⟪w, x - Metric.nearestPointProj K x⟫ = 0
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw; let e : E := ‖w‖⁻¹ • w
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
    let f : E → ℝ := fun x ↦ ⟪x - Metric.nearestPointProj K x, e⟫
    let Φ := TauCeti.orthogonalLineEquiv e he
    have hΦ_mp := TauCeti.measurePreserving_orthogonalLineEquiv e he
    have hinner_e : ∫ x in Kr, f x = 0 := by
      calc ∫ x in Kr, f x = ∫ x, Kr.indicator f x := (integral_indicator hKr_meas).symm
        _ = ∫ p : (ℝ ∙ e)ᗮ × ℝ, Kr.indicator f (Φ p) ∂(volume.prod volume) :=
            (hΦ_mp.integral_comp Φ.toHomeomorph.measurableEmbedding _).symm
        _ = ∫ y : (ℝ ∙ e)ᗮ, ∫ t : ℝ, Kr.indicator f (Φ (y, t)) :=
            integral_prod _ (hΦ_mp.integrable_comp_of_integrable
              ((integrable_indicator_iff hKr_meas).mpr (((continuous_id.sub
                (continuous_nearestPointProj hKne hKcp hKcv)).inner
                  continuous_const).continuousOn.integrableOn_compact hKr_comp)))
        _ = 0 := integral_eq_zero_of_ae (.of_forall fun y ↦ by
            have hpt : (fun t : ℝ ↦ Kr.indicator f (Φ (y, t))) =
                {t : ℝ | (y : E) + t • e ∈ Kr}.indicator
                  (fun t ↦ ⟪(y : E) + t • e - Metric.nearestPointProj K ((y : E) + t • e), e⟫) :=
              funext fun t ↦ by by_cases ht : (y : E) + t • e ∈ Kr <;>
                simp [Set.indicator, Φ, TauCeti.orthogonalLineEquiv_apply, f, ht]
            simp_rw [hpt]
            rw [integral_indicator (s := {t : ℝ | (y : E) + t • e ∈ Kr}) (hKr_meas.preimage
                (continuous_const.add (continuous_id.smul continuous_const)).measurable)]
            exact line_integral_inner_sub_nearestPointProj_eq_zero hKne hKcp hKcv hr he y)
    have hrew : (fun x : E ↦ ⟪w, x - Metric.nearestPointProj K x⟫) = fun x ↦ ‖w‖ * f x :=
      funext fun x ↦ by
        nth_rw 1 [show w = ‖w‖ • e by rw [smul_smul, mul_inv_cancel₀ hwnorm.ne', one_smul]]
        rw [real_inner_smul_left, real_inner_comm]
    rw [hrew, integral_const_mul, hinner_e, mul_zero]

/-- **First-moment projection identity**: for any nonempty compact convex set `K ⊆ E` and
`r ≥ 0`, the integral of `x` over `K + r • Metric.closedBall 0 1` equals the integral of
`Metric.nearestPointProj K x` over the same parallel body. -/
theorem setIntegral_eq_setIntegral_nearestPointProj [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hKne : K.Nonempty) (hKcp : IsCompact K) (hKcv : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    ∫ x in K + r • Metric.closedBall (0 : E) 1, x =
      ∫ x in K + r • Metric.closedBall (0 : E) 1, Metric.nearestPointProj K x := by
  let Kr : Set E := K + r • Metric.closedBall (0 : E) 1
  have hKr_comp : IsCompact Kr := hKcp.add ((isCompact_closedBall_finDim (0 : E) 1).smul r)
  have hdiff := integral_sub_nearestPointProj_eq_zero hKne hKcp hKcv hr
  rw [integral_sub (f := fun x : E ↦ x) (g := fun x : E ↦ Metric.nearestPointProj K x)
    (continuous_id.continuousOn.integrableOn_compact hKr_comp)
    ((continuous_nearestPointProj hKne hKcp hKcv).continuousOn.integrableOn_compact
      hKr_comp)] at hdiff
  exact sub_eq_zero.mp hdiff

end BoundaryNormalCancellation

end Convex
