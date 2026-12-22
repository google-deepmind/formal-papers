module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea

import PaperLib.Geometry.Convex.DualCurvature.Basic
import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import Mathlib.Analysis.Convex.Radon
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Perimeter, Steiner Parallel Formula, and Point-Set Perimeter Bounds

This module defines the planar perimeter `ConvexBody.planarPerimeter` of a two-dimensional convex
body `K : ConvexBody (EuclideanSpace ℝ (Fin 2))` as `2 * K.intrinsicVolume 1` (equivalently
`2 * K.quermassintegralMixed 1`), connects it to the spherical support-function integral, Cauchy's
surface-area formula, De Giorgi perimeter, and `1`-dimensional boundary Hausdorff measure, proves
Steiner's planar parallel-body formula, establishes sharp perimeter lower bounds `Q * s ≤ perim(K)`
for `Q ∈ {2, 3, 4}` points at pairwise distance at least `s` (giving `4π + 2Q` for the outer
radius-`2` parallel body), proves the polygonal perimeter upper bound, and supplies `Q = 1` and
`Q = 7` sharpness counterexamples.

## Main declarations

- `ConvexBody.planarPerimeter`, `ConvexBody.planarPerimeter_def`: planar perimeter
  `2 * K.intrinsicVolume 1`.
- `ConvexBody.planarPerimeter_eq_integral_innerSupportFun`:
  `K.planarPerimeter = ∫ u : sphere 0 1, K.innerSupportFun u ∂volume.toSphere`.
- `ConvexBody.planarPerimeter_add`, `ConvexBody.planarPerimeter_smul`,
  `ConvexBody.planarPerimeter_vadd`, `ConvexBody.planarPerimeter_linearIsometryEquiv`,
  `ConvexBody.planarPerimeter_unitBall`, `ConvexBody.planarPerimeter_add_smul_unitBall`:
  Minkowski additivity, positive homogeneity, Euclidean invariance, unit-disk perimeter `2π`, and
  Steiner's planar parallel-body identity `perim(K + r B²) = perim(K) + 2π r`.
- `ConvexBody.interior_add_smul_unitBall_nonempty`,
  `ConvexBody.planarPerimeter_eq_perimeter_toReal`,
  `ConvexBody.planarPerimeter_eq_hausdorffMeasure_frontier_toReal`: identification with
  distributional perimeter and `1`-dimensional Euclidean Hausdorff measure `μHE[1]` on `frontier K`
  whenever `(interior (K : Set ℝ²)).Nonempty`.
- `ConvexBody.two_mul_dist_le_planarPerimeter_of_mem`,
  `ConvexBody.sum_dist_triangle_le_planarPerimeter`,
  `ConvexBody.two_mul_le_planarPerimeter_of_fin_two`,
  `ConvexBody.three_mul_le_planarPerimeter_of_fin_three`,
  `ConvexBody.four_mul_le_planarPerimeter_of_fin_four`,
  `ConvexBody.mul_le_planarPerimeter_of_le_four`,
  `ConvexBody.four_pi_add_two_mul_le_planarPerimeter_add_two_unitBall`,
  `ConvexBody.four_pi_add_two_mul_le_hausdorffMeasure_frontier_add_two_unitBall`: sharp perimeter
  lower bounds for `2 ≤ Q ≤ 4` well-separated points in `K`.
- `ConvexBody.planarPerimeter_convexHull_le_sum`,
  `ConvexBody.planarPerimeter_singleton_add_two_unitBall`,
  `ConvexBody.exists_pairwise_dist_ge_two_fin_seven_planarPerimeter_lt`: polygonal upper bound
  and `Q = 1`, `Q = 7` sharpness witnesses showing `4π + 2Q` fails outside `2 ≤ Q ≤ 4`.

## References

* Alexander R. Klotz, Caleb J. Anderson, Michael S. Dimitriyev, *Chirality Effects in Molecular
  Chainmail*, arXiv:2406.13590 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Perimeter, Spherical Support Integral, and Steiner's Formula -/

section PlanarPerimeterCore

/-- The planar perimeter `2 * K.intrinsicVolume 1` of a convex body `K : ConvexBody ℝ²`. -/
def planarPerimeter (K : ConvexBody ℝ²) : ℝ :=
  2 * K.intrinsicVolume 1

/-- Definitional unfolding of `ConvexBody.planarPerimeter`. -/
theorem planarPerimeter_def (K : ConvexBody ℝ²) :
    K.planarPerimeter = 2 * K.intrinsicVolume 1 := by
  rw [planarPerimeter]

/-- Planar perimeter is always nonnegative. -/
theorem planarPerimeter_nonneg (K : ConvexBody ℝ²) : 0 ≤ K.planarPerimeter := by
  rw [planarPerimeter_def]
  exact mul_nonneg (by norm_num) (intrinsicVolume_nonneg 1 K)

/-- Planar perimeter is monotone under convex body inclusion. -/
theorem planarPerimeter_mono {K L : ConvexBody ℝ²} (hKL : K ≤ L) :
    K.planarPerimeter ≤ L.planarPerimeter := by
  rw [planarPerimeter_def, planarPerimeter_def]
  exact mul_le_mul_of_nonneg_left (intrinsicVolume_mono 1 hKL) (by norm_num)

/-- Planar perimeter is invariant under translation. -/
@[simp, grind =]
theorem planarPerimeter_vadd (x : ℝ²) (K : ConvexBody ℝ²) :
    (x +ᵥ K).planarPerimeter = K.planarPerimeter := by
  rw [planarPerimeter_def, planarPerimeter_def, intrinsicVolume_vadd]

/-- Planar perimeter is positively homogeneous of degree `1` (`0 ≤ c`). -/
theorem planarPerimeter_smul {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody ℝ²) :
    (c • K).planarPerimeter = c * K.planarPerimeter := by
  rw [planarPerimeter_def, planarPerimeter_def, intrinsicVolume_smul (n := 2) (by omega) hc K,
    pow_one]
  ring

/-- Planar perimeter is invariant under orthogonal transformations of `ℝ²`. -/
theorem planarPerimeter_linearIsometryEquiv (U : ℝ² ≃ₗᵢ[ℝ] ℝ²) (K : ConvexBody ℝ²) :
    (K.map U.toLinearIsometry.toContinuousLinearMap).planarPerimeter = K.planarPerimeter := by
  rw [planarPerimeter_def, planarPerimeter_def, intrinsicVolume_linearIsometryEquiv]

/-- **Spherical support-function formula for planar perimeter**:
`K.planarPerimeter = ∫ u : sphere (0 : ℝ²) 1, K.innerSupportFun u ∂volume.toSphere`. -/
theorem planarPerimeter_eq_integral_innerSupportFun (K : ConvexBody ℝ²) :
    K.planarPerimeter =
      ∫ u : sphere (0 : ℝ²) 1, K.innerSupportFun (u : ℝ²)
        ∂(volume : Measure ℝ²).toSphere := by
  rw [planarPerimeter_def, intrinsicVolume_def, show (2 - 1 : ℕ) = 1 from rfl,
    show Nat.choose 2 1 = 2 from rfl, Nat.cast_ofNat, unitBallVol_one, div_self (by norm_num),
    one_mul, quermassintegralMixed_pred_eq_integral (n := 2) (by omega) K]
  ring

private lemma continuous_innerSupportFun_sphere_neg (K : ConvexBody ℝ²) :
    Continuous (fun u : sphere (0 : ℝ²) 1 ↦ K.innerSupportFun (-(u : ℝ²))) := by
  have hsph : Continuous (fun u : sphere (0 : ℝ²) 1 ↦
      (⟨-(u : ℝ²), by simp⟩ : sphere (0 : ℝ²) 1)) :=
    continuous_subtypeVal.neg.subtype_mk _
  exact (Convex.continuous_innerSupportFun_sphere K).comp hsph

private lemma integrable_innerSupportFun_sphere (K : ConvexBody ℝ²) :
    Integrable (fun u : sphere (0 : ℝ²) 1 ↦ K.innerSupportFun (u : ℝ²))
      (volume : Measure ℝ²).toSphere :=
  (Convex.continuous_innerSupportFun_sphere K).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_innerSupportFun_sphere_neg (K : ConvexBody ℝ²) :
    Integrable (fun u : sphere (0 : ℝ²) 1 ↦ K.innerSupportFun (-(u : ℝ²)))
      (volume : Measure ℝ²).toSphere :=
  (continuous_innerSupportFun_sphere_neg K).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Planar perimeter is additive under Minkowski addition. -/
theorem planarPerimeter_add (K L : ConvexBody ℝ²) :
    (K + L).planarPerimeter = K.planarPerimeter + L.planarPerimeter := by
  rw [planarPerimeter_eq_integral_innerSupportFun, planarPerimeter_eq_integral_innerSupportFun,
    planarPerimeter_eq_integral_innerSupportFun]
  simp_rw [innerSupportFun_add]
  exact integral_add (integrable_innerSupportFun_sphere K) (integrable_innerSupportFun_sphere L)

/-- The planar perimeter of `closedUnitBall ℝ²` equals `2 * π`. -/
@[simp]
theorem planarPerimeter_unitBall : (closedUnitBall ℝ²).planarPerimeter = 2 * Real.pi := by
  rw [planarPerimeter_def, intrinsicVolume_one_unitBall_fin_two]

/-- **Steiner's planar parallel-body perimeter formula**: for any convex body `K : ConvexBody ℝ²`
and `0 ≤ r`, `(K + r • closedUnitBall ℝ²).planarPerimeter = K.planarPerimeter + 2 * π * r`. -/
theorem planarPerimeter_add_smul_unitBall (K : ConvexBody ℝ²) {r : ℝ} (hr : 0 ≤ r) :
    (K + r • closedUnitBall ℝ²).planarPerimeter = K.planarPerimeter + 2 * Real.pi * r := by
  rw [planarPerimeter_add, planarPerimeter_smul hr, planarPerimeter_unitBall]
  ring

private lemma integral_sphere_comp_linearIsometryEquiv (U : ℝ² ≃ₗᵢ[ℝ] ℝ²) (f : ℝ² → ℝ) :
    ∫ u : sphere (0 : ℝ²) 1, f (U (u : ℝ²)) ∂(volume : Measure ℝ²).toSphere =
      ∫ u : sphere (0 : ℝ²) 1, f (u : ℝ²) ∂(volume : Measure ℝ²).toSphere := by
  let g : sphere (0 : ℝ²) 1 → sphere (0 : ℝ²) 1 := Subtype.map U fun _ hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g
      (volume : Measure ℝ²).toSphere (volume : Measure ℝ²).toSphere :=
    ⟨U.continuous.measurable.subtype_map _,
      by rw [U.map_toSphere volume, U.measurePreserving.map_eq]⟩
  let gH : sphere (0 : ℝ²) 1 ≃ₜ sphere (0 : ℝ²) 1 :=
    ⟨⟨g, Subtype.map U.symm fun _ hx ↦ by simpa using hx,
      fun u ↦ Subtype.ext (U.symm_apply_apply u.val), fun u ↦ Subtype.ext
          (U.apply_symm_apply u.val)⟩,
      (U.continuous.comp continuous_subtypeVal).subtype_mk _,
      (U.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  exact hg_mp.integral_comp gH.measurableEmbedding (fun u : sphere (0 : ℝ²) 1 ↦ f (u : ℝ²))

private lemma integral_sphere_innerSupportFun_neg (K : ConvexBody ℝ²) :
    ∫ u : sphere (0 : ℝ²) 1, K.innerSupportFun (-(u : ℝ²))
        ∂(volume : Measure ℝ²).toSphere = K.planarPerimeter := by
  rw [planarPerimeter_eq_integral_innerSupportFun]
  have hneg : ∀ x : ℝ², -x = LinearIsometryEquiv.neg ℝ x := fun _ ↦ rfl
  simp_rw [hneg]
  exact integral_sphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) K.innerSupportFun

private lemma integral_sphere_abs_inner (w : ℝ²) :
    ∫ u : sphere (0 : ℝ²) 1, |⟪(u : ℝ²), w⟫| ∂(volume : Measure ℝ²).toSphere = 4 * ‖w‖ := by
  rw [integral_abs_inner_toSphere, show (2 - 1 : ℕ) = 1 from rfl, unitBallVol_one]
  ring

private lemma integrable_sphere_abs_inner (w : ℝ²) :
    Integrable (fun u : sphere (0 : ℝ²) 1 ↦ |⟪(u : ℝ²), w⟫|) (volume : Measure ℝ²).toSphere :=
  (continuous_abs.comp ((continuous_subtypeVal (p := fun x : ℝ² ↦ x ∈ sphere 0 1)).inner
    continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Adding any positive radius ball `r • closedUnitBall (EuclideanSpace ℝ (Fin n))` (`0 < r`)
produces a convex body with nonempty interior. -/
theorem interior_add_smul_unitBall_nonempty {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {r : ℝ} (hr : 0 < r) :
    (interior ((K + r • closedUnitBall (EuclideanSpace ℝ (Fin n)) :
      ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ r, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩⟩
  rw [coe_add, coe_smul]
  refine ⟨x₀, hx₀, y - x₀, ⟨r⁻¹ • (y - x₀), ?_, ?_⟩, add_sub_cancel x₀ y⟩
  · rw [coe_closedUnitBall, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_inv_cancel₀ hr.ne', mul_comm]
    have hy' : ‖y - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact mul_le_mul_of_nonneg_right hy'.le (inv_nonneg.mpr hr.le)
  · dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- For a convex body `K : ConvexBody ℝ²` with nonempty interior, `K.planarPerimeter` agrees with
the real De Giorgi perimeter `(TauCeti.perimeter volume ⊤ (K : Set ℝ²)).toReal`. -/
theorem planarPerimeter_eq_perimeter_toReal (K : ConvexBody ℝ²)
    (hK : (interior (K : Set ℝ²)).Nonempty) :
    K.planarPerimeter = (TauCeti.perimeter volume ⊤ (K : Set ℝ²)).toReal := by
  rw [cauchySurfaceAreaFormula K hK, finrank_euclideanSpace_fin, show (2 - 1 : ℕ) = 1 from rfl,
    ← unitBallVol_def 1, unitBallVol_one]
  have hproj : ∫ u : sphere (0 : ℝ²) 1, K.projArea (u : ℝ²)
      ∂(volume : Measure ℝ²).toSphere = 2 * K.planarPerimeter := by
    simp_rw [projArea_eq_innerWidth_planarRot90, innerWidth_def]
    have hcont : Continuous (fun u : sphere (0 : ℝ²) 1 ↦
        K.innerSupportFun (planarRot90 (u : ℝ²))) := by
      have hsph : Continuous (fun u : sphere (0 : ℝ²) 1 ↦
          (⟨planarRot90 (u : ℝ²), by simp⟩ : sphere (0 : ℝ²) 1)) :=
        (planarRot90.continuous.comp continuous_subtypeVal).subtype_mk _
      exact (Convex.continuous_innerSupportFun_sphere K).comp hsph
    have hcont_neg : Continuous (fun u : sphere (0 : ℝ²) 1 ↦
        K.innerSupportFun (-(planarRot90 (u : ℝ²)))) := by
      have hsph : Continuous (fun u : sphere (0 : ℝ²) 1 ↦
          (⟨-(planarRot90 (u : ℝ²)), by simp⟩ : sphere (0 : ℝ²) 1)) :=
        ((planarRot90.continuous.comp continuous_subtypeVal).neg).subtype_mk _
      exact (Convex.continuous_innerSupportFun_sphere K).comp hsph
    have hneg_rot : ∀ x : ℝ², -planarRot90 x =
        (planarRot90.trans (LinearIsometryEquiv.neg ℝ)) x := fun x ↦ by
      simp [LinearIsometryEquiv.trans_apply]
    rw [integral_add
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hcont_neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_sphere_comp_linearIsometryEquiv planarRot90 K.innerSupportFun]
    simp_rw [hneg_rot]
    rw [integral_sphere_comp_linearIsometryEquiv
      (planarRot90.trans (LinearIsometryEquiv.neg ℝ)) K.innerSupportFun,
      ← planarPerimeter_eq_integral_innerSupportFun]
    ring
  rw [hproj]
  ring

/-- For a convex body `K : ConvexBody ℝ²` with nonempty interior, `K.planarPerimeter` agrees with
the `1`-dimensional Euclidean Hausdorff measure `(μHE[1] (frontier (K : Set ℝ²))).toReal`. -/
theorem planarPerimeter_eq_hausdorffMeasure_frontier_toReal (K : ConvexBody ℝ²)
    (hK : (interior (K : Set ℝ²)).Nonempty) :
    K.planarPerimeter = (μHE[1] (frontier (K : Set ℝ²))).toReal := by
  rw [planarPerimeter_eq_perimeter_toReal K hK,
    K.convex.perimeter_eq_euclideanHausdorffMeasure_frontier K.isCompact.isBounded hK,
    finrank_euclideanSpace_fin]

end PlanarPerimeterCore

/-! ### 2. Lower Bounds from `Q ∈ {2, 3, 4}` Well-Separated Points -/

section PointPerimeterLowerBounds

private lemma innerSupportFun_neg_le_sub (K : ConvexBody ℝ²) {x : ℝ²} (hx : x ∈ K) (u : ℝ²) :
    -K.innerSupportFun (-u) ≤ ⟪x, u⟫ := by
  have h := K.inner_le_innerSupportFun (-u) hx
  rw [inner_neg_right] at h
  linarith

private lemma abs_inner_sub_le_innerWidth {K : ConvexBody ℝ²} {a b : ℝ²}
    (ha : a ∈ K) (hb : b ∈ K) (u : ℝ²) :
    |⟪b - a, u⟫| ≤ K.innerSupportFun u + K.innerSupportFun (-u) := by
  rw [inner_sub_left]
  have ha1 := K.inner_le_innerSupportFun u ha
  have hb1 := K.inner_le_innerSupportFun u hb
  have ha2 := innerSupportFun_neg_le_sub K ha u
  have hb2 := innerSupportFun_neg_le_sub K hb u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any two points `a, b ∈ K`, `2 * dist a b ≤ K.planarPerimeter`. -/
theorem two_mul_dist_le_planarPerimeter_of_mem {K : ConvexBody ℝ²} {a b : ℝ²}
    (ha : a ∈ K) (hb : b ∈ K) :
    2 * dist a b ≤ K.planarPerimeter := by
  have hint : ∫ u : sphere (0 : ℝ²) 1, |⟪(u : ℝ²), b - a⟫|
      ∂(volume : Measure ℝ²).toSphere ≤
      ∫ u : sphere (0 : ℝ²) 1,
        (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²)))
        ∂(volume : Measure ℝ²).toSphere := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      ((integrable_innerSupportFun_sphere K).add (integrable_innerSupportFun_sphere_neg K))
      (ae_of_all _ fun u ↦ by
        dsimp only
        rw [real_inner_comm]
        exact abs_inner_sub_le_innerWidth ha hb (u : ℝ²))
  rw [integral_sphere_abs_inner,
    integral_add (integrable_innerSupportFun_sphere K) (integrable_innerSupportFun_sphere_neg K),
    ← planarPerimeter_eq_integral_innerSupportFun, integral_sphere_innerSupportFun_neg] at hint
  rw [dist_comm, dist_eq_norm]
  linarith

/-- For any two points in `K` at distance at least `s`, `2 * s ≤ K.planarPerimeter`. -/
theorem two_mul_le_planarPerimeter_of_fin_two {K : ConvexBody ℝ²} {s : ℝ}
    (p : Fin 2 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) :
    2 * s ≤ K.planarPerimeter := by
  have hs : s ≤ dist (p 0) (p 1) := hdist (by decide)
  linarith [two_mul_dist_le_planarPerimeter_of_mem (hp 0) (hp 1)]

private lemma three_abs_cycle_eq (x₀ x₁ x₂ : ℝ) :
    |x₀ - x₁| + |x₁ - x₂| + |x₂ - x₀| =
      2 * (max x₀ (max x₁ x₂) - min x₀ (min x₁ x₂)) := by
  wlog h01 : x₀ ≤ x₁ generalizing x₀ x₁ x₂
  · have h := this x₁ x₀ x₂ (le_of_not_ge h01)
    rw [max_left_comm x₀ x₁ x₂, min_left_comm x₀ x₁ x₂]
    linarith [abs_sub_comm x₀ x₁, abs_sub_comm x₁ x₂, abs_sub_comm x₂ x₀]
  rw [abs_of_nonpos (sub_nonpos.mpr h01)]
  rcases le_total x₂ x₀ with h20 | h02
  · have h21 : x₂ ≤ x₁ := h20.trans h01
    rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonpos (sub_nonpos.mpr h20),
      max_eq_left h21, max_eq_right h01, min_eq_right h21, min_eq_right h20]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h02)]
    rcases le_total x₂ x₁ with h21 | h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21), max_eq_left h21, max_eq_right h01,
        min_eq_right h21, min_eq_left h02]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), max_eq_right h12, max_eq_right (h01.trans h12),
        min_eq_left h12, min_eq_left h01]
      ring

/-- Triangle perimeter inequality in `ℝ²`: for any three points `p 0, p 1, p 2 ∈ K`,
`dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 0) ≤ K.planarPerimeter`. -/
theorem sum_dist_triangle_le_planarPerimeter {K : ConvexBody ℝ²} (p : Fin 3 → ℝ²)
    (hp : ∀ i, p i ∈ K) :
    dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 0) ≤ K.planarPerimeter := by
  have hpt (u : sphere (0 : ℝ²) 1) :
      |⟪(u : ℝ²), p 0 - p 1⟫| + |⟪(u : ℝ²), p 1 - p 2⟫| + |⟪(u : ℝ²), p 2 - p 0⟫| ≤
        2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))) := by
    have h01 : ⟪(u : ℝ²), p 0 - p 1⟫ = ⟪p 0, (u : ℝ²)⟫ - ⟪p 1, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have h12 : ⟪(u : ℝ²), p 1 - p 2⟫ = ⟪p 1, (u : ℝ²)⟫ - ⟪p 2, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have h20 : ⟪(u : ℝ²), p 2 - p 0⟫ = ⟪p 2, (u : ℝ²)⟫ - ⟪p 0, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    rw [h01, h12, h20, three_abs_cycle_eq]
    have hmax : max ⟪p 0, (u : ℝ²)⟫ (max ⟪p 1, (u : ℝ²)⟫ ⟪p 2, (u : ℝ²)⟫) ≤
        K.innerSupportFun (u : ℝ²) :=
      max_le (K.inner_le_innerSupportFun _ (hp 0))
        (max_le (K.inner_le_innerSupportFun _ (hp 1)) (K.inner_le_innerSupportFun _ (hp 2)))
    have hmin : -K.innerSupportFun (-(u : ℝ²)) ≤
        min ⟪p 0, (u : ℝ²)⟫ (min ⟪p 1, (u : ℝ²)⟫ ⟪p 2, (u : ℝ²)⟫) :=
      le_min (innerSupportFun_neg_le_sub K (hp 0) (u : ℝ²))
        (le_min (innerSupportFun_neg_le_sub K (hp 1) (u : ℝ²))
          (innerSupportFun_neg_le_sub K (hp 2) (u : ℝ²)))
    linarith
  have hi012 : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        |⟪(u : ℝ²), p 0 - p 1⟫| + |⟪(u : ℝ²), p 1 - p 2⟫|)
      (volume : Measure ℝ²).toSphere :=
    (integrable_sphere_abs_inner _).add (integrable_sphere_abs_inner _)
  have hi_rhs : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))))
      (volume : Measure ℝ²).toSphere :=
    ((integrable_innerSupportFun_sphere K).add (integrable_innerSupportFun_sphere_neg K)).const_mul
      2
  have hint := integral_mono_of_nonneg
    (ae_of_all _ fun u ↦ by positivity)
    hi_rhs
    (ae_of_all _ hpt)
  have hrhs : ∫ u : sphere (0 : ℝ²) 1,
      (2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))))
      ∂(volume : Measure ℝ²).toSphere = 4 * K.planarPerimeter := by
    rw [integral_const_mul,
      integral_add (integrable_innerSupportFun_sphere K) (integrable_innerSupportFun_sphere_neg K),
      ← planarPerimeter_eq_integral_innerSupportFun, integral_sphere_innerSupportFun_neg]
    ring
  rw [integral_add hi012 (integrable_sphere_abs_inner _),
    integral_add (integrable_sphere_abs_inner _) (integrable_sphere_abs_inner _),
    integral_sphere_abs_inner, integral_sphere_abs_inner, integral_sphere_abs_inner, hrhs] at hint
  simp only [← dist_eq_norm] at hint
  linarith

/-- For any three points in `K` pairwise at distance at least `s`, `3 * s ≤ K.planarPerimeter`. -/
theorem three_mul_le_planarPerimeter_of_fin_three {K : ConvexBody ℝ²} {s : ℝ}
    (p : Fin 3 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) :
    3 * s ≤ K.planarPerimeter := by
  have h01 : s ≤ dist (p 0) (p 1) := hdist (by decide)
  have h12 : s ≤ dist (p 1) (p 2) := hdist (by decide)
  have h20 : s ≤ dist (p 2) (p 0) := hdist (by decide)
  linarith [sum_dist_triangle_le_planarPerimeter p hp]

private lemma four_abs_cycle_eq_of_inter {α β γ δ t : ℝ}
    (ht1 : min α β ≤ t ∧ t ≤ max α β) (ht2 : min γ δ ≤ t ∧ t ≤ max γ δ) :
    |α - γ| + |γ - β| + |β - δ| + |δ - α| =
      2 * (max (max α β) (max γ δ) - min (min α β) (min γ δ)) := by
  wlog hαβ : α ≤ β generalizing α β γ δ
  · have h1 : min β α ≤ t ∧ t ≤ max β α := by simpa [min_comm, max_comm] using ht1
    have := this h1 ht2 (le_of_not_ge hαβ)
    rw [min_comm β α, max_comm β α] at this
    linarith [abs_sub_comm α γ, abs_sub_comm γ β, abs_sub_comm β δ, abs_sub_comm δ α]
  wlog hγδ : γ ≤ δ generalizing γ δ
  · have h2 : min δ γ ≤ t ∧ t ≤ max δ γ := by simpa [min_comm, max_comm] using ht2
    have := this h2 (le_of_not_ge hγδ)
    rw [min_comm δ γ, max_comm δ γ] at this
    linarith [abs_sub_comm α γ, abs_sub_comm γ β, abs_sub_comm β δ, abs_sub_comm δ α]
  rw [min_eq_left hαβ, max_eq_right hαβ] at ht1 ⊢
  rw [min_eq_left hγδ, max_eq_right hγδ] at ht2 ⊢
  have hγβ : |γ - β| = β - γ := by
    rw [abs_of_nonpos (sub_nonpos.mpr (ht2.1.trans ht1.2))]; ring
  have hδα : |δ - α| = δ - α := abs_of_nonneg (sub_nonneg.mpr (ht1.1.trans ht2.2))
  have hαγ : |α - γ| = α + γ - 2 * min α γ := by
    rcases le_total α γ with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h];
       rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]] <;> ring
  have hβδ : |β - δ| = 2 * max β δ - (β + δ) := by
    rcases le_total β δ with h | h <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h];
       rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]] <;> ring
  linarith

private lemma four_mul_le_of_radon_two_two {K : ConvexBody ℝ²} {s : ℝ}
    (p : Fin 4 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) {a b c d : Fin 4}
    (hac : a ≠ c) (hcb : c ≠ b) (hbd : b ≠ d) (hda : d ≠ a)
    {q : ℝ²} (hq1 : q ∈ convexHull ℝ {p a, p b}) (hq2 : q ∈ convexHull ℝ {p c, p d}) :
    4 * s ≤ K.planarPerimeter := by
  have hmem_Icc (x y : ℝ²) (hq : q ∈ convexHull ℝ {x, y}) (u : ℝ²) :
      min ⟪x, u⟫ ⟪y, u⟫ ≤ ⟪q, u⟫ ∧ ⟪q, u⟫ ≤ max ⟪x, u⟫ ⟪y, u⟫ := by
    let S : Set ℝ² := {z : ℝ² | min ⟪x, u⟫ ⟪y, u⟫ ≤ ⟪z, u⟫ ∧ ⟪z, u⟫ ≤ max ⟪x, u⟫ ⟪y, u⟫}
    have hS : Convex ℝ S := by
      intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ ha12
      simp only [S, mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hz₁ hz₂ ⊢
      have hm : a₁ * min ⟪x, u⟫ ⟪y, u⟫ + a₂ * min ⟪x, u⟫ ⟪y, u⟫ = min ⟪x, u⟫ ⟪y, u⟫ := by
        rw [← add_mul, ha12, one_mul]
      have hM : a₁ * max ⟪x, u⟫ ⟪y, u⟫ + a₂ * max ⟪x, u⟫ ⟪y, u⟫ = max ⟪x, u⟫ ⟪y, u⟫ := by
        rw [← add_mul, ha12, one_mul]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hz₁.1 ha₁,
        mul_le_mul_of_nonneg_left hz₂.1 ha₂, mul_le_mul_of_nonneg_left hz₁.2 ha₁,
        mul_le_mul_of_nonneg_left hz₂.2 ha₂]
    have hsub : ({x, y} : Set ℝ²) ⊆ S := by
      intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> simp [S]
    exact convexHull_min hsub hS hq
  have hpt (u : sphere (0 : ℝ²) 1) :
      |⟪(u : ℝ²), p a - p c⟫| + |⟪(u : ℝ²), p c - p b⟫| +
        |⟪(u : ℝ²), p b - p d⟫| + |⟪(u : ℝ²), p d - p a⟫| ≤
        2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))) := by
    have hac' : ⟪(u : ℝ²), p a - p c⟫ = ⟪p a, (u : ℝ²)⟫ - ⟪p c, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have hcb' : ⟪(u : ℝ²), p c - p b⟫ = ⟪p c, (u : ℝ²)⟫ - ⟪p b, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have hbd' : ⟪(u : ℝ²), p b - p d⟫ = ⟪p b, (u : ℝ²)⟫ - ⟪p d, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    have hda' : ⟪(u : ℝ²), p d - p a⟫ = ⟪p d, (u : ℝ²)⟫ - ⟪p a, (u : ℝ²)⟫ := by
      rw [real_inner_comm, inner_sub_left]
    rw [hac', hcb', hbd', hda',
      four_abs_cycle_eq_of_inter (hmem_Icc _ _ hq1 _) (hmem_Icc _ _ hq2 _)]
    have hmax : max (max ⟪p a, (u : ℝ²)⟫ ⟪p b, (u : ℝ²)⟫)
        (max ⟪p c, (u : ℝ²)⟫ ⟪p d, (u : ℝ²)⟫) ≤ K.innerSupportFun (u : ℝ²) :=
      max_le (max_le (K.inner_le_innerSupportFun _ (hp a))
        (K.inner_le_innerSupportFun _ (hp b)))
        (max_le (K.inner_le_innerSupportFun _ (hp c))
          (K.inner_le_innerSupportFun _ (hp d)))
    have hmin : -K.innerSupportFun (-(u : ℝ²)) ≤
        min (min ⟪p a, (u : ℝ²)⟫ ⟪p b, (u : ℝ²)⟫)
          (min ⟪p c, (u : ℝ²)⟫ ⟪p d, (u : ℝ²)⟫) :=
      le_min (le_min (innerSupportFun_neg_le_sub K (hp a) (u : ℝ²))
        (innerSupportFun_neg_le_sub K (hp b) (u : ℝ²)))
        (le_min (innerSupportFun_neg_le_sub K (hp c) (u : ℝ²))
          (innerSupportFun_neg_le_sub K (hp d) (u : ℝ²)))
    linarith
  have hi12 : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦ |⟪(u : ℝ²), p a - p c⟫| + |⟪(u : ℝ²), p c - p b⟫|)
      (volume : Measure ℝ²).toSphere :=
    (integrable_sphere_abs_inner _).add (integrable_sphere_abs_inner _)
  have hi123 : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        |⟪(u : ℝ²), p a - p c⟫| + |⟪(u : ℝ²), p c - p b⟫| + |⟪(u : ℝ²), p b - p d⟫|)
      (volume : Measure ℝ²).toSphere :=
    hi12.add (integrable_sphere_abs_inner _)
  have hi_rhs : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))))
      (volume : Measure ℝ²).toSphere :=
    ((integrable_innerSupportFun_sphere K).add (integrable_innerSupportFun_sphere_neg K)).const_mul
      2
  have hint := integral_mono_of_nonneg
    (ae_of_all _ fun u ↦ by positivity)
    hi_rhs
    (ae_of_all _ hpt)
  have hrhs : ∫ u : sphere (0 : ℝ²) 1,
      (2 * (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²))))
      ∂(volume : Measure ℝ²).toSphere = 4 * K.planarPerimeter := by
    rw [integral_const_mul,
      integral_add (integrable_innerSupportFun_sphere K) (integrable_innerSupportFun_sphere_neg K),
      ← planarPerimeter_eq_integral_innerSupportFun, integral_sphere_innerSupportFun_neg]
    ring
  rw [integral_add hi123 (integrable_sphere_abs_inner _),
    integral_add hi12 (integrable_sphere_abs_inner _),
    integral_add (integrable_sphere_abs_inner _) (integrable_sphere_abs_inner _),
    integral_sphere_abs_inner, integral_sphere_abs_inner, integral_sphere_abs_inner,
    integral_sphere_abs_inner, hrhs] at hint
  simp only [← dist_eq_norm] at hint
  have h1 := hdist hac; have h2 := hdist hcb; have h3 := hdist hbd; have h4 := hdist hda
  linarith

private lemma convex_combo_variance_identity {t₀ t₁ t₂ : ℝ} (ht : t₀ + t₁ + t₂ = 1)
    (x₀ x₁ x₂ d : ℝ²) (hd : t₀ • x₀ + t₁ • x₁ + t₂ • x₂ = d) :
    t₀ * ‖x₀ - d‖ ^ 2 + t₁ * ‖x₁ - d‖ ^ 2 + t₂ * ‖x₂ - d‖ ^ 2 =
      t₀ * t₁ * ‖x₀ - x₁‖ ^ 2 + t₁ * t₂ * ‖x₁ - x₂‖ ^ 2 + t₂ * t₀ * ‖x₂ - x₀‖ ^ 2 := by
  have hv_sq (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hd0 : d 0 = t₀ * x₀ 0 + t₁ * x₁ 0 + t₂ * x₂ 0 := by
    have := congrArg (fun z : ℝ² ↦ z 0) hd
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
  have hd1 : d 1 = t₀ * x₀ 1 + t₁ * x₁ 1 + t₂ * x₂ 1 := by
    have := congrArg (fun z : ℝ² ↦ z 1) hd
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this.symm
  simp only [hv_sq, PiLp.sub_apply, hd0, hd1]
  linear_combination
    (-t₀ * (x₀ 0) ^ 2 - t₁ * (x₁ 0) ^ 2 - t₂ * (x₂ 0) ^ 2 - t₀ * (x₀ 1) ^ 2 - t₁ * (x₁ 1) ^ 2 -
      t₂ * (x₂ 1) ^ 2 + (t₀ * x₀ 0 + t₁ * x₁ 0 + t₂ * x₂ 0) ^ 2 +
      (t₀ * x₀ 1 + t₁ * x₁ 1 + t₂ * x₂ 1) ^ 2) * ht

private lemma ravi_sos_bound {t₀ t₁ t₂ A B C : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₀ + t₁ + t₂ = 1)
    (hABC1 : A ≤ B + C) (hABC2 : B ≤ C + A) (hABC3 : C ≤ A + B) :
    4 * (t₀ * t₁ * C ^ 2 + t₁ * t₂ * A ^ 2 + t₂ * t₀ * B ^ 2) ≤ ((A + B + C) / 2) ^ 2 := by
  set x := (B + C - A) / 2
  set y := (C + A - B) / 2
  set z := (A + B - C) / 2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have hA : A = y + z := by dsimp [y, z]; ring
  have hB : B = z + x := by dsimp [z, x]; ring
  have hC : C = x + y := by dsimp [x, y]; ring
  have hS : (A + B + C) / 2 = x + y + z := by rw [hA, hB, hC]; ring
  have hid : (t₀ + t₁ + t₂) ^ 2 * (x + y + z) ^ 2 -
      4 * (t₀ * t₁ * (x + y) ^ 2 + t₁ * t₂ * (y + z) ^ 2 + t₂ * t₀ * (z + x) ^ 2) =
      (t₀ * (y + z - x) + t₁ * (z + x - y) + t₂ * (x + y - z)) ^ 2 +
      4 * (x * y * (t₀ - t₁) ^ 2 + y * z * (t₁ - t₂) ^ 2 + z * x * (t₂ - t₀) ^ 2) +
      4 * (t₀ * t₁ * z * (x + y) + t₁ * t₂ * x * (y + z) + t₂ * t₀ * y * (z + x)) := by
    ring
  rw [hS, hA, hB, hC, ← one_mul ((x + y + z) ^ 2), show (1 : ℝ) = (t₀ + t₁ + t₂) ^ 2 by
    rw [ht, one_pow]]
  linarith [sq_nonneg (t₀ * (y + z - x) + t₁ * (z + x - y) + t₂ * (x + y - z)),
    show 0 ≤ 4 * (x * y * (t₀ - t₁) ^ 2 + y * z * (t₁ - t₂) ^ 2 + z * x * (t₂ - t₀) ^ 2) by
      positivity,
    show 0 ≤ 4 * (t₀ * t₁ * z * (x + y) + t₁ * t₂ * x * (y + z) + t₂ * t₀ * y * (z + x)) by
      positivity]

private lemma four_mul_le_of_radon_one_three {K : ConvexBody ℝ²} {s : ℝ} (hs : 0 < s)
    (p : Fin 4 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) {a b c d : Fin 4}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hd : p d ∈ convexHull ℝ ({p a, p b, p c} : Set ℝ²)) :
    4 * s ≤ K.planarPerimeter := by
  classical
  have hp_ne {i j : Fin 4} (hij : i ≠ j) : p i ≠ p j := fun h ↦ by
    have := hdist hij
    dsimp only at this
    rw [h, dist_self] at this
    linarith
  have hpab : p a ≠ p b := hp_ne hab
  have hpbc : p b ≠ p c := hp_ne hbc
  have hpac : p a ≠ p c := hp_ne hac
  let S : Finset ℝ² := {p a, p b, p c}
  have hdS : p d ∈ convexHull ℝ (S : Set ℝ²) := by
    simpa [S] using hd
  obtain ⟨w, hw0, hw1, hwd⟩ := Finset.mem_convexHull'.mp hdS
  have ha_mem : p a ∈ S := by simp [S]
  have hb_mem : p b ∈ S := by simp [S]
  have hc_mem : p c ∈ S := by simp [S]
  have hwsum : ∑ y ∈ S, w y = w (p a) + w (p b) + w (p c) := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [hpab, hpac]), Finset.sum_insert (by simp [hpbc]),
      Finset.sum_singleton]
    ring
  have hwwsum : ∑ y ∈ S, w y • y = w (p a) • p a + w (p b) • p b + w (p c) • p c := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [hpab, hpac]), Finset.sum_insert (by simp [hpbc]),
      Finset.sum_singleton]
    abel
  set t₀ := w (p a); set t₁ := w (p b); set t₂ := w (p c)
  have ht₀ : 0 ≤ t₀ := hw0 _ ha_mem
  have ht₁ : 0 ≤ t₁ := hw0 _ hb_mem
  have ht₂ : 0 ≤ t₂ := hw0 _ hc_mem
  have ht : t₀ + t₁ + t₂ = 1 := hwsum ▸ hw1
  have hcomb : t₀ • p a + t₁ • p b + t₂ • p c = p d := hwwsum ▸ hwd
  have hvar := convex_combo_variance_identity ht (p a) (p b) (p c) (p d) hcomb
  have hsa : s ^ 2 ≤ ‖p a - p d‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hs.le (hdist had) 2
  have hsb : s ^ 2 ≤ ‖p b - p d‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hs.le (hdist hbd) 2
  have hsc : s ^ 2 ≤ ‖p c - p d‖ ^ 2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ hs.le (hdist hcd) 2
  have hvar_lb : s ^ 2 ≤
      t₀ * ‖p a - p d‖ ^ 2 + t₁ * ‖p b - p d‖ ^ 2 + t₂ * ‖p c - p d‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsa ht₀
    have h2 := mul_le_mul_of_nonneg_left hsb ht₁
    have h3 := mul_le_mul_of_nonneg_left hsc ht₂
    nlinarith
  have htri1 : dist (p b) (p c) ≤ dist (p c) (p a) + dist (p a) (p b) := by
    have h := dist_triangle (p b) (p a) (p c)
    rw [dist_comm (p b) (p a), dist_comm (p a) (p c), add_comm] at h
    exact h
  have htri2 : dist (p c) (p a) ≤ dist (p a) (p b) + dist (p b) (p c) := by
    have h := dist_triangle (p c) (p b) (p a)
    rw [dist_comm (p c) (p b), dist_comm (p b) (p a), add_comm] at h
    exact h
  have htri3 : dist (p a) (p b) ≤ dist (p b) (p c) + dist (p c) (p a) := by
    have h := dist_triangle (p a) (p c) (p b)
    rw [dist_comm (p c) (p b), dist_comm (p a) (p c), add_comm] at h
    exact h
  have hravi := ravi_sos_bound ht₀ ht₁ ht₂ ht htri1 htri2 htri3
  simp only [dist_eq_norm] at hravi
  have hsq : (2 * s) ^ 2 ≤
      ((‖p b - p c‖ + ‖p c - p a‖ + ‖p a - p b‖) / 2) ^ 2 := by
    nlinarith
  have hlin : 2 * s ≤ (‖p b - p c‖ + ‖p c - p a‖ + ‖p a - p b‖) / 2 := by
    nlinarith [norm_nonneg (p b - p c), norm_nonneg (p c - p a), norm_nonneg (p a - p b)]
  have htri := sum_dist_triangle_le_planarPerimeter ![p a, p b, p c] fun i ↦ by
    fin_cases i <;> exact hp _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, dist_eq_norm] at htri
  linarith

private lemma four_mul_le_of_radon_one {K : ConvexBody ℝ²} {s : ℝ} (hs : 0 < s)
    (p : Fin 4 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) {d : Fin 4} {J : Set (Fin 4)} (hJd : J = ({d} : Set (Fin 4))ᶜ)
    (hd : p d ∈ convexHull ℝ (p '' J)) :
    4 * s ≤ K.planarPerimeter := by
  fin_cases d
  · have hS : p '' J = ({p 1, p 2, p 3} : Set ℝ²) := by
      ext y; simp only [hJd, mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
    rw [hS] at hd
    exact four_mul_le_of_radon_one_three hs p hdist hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hd
  · have hS : p '' J = ({p 0, p 2, p 3} : Set ℝ²) := by
      ext y; simp only [hJd, mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
    rw [hS] at hd
    exact four_mul_le_of_radon_one_three hs p hdist hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hd
  · have hS : p '' J = ({p 0, p 1, p 3} : Set ℝ²) := by
      ext y; simp only [hJd, mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨3, by decide, rfl⟩
    rw [hS] at hd
    exact four_mul_le_of_radon_one_three hs p hdist hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hd
  · have hS : p '' J = ({p 0, p 1, p 2} : Set ℝ²) := by
      ext y; simp only [hJd, mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩; fin_cases i <;> simp_all
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by decide, rfl⟩
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rw [hS] at hd
    exact four_mul_le_of_radon_one_three hs p hdist hp (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hd

/-- **Planar four-point perimeter lower bound**: for any four points in `K` at pairwise distance
at least `s`, `4 * s ≤ K.planarPerimeter`. -/
theorem four_mul_le_planarPerimeter_of_fin_four {K : ConvexBody ℝ²} {s : ℝ}
    (p : Fin 4 → ℝ²) (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j)))
    (hp : ∀ i, p i ∈ K) :
    4 * s ≤ K.planarPerimeter := by
  classical
  rcases le_or_gt s 0 with hs0 | hs_pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hs0).trans (planarPerimeter_nonneg K)
  have hnot : ¬ AffineIndependent ℝ p := by
    intro haff
    have hcard := haff.card_le_finrank_succ (k := ℝ) (V := ℝ²)
    have hle : finrank ℝ (vectorSpan ℝ (Set.range p)) ≤ finrank ℝ ℝ² := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at hle
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨I, q, hq1, hq2⟩ := Convex.radon_partition hnot
  let S : Finset (Fin 4) := I.toFinset
  have hI_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hIe : I = ∅ := by ext i; simpa [S] using congrArg (i ∈ ·) h
    simp [hIe] at hq1
  have hIc_ne : Sᶜ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hIce : Iᶜ = ∅ := by ext i; simpa [S] using congrArg (i ∈ ·) h
    simp [hIce] at hq2
  have hScard : S.card + Sᶜ.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.add_sub_of_le (Finset.card_le_univ S)
  have hSpos : 0 < S.card := Finset.card_pos.mpr hI_ne
  have hScpos : 0 < Sᶜ.card := Finset.card_pos.mpr hIc_ne
  have hcases : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · obtain ⟨d, hdS⟩ := Finset.card_eq_one.mp h1
    have hIeq : I = {d} := by ext i; simpa [S] using congrArg (i ∈ ·) hdS
    rw [hIeq, image_singleton, convexHull_singleton, mem_singleton_iff] at hq1
    subst hq1
    exact four_mul_le_of_radon_one hs_pos p hdist hp (J := Iᶜ) (by rw [hIeq]) hq2
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
    obtain ⟨c, d, hcd, hScd⟩ := Finset.card_eq_two.mp (by omega : Sᶜ.card = 2)
    have hdisj : ∀ x ∈ S, x ∉ Sᶜ := fun x hx hxc ↦ (Finset.mem_compl.mp hxc) hx
    have hac : a ≠ c := fun h ↦ hdisj a (by simp [hSab]) (by simp [hScd, h])
    have had : a ≠ d := fun h ↦ hdisj a (by simp [hSab]) (by simp [hScd, h])
    have hbc : b ≠ c := fun h ↦ hdisj b (by simp [hSab]) (by simp [hScd, h])
    have hbd : b ≠ d := fun h ↦ hdisj b (by simp [hSab]) (by simp [hScd, h])
    have hIeq : p '' I = {p a, p b} := by
      ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨i, hi, hy⟩ ↦ ?_, ?_⟩
      · have hi' : i ∈ S := Set.mem_toFinset.mpr hi
        rw [hSab] at hi'
        rcases Finset.mem_insert.mp hi' with rfl | hmem
        · exact Or.inl hy.symm
        · rw [Finset.mem_singleton.mp hmem] at hy; exact Or.inr hy.symm
      · rintro (rfl | rfl)
        · exact ⟨a, Set.mem_toFinset.mp (by change a ∈ S; rw [hSab]; simp), rfl⟩
        · exact ⟨b, Set.mem_toFinset.mp (by change b ∈ S; rw [hSab]; simp), rfl⟩
    have hIceq : p '' Iᶜ = {p c, p d} := by
      ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨i, hi, hy⟩ ↦ ?_, ?_⟩
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr (by simpa [S] using hi)
        rw [hScd] at hi'
        rcases Finset.mem_insert.mp hi' with rfl | hmem
        · exact Or.inl hy.symm
        · rw [Finset.mem_singleton.mp hmem] at hy; exact Or.inr hy.symm
      · rintro (rfl | rfl)
        · have hcSc : c ∈ Sᶜ := by rw [hScd]; simp
          exact ⟨c, by simpa [S] using Finset.mem_compl.mp hcSc, rfl⟩
        · have hdSc : d ∈ Sᶜ := by rw [hScd]; simp
          exact ⟨d, by simpa [S] using Finset.mem_compl.mp hdSc, rfl⟩
    rw [hIeq] at hq1; rw [hIceq] at hq2
    exact four_mul_le_of_radon_two_two p hdist hp hac hbc.symm hbd had.symm hq1 hq2
  · obtain ⟨d, hdSc⟩ := Finset.card_eq_one.mp (by omega : Sᶜ.card = 1)
    have hIceq : Iᶜ = {d} := by
      ext i
      simpa [S, Finset.mem_compl] using congrArg (i ∈ ·) hdSc
    have hIeq : I = ({d} : Set (Fin 4))ᶜ := by rw [← hIceq, compl_compl]
    rw [hIceq, image_singleton, convexHull_singleton, mem_singleton_iff] at hq2
    subst hq2
    exact four_mul_le_of_radon_one hs_pos p hdist hp hIeq hq1

/-- Unified perimeter lower bound for `2 ≤ Q ≤ 4` points at pairwise distance at least `s`:
`Q * s ≤ K.planarPerimeter`. -/
theorem mul_le_planarPerimeter_of_le_four {K : ConvexBody ℝ²} {s : ℝ} {Q : ℕ}
    (hQ2 : 2 ≤ Q) (hQ4 : Q ≤ 4) (p : Fin Q → ℝ²)
    (hdist : Pairwise (fun i j ↦ s ≤ dist (p i) (p j))) (hp : ∀ i, p i ∈ K) :
    (Q : ℝ) * s ≤ K.planarPerimeter := by
  have hQ : Q = 2 ∨ Q = 3 ∨ Q = 4 := by omega
  rcases hQ with rfl | rfl | rfl
  · simpa using two_mul_le_planarPerimeter_of_fin_two p hdist hp
  · simpa using three_mul_le_planarPerimeter_of_fin_three p hdist hp
  · simpa using four_mul_le_planarPerimeter_of_fin_four p hdist hp

/-- Outer parallel perimeter lower bound `4π + 2Q ≤ perim(K + 2 • B²)` for `2 ≤ Q ≤ 4`
centers in `K` at pairwise distance at least `2`. -/
theorem four_pi_add_two_mul_le_planarPerimeter_add_two_unitBall {K : ConvexBody ℝ²} {Q : ℕ}
    (hQ2 : 2 ≤ Q) (hQ4 : Q ≤ 4) (p : Fin Q → ℝ²)
    (hdist : Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j))) (hp : ∀ i, p i ∈ K) :
    4 * Real.pi + 2 * (Q : ℝ) ≤ (K + (2 : ℝ) • closedUnitBall ℝ²).planarPerimeter := by
  rw [planarPerimeter_add_smul_unitBall K (by norm_num)]
  have h := mul_le_planarPerimeter_of_le_four hQ2 hQ4 p hdist hp
  linarith

/-- Same outer parallel lower bound `4π + 2Q` expressed in terms of `1`-dimensional Euclidean
Hausdorff measure `μHE[1]` on the frontier of `K + 2 • closedUnitBall ℝ²`. -/
theorem four_pi_add_two_mul_le_hausdorffMeasure_frontier_add_two_unitBall
    {K : ConvexBody ℝ²} {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ4 : Q ≤ 4) (p : Fin Q → ℝ²)
    (hdist : Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j))) (hp : ∀ i, p i ∈ K) :
    4 * Real.pi + 2 * (Q : ℝ) ≤
      (μHE[1] (frontier
        ((K + (2 : ℝ) • closedUnitBall ℝ² : ConvexBody ℝ²) : Set ℝ²))).toReal := by
  rw [← planarPerimeter_eq_hausdorffMeasure_frontier_toReal _
    (interior_add_smul_unitBall_nonempty K (by norm_num))]
  exact four_pi_add_two_mul_le_planarPerimeter_add_two_unitBall hQ2 hQ4 p hdist hp

end PointPerimeterLowerBounds

/-! ### 3. Polygonal Perimeter Upper Bound and Sharpness Beyond `2 ≤ Q ≤ 4` -/

section PolygonAndSharpness

private lemma two_mul_sub_le_cyclic_abs_sum {m : ℕ} [NeZero m] (f : Fin m → ℝ) (a b : Fin m) :
    2 * (f a - f b) ≤ ∑ i : Fin m, |f (i + 1) - f i| := by
  have hm : 0 < m := NeZero.pos m
  let g : ℕ → ℝ := fun k ↦ f (a + ⟨k % m, Nat.mod_lt k hm⟩)
  have hg_zero : g 0 = f a := by
    have h0 : (⟨0 % m, Nat.mod_lt 0 hm⟩ : Fin m) = 0 := Fin.ext (Nat.zero_mod m)
    rw [show g 0 = f (a + ⟨0 % m, Nat.mod_lt 0 hm⟩) from rfl, h0, add_zero]
  have hg_m : g m = f a := by
    have hm0 : (⟨m % m, Nat.mod_lt m hm⟩ : Fin m) = 0 := Fin.ext (Nat.mod_self m)
    rw [show g m = f (a + ⟨m % m, Nat.mod_lt m hm⟩) from rfl, hm0, add_zero]
  have hsum_eq : ∑ i : Fin m, |f (i + 1) - f i| =
      ∑ k ∈ Finset.range m, |g (k + 1) - g k| := by
    calc ∑ i : Fin m, |f (i + 1) - f i|
        = ∑ k : Fin m, |f ((a + k) + 1) - f (a + k)| :=
          (Equiv.sum_comp (Equiv.addLeft a) (fun i ↦ |f (i + 1) - f i|)).symm
      _ = ∑ k : Fin m, |g ((k : ℕ) + 1) - g (k : ℕ)| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk0 : (⟨(k : ℕ) % m, Nat.mod_lt k hm⟩ : Fin m) = k :=
            Fin.ext (Nat.mod_eq_of_lt k.isLt)
          have hk1 : (⟨((k : ℕ) + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = k + 1 := by
            apply Fin.ext
            simp [Fin.add_def, Nat.add_mod]
          simp [g, hk0, hk1, add_assoc]
      _ = ∑ k ∈ Finset.range m, |g (k + 1) - g k| :=
          Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ |g (k + 1) - g k|) m
  set r : ℕ := (b - a).val
  have hr : r < m := (b - a).isLt
  have har : a + ⟨r % m, Nat.mod_lt r hm⟩ = b := by
    have hfin : (⟨r % m, Nat.mod_lt r hm⟩ : Fin m) = b - a :=
      Fin.ext (Nat.mod_eq_of_lt hr)
    rw [hfin, add_sub_cancel]
  have hgr : g r = f b := by simp [g, har]
  have h1 : f a - f b ≤ ∑ k ∈ Finset.range r, |g (k + 1) - g k| := by
    calc f a - f b = g 0 - g r := by rw [hg_zero, hgr]
      _ = -(g r - g 0) := by ring
      _ = -(∑ k ∈ Finset.range r, (g (k + 1) - g k)) := by
          rw [Finset.sum_range_sub g r]
      _ = ∑ k ∈ Finset.range r, (g k - g (k + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range r, |g (k + 1) - g k| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_sub_comm]; exact le_abs_self _
  have h2 : f a - f b ≤ ∑ k ∈ Finset.Ico r m, |g (k + 1) - g k| := by
    calc f a - f b = g m - g r := by rw [hg_m, hgr]
      _ = g (r + (m - r)) - g r := by rw [Nat.add_sub_of_le hr.le]
      _ = ∑ k ∈ Finset.range (m - r), (g (r + (k + 1)) - g (r + k)) :=
          (Finset.sum_range_sub (fun k ↦ g (r + k)) (m - r)).symm
      _ ≤ ∑ k ∈ Finset.range (m - r), |g (r + k + 1) - g (r + k)| :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [show r + (k + 1) = r + k + 1 by omega]
            exact le_abs_self _
      _ = ∑ k ∈ Finset.Ico r m, |g (k + 1) - g k| :=
          (Finset.sum_Ico_eq_sum_range (fun k ↦ |g (k + 1) - g k|) r m).symm
  have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ |g (k + 1) - g k|) hr.le
  rw [← hsum_eq] at hsplit
  linarith

/-- **Polygonal perimeter upper bound**: for any nonempty finite family `v : Fin m → ℝ²`
(`[NeZero m]`), the planar perimeter of its convex hull is at most the closed polygonal edge sum
`∑ i : Fin m, dist (v i) (v (i + 1))`. -/
theorem planarPerimeter_convexHull_le_sum {m : ℕ} [NeZero m] (v : Fin m → ℝ²) :
    let K : ConvexBody ℝ² :=
      ⟨convexHull ℝ (Set.range v), convex_convexHull ℝ (Set.range v),
        (Set.finite_range v).isCompact.convexHull, (Set.range_nonempty v).convexHull⟩
    K.planarPerimeter ≤ ∑ i : Fin m, dist (v i) (v (i + 1)) := by
  intro K
  have hpt (u : sphere (0 : ℝ²) 1) :
      K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin m, |⟪(u : ℝ²), v (i + 1) - v i⟫| := by
    obtain ⟨x₁, hx₁K, hx₁⟩ := K.exists_mem_inner_eq_innerSupportFun (u : ℝ²)
    obtain ⟨x₂, hx₂K, hx₂⟩ := K.exists_mem_inner_eq_innerSupportFun (-(u : ℝ²))
    have hx₁' : x₁ ∈ convexHull ℝ (Set.range v) := hx₁K
    have hx₂' : x₂ ∈ convexHull ℝ (Set.range v) := hx₂K
    have hsup (w : ℝ²) (hw : w ∈ convexHull ℝ (Set.range v)) (z : ℝ²) :
        ∃ i : Fin m, ⟪w, z⟫ ≤ ⟪v i, z⟫ := by
      let f : Fin m → ℝ := fun i ↦ ⟪v i, z⟫
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
      have hsub : Set.range v ⊆ {y : ℝ² | ⟪y, z⟫ ≤ f i₀} := by
        rintro y ⟨i, rfl⟩; exact hi₀ i (Finset.mem_univ i)
      have hconv : Convex ℝ {y : ℝ² | ⟪y, z⟫ ≤ f i₀} := by
        intro y₁ hy₁ y₂ hy₂ a₁ a₂ ha₁ ha₂ ha12
        simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hy₁ hy₂ ⊢
        have hf : a₁ * f i₀ + a₂ * f i₀ = f i₀ := by rw [← add_mul, ha12, one_mul]
        nlinarith
      exact ⟨i₀, convexHull_min hsub hconv hw⟩
    obtain ⟨a, ha⟩ := hsup x₁ hx₁' (u : ℝ²)
    obtain ⟨b, hb⟩ := hsup x₂ hx₂' (-(u : ℝ²))
    simp only [inner_neg_right] at hb
    rw [← hx₁, ← hx₂, inner_neg_right]
    have hcyc := two_mul_sub_le_cyclic_abs_sum (fun i ↦ ⟪v i, (u : ℝ²)⟫) a b
    have hcongr : ∑ i : Fin m, |⟪v (i + 1), (u : ℝ²)⟫ - ⟪v i, (u : ℝ²)⟫| =
        ∑ i : Fin m, |⟪(u : ℝ²), v (i + 1) - v i⟫| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← inner_sub_left (v (i + 1)) (v i) (u : ℝ²), real_inner_comm]
    rw [hcongr] at hcyc
    linarith
  have hi_elem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun u : sphere (0 : ℝ²) 1 ↦ |⟪(u : ℝ²), v (i + 1) - v i⟫|)
        (volume : Measure ℝ²).toSphere :=
    fun i _ ↦ integrable_sphere_abs_inner (v (i + 1) - v i)
  have hi_sum : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        (1 / 2 : ℝ) * ∑ i : Fin m, |⟪(u : ℝ²), v (i + 1) - v i⟫|)
      (volume : Measure ℝ²).toSphere :=
    (integrable_finsetSum Finset.univ hi_elem).const_mul _
  have hi_lhs : Integrable
      (fun u : sphere (0 : ℝ²) 1 ↦
        K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²)))
      (volume : Measure ℝ²).toSphere :=
    (integrable_innerSupportFun_sphere K).add (integrable_innerSupportFun_sphere_neg K)
  have hint := integral_mono_of_nonneg
    (ae_of_all _ fun u ↦ by
      rw [Pi.zero_apply]
      obtain ⟨x, hx⟩ := K.nonempty
      linarith [K.inner_le_innerSupportFun (u : ℝ²) hx,
        innerSupportFun_neg_le_sub K hx (u : ℝ²)])
    hi_sum
    (ae_of_all _ hpt)
  have hlhs : ∫ u : sphere (0 : ℝ²) 1,
      (K.innerSupportFun (u : ℝ²) + K.innerSupportFun (-(u : ℝ²)))
      ∂(volume : Measure ℝ²).toSphere = 2 * K.planarPerimeter := by
    rw [integral_add (integrable_innerSupportFun_sphere K)
        (integrable_innerSupportFun_sphere_neg K),
      ← planarPerimeter_eq_integral_innerSupportFun, integral_sphere_innerSupportFun_neg]
    ring
  rw [hlhs, integral_const_mul, integral_finsetSum Finset.univ hi_elem] at hint
  simp_rw [integral_sphere_abs_inner, ← dist_eq_norm] at hint
  have hsum_comm : ∑ i : Fin m, dist (v (i + 1)) (v i) = ∑ i : Fin m, dist (v i) (v (i + 1)) :=
    Finset.sum_congr rfl fun i _ ↦ dist_comm _ _
  rw [← Finset.mul_sum, hsum_comm] at hint
  linarith

/-- For `Q = 1`, the outer radius-`2` parallel body of a singleton has perimeter `4π < 4π + 2`. -/
theorem planarPerimeter_singleton_add_two_unitBall (x : ℝ²) :
    (singleton x + (2 : ℝ) • closedUnitBall ℝ²).planarPerimeter = 4 * Real.pi := by
  have hx : singleton x = x +ᵥ singleton (0 : ℝ²) := by
    ext y; simp [mem_vadd_set, eq_comm]
  have h0 : (0 : ConvexBody ℝ²) = (0 : ℝ) • closedUnitBall ℝ² := by
    ext y; simp [Set.mem_zero]
  rw [planarPerimeter_add_smul_unitBall _ (by norm_num), hx, planarPerimeter_vadd,
    singleton_zero, h0, planarPerimeter_smul (le_refl 0), zero_mul, zero_add]
  ring

private noncomputable def hexPoint (k : Fin 6) : ℝ² :=
  let θ := (k : ℝ) * (Real.pi / 3)
  WithLp.toLp 2 ![2 * Real.cos θ, 2 * Real.sin θ]

private lemma norm_hexPoint (k : Fin 6) : ‖hexPoint k‖ = 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [hexPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * (Real.pi / 3))]

private lemma dist_hexPoint_eq (j k : Fin 6) :
    dist (hexPoint j) (hexPoint k) ^ 2 =
      8 * (1 - Real.cos (((j : ℝ) - (k : ℝ)) * (Real.pi / 3))) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [hexPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hcos_sub := Real.cos_sub ((j : ℝ) * (Real.pi / 3)) ((k : ℝ) * (Real.pi / 3))
  rw [← sub_mul] at hcos_sub
  nlinarith [Real.sin_sq_add_cos_sq ((j : ℝ) * (Real.pi / 3)),
    Real.sin_sq_add_cos_sq ((k : ℝ) * (Real.pi / 3)), hcos_sub]

private lemma cos_pi_div_three_two : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
  rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_pi_div_three_four : Real.cos (4 * (Real.pi / 3)) = -(1 / 2) := by
  rw [show 4 * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma cos_pi_div_three_five : Real.cos (5 * (Real.pi / 3)) = 1 / 2 := by
  rw [show 5 * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_fin6_diff_le (a b : Fin 6) (hab : a ≠ b) :
    Real.cos (((a : ℝ) - (b : ℝ)) * (Real.pi / 3)) ≤ 1 / 2 := by
  wlog hba : (b : ℕ) < (a : ℕ) generalizing a b
  · have hlt : (a : ℕ) < (b : ℕ) := lt_of_le_of_ne (not_lt.mp hba) (Fin.val_ne_iff.mpr hab)
    rw [← Real.cos_neg, show -(((a : ℝ) - (b : ℝ)) * (Real.pi / 3)) =
        ((b : ℝ) - (a : ℝ)) * (Real.pi / 3) by ring]
    exact this b a hab.symm hlt
  have hcast : (a : ℝ) - (b : ℝ) = (((a : ℕ) - (b : ℕ) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hba.le]
  rw [hcast]
  have hd : (a : ℕ) - (b : ℕ) = 1 ∨ (a : ℕ) - (b : ℕ) = 2 ∨ (a : ℕ) - (b : ℕ) = 3 ∨
      (a : ℕ) - (b : ℕ) = 4 ∨ (a : ℕ) - (b : ℕ) = 5 := by
    have ha : (a : ℕ) < 6 := a.isLt
    omega
  rcases hd with h | h | h | h | h <;> rw [h]
  · norm_num [Real.cos_pi_div_three]
  · norm_num [cos_pi_div_three_two]
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by norm_num; ring, Real.cos_pi]; norm_num
  · norm_num [cos_pi_div_three_four]
  · norm_num [cos_pi_div_three_five]

private lemma dist_hexPoint_succ (k : Fin 6) : dist (hexPoint k) (hexPoint (k + 1)) = 2 := by
  have hsq : dist (hexPoint k) (hexPoint (k + 1)) ^ 2 = 4 := by
    rw [dist_hexPoint_eq]
    have hcos : Real.cos (((k : ℝ) - ((k + 1 : Fin 6) : ℕ)) * (Real.pi / 3)) = 1 / 2 := by
      by_cases hk5 : (k : ℕ) < 5
      · have hk1 : ((k + 1 : Fin 6) : ℕ) = (k : ℕ) + 1 := by
          change ((k : ℕ) + 1) % 6 = (k : ℕ) + 1
          exact Nat.mod_eq_of_lt (by omega)
        rw [hk1, Nat.cast_add, Nat.cast_one,
          show ((k : ℝ) - ((k : ℝ) + 1)) * (Real.pi / 3) = -(Real.pi / 3) by ring,
          Real.cos_neg, Real.cos_pi_div_three]
      · have hk_eq : (k : ℕ) = 5 := by omega
        have hk1 : ((k + 1 : Fin 6) : ℕ) = 0 := by
          change ((k : ℕ) + 1) % 6 = 0
          rw [hk_eq]
        rw [hk_eq, hk1, Nat.cast_zero, sub_zero, show ((5 : ℕ) : ℝ) = 5 by norm_num,
          cos_pi_div_three_five]
    rw [hcos]; norm_num
  nlinarith [dist_nonneg (x := hexPoint k) (y := hexPoint (k + 1))]

/-- **`Q = 7` sharpness counterexample**: there exist `7` points `p : Fin 7 → ℝ²` at pairwise
distance at least `2` whose convex hull `K` satisfies `K.planarPerimeter ≤ 12 < 14 = 2 * 7`, so
`(K + 2 • closedUnitBall ℝ²).planarPerimeter ≤ 4π + 12 < 4π + 14`. Thus the `4π + 2Q` bound
genuinely requires `2 ≤ Q ≤ 4`. -/
theorem exists_pairwise_dist_ge_two_fin_seven_planarPerimeter_lt :
    ∃ (p : Fin 7 → ℝ²) (K : ConvexBody ℝ²),
      Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j)) ∧ (∀ i, p i ∈ K) ∧
        K.planarPerimeter ≤ 12 ∧ K.planarPerimeter < 2 * (7 : ℝ) ∧
        (K + (2 : ℝ) • closedUnitBall ℝ²).planarPerimeter < 4 * Real.pi + 2 * (7 : ℝ) := by
  let K : ConvexBody ℝ² :=
    ⟨convexHull ℝ (Set.range hexPoint), convex_convexHull ℝ (Set.range hexPoint),
      (Set.finite_range hexPoint).isCompact.convexHull, (Set.range_nonempty hexPoint).convexHull⟩
  let p : Fin 7 → ℝ² := fun i ↦ if hi : (i : ℕ) < 6 then hexPoint ⟨i, hi⟩ else 0
  have hpair_hex : ∀ a b : Fin 6, a ≠ b → 2 ≤ dist (hexPoint a) (hexPoint b) := by
    intro a b hab
    have hsq : 4 ≤ dist (hexPoint a) (hexPoint b) ^ 2 := by
      rw [dist_hexPoint_eq]
      linarith [cos_fin6_diff_le a b hab]
    nlinarith [dist_nonneg (x := hexPoint a) (y := hexPoint b)]
  have hdist : Pairwise (fun i j ↦ 2 ≤ dist (p i) (p j)) := by
    intro i j hij
    dsimp [p]
    split_ifs with hi hj hj
    · exact hpair_hex ⟨i, hi⟩ ⟨j, hj⟩ fun h ↦ hij (Fin.ext (Fin.mk.inj h))
    · rw [dist_zero_right]; exact (norm_hexPoint _).ge
    · rw [dist_zero_left]; exact (norm_hexPoint _).ge
    · exfalso; apply hij; exact Fin.ext (by omega)
  have hp_mem : ∀ i, p i ∈ K := by
    intro i
    dsimp [p]
    split_ifs with hi
    · exact subset_convexHull ℝ (Set.range hexPoint) ⟨⟨i, hi⟩, rfl⟩
    · have h0 : (0 : ℝ²) = (1 / 2 : ℝ) • hexPoint 0 + (1 / 2 : ℝ) • hexPoint 3 := by
        ext k
        fin_cases k
        · simp [hexPoint, Real.cos_zero, show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring,
            Real.cos_pi]
        · simp [hexPoint, Real.sin_zero, show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring,
            Real.sin_pi]
      rw [h0]
      exact (convex_convexHull ℝ (Set.range hexPoint))
        (subset_convexHull ℝ (Set.range hexPoint) ⟨0, rfl⟩)
        (subset_convexHull ℝ (Set.range hexPoint) ⟨3, rfl⟩)
        (by norm_num) (by norm_num) (by norm_num)
  have hperim_le : K.planarPerimeter ≤ 12 := by
    have hpoly := planarPerimeter_convexHull_le_sum hexPoint
    have hsum : ∑ i : Fin 6, dist (hexPoint i) (hexPoint (i + 1)) = 12 := by
      simp_rw [dist_hexPoint_succ]
      norm_num
    exact hpoly.trans_eq hsum
  refine ⟨p, K, hdist, hp_mem, hperim_le, by linarith, ?_⟩
  rw [planarPerimeter_add_smul_unitBall K (by norm_num)]
  linarith

end PolygonAndSharpness

end ConvexBody

end
