/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.LongRayLog
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.HalfPlaneGeometry
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Conformal quarter and outer-ray bounds

Normalize with a Cayley map and apply the quarter theorem and the boundary-logarithm
estimate.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Topology Metric Complex MeasureTheory TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

/-- Real-affine rescaling of the Cayley map preserves the relevant disk and boundary data. -/
private lemma scaled_cayley_coordinate_properties {x y : ℝ} (hy : 0 < y) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
    let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
    Q 0 = z ∧ MapsTo Q (ball 0 1) UpperHalfPlane.upperHalfPlaneSet ∧
      MapsTo Q (closedBall 0 1 \ {1}) Complex.closedUpperHalfPlane ∧ InjOn Q (ball 0 1) ∧
      (∀ w : ℂ, w ≠ 1 → HasDerivAt Q ((y : ℂ) * (2 * I / (1 - w) ^ 2)) w) ∧
      DifferentiableOn ℂ Q (ball 0 1) ∧ ContinuousOn Q (closedBall 0 1 \ {1}) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hQ0 : Q 0 = z := by simp [Q, φ, z]
  have hQmaps : MapsTo Q (ball 0 1) UpperHalfPlane.upperHalfPlaneSet := by
    intro w hw
    have hφ := bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hw
    change 0 < (Q w).im
    have hφ' : 0 < (φ w).im := hφ
    simpa [Q] using mul_pos hy hφ'
  have hQmapsCl : MapsTo Q (closedBall 0 1 \ {1}) Complex.closedUpperHalfPlane := by
    intro w hw
    have hφ := bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo hw
    rw [Complex.mem_closedUpperHalfPlane_iff]
    have hφ' : 0 ≤ (φ w).im := hφ
    simpa [Q] using mul_nonneg hy.le hφ'
  have hQinj : InjOn Q (ball 0 1) := by
    intro u hu v hv huv
    apply bijOn_I_mul_one_add_div_one_sub_ball.injOn hu hv
    change (x : ℂ) + (y : ℂ) * φ u = (x : ℂ) + (y : ℂ) * φ v at huv
    exact mul_left_cancel₀ hy' (add_left_cancel huv)
  have hQder (w : ℂ) (hw : w ≠ 1) :
      HasDerivAt Q ((y : ℂ) * (2 * I / (1 - w) ^ 2)) w := by
    exact ((hasDerivAt_I_mul_one_add_div_one_sub hw).const_mul (y : ℂ)).const_add (x : ℂ)
  have hQD : DifferentiableOn ℂ Q (ball 0 1) := by
    intro w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    exact (hQder w hw1).differentiableAt.differentiableWithinAt
  have hQC : ContinuousOn Q (closedBall 0 1 \ {1}) :=
    fun w hw ↦ (hQder w hw.2).continuousAt.continuousWithinAt
  exact ⟨hQ0, hQmaps, hQmapsCl, hQinj, hQder, hQD, hQC⟩

/-- The normalized conformal map is schlicht, with its original derivative scale. -/
private lemma normalized_cayley_schlicht_properties
    {Ω : Set ℂ} {f : ℂ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let D := ‖deriv f z‖
    let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
    let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
    let c : ℂ := 2 * I * (y : ℂ) * deriv f z
    let F : ℂ → ℂ := fun w ↦ (f (Q w) - f z) / c
    0 < D ∧ c ≠ 0 ∧ MapsTo Q (ball 0 1) UpperHalfPlane.upperHalfPlaneSet ∧
      IsSchlicht F ∧ ContinuousOn F (closedBall 0 1 \ {1}) ∧ ‖c‖ = 2 * y * D := by
  dsimp only
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let D := ‖deriv f z‖
  have hz : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < z.im
    simpa [z] using hy
  have hdf : deriv f z ≠ 0 :=
    deriv_ne_zero_of_injOn hfD UpperHalfPlane.isOpen_upperHalfPlaneSet hfB.injOn hz
  have hD : 0 < D := norm_pos_iff.mpr hdf
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
  let c : ℂ := 2 * I * (y : ℂ) * deriv f z
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hy') hdf
  let F : ℂ → ℂ := fun w ↦ (f (Q w) - f z) / c
  obtain ⟨hQ0, hQmaps, hQmapsCl, hQinj, hQder, hQD, hQC⟩ :=
    scaled_cayley_coordinate_properties (x := x) hy
  have hFD : DifferentiableOn ℂ F (ball 0 1) :=
    ((hfD.comp hQD hQmaps).sub_const (f z)).div_const c
  have hFC : ContinuousOn F (closedBall 0 1 \ {1}) :=
    ((hfC.comp hQC hQmapsCl).sub continuousOn_const).div_const c
  have hFinj : InjOn F (ball 0 1) := by
    intro u hu v hv huv
    apply hQinj hu hv
    apply hfB.injOn (hQmaps hu) (hQmaps hv)
    change (f (Q u) - f z) / c = (f (Q v) - f z) / c at huv
    exact sub_left_inj.mp (mul_right_cancel₀ hc ((div_eq_div_iff hc hc).mp huv))
  have hQ0' : Q 0 = z := hQ0
  have hFzero : F 0 = 0 := by simp [F, hQ0']
  have hFder : deriv F 0 = 1 := by
    have hfat :=
      (hfD.differentiableAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    have hq := hQder (0 : ℂ) (by norm_num)
    have hfat' : HasDerivAt f (deriv f z) (Q 0) := by rwa [hQ0']
    have hcomp := hfat'.comp 0 hq
    have h := (hcomp.sub_const (f z)).div_const c
    refine h.deriv.trans ?_
    simp only [sub_zero, one_pow, div_one]
    change (deriv f z * ((y : ℂ) * (2 * I))) / c = 1
    rw [div_eq_one_iff_eq hc]
    dsimp [c]
    ring
  have hsch : IsSchlicht F := isSchlicht_iff.mpr ⟨hFD, hFinj, hFzero, hFder⟩
  have hcn : ‖c‖ = 2 * y * D := by
    simp [c, Real.norm_of_nonneg hy.le, D, mul_assoc]
  exact ⟨hD, hc, hQmaps, hsch, hFC, hcn⟩

/-- The two quarter arcs yield boundary parameters strictly to either side of x ± y. -/
private lemma normalized_cayley_ray_endpoints {f : ℂ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hD : 0 < ‖deriv f ((x : ℂ) + (y : ℂ) * I)‖)
    (hsch :
      IsSchlicht (fun w ↦
        (f ((x : ℂ) + (y : ℂ) * (I * (1 + w) / (1 - w))) -
          f ((x : ℂ) + (y : ℂ) * I)) /
            (2 * I * (y : ℂ) * deriv f ((x : ℂ) + (y : ℂ) * I))))
    (hFC : ContinuousOn (fun w ↦
      (f ((x : ℂ) + (y : ℂ) * (I * (1 + w) / (1 - w))) -
        f ((x : ℂ) + (y : ℂ) * I)) /
          (2 * I * (y : ℂ) * deriv f ((x : ℂ) + (y : ℂ) * I)))
      (closedBall 0 1 \ {1}))
    (hcn : ‖2 * I * (y : ℂ) * deriv f ((x : ℂ) + (y : ℂ) * I)‖ =
      2 * y * ‖deriv f ((x : ℂ) + (y : ℂ) * I)‖) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let D := ‖deriv f z‖
    (∃ s < x - y, ‖f (s : ℂ) - f z‖ ≤ 200 * y * D) ∧
      (∃ t > x + y, ‖f (t : ℂ) - f z‖ ≤ 200 * y * D) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let D := ‖deriv f z‖
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
  let c : ℂ := 2 * I * (y : ℂ) * deriv f z
  let F : ℂ → ℂ := fun w ↦ (f (Q w) - f z) / c
  have hsch' : IsSchlicht F := hsch
  have hFC' : ContinuousOn F (closedBall 0 1 \ {1}) := hFC
  have hcn' : ‖c‖ = 2 * y * D := hcn
  have hD' : 0 < D := hD
  have hp := Real.pi_pos
  have hLeft := schlicht_exists_small_boundary_point hsch' hFC'
    (A := 0) (B := Real.pi / 2) le_rfl (by linarith) (by ring)
  have hRight := schlicht_exists_small_boundary_point hsch' hFC'
    (A := 3 * Real.pi / 2) (B := 2 * Real.pi) (by positivity) le_rfl (by ring)
  have hAngle (θ : ℝ) (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
      ∃ t : ℝ, cayleyAngle t = θ ∧ φ (circleMap 0 1 θ) = (t : ℂ) := by
    obtain ⟨t, ht⟩ : θ ∈ range cayleyAngle := by rw [range_cayleyAngle]; exact hθ
    refine ⟨t, ht, ?_⟩
    rw [← ht, circleMap_zero, Complex.ofReal_one, one_mul, exp_cayleyAngle_mul_I]
    exact I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_im_nonneg (z := (t : ℂ)) (by simp))
  have hAngNorm (θ t : ℝ) (ht : φ (circleMap 0 1 θ) = (t : ℂ))
      (hh : ‖F (circleMap 0 1 θ)‖ ≤ 100) :
      ‖f ((x + y * t : ℝ) : ℂ) - f z‖ ≤ 200 * y * D := by
    have hQθ : Q (circleMap 0 1 θ) = ((x + y * t : ℝ) : ℂ) := by simp [Q, ht]
    rw [show F (circleMap 0 1 θ) = (f ((x + y * t : ℝ) : ℂ) - f z) / c by simp [F, hQθ],
      norm_div, hcn'] at hh
    have h := (div_le_iff₀ (by positivity : 0 < 2 * y * D)).mp hh
    linarith
  constructor
  · obtain ⟨θ, hθ, hθN⟩ := hLeft
    obtain ⟨t, ht, htφ⟩ := hAngle θ ⟨hθ.1, hθ.2.trans (by linarith)⟩
    have ht' : t < -1 := by
      rw [cayleyAngle_def] at ht
      apply Real.arctan_lt_arctan_iff.mp
      rw [Real.arctan_neg, Real.arctan_one]
      linarith [hθ.2]
    refine ⟨x + y * t, ?_, hAngNorm θ t htφ hθN⟩
    linarith [mul_lt_mul_of_pos_left ht' hy]
  · obtain ⟨θ, hθ, hθN⟩ := hRight
    obtain ⟨t, ht, htφ⟩ := hAngle θ ⟨by linarith [hθ.1], hθ.2⟩
    have ht' : 1 < t := by
      rw [cayleyAngle_def] at ht
      apply Real.arctan_lt_arctan_iff.mp
      rw [Real.arctan_one]
      linarith [hθ.1]
    refine ⟨x + y * t, ?_, hAngNorm θ t htφ hθN⟩
    linarith [mul_lt_mul_of_pos_left ht' hy]

/-- At any z in the half-plane, the missing boundary is at least
y |Φ'(z)|/2 away and each of the two outer rays contains a point
within 200 y |Φ'(z)| of Φ(z). -/
theorem conformal_ray_quarter_bounds
    {Ω : Set ℂ} {f : ℂ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hΩ : IsOpen Ω)
    (hfD : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hfC : ContinuousOn f Complex.closedUpperHalfPlane)
    (hfB : BijOn f UpperHalfPlane.upperHalfPlaneSet Ω) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let D := ‖deriv f z‖
    0 < D ∧ (∀ a ∈ frontier Ω, y * D / 2 ≤ ‖a - f z‖) ∧
    (∃ s < x - y, ‖f (s : ℂ) - f z‖ ≤ 200 * y * D) ∧
    (∃ t > x + y, ‖f (t : ℂ) - f z‖ ≤ 200 * y * D) := by
  dsimp only
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  let D := ‖deriv f z‖
  let φ : ℂ → ℂ := fun w ↦ I * (1 + w) / (1 - w)
  let Q : ℂ → ℂ := fun w ↦ (x : ℂ) + (y : ℂ) * φ w
  let c : ℂ := 2 * I * (y : ℂ) * deriv f z
  let F : ℂ → ℂ := fun w ↦ (f (Q w) - f z) / c
  obtain ⟨hD, hc, hQmaps, hsch, hFC, hcn⟩ :=
    normalized_cayley_schlicht_properties (x := x) hy hfD hfC hfB
  have hquarter (a : ℂ) (ha : a ∈ frontier Ω) : y * D / 2 ≤ ‖a - f z‖ := by
    have ha' : a ∉ Ω := fun h ↦ ha.2 (hΩ.interior_eq.symm ▸ h)
    have hnot : (a - f z) / c ∉ F '' ball 0 1 := by
      rintro ⟨w, hw, heq⟩
      change (f (Q w) - f z) / c = (a - f z) / c at heq
      have hfa : f (Q w) = a :=
        sub_left_inj.mp (mul_right_cancel₀ hc ((div_eq_div_iff hc hc).mp heq))
      exact ha' (hfa ▸ hfB.mapsTo (hQmaps hw))
    have h := one_fourth_le_norm_of_notMem_image_of_isSchlicht hsch hnot
    rw [norm_div, hcn] at h
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * y * D)).mp h
    linarith
  obtain ⟨hLeft, hRight⟩ := normalized_cayley_ray_endpoints hy hD hsch hFC hcn
  exact ⟨hD, hquarter, hLeft, hRight⟩


end PaperLib.EuclideanSpace.KovalevLine
