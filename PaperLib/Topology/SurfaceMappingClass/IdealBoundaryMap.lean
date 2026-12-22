module

public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo

/-!
# Ideal-Boundary Extension of Quasi-Isometries and Hyperbolic Dynamics

This module builds two bridges from `PaperLib.Topology.SurfaceMappingClass.HyperbolicMorse` to
Nielsen's boundary extension theorem:

1. **Functorial ideal-boundary extension of quasi-isometries of `ℍ`**:
   - `TauCeti.UpperHalfPlane.boundaryMapOfQI`: extends every quasi-isometric embedding `Φ : ℍ → ℍ`
     continuously (`continuous_boundaryMapOfQI`) to `OnePoint ℝ`.
   - `TauCeti.UpperHalfPlane.boundaryMapOfQI_congr_bounded`, `boundaryMapOfQI_id`,
     `boundaryMapOfQI_smul`, `boundaryMapOfQI_comp`: the extension depends only on the
     bounded-distance class of `Φ`, is functorial under composition, and extends `PSL(2, ℝ)`
     isometries to their Möbius action.
   - `TauCeti.UpperHalfPlane.boundaryHomeomorphOfQI`: upgrades any quasi-isometry `Φ : ℍ → ℍ` to a
     homeomorphism `OnePoint ℝ ≃ₜ OnePoint ℝ`.
2. **Hyperbolic elements and North–South ideal dynamics**:
   - `TauCeti.UpperHalfPlane.IsHyperbolic`, `TauCeti.UpperHalfPlane.attractingFixedPoint`,
     `TauCeti.UpperHalfPlane.repellingFixedPoint`.
   - `TauCeti.UpperHalfPlane.tendsto_pow_smul_attractingFixedPoint`: every ideal point other than
     the repelling fixed point converges under forward iteration to the attracting fixed point.
-/

public section

noncomputable section

open Filter Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Pointwise OnePoint

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

/-! ### 1. Functorial Ideal-Boundary Extension of Quasi-Isometries of `ℍ` -/

private theorem isQuasiGeodesicRay_comp_rayToward {L C : ℝ} {Φ : ℍ → ℍ}
    (hΦ : Metric.IsQuasiIsometricEmbedding L C Φ) (ξ : OnePoint ℝ) (m n : ℕ) :
    L⁻¹ * |(m : ℝ) - n| - C ≤
        dist (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) m))
          (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)) ∧
      dist (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) m))
        (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)) ≤
        L * |(m : ℝ) - n| + C := by
  have h1 := hΦ.le_dist
    (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) m)
    (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)
  have h2 := hΦ.dist_le
    (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) m)
    (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)
  rw [dist_geodesicLine] at h1 h2
  exact ⟨h1, h2⟩

/-- The ideal-boundary map `OnePoint ℝ → OnePoint ℝ` induced by any quasi-isometric embedding
`Φ : ℍ → ℍ`: it sends `ξ ∈ OnePoint ℝ` to the unique ideal limit of the quasi-geodesic image
`n ↦ Φ (geodesicLine (rayToward I (.inr ξ)) n)`. -/
def boundaryMapOfQI {L C : ℝ} {Φ : ℍ → ℍ} (hΦ : Metric.IsQuasiIsometricEmbedding L C Φ)
    (ξ : OnePoint ℝ) : OnePoint ℝ :=
  (exists_tendsto_discCoordinate_I_of_quasiGeodesicRay hΦ.one_le hΦ.nonneg
    (isQuasiGeodesicRay_comp_rayToward hΦ ξ)).choose

/-- Along the standard geodesic ray `rayToward I (.inr ξ)`, `Φ` converges in Cayley coordinates to
`boundaryMapOfQI hΦ ξ`. -/
theorem tendsto_discCoordinate_I_boundaryMapOfQI {L C : ℝ} {Φ : ℍ → ℍ}
    (hΦ : Metric.IsQuasiIsometricEmbedding L C Φ) (ξ : OnePoint ℝ) :
    Tendsto
      (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I
        (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)))
      atTop (𝓝 (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)) :=
  (exists_tendsto_discCoordinate_I_of_quasiGeodesicRay hΦ.one_le hΦ.nonneg
    (isQuasiGeodesicRay_comp_rayToward hΦ ξ)).choose_spec.1

private theorem norm_discCoordinate_I_sub_boundaryMapOfQI {L C : ℝ} {Φ : ℍ → ℍ}
    (hΦ : Metric.IsQuasiIsometricEmbedding L C Φ) (ξ : OnePoint ℝ) (n : ℕ) :
    ‖discCoordinate UpperHalfPlane.I
        (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)) -
      (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)‖ ≤
      (2 * Real.sinh ((L + C) / 2) *
          Real.exp ((C + dist (Φ UpperHalfPlane.I) UpperHalfPlane.I) / 2)) *
        (Real.exp (-(L⁻¹ / 2))) ^ n / (1 - Real.exp (-(L⁻¹ / 2))) := by
  have h := (exists_tendsto_discCoordinate_I_of_quasiGeodesicRay hΦ.one_le hΦ.nonneg
    (isQuasiGeodesicRay_comp_rayToward hΦ ξ)).choose_spec.2 n
  dsimp only [boundaryMapOfQI]
  simpa only [Nat.cast_zero, UpperHalfPlane.geodesicLine_rayToward_zero] using h

private theorem tendsto_dist_I_atTop_of_quasiGeodesicRay {L C : ℝ} (hL : 1 ≤ L)
    {x : ℕ → ℍ} (hx : ∀ m n : ℕ, L⁻¹ * |(m : ℝ) - n| - C ≤ dist (x m) (x n)) :
    Tendsto (fun n : ℕ ↦ dist (x n) UpperHalfPlane.I) atTop atTop := by
  have hLpos : 0 < L := by linarith
  rw [tendsto_atTop_atTop]
  intro M
  set B₀ := C + dist (x 0) UpperHalfPlane.I
  refine ⟨⌈L * (max M 0 + B₀)⌉₊, fun n hn ↦ ?_⟩
  have hn' : L * (max M 0 + B₀) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hmul := mul_le_mul_of_nonneg_left hn' (inv_nonneg.mpr hLpos.le)
  rw [inv_mul_cancel_left₀ hLpos.ne'] at hmul
  have h1 := hx n 0
  simp only [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h1
  have htri := dist_triangle (x n) UpperHalfPlane.I (x 0)
  rw [dist_comm UpperHalfPlane.I (x 0)] at htri
  linarith [le_max_left M 0]

/-- **Universal quasi-geodesic ray stability**: if `x : ℕ → ℍ` is any discrete quasi-geodesic ray
converging in Cayley coordinates to `ξ ∈ OnePoint ℝ`, then `Φ ∘ x` converges in Cayley coordinates
to `boundaryMapOfQI hΦ ξ`. -/
theorem tendsto_discCoordinate_I_comp_of_quasiGeodesicRay
    {L₁ C₁ L₂ C₂ : ℝ} {Φ : ℍ → ℍ} (hΦ : Metric.IsQuasiIsometricEmbedding L₂ C₂ Φ)
    (hL₁ : 1 ≤ L₁) (hC₁ : 0 ≤ C₁) {x : ℕ → ℍ} {ξ : OnePoint ℝ}
    (hx : ∀ m n : ℕ, L₁⁻¹ * |(m : ℝ) - n| - C₁ ≤ dist (x m) (x n) ∧
      dist (x m) (x n) ≤ L₁ * |(m : ℝ) - n| + C₁)
    (hlim : Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (x n)) atTop
      (𝓝 (cayleyBoundary ξ : ℂ))) :
    Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I (Φ (x n))) atTop
      (𝓝 (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)) := by
  obtain ⟨B, m, hB, hm_top, hm_dist⟩ :=
    exists_rayToward_approx_of_quasiGeodesicRay hL₁ hC₁ hx hlim
  have hray := (tendsto_discCoordinate_I_boundaryMapOfQI hΦ ξ).comp hm_top
  have hΦx_top : Tendsto (fun n : ℕ ↦ dist (Φ (x n)) UpperHalfPlane.I) atTop atTop := by
    refine tendsto_dist_I_atTop_of_quasiGeodesicRay (L := L₁ * L₂) (C := L₂⁻¹ * C₁ + C₂)
      (by nlinarith [hΦ.one_le]) fun i j ↦ ?_
    have h1 := (hx i j).1
    have h2 := hΦ.le_dist (x i) (x j)
    have h3 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hΦ.pos.le)
    rw [mul_inv_rev, mul_assoc]
    linarith
  have hdiff0 : Tendsto
      (fun n : ℕ ↦ ‖discCoordinate UpperHalfPlane.I (Φ (x n)) -
        discCoordinate UpperHalfPlane.I
          (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) (m n : ℝ)))‖)
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        ‖discCoordinate UpperHalfPlane.I (Φ (x n)) -
          discCoordinate UpperHalfPlane.I
            (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) (m n : ℝ)))‖ ≤
          Real.sinh ((L₂ * B + C₂) / 2) / Real.cosh (dist (Φ (x n)) UpperHalfPlane.I / 2) := by
      filter_upwards [hm_dist] with n hn
      rw [norm_discCoordinate_I_sub]
      have hdistΦ : dist (Φ (x n))
          (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) (m n : ℝ))) ≤
          L₂ * B + C₂ :=
        (hΦ.dist_le _ _).trans (by nlinarith [hΦ.pos])
      have hnum : Real.sinh (dist (Φ (x n))
          (Φ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) (m n : ℝ))) / 2) ≤
          Real.sinh ((L₂ * B + C₂) / 2) :=
        Real.sinh_le_sinh.mpr (by linarith)
      have hden : Real.cosh (dist (Φ (x n)) UpperHalfPlane.I / 2) ≤
          Real.cosh (dist (Φ (x n)) UpperHalfPlane.I / 2) *
            Real.cosh (dist (Φ (geodesicLine
              (rayToward UpperHalfPlane.I (.inr ξ)) (m n : ℝ))) UpperHalfPlane.I / 2) :=
        le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _)
      have hnn : 0 ≤ L₂ * B + C₂ := by have := hΦ.pos; have := hΦ.nonneg; positivity
      exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum (Real.cosh_pos _) hden
    have hc_top : Tendsto (fun n : ℕ ↦ Real.cosh (dist (Φ (x n)) UpperHalfPlane.I / 2))
        atTop atTop :=
      Real.tendsto_cosh_atTop.comp (hΦx_top.atTop_div_const zero_lt_two)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using tendsto_const_nhds.div_atTop hc_top)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using
    (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff0).add hray

private lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **Continuity of the ideal-boundary extension** of any quasi-isometric embedding of `ℍ`. -/
theorem continuous_boundaryMapOfQI {L C : ℝ} {Φ : ℍ → ℍ}
    (hΦ : Metric.IsQuasiIsometricEmbedding L C Φ) :
    Continuous (boundaryMapOfQI hΦ) := by
  have hLpos : 0 < L := hΦ.pos
  have hC : 0 ≤ C := hΦ.nonneg
  set B₀ := C + dist (Φ UpperHalfPlane.I) UpperHalfPlane.I
  set A := 2 * Real.sinh ((L + C) / 2) * Real.exp (B₀ / 2)
  set q := Real.exp (-(L⁻¹ / 2))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [inv_pos.mpr hLpos])
  have hcont_c :
      Continuous (fun ξ : OnePoint ℝ ↦ (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)) := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hpow1 : Tendsto (fun N : ℕ ↦ A * q ^ N / (1 - q)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A).div_const (1 - q)
    have hpow2 : Tendsto (fun N : ℕ ↦ A * q ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A
    obtain ⟨N, hN1, hN2⟩ :=
      (((tendsto_order.mp hpow1).2 (ε / 3) (by positivity)).and
        ((tendsto_order.mp hpow2).2 (ε / 3) (by positivity))).exists
    set δ := Real.sinh (1 / 2) * Real.exp (-(N : ℝ))
    have hδ : 0 < δ := by
      have : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
      positivity
    have hcb : Continuous (fun ξ : OnePoint ℝ ↦ (cayleyBoundary ξ : ℂ)) :=
      continuous_subtypeVal.comp cayleyBoundary.continuous
    filter_upwards [Metric.tendsto_nhds.mp hcb.continuousAt.tendsto δ hδ] with ξ hξ
    rw [Complex.dist_eq] at hξ ⊢
    set z := geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) (N : ℝ)
    set z₀ := geodesicLine (rayToward UpperHalfPlane.I (.inr ξ₀)) (N : ℝ)
    have hdz : dist z UpperHalfPlane.I = (N : ℝ) := by
      rw [← UpperHalfPlane.geodesicLine_rayToward_zero UpperHalfPlane.I (.inr ξ),
        dist_geodesicLine, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)]
    have hdz₀ : dist z₀ UpperHalfPlane.I = (N : ℝ) := by
      rw [← UpperHalfPlane.geodesicLine_rayToward_zero UpperHalfPlane.I (.inr ξ₀),
        dist_geodesicLine, sub_zero, abs_of_nonneg (Nat.cast_nonneg N)]
    have hdisc_z :
        ‖discCoordinate UpperHalfPlane.I z - discCoordinate UpperHalfPlane.I z₀‖ ≤ δ := by
      rw [discCoordinate_I_rayToward, discCoordinate_I_rayToward, ← sub_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩)).trans hξ.le
    have hdist_zz₀ : dist z z₀ ≤ 1 := by
      have hsep := norm_discCoordinate_I_sub z z₀
      rw [hdz, hdz₀] at hsep
      have hpos : 0 < Real.cosh ((N : ℝ) / 2) * Real.cosh ((N : ℝ) / 2) := by positivity
      have hsinh : Real.sinh (dist z z₀ / 2) ≤ Real.sinh (1 / 2) := by
        rw [← (eq_div_iff hpos.ne').mp hsep]
        have hc : Real.cosh ((N : ℝ) / 2) ≤ Real.exp ((N : ℝ) / 2) :=
          cosh_le_exp_of_nonneg (by positivity)
        have hprod : Real.cosh ((N : ℝ) / 2) * Real.cosh ((N : ℝ) / 2) ≤ Real.exp (N : ℝ) := by
          calc Real.cosh ((N : ℝ) / 2) * Real.cosh ((N : ℝ) / 2)
              ≤ Real.exp ((N : ℝ) / 2) * Real.exp ((N : ℝ) / 2) :=
                mul_le_mul hc hc (Real.cosh_pos _).le (Real.exp_pos _).le
            _ = Real.exp (N : ℝ) := by rw [← Real.exp_add, add_halves]
        calc ‖discCoordinate UpperHalfPlane.I z - discCoordinate UpperHalfPlane.I z₀‖ *
                (Real.cosh ((N : ℝ) / 2) * Real.cosh ((N : ℝ) / 2))
            ≤ δ * Real.exp (N : ℝ) :=
              mul_le_mul hdisc_z hprod (by positivity) hδ.le
          _ = Real.sinh (1 / 2) := by
              dsimp [δ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      linarith [Real.sinh_le_sinh.mp hsinh]
    have hΦdist : dist (Φ z) (Φ z₀) ≤ L + C :=
      (hΦ.dist_le z z₀).trans (by nlinarith [hΦ.pos])
    have hΦz_lo : L⁻¹ * (N : ℝ) - B₀ ≤ dist (Φ z) UpperHalfPlane.I := by
      have h1 := hΦ.le_dist z UpperHalfPlane.I
      rw [hdz] at h1
      have htri := dist_triangle (Φ z) UpperHalfPlane.I (Φ UpperHalfPlane.I)
      rw [dist_comm UpperHalfPlane.I (Φ UpperHalfPlane.I)] at htri
      linarith
    have hmid : ‖discCoordinate UpperHalfPlane.I (Φ z) -
        discCoordinate UpperHalfPlane.I (Φ z₀)‖ < ε / 3 := by
      rw [norm_discCoordinate_I_sub]
      have hnum : Real.sinh (dist (Φ z) (Φ z₀) / 2) ≤ Real.sinh ((L + C) / 2) :=
        Real.sinh_le_sinh.mpr (by linarith)
      have hden1 : Real.exp ((L⁻¹ * (N : ℝ) - B₀) / 2) / 2 ≤
          Real.cosh (dist (Φ z) UpperHalfPlane.I / 2) := by
        have he : Real.exp ((L⁻¹ * (N : ℝ) - B₀) / 2) ≤
            Real.exp (dist (Φ z) UpperHalfPlane.I / 2) :=
          Real.exp_le_exp.mpr (by linarith)
        have hch : Real.exp (dist (Φ z) UpperHalfPlane.I / 2) / 2 ≤
            Real.cosh (dist (Φ z) UpperHalfPlane.I / 2) := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(dist (Φ z) UpperHalfPlane.I / 2))]
        linarith
      have hden : Real.exp ((L⁻¹ * (N : ℝ) - B₀) / 2) / 2 ≤
          Real.cosh (dist (Φ z) UpperHalfPlane.I / 2) *
            Real.cosh (dist (Φ z₀) UpperHalfPlane.I / 2) :=
        hden1.trans (le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))
      have hdiv := div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity)) hnum
        (by positivity : 0 < Real.exp ((L⁻¹ * (N : ℝ) - B₀) / 2) / 2) hden
      have heq : Real.sinh ((L + C) / 2) / (Real.exp ((L⁻¹ * (N : ℝ) - B₀) / 2) / 2) =
          A * q ^ N := by
        dsimp [A, q]
        rw [← Real.exp_natCast_mul, div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
        have hmul : Real.exp (-((L⁻¹ * (N : ℝ) - B₀) / 2)) =
            Real.exp (B₀ / 2) * Real.exp ((N : ℝ) * -(L⁻¹ / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hmul]; ring
      exact (hdiv.trans_eq heq).trans_lt hN2
    have ht1 : ‖discCoordinate UpperHalfPlane.I (Φ z) -
        (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)‖ < ε / 3 :=
      (norm_discCoordinate_I_sub_boundaryMapOfQI hΦ ξ N).trans_lt hN1
    have ht2 : ‖discCoordinate UpperHalfPlane.I (Φ z₀) -
        (cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ)‖ < ε / 3 :=
      (norm_discCoordinate_I_sub_boundaryMapOfQI hΦ ξ₀ N).trans_lt hN1
    have htri := norm_sub_le
      ((cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ) - discCoordinate UpperHalfPlane.I (Φ z))
      ((cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) - discCoordinate UpperHalfPlane.I (Φ z))
    have htri2 := norm_sub_le
      ((cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) - discCoordinate UpperHalfPlane.I (Φ z₀))
      (discCoordinate UpperHalfPlane.I (Φ z) - discCoordinate UpperHalfPlane.I (Φ z₀))
    rw [norm_sub_rev (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ)] at htri
    have hrew1 : ((cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ) -
          discCoordinate UpperHalfPlane.I (Φ z)) -
        ((cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) -
          discCoordinate UpperHalfPlane.I (Φ z)) =
        (cayleyBoundary (boundaryMapOfQI hΦ ξ) : ℂ) -
          (cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) := by ring
    have hrew2 : ((cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) -
          discCoordinate UpperHalfPlane.I (Φ z₀)) -
        (discCoordinate UpperHalfPlane.I (Φ z) - discCoordinate UpperHalfPlane.I (Φ z₀)) =
        (cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ) -
          discCoordinate UpperHalfPlane.I (Φ z) := by ring
    rw [hrew1] at htri
    rw [hrew2, norm_sub_rev (cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ),
      norm_sub_rev (cayleyBoundary (boundaryMapOfQI hΦ ξ₀) : ℂ)] at htri2
    rw [norm_sub_rev (discCoordinate UpperHalfPlane.I (Φ z))] at htri2
    linarith
  have hcirc : Continuous (fun ξ : OnePoint ℝ ↦ cayleyBoundary (boundaryMapOfQI hΦ ξ)) := by
    rw [continuous_iff_continuousAt]
    intro ξ₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    exact fun ε hε ↦ Metric.tendsto_nhds.mp hcont_c.continuousAt.tendsto ε hε
  have hinv : boundaryMapOfQI hΦ =
      cayleyBoundary.symm ∘ (fun ξ ↦ cayleyBoundary (boundaryMapOfQI hΦ ξ)) := by
    funext ξ; simp
  rw [hinv]
  exact cayleyBoundary.symm.continuous.comp hcirc

/-- Equality in `OnePoint ℝ` follows from equality of Cayley boundary coordinates in `ℂ`. -/
theorem eq_of_cayleyBoundary_coe_eq {ξ η : OnePoint ℝ}
    (h : (cayleyBoundary ξ : ℂ) = (cayleyBoundary η : ℂ)) : ξ = η :=
  cayleyBoundary.injective (Circle.coe_injective h)

/-- Two quasi-isometric embeddings of `ℍ` at bounded hyperbolic distance induce the exact same
ideal-boundary map. -/
theorem boundaryMapOfQI_congr_bounded {L₁ C₁ L₂ C₂ : ℝ} {Φ₁ Φ₂ : ℍ → ℍ}
    (hΦ₁ : Metric.IsQuasiIsometricEmbedding L₁ C₁ Φ₁)
    (hΦ₂ : Metric.IsQuasiIsometricEmbedding L₂ C₂ Φ₂)
    {D : ℝ} (hD : ∀ z : ℍ, dist (Φ₁ z) (Φ₂ z) ≤ D) :
    boundaryMapOfQI hΦ₁ = boundaryMapOfQI hΦ₂ := by
  funext ξ
  have hlim1 := tendsto_discCoordinate_I_boundaryMapOfQI hΦ₁ ξ
  have hlim2 := tendsto_discCoordinate_I_boundaryMapOfQI hΦ₂ ξ
  have htop : Tendsto
      (fun n : ℕ ↦ dist (Φ₁ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))
        UpperHalfPlane.I) atTop atTop :=
    tendsto_dist_I_atTop_of_quasiGeodesicRay hΦ₁.one_le
      fun m n ↦ (isQuasiGeodesicRay_comp_rayToward hΦ₁ ξ m n).1
  have hDnn : 0 ≤ D := dist_nonneg.trans (hD UpperHalfPlane.I)
  have hdiff0 : Tendsto
      (fun n : ℕ ↦ ‖discCoordinate UpperHalfPlane.I
          (Φ₁ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)) -
        discCoordinate UpperHalfPlane.I
          (Φ₂ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))‖) atTop (𝓝 0) := by
    have hstep : ∀ n : ℕ, ‖discCoordinate UpperHalfPlane.I
          (Φ₁ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)) -
        discCoordinate UpperHalfPlane.I
          (Φ₂ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))‖ ≤
        Real.sinh (D / 2) / Real.cosh
          (dist (Φ₁ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))
            UpperHalfPlane.I / 2) := by
      intro n
      rw [norm_discCoordinate_I_sub]
      exact div_le_div₀ (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.sinh_le_sinh.mpr
          (by linarith [hD (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)]))
        (Real.cosh_pos _)
        (le_mul_of_one_le_right (Real.cosh_pos _).le (Real.one_le_cosh _))
    have hc_top := Real.tendsto_cosh_atTop.comp (htop.atTop_div_const zero_lt_two)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hstep
      (by simpa using tendsto_const_nhds.div_atTop hc_top)
  have hlim2' : Tendsto
      (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I
        (Φ₁ (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n)))
      atTop (𝓝 (cayleyBoundary (boundaryMapOfQI hΦ₂ ξ) : ℂ)) := by
    simpa only [sub_add_cancel, zero_add] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr hdiff0).add hlim2
  exact eq_of_cayleyBoundary_coe_eq (tendsto_nhds_unique hlim1 hlim2')

/-- The identity isometry of `ℍ` induces the identity map on `OnePoint ℝ`. -/
theorem boundaryMapOfQI_id (ξ : OnePoint ℝ) :
    boundaryMapOfQI (isometry_id (α := ℍ)).isQuasiIsometricEmbedding ξ = ξ := by
  have h1 := tendsto_discCoordinate_I_boundaryMapOfQI
    (isometry_id (α := ℍ)).isQuasiIsometricEmbedding ξ
  have h2 : Tendsto
      (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I
        (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))
      atTop (𝓝 (cayleyBoundary ξ : ℂ)) := by
    have htanh : Tendsto (fun n : ℕ ↦ ((Real.tanh ((n : ℝ) / 2) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_tanh_atTop.comp hdiv)
    have hmul := htanh.const_mul (cayleyBoundary ξ : ℂ)
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (discCoordinate_I_rayToward ξ n).symm
  exact eq_of_cayleyBoundary_coe_eq (tendsto_nhds_unique h1 h2)

/-- Every hyperbolic isometry `g ∈ PSL(2, ℝ)` induces its Möbius action on `OnePoint ℝ`. -/
theorem boundaryMapOfQI_smul (g : PSL(2, ℝ)) (ξ : OnePoint ℝ) :
    boundaryMapOfQI (isometry_smul ℍ g).isQuasiIsometricEmbedding ξ = g • ξ := by
  have h1 := tendsto_discCoordinate_I_boundaryMapOfQI
    (isometry_smul ℍ g).isQuasiIsometricEmbedding ξ
  have hray : Tendsto
      (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I
        (geodesicLine (rayToward UpperHalfPlane.I (.inr ξ)) n))
      atTop (𝓝 (cayleyBoundary ξ : ℂ)) := by
    simpa only [id_eq, boundaryMapOfQI_id] using
      tendsto_discCoordinate_I_boundaryMapOfQI
        (isometry_id (α := ℍ)).isQuasiIsometricEmbedding ξ
  exact eq_of_cayleyBoundary_coe_eq (tendsto_nhds_unique h1 (tendsto_discCoordinate_I_smul g hray))

/-- Functoriality of `boundaryMapOfQI` under composition of quasi-isometric embeddings. -/
theorem boundaryMapOfQI_comp {L₁ C₁ L₂ C₂ : ℝ} {Φ Ψ : ℍ → ℍ}
    (hΦ : Metric.IsQuasiIsometricEmbedding L₁ C₁ Φ)
    (hΨ : Metric.IsQuasiIsometricEmbedding L₂ C₂ Ψ) (ξ : OnePoint ℝ) :
    boundaryMapOfQI (hΨ.comp hΦ) ξ = boundaryMapOfQI hΨ (boundaryMapOfQI hΦ ξ) := by
  have h1 := tendsto_discCoordinate_I_boundaryMapOfQI (hΨ.comp hΦ) ξ
  have h2 := tendsto_discCoordinate_I_comp_of_quasiGeodesicRay hΨ hΦ.one_le hΦ.nonneg
    (isQuasiGeodesicRay_comp_rayToward hΦ ξ) (tendsto_discCoordinate_I_boundaryMapOfQI hΦ ξ)
  exact eq_of_cayleyBoundary_coe_eq (tendsto_nhds_unique h1 h2)

/-- The canonical homeomorphism `OnePoint ℝ ≃ₜ OnePoint ℝ` induced by any quasi-isometry of `ℍ`. -/
def boundaryHomeomorphOfQI {L C : ℝ} {Φ : ℍ → ℍ} (hΦ : Metric.IsQuasiIsometry L C Φ) :
    OnePoint ℝ ≃ₜ OnePoint ℝ :=
  let hinv := hΦ.exists_quasiInverse
  { toFun := boundaryMapOfQI hΦ.1
    invFun := boundaryMapOfQI hinv.choose_spec.1.1
    left_inv := fun ξ ↦ by
      have hΨ := hinv.choose_spec.1
      have hleft := hinv.choose_spec.2.2
      rw [← boundaryMapOfQI_comp hΦ.1 hΨ.1,
        boundaryMapOfQI_congr_bounded (hΨ.1.comp hΦ.1)
          (isometry_id (α := ℍ)).isQuasiIsometricEmbedding hleft,
        boundaryMapOfQI_id]
    right_inv := fun ξ ↦ by
      have hΨ := hinv.choose_spec.1
      have hright := hinv.choose_spec.2.1
      rw [← boundaryMapOfQI_comp hΨ.1 hΦ.1,
        boundaryMapOfQI_congr_bounded (hΦ.1.comp hΨ.1)
          (isometry_id (α := ℍ)).isQuasiIsometricEmbedding hright,
        boundaryMapOfQI_id]
    continuous_toFun := continuous_boundaryMapOfQI hΦ.1
    continuous_invFun := continuous_boundaryMapOfQI hinv.choose_spec.1.1 }

/-- Evaluation of `boundaryHomeomorphOfQI`. -/
@[simp]
theorem boundaryHomeomorphOfQI_apply {L C : ℝ} {Φ : ℍ → ℍ} (hΦ : Metric.IsQuasiIsometry L C Φ)
    (ξ : OnePoint ℝ) :
    boundaryHomeomorphOfQI hΦ ξ = boundaryMapOfQI hΦ.1 ξ := (rfl)

/-! ### 2. Hyperbolic Elements and North–South Ideal Dynamics -/

/-- An element `g ∈ PSL(2, ℝ)` is **hyperbolic** if it is conjugate to a strictly positive dilation
`dilation s` (`s > 0`). -/
def IsHyperbolic (g : PSL(2, ℝ)) : Prop :=
  ∃ (σ : PSL(2, ℝ)) (s : ℝ), 0 < s ∧ g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹

/-- Definitional unfolding of `IsHyperbolic`. -/
theorem isHyperbolic_def (g : PSL(2, ℝ)) :
    IsHyperbolic g ↔
      ∃ (σ : PSL(2, ℝ)) (s : ℝ), 0 < s ∧ g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ :=
  Iff.rfl

private lemma pslS_mul_dilation_mul_pslS_inv (s : ℝ) :
    pslS * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * pslS⁻¹ =
      ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [pslS_inv, pslS_mul_dilation_mul_pslS]

/-- `pslS` fixes `I ∈ ℍ`. -/
theorem pslS_smul_I : (pslS : PSL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I := by
  have h := geodesicLine_mul_pslS (1 : PSL(2, ℝ)) 0
  simp only [one_mul, neg_zero, geodesicLine_zero, one_smul] at h
  exact h

private theorem pslMk_dilation_pow (s : ℝ) (n : ℕ) :
    (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) ^ n) =
      ((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  induction n with
  | zero => simp [Matrix.SpecialLinearGroup.dilation_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← QuotientGroup.mk_mul, ← Matrix.SpecialLinearGroup.dilation_add]
    congr 2; push_cast; ring

/-- Every `A ∈ SL(2, ℝ)` with `|tr A| > 2` projects to a hyperbolic element of `PSL(2, ℝ)`. -/
theorem isHyperbolic_of_two_lt_abs_trace {A : SL(2, ℝ)}
    (h : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    IsHyperbolic (A : PSL(2, ℝ)) := by
  obtain ⟨σ, s, hs, hA⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace h
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨σ * pslS, -s, by linarith, ?_⟩
    rw [hA, show σ * pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * (σ * pslS)⁻¹ =
      σ * (pslS * ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) * pslS⁻¹) * σ⁻¹ by group,
      pslS_mul_dilation_mul_pslS_inv, neg_neg]
  · exact ⟨σ, s, hpos, hA⟩

/-- The inverse of a hyperbolic element is hyperbolic. -/
theorem isHyperbolic_inv_iff {g : PSL(2, ℝ)} : IsHyperbolic g⁻¹ ↔ IsHyperbolic g := by
  have hfwd : ∀ {x : PSL(2, ℝ)}, IsHyperbolic x → IsHyperbolic x⁻¹ := by
    rintro x ⟨σ, s, hs, rfl⟩
    refine ⟨σ * pslS, s, hs, ?_⟩
    have hinv : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [show (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
      σ * (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * σ⁻¹ by group,
      hinv, ← pslS_mul_dilation_mul_pslS_inv]
    group
  exact ⟨fun h ↦ inv_inv g ▸ hfwd h, hfwd⟩

/-- Forward orbit convergence in `ℍ` for a hyperbolic conjugate `σ * dilation s * σ⁻¹` (`0 < s`). -/
theorem tendsto_discCoordinate_I_pow_smul_of_eq_conj_dilation {g σ : PSL(2, ℝ)} {s : ℝ}
    (hs : 0 < s) (hg : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) (z : ℍ) :
    Tendsto (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I ((g ^ n) • z)) atTop
      (𝓝 (cayleyBoundary (σ • (∞ : OnePoint ℝ)) : ℂ)) := by
  set w : ℍ := σ⁻¹ • z
  have hrew : ∀ n : ℕ, (g ^ n) • z =
      σ • (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) • w) := by
    intro n
    rw [hg, conj_pow, pslMk_dilation_pow, mul_smul, mul_smul]
  have hlim_w : Tendsto
      (fun n : ℕ ↦ discCoordinate UpperHalfPlane.I
        (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) • w))
      atTop (𝓝 (cayleyBoundary (∞ : OnePoint ℝ) : ℂ)) := by
    rw [cayleyBoundary_infty, Circle.coe_one]
    have hexp0 :
        Tendsto (fun n : ℕ ↦ ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) * s) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hs
      have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    have hwne : (w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero w
    have hnum : Tendsto (fun n : ℕ ↦ (w : ℂ) - ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (w : ℂ)) := by
      simpa using tendsto_const_nhds.sub (hexp0.mul_const Complex.I)
    have hden : Tendsto (fun n : ℕ ↦ (w : ℂ) + ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 (w : ℂ)) := by
      simpa using tendsto_const_nhds.add (hexp0.mul_const Complex.I)
    have hdiv := hnum.div hden hwne
    rw [div_self hwne] at hdiv
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Pi.div_apply]
    rw [discCoordinate_I_eq, UpperHalfPlane.pslMk_smul, coe_dilation_smul]
    have he : ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hprod : ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) *
        ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    have hnum_eq : ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) *
        ((w : ℂ) - ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ) * Complex.I) =
        ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) * (w : ℂ) - Complex.I := by
      rw [mul_sub, ← mul_assoc, hprod, one_mul]
    have hden_eq : ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) *
        ((w : ℂ) + ((Real.exp (-((n : ℝ) * s)) : ℝ) : ℂ) * Complex.I) =
        ((Real.exp ((n : ℝ) * s) : ℝ) : ℂ) * (w : ℂ) + Complex.I := by
      rw [mul_add, ← mul_assoc, hprod, one_mul]
    rw [← hnum_eq, ← hden_eq, mul_div_mul_left _ _ he]
  exact (tendsto_discCoordinate_I_smul σ hlim_w).congr fun n ↦ by rw [hrew n]

/-- **North–South ideal dynamics** for a hyperbolic conjugate `σ * dilation s * σ⁻¹` (`0 < s`):
every boundary point other than `σ • 0` converges under forward iteration to `σ • ∞`. -/
theorem tendsto_pow_smul_of_eq_conj_dilation {g σ : PSL(2, ℝ)} {s : ℝ} (hs : 0 < s)
    (hg : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)
    {ξ : OnePoint ℝ} (hξ : ξ ≠ σ • ((0 : ℝ) : OnePoint ℝ)) :
    Tendsto (fun n : ℕ ↦ (g ^ n) • ξ) atTop (𝓝 (σ • (∞ : OnePoint ℝ))) := by
  set η : OnePoint ℝ := σ⁻¹ • ξ
  have hη0 : η ≠ ((0 : ℝ) : OnePoint ℝ) := fun h ↦
    hξ (by rw [← smul_inv_smul σ ξ]; exact congrArg (σ • ·) h)
  have hη_add : (cayleyBoundary η : ℂ) + 1 ≠ 0 := by
    intro h
    apply hη0
    apply eq_of_cayleyBoundary_coe_eq
    rw [cayleyBoundary_zero]
    exact eq_neg_of_add_eq_zero_left h
  have hnorm_pos : 0 < ‖(cayleyBoundary η : ℂ) + 1‖ := norm_pos_iff.mpr hη_add
  obtain ⟨K, hKpos, hK⟩ := exists_lipschitz_cayleyBoundary_smul σ
  have hlim_c : Tendsto (fun n : ℕ ↦ (cayleyBoundary ((g ^ n) • ξ) : ℂ)) atTop
      (𝓝 (cayleyBoundary (σ • (∞ : OnePoint ℝ)) : ℂ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hexp0 : Tendsto
        (fun n : ℕ ↦ K * (6 * Real.exp (-((n : ℝ) * s)) / ‖(cayleyBoundary η : ℂ) + 1‖))
        atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) * s) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hs
      have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) * s))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
      simpa using ((h0.const_mul 6).div_const _).const_mul K
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * s :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop 1
    filter_upwards [hlarge, (tendsto_order.mp hexp0).2 ε hε] with n hns hnε
    rw [Complex.dist_eq, hg, conj_pow, pslMk_dilation_pow, mul_smul, mul_smul]
    have h1 := hK (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) • η) (∞ : OnePoint ℝ)
    rw [cayleyBoundary_infty, Circle.coe_one] at h1
    have h2 := norm_cayleyBoundary_dilation_sub_one_mul hns η
    have h3 : ‖(cayleyBoundary (((dilation ((n : ℝ) * s) : SL(2, ℝ)) : PSL(2, ℝ)) • η) : ℂ) - 1‖ ≤
        6 * Real.exp (-((n : ℝ) * s)) / ‖(cayleyBoundary η : ℂ) + 1‖ :=
      (le_div_iff₀ hnorm_pos).mpr h2
    exact (h1.trans (mul_le_mul_of_nonneg_left h3 hKpos.le)).trans_lt hnε
  have hcirc : Tendsto (fun n : ℕ ↦ cayleyBoundary ((g ^ n) • ξ)) atTop
      (𝓝 (cayleyBoundary (σ • (∞ : OnePoint ℝ)))) := by
    rw [Metric.tendsto_nhds]
    exact fun ε hε ↦ Metric.tendsto_nhds.mp hlim_c ε hε
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    cayleyBoundary.symm.continuous.continuousAt.tendsto.comp hcirc

/-- The unique **attracting ideal fixed point** of a hyperbolic element `g ∈ PSL(2, ℝ)`. -/
def attractingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : OnePoint ℝ :=
  hg.choose • (∞ : OnePoint ℝ)

/-- The unique **repelling ideal fixed point** of a hyperbolic element `g ∈ PSL(2, ℝ)`. -/
def repellingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) : OnePoint ℝ :=
  hg.choose • ((0 : ℝ) : OnePoint ℝ)

/-- Characterization of `attractingFixedPoint` from any conjugacy to a positive dilation. -/
theorem attractingFixedPoint_eq_of_conj_dilation {g σ : PSL(2, ℝ)} {s : ℝ} (hs : 0 < s)
    (hg_eq : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) (hg : IsHyperbolic g) :
    attractingFixedPoint hg = σ • (∞ : OnePoint ℝ) := by
  have h1 := tendsto_discCoordinate_I_pow_smul_of_eq_conj_dilation hg.choose_spec.choose_spec.1
    hg.choose_spec.choose_spec.2 UpperHalfPlane.I
  have h2 := tendsto_discCoordinate_I_pow_smul_of_eq_conj_dilation hs hg_eq UpperHalfPlane.I
  exact eq_of_cayleyBoundary_coe_eq (tendsto_nhds_unique h1 h2)

/-- The attracting fixed point of `g⁻¹` equals the repelling fixed point of `g`. -/
theorem attractingFixedPoint_inv {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    attractingFixedPoint (isHyperbolic_inv_iff.mpr hg) = repellingFixedPoint hg := by
  set σ : PSL(2, ℝ) := hg.choose
  set s : ℝ := hg.choose_spec.choose
  have hs : 0 < s := hg.choose_spec.choose_spec.1
  have hge : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := hg.choose_spec.choose_spec.2
  have hinv_eq : g⁻¹ = (σ * pslS) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * (σ * pslS)⁻¹ := by
    have hdi : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [hge, show (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
      σ * (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * σ⁻¹ by group,
      hdi, ← pslS_mul_dilation_mul_pslS_inv]
    group
  rw [attractingFixedPoint_eq_of_conj_dilation hs hinv_eq, mul_smul, pslS_smul_infty]
  rfl

/-- Characterization of `repellingFixedPoint` from any conjugacy to a positive dilation. -/
theorem repellingFixedPoint_eq_of_conj_dilation {g σ : PSL(2, ℝ)} {s : ℝ} (hs : 0 < s)
    (hg_eq : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) (hg : IsHyperbolic g) :
    repellingFixedPoint hg = σ • ((0 : ℝ) : OnePoint ℝ) := by
  rw [← attractingFixedPoint_inv hg]
  have hinv_eq : g⁻¹ = (σ * pslS) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * (σ * pslS)⁻¹ := by
    have hdi : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [hg_eq, show (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
      σ * (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * σ⁻¹ by group,
      hdi, ← pslS_mul_dilation_mul_pslS_inv]
    group
  rw [attractingFixedPoint_eq_of_conj_dilation hs hinv_eq, mul_smul, pslS_smul_infty]

/-- The repelling fixed point of `g⁻¹` equals the attracting fixed point of `g`. -/
theorem repellingFixedPoint_inv {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    repellingFixedPoint (isHyperbolic_inv_iff.mpr hg) = attractingFixedPoint hg := by
  set σ : PSL(2, ℝ) := hg.choose
  set s : ℝ := hg.choose_spec.choose
  have hs : 0 < s := hg.choose_spec.choose_spec.1
  have hge : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := hg.choose_spec.choose_spec.2
  have hinv_eq : g⁻¹ = (σ * pslS) * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * (σ * pslS)⁻¹ := by
    have hdi : (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ =
        ((dilation (-s) : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [hge, show (σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹)⁻¹ =
      σ * (((dilation s : SL(2, ℝ)) : PSL(2, ℝ)))⁻¹ * σ⁻¹ by group,
      hdi, ← pslS_mul_dilation_mul_pslS_inv]
    group
  rw [repellingFixedPoint_eq_of_conj_dilation hs hinv_eq, mul_smul, pslS_smul_zero]
  rfl

/-- `g` fixes `attractingFixedPoint hg`. -/
theorem smul_attractingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    g • attractingFixedPoint hg = attractingFixedPoint hg := by
  set σ : PSL(2, ℝ) := hg.choose
  set s : ℝ := hg.choose_spec.choose
  have hge : g = σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹ := hg.choose_spec.choose_spec.2
  change g • (σ • (∞ : OnePoint ℝ)) = σ • (∞ : OnePoint ℝ)
  rw [hge, mul_smul, mul_smul, inv_smul_smul, dilation_smul_infty]

/-- `g` fixes `repellingFixedPoint hg`. -/
theorem smul_repellingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    g • repellingFixedPoint hg = repellingFixedPoint hg := by
  rw [← attractingFixedPoint_inv hg]
  have h := smul_attractingFixedPoint (isHyperbolic_inv_iff.mpr hg)
  exact (inv_smul_eq_iff.mp h).symm

/-- The attracting and repelling fixed points of a hyperbolic element are distinct. -/
theorem attractingFixedPoint_ne_repellingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    attractingFixedPoint hg ≠ repellingFixedPoint hg := by
  intro h
  have h0 : (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := MulAction.injective hg.choose h
  exact OnePoint.coe_ne_infty 0 h0.symm

/-- **North–South ideal convergence**: for any hyperbolic `g ∈ PSL(2, ℝ)` and any boundary point
`ξ ≠ repellingFixedPoint hg`, `(g ^ n) • ξ → attractingFixedPoint hg`. -/
theorem tendsto_pow_smul_attractingFixedPoint {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {ξ : OnePoint ℝ} (hξ : ξ ≠ repellingFixedPoint hg) :
    Tendsto (fun n : ℕ ↦ (g ^ n) • ξ) atTop (𝓝 (attractingFixedPoint hg)) :=
  tendsto_pow_smul_of_eq_conj_dilation hg.choose_spec.choose_spec.1
    hg.choose_spec.choose_spec.2 hξ

/-- Every hyperbolic element has infinite order in `PSL(2, ℝ)`. -/
theorem not_isOfFinOrder_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    ¬ IsOfFinOrder g := by
  obtain ⟨σ, s, hs, rfl⟩ := hg
  intro hfin
  rw [isOfFinOrder_iff_pow_eq_one] at hfin
  obtain ⟨n, hn, hpow⟩ := hfin
  have hdist :
      dist (((σ * ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)) * σ⁻¹) ^ n) • (σ • UpperHalfPlane.I))
        (σ • UpperHalfPlane.I) = (n : ℝ) * s := by
    have h0 : geodesicLine (1 : PSL(2, ℝ)) 0 = UpperHalfPlane.I := by
      rw [geodesicLine_zero, one_smul]
    rw [conj_pow, pslMk_dilation_pow, mul_smul, mul_smul, inv_smul_smul,
      (isometry_smul ℍ σ).dist_eq, UpperHalfPlane.pslMk_smul,
      ← geodesicLine_one_eq_dilation_smul_I, ← h0, dist_geodesicLine, sub_zero,
      abs_of_pos (mul_pos (Nat.cast_pos.mpr hn) hs)]
  rw [hpow, one_smul, dist_self] at hdist
  have hpos : 0 < (n : ℝ) * s := mul_pos (Nat.cast_pos.mpr hn) hs
  linarith

end TauCeti.UpperHalfPlane

end
