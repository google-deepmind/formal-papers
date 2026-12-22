/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# Schwarz–Pick Contraction, Funnel–Annulus Coverings, and Modulus–Length Bounds

This file develops four connected ingredients in hyperbolic complex analysis on the upper
half-plane `ℍ`:

1. **Schwarz–Pick theorem on `ℍ` (distance, derivative, and area contraction)**:
   transporting the unit-disc Schwarz–Pick inequalities across the Cayley transform
   `z ↦ (z - i) / (z + i)` yields hyperbolic distance contraction, the infinitesimal Poincaré
   derivative bound `‖F' z‖ · Im z ≤ Im (F z)`, and hyperbolic area contraction for injective
   holomorphic maps `f : ℍ → ℍ`.
2. **Hyperbolic area of fundamental half-strips**:
   the half-strip `{z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}` has hyperbolic area `w / B < ∞`,
   and so does its image under any injective holomorphic self-map of `ℍ`.
3. **Explicit funnel-to-annulus covering map**:
   the holomorphic map `funnelToAnnulus a z = exp (-2πi log z / log a)` (`a > 1`) has nonvanishing
   derivative on `ℍ`, is invariant under the scaling deck group `⟨z ↦ a · z⟩`, maps any open
   sector `{0 < z.im ∧ z.arg < θ₀}` (`θ₀ ≤ π`) onto `{1 < ‖w‖ < exp (2π θ₀ / log a)}` (and the
   first quadrant onto `{1 < ‖w‖ < exp (π² / log a)}`), and admits explicit local holomorphic
   inverses built from `annulusToFunnel a w = exp (i log a log w / (2π))`, making it an open
   holomorphic covering map.
4. **Annulus modulus–length bound**:
   if a holomorphic map `f : ℍ → ℍ` conjugates `z ↦ exp (π / M) · z` (`M > 0`) to `g ∈ PSL(2, ℝ)`,
   then `dist (g • f z) (f z) ≤ π / M` for every `z` on the imaginary axis, the translation length
   `sInf {dist (g • w) w | w : ℍ}` is at most `π / M`, every `SL(2, ℝ)` lift `A` with
   `2 ≤ |tr A|` satisfies `2 arcosh (|tr A| / 2) ≤ π / M`, and existence of such maps for all
   `M > 0` forces `|tr A| ≤ 2`.

## Main declarations

* `Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley` — relates `dist z w` on `ℍ` to
  `2 * TauCeti.hyperbolicDist` under the Cayley transform.
* `Fuchsian.dist_map_le_of_differentiableOn_upperHalfPlane` and
  `Fuchsian.dist_map_le_of_mdifferentiable` — Schwarz–Pick distance contraction on `ℍ`.
* `Fuchsian.norm_deriv_mul_im_le_im` — infinitesimal Schwarz–Pick inequality on `ℍ`.
* `Fuchsian.volume_image_le_of_holomorphic_injOn` — hyperbolic area contraction on `ℍ`.
* `Fuchsian.volume_halfStrip_eq`, `Fuchsian.volume_halfStrip_lt_top`, and
  `Fuchsian.volume_image_halfStrip_lt_top` — exact and finite hyperbolic area of fundamental
  half-strips and their injective holomorphic images.
* `Fuchsian.funnelToAnnulus`, `Fuchsian.annulusToFunnel`,
  `Fuchsian.differentiableOn_funnelToAnnulus`, `Fuchsian.deriv_funnelToAnnulus_ne_zero`,
  `Fuchsian.funnelToAnnulus_mul_scaling`, `Fuchsian.funnelToAnnulus_eq_iff`,
  `Fuchsian.norm_funnelToAnnulus`, `Fuchsian.image_funnelToAnnulus_sector`,
  `Fuchsian.image_funnelToAnnulus_rightQuadrant`,
  `Fuchsian.exists_local_holomorphic_inverse_funnelToAnnulus`, and
  `Fuchsian.isCoveringMap_funnelToAnnulus_sector` — explicit funnel-to-annulus holomorphic
  covering map and local inverses.
* `Fuchsian.dist_smul_apply_le_pi_div_modulus_of_re_eq_zero`,
  `Fuchsian.translationLength_le_pi_div_modulus`,
  `Fuchsian.two_mul_arcosh_abs_trace_div_two_le_pi_div_modulus`, and
  `Fuchsian.abs_trace_le_two_of_arbitrary_modulus` — annulus modulus–length bounds and
  non-hyperbolicity criterion.

## Source correspondence

* Funnels as annuli, modulus–length bound, and non-hyperbolicity from arbitrary modulus.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate ENNReal Manifold MatrixGroups NNReal UpperHalfPlane

namespace Fuchsian

/-! ### 1. Schwarz–Pick Theorem on the Upper Half-Plane -/

/-- The Cayley transform `z ↦ (z - i) / (z + i)` conjugates the hyperbolic metric on `ℍ` to twice
Tau Ceti's unit-disc hyperbolic distance `TauCeti.hyperbolicDist`. -/
theorem dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley (z w : ℍ) :
    dist z w =
      2 * TauCeti.hyperbolicDist (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))
        (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) := by
  have hz : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hw : (w : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le
  have hconj_add : (starRingEnd ℂ) ((w : ℂ) + Complex.I) = (starRingEnd ℂ) (w : ℂ) - Complex.I := by
    simp [map_add, Complex.conj_I, sub_eq_add_neg]
  have hw_conj : (starRingEnd ℂ) (w : ℂ) - Complex.I ≠ 0 := hconj_add ▸ (map_ne_zero _).mpr hw
  have hzw_conj : (z : ℂ) - (starRingEnd ℂ) (w : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, Complex.zero_im] at him
    linarith [z.im_pos, w.im_pos]
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hnum := TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I hz hw
  have hconj_v : (starRingEnd ℂ) (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) =
      ((starRingEnd ℂ) (w : ℂ) + Complex.I) / ((starRingEnd ℂ) (w : ℂ) - Complex.I) := by
    simp [map_div₀, map_add, Complex.conj_I, sub_eq_add_neg]
  have hden : (1 : ℂ) - (starRingEnd ℂ) (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) *
      (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)) =
      -(2 * Complex.I) * ((z : ℂ) - (starRingEnd ℂ) (w : ℂ)) /
        (((starRingEnd ℂ) (w : ℂ) - Complex.I) * ((z : ℂ) + Complex.I)) := by
    rw [hconj_v]; field_simp; ring
  have hratio : (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) -
        ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) /
      (1 - (starRingEnd ℂ) (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) *
        (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))) =
      -((z : ℂ) - (w : ℂ)) / ((z : ℂ) - (starRingEnd ℂ) (w : ℂ)) *
        (((starRingEnd ℂ) (w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) := by
    rw [hnum, hden]; field_simp
  have hnorm_unit : ‖((starRingEnd ℂ) (w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)‖ = 1 := by
    rw [norm_div, ← hconj_add, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hw)]
  have hp : TauCeti.pseudoHyperbolicExpr (((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I))
      (((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I)) = Real.tanh (dist z w / 2) := by
    rw [TauCeti.pseudoHyperbolicExpr_def, hratio, norm_mul, hnorm_unit, mul_one, norm_div,
      norm_neg, UpperHalfPlane.tanh_half_dist, Complex.dist_eq, Complex.dist_eq]
  rw [TauCeti.hyperbolicDist_def, hp, Real.artanh_tanh]; ring

/-- The Cayley conjugate `w ↦ c (F (c⁻¹ w))` of a holomorphic self-map `F` of `{z | 0 < z.im}` is
holomorphic on the open unit disc and maps it into itself. -/
private theorem cayley_conjugate_differentiableOn_and_mapsTo {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hmaps : Set.MapsTo F {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im}) :
    DifferentiableOn ℂ (fun u : ℂ ↦
        (F (Complex.I * (1 + u) / (1 - u)) - Complex.I) /
          (F (Complex.I * (1 + u) / (1 - u)) + Complex.I)) (Metric.ball (0 : ℂ) 1) ∧
      Set.MapsTo (fun u : ℂ ↦
        (F (Complex.I * (1 + u) / (1 - u)) - Complex.I) /
          (F (Complex.I * (1 + u) / (1 - u)) + Complex.I))
        (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
  have hinv_maps : Set.MapsTo (fun u : ℂ ↦ Complex.I * (1 + u) / (1 - u))
      (Metric.ball (0 : ℂ) 1) {z : ℂ | 0 < z.im} :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hcay_maps : Set.MapsTo (fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I))
      {z : ℂ | 0 < z.im} (Metric.ball (0 : ℂ) 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hinv_diff : DifferentiableOn ℂ (fun u : ℂ ↦ Complex.I * (1 + u) / (1 - u))
      (Metric.ball (0 : ℂ) 1) := fun u hu ↦ by
    have hu1 : u ≠ 1 := fun h ↦ by simp [h] at hu
    exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hu1).differentiableAt.differentiableWithinAt
  have hcay_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I))
      {z : ℂ | 0 < z.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun z (hz : 0 < z.im) ↦ hz.le
  exact ⟨hcay_diff.comp (hF.comp hinv_diff hinv_maps) (hmaps.comp hinv_maps),
    hcay_maps.comp (hmaps.comp hinv_maps)⟩

/-- **Schwarz–Pick distance contraction on `ℍ` (unbundled form).** Every holomorphic map
`F : ℂ → ℂ` preserving the open upper half-plane `{z : ℂ | 0 < z.im}` does not increase the
hyperbolic distance. -/
theorem dist_map_le_of_differentiableOn_upperHalfPlane {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hmaps : Set.MapsTo F {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im}) (z w : ℍ) :
    dist (⟨F z, hmaps z.im_pos⟩ : ℍ) ⟨F w, hmaps w.im_pos⟩ ≤ dist z w := by
  obtain ⟨hg_diff, hg_maps⟩ := cayley_conjugate_differentiableOn_and_mapsTo hF hmaps
  have hz_ball : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.im_pos
  have hw_ball : ((w : ℂ) - Complex.I) / ((w : ℂ) + Complex.I) ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo w.im_pos
  have hinv_z := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)
  have hinv_w := TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
    (TauCeti.add_I_ne_zero_of_im_nonneg w.im_pos.le)
  rw [dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley,
    dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
  have hle := TauCeti.hyperbolicDist_map_le hg_diff hg_maps hz_ball hw_ball
  simp only [hinv_z, hinv_w] at hle
  linarith

/-- **Schwarz–Pick distance contraction on `ℍ` (manifold form).** Every holomorphic self-map
`f : ℍ → ℍ` does not increase the hyperbolic distance. -/
theorem dist_map_le_of_mdifferentiable {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (z w : ℍ) : dist (f z) (f w) ≤ dist z w := by
  let F : ℂ → ℂ := fun ζ ↦ (f (UpperHalfPlane.ofComplex ζ) : ℂ)
  have hF : DifferentiableOn ℂ F {ζ : ℂ | 0 < ζ.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (UpperHalfPlane.mdifferentiable_coe.comp hf)
  have hmaps : Set.MapsTo F {ζ : ℂ | 0 < ζ.im} {ζ : ℂ | 0 < ζ.im} := fun ζ _ ↦
    (f (UpperHalfPlane.ofComplex ζ)).im_pos
  have hle := dist_map_le_of_differentiableOn_upperHalfPlane hF hmaps z w
  have hz : (⟨F z, hmaps z.im_pos⟩ : ℍ) = f z :=
    UpperHalfPlane.ext (by simp [F, UpperHalfPlane.ofComplex_apply])
  have hw : (⟨F w, hmaps w.im_pos⟩ : ℍ) = f w :=
    UpperHalfPlane.ext (by simp [F, UpperHalfPlane.ofComplex_apply])
  rwa [hz, hw] at hle

/-- The Poincaré defect of the Cayley image `(w - i) / (w + i)` is `4 * w.im / ‖w + i‖ ^ 2`. -/
private theorem one_sub_norm_sq_cayley {w : ℂ} (hw : w + Complex.I ≠ 0) :
    1 - ‖(w - Complex.I) / (w + Complex.I)‖ ^ 2 = 4 * w.im / ‖w + Complex.I‖ ^ 2 := by
  have hnorm_sq : ‖w + Complex.I‖ ^ 2 = ‖w - Complex.I‖ ^ 2 + 4 * w.im := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  have hpos : 0 < ‖w + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  rw [norm_div, div_pow, one_sub_div hpos.ne', hnorm_sq]
  ring

/-- The derivative of the Cayley transform `z ↦ (z - i) / (z + i)` away from `-i` is
`2 * i / (z + i) ^ 2`. -/
private theorem hasDerivAt_cayley {w : ℂ} (hw : w + Complex.I ≠ 0) :
    HasDerivAt (fun ζ : ℂ ↦ (ζ - Complex.I) / (ζ + Complex.I)) (2 * Complex.I / (w + Complex.I) ^ 2)
      w := by
  refine (((hasDerivAt_id w).sub_const Complex.I).div ((hasDerivAt_id w).add_const Complex.I)
    hw).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- **Infinitesimal Schwarz–Pick inequality on `ℍ`.** Every holomorphic self-map `F` of the open
upper half-plane `{z : ℂ | 0 < z.im}` satisfies `‖deriv F z‖ * z.im ≤ (F z).im` for all `z : ℍ`. -/
theorem norm_deriv_mul_im_le_im {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 0 < z.im})
    (hmaps : Set.MapsTo F {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im}) (z : ℍ) :
    ‖deriv F z‖ * z.im ≤ (F z).im := by
  obtain ⟨hg_diff, hg_maps⟩ := cayley_conjugate_differentiableOn_and_mapsTo hF hmaps
  set u : ℂ := ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I)
  have hz : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
  have hFz_im : 0 < (F z).im := hmaps z.im_pos
  have hFz : F z + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hFz_im.le
  have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo z.im_pos
  have hu1 : u ≠ 1 := fun h ↦ by simp [h] at hu_ball
  have hinv_u : Complex.I * (1 + u) / (1 - u) = (z : ℂ) :=
    TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hz
  have h1_sub_u : 1 - u = 2 * Complex.I / ((z : ℂ) + Complex.I) := by
    dsimp only [u]; field_simp; ring
  have hd_inv := TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hu1
  have hd_F : HasDerivAt F (deriv F z) (Complex.I * (1 + u) / (1 - u)) := by
    rw [hinv_u]
    exact (hF.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)).hasDerivAt
  have hd_cay : HasDerivAt (fun ζ : ℂ ↦ (ζ - Complex.I) / (ζ + Complex.I))
      (2 * Complex.I / (F z + Complex.I) ^ 2) (F (Complex.I * (1 + u) / (1 - u))) := by
    rw [hinv_u]; exact hasDerivAt_cayley hFz
  have hd_g : HasDerivAt (fun ξ : ℂ ↦
      (F (Complex.I * (1 + ξ) / (1 - ξ)) - Complex.I) /
        (F (Complex.I * (1 + ξ) / (1 - ξ)) + Complex.I))
      (deriv F z * (((z : ℂ) + Complex.I) ^ 2 / (F z + Complex.I) ^ 2)) u := by
    refine (hd_cay.comp u (hd_F.comp u hd_inv)).congr_deriv ?_
    rw [h1_sub_u]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp
  have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_diff hg_maps hu_ball
  rw [hd_g.deriv, hinv_u, norm_mul, norm_div, norm_pow, norm_pow,
    one_sub_norm_sq_cayley hFz, one_sub_norm_sq_cayley hz] at hsp
  have hnz : 0 < ‖(z : ℂ) + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hnFz : 0 < ‖F z + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hFz)
  have hsimp_lhs : ‖deriv F z‖ * (‖(z : ℂ) + Complex.I‖ ^ 2 / ‖F z + Complex.I‖ ^ 2) /
      (4 * (F z).im / ‖F z + Complex.I‖ ^ 2) =
      ‖deriv F z‖ * ‖(z : ℂ) + Complex.I‖ ^ 2 / (4 * (F z).im) := by field_simp
  have hsimp_rhs : 1 / (4 * (z : ℂ).im / ‖(z : ℂ) + Complex.I‖ ^ 2) =
      ‖(z : ℂ) + Complex.I‖ ^ 2 / (4 * z.im) := by
    rw [UpperHalfPlane.coe_im]; field_simp
  rw [hsimp_lhs, hsimp_rhs, div_le_div_iff₀ (by positivity) (by positivity)] at hsp
  have h4nz : 0 < 4 * ‖(z : ℂ) + Complex.I‖ ^ 2 := by positivity
  nlinarith

/-- The real Jacobian determinant of multiplication by `c : ℂ` on `ℂ` is `‖c‖ ^ 2`. -/
private theorem det_toSpanSingleton_restrictScalars (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

/-- **Hyperbolic area contraction on `ℍ`.** An injective holomorphic map `f : ℍ → ℍ` does not
increase the hyperbolic area of any measurable set. -/
theorem volume_image_le_of_holomorphic_injOn {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {s : Set ℍ} (hs : MeasurableSet s) (hinj : Set.InjOn f s) :
    MeasureTheory.volume (f '' s) ≤ MeasureTheory.volume s := by
  let F : ℂ → ℂ := fun ζ ↦ (f (UpperHalfPlane.ofComplex ζ) : ℂ)
  have hF : DifferentiableOn ℂ F {ζ : ℂ | 0 < ζ.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (UpperHalfPlane.mdifferentiable_coe.comp hf)
  have hmaps : Set.MapsTo F {ζ : ℂ | 0 < ζ.im} {ζ : ℂ | 0 < ζ.im} := fun ζ _ ↦
    (f (UpperHalfPlane.ofComplex ζ)).im_pos
  have himg : (UpperHalfPlane.coe '' (f '' s)) = F '' (UpperHalfPlane.coe '' s) := by
    ext w; simp [F, UpperHalfPlane.ofComplex_apply]
  have hinjF : Set.InjOn F (UpperHalfPlane.coe '' s) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hEq
    exact congrArg UpperHalfPlane.coe
      (hinj hz₁ hz₂ (by simpa [F, UpperHalfPlane.ofComplex_apply] using hEq))
  have hsC : MeasurableSet (UpperHalfPlane.coe '' s) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hs
  have hfderiv : ∀ ζ ∈ UpperHalfPlane.coe '' s,
      HasFDerivWithinAt F ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F ζ)).restrictScalars ℝ)
        (UpperHalfPlane.coe '' s) ζ := by
    rintro _ ⟨τ, -, rfl⟩
    have hd : HasDerivAt F (deriv F τ) τ :=
      (hF.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)).hasDerivAt
    exact (hd.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [UpperHalfPlane.volume_eq_lintegral, UpperHalfPlane.volume_eq_lintegral, himg,
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsC hfderiv hinjF]
  refine MeasureTheory.setLIntegral_mono' hsC ?_
  rintro _ ⟨τ, -, rfl⟩
  rw [det_toSpanSingleton_restrictScalars, abs_of_nonneg (sq_nonneg _)]
  have hsp := norm_deriv_mul_im_le_im hF hmaps τ
  have hτ_im : 0 < τ.im := τ.im_pos
  have hFτ_im : 0 < (F τ).im := hmaps τ.im_pos
  have hnn : ‖deriv F τ‖ ^ 2 * (1 / (F τ).im) ^ 2 ≤ (1 / τ.im) ^ 2 := by
    have hsq : (‖deriv F τ‖ * τ.im) ^ 2 ≤ (F τ).im ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsp 2
    rw [one_div, one_div, inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hFτ_im),
      ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hτ_im)]
    linarith [mul_pow ‖deriv F τ‖ τ.im 2]
  have hcast : ∀ r : ℝ, 0 < r → (((1 / ‖r‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / r) ^ 2) := by
    intro r hr; rw [← ENNReal.ofReal_coe_nnreal]; simp [Real.nnNorm_of_nonneg hr.le]
  rw [hcast (F τ).im hFτ_im, hcast (τ : ℂ).im hτ_im, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hnn

/-! ### 2. Hyperbolic Area of a Fundamental Half-Strip -/

/-- The fundamental half-strip `{z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}` (`w > 0`, `B > 0`) has
hyperbolic area `w / B`. -/
theorem volume_halfStrip_eq {w B : ℝ} (hw : 0 < w) (hB : 0 < B) :
    MeasureTheory.volume {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} = ENNReal.ofReal (w / B) := by
  have hset : {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} =
      {z : ℍ | z.re ∈ Set.Ioo 0 w ∧ B < z.im} := by
    ext z; simp [Set.mem_Ioo, and_assoc]
  rw [hset, UpperHalfPlane.volume_setOf_re_mem_and_lt_im (Set.Ioo 0 w) hB, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_mul hw.le, div_eq_mul_inv]

/-- Every fundamental half-strip `{z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}` (`w > 0`, `B > 0`)
has finite hyperbolic area. -/
theorem volume_halfStrip_lt_top {w B : ℝ} (hw : 0 < w) (hB : 0 < B) :
    MeasureTheory.volume {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} < ⊤ := by
  rw [volume_halfStrip_eq hw hB]
  exact ENNReal.ofReal_lt_top

/-- The image of a fundamental half-strip under any injective holomorphic map `f : ℍ → ℍ` has
finite hyperbolic area. -/
theorem volume_image_halfStrip_lt_top {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    {w B : ℝ} (hw : 0 < w) (hB : 0 < B)
    (hinj : Set.InjOn f {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}) :
    MeasureTheory.volume (f '' {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im}) < ⊤ := by
  have hopen : IsOpen {z : ℍ | 0 < z.re ∧ z.re < w ∧ B < z.im} :=
    (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
      ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))
  exact (volume_image_le_of_holomorphic_injOn hf hopen.measurableSet hinj).trans_lt
    (volume_halfStrip_lt_top hw hB)

/-! ### 3. Explicit Funnel-to-Annulus Biholomorphism and Covering Map -/

/-- The funnel-to-annulus map `z ↦ exp (-2πi log z / log a)`. For `a > 1` it sends the upper
half-plane onto an annulus and is invariant under scaling by `a`. -/
def funnelToAnnulus (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * Complex.log z / Real.log a)

/-- The defining formula for `funnelToAnnulus`. -/
theorem funnelToAnnulus_def (a : ℝ) (z : ℂ) :
    funnelToAnnulus a z =
      Complex.exp (-2 * Real.pi * Complex.I * Complex.log z / Real.log a) := by
  rw [funnelToAnnulus]

/-- `funnelToAnnulus a 1 = 1`. -/
@[simp]
theorem funnelToAnnulus_one (a : ℝ) : funnelToAnnulus a 1 = 1 := by simp [funnelToAnnulus_def]

/-- `funnelToAnnulus a z` is never zero. -/
@[simp]
theorem funnelToAnnulus_ne_zero (a : ℝ) (z : ℂ) : funnelToAnnulus a z ≠ 0 := by
  rw [funnelToAnnulus_def]; exact Complex.exp_ne_zero _

/-- The principal local inverse `w ↦ exp (i log a log w / (2π))` of `funnelToAnnulus a`. -/
def annulusToFunnel (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * Real.log a * Complex.log w / (2 * Real.pi))

/-- The defining formula for `annulusToFunnel`. -/
theorem annulusToFunnel_def (a : ℝ) (w : ℂ) :
    annulusToFunnel a w =
      Complex.exp (Complex.I * Real.log a * Complex.log w / (2 * Real.pi)) := by
  rw [annulusToFunnel]

/-- `annulusToFunnel a 1 = 1`. -/
@[simp]
theorem annulusToFunnel_one (a : ℝ) : annulusToFunnel a 1 = 1 := by simp [annulusToFunnel_def]

/-- `annulusToFunnel a w` is never zero. -/
@[simp]
theorem annulusToFunnel_ne_zero (a : ℝ) (w : ℂ) : annulusToFunnel a w ≠ 0 := by
  rw [annulusToFunnel_def]; exact Complex.exp_ne_zero _

/-- The derivative of `funnelToAnnulus a` at any point of the open upper half-plane. -/
theorem hasDerivAt_funnelToAnnulus (a : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (funnelToAnnulus a)
      (funnelToAnnulus a z * (-2 * Real.pi * Complex.I * z⁻¹ / Real.log a)) z := by
  have hinner : HasDerivAt (fun ζ : ℂ ↦ -2 * Real.pi * Complex.I * Complex.log ζ / Real.log a)
      (-2 * Real.pi * Complex.I * z⁻¹ / Real.log a) z :=
    ((Complex.hasDerivAt_log (Or.inr hz.ne')).const_mul (-2 * Real.pi * Complex.I)).div_const _
  convert hinner.cexp using 1
  · ext ζ; exact (funnelToAnnulus_def a ζ).symm
  · rw [funnelToAnnulus_def]

/-- `funnelToAnnulus a` is holomorphic on the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_funnelToAnnulus (a : ℝ) :
    DifferentiableOn ℂ (funnelToAnnulus a) {z : ℂ | 0 < z.im} := fun _ hz ↦
  (hasDerivAt_funnelToAnnulus a hz).differentiableAt.differentiableWithinAt

/-- For `a > 1`, `funnelToAnnulus a` has nonvanishing derivative throughout `{z : ℂ | 0 < z.im}`. -/
theorem deriv_funnelToAnnulus_ne_zero {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : 0 < z.im) :
    deriv (funnelToAnnulus a) z ≠ 0 := by
  rw [(hasDerivAt_funnelToAnnulus a hz).deriv]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hlog : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ha).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine mul_ne_zero (funnelToAnnulus_ne_zero a z) (div_ne_zero ?_ hlog)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hpi) Complex.I_ne_zero)
    (inv_ne_zero hz0)

/-- `funnelToAnnulus a` is invariant under multiplication by `a` on `{z : ℂ | 0 < z.im}`. -/
theorem funnelToAnnulus_mul_scaling {a : ℝ} (ha : 1 < a) {z : ℂ} (hz : 0 < z.im) :
    funnelToAnnulus a ((a : ℂ) * z) = funnelToAnnulus a z := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hloga : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ha).ne'
  rw [funnelToAnnulus_def, funnelToAnnulus_def, Complex.log_ofReal_mul ha0 hz0]
  have harg : -2 * Real.pi * Complex.I * ((Real.log a : ℂ) + Complex.log z) / Real.log a =
      -(2 * Real.pi * Complex.I) + -2 * Real.pi * Complex.I * Complex.log z / Real.log a := by
    field_simp; ring
  rw [harg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]

/-- `funnelToAnnulus a` is invariant under every integer power of scaling by `a`. -/
theorem funnelToAnnulus_zpow_mul_scaling {a : ℝ} (ha : 1 < a) (n : ℤ) {z : ℂ} (hz : 0 < z.im) :
    funnelToAnnulus a ((a : ℂ) ^ n * z) = funnelToAnnulus a z := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < ((a : ℂ) ^ (k : ℤ) * z).im := by
      have hcast : (a : ℂ) ^ (k : ℤ) = ((a ^ (k : ℤ) : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.im_ofReal_mul]
      exact mul_pos (zpow_pos ha0 k) hz
    rw [zpow_add_one₀ haC, mul_comm ((a : ℂ) ^ (k : ℤ)), mul_assoc,
      funnelToAnnulus_mul_scaling ha hpos, ih]
  | pred k ih =>
    have hpos : 0 < ((a : ℂ) ^ (-(k : ℤ) - 1) * z).im := by
      have hcast : (a : ℂ) ^ (-(k : ℤ) - 1) = ((a ^ (-(k : ℤ) - 1) : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.im_ofReal_mul]
      exact mul_pos (zpow_pos ha0 _) hz
    have hstep : (a : ℂ) * ((a : ℂ) ^ (-(k : ℤ) - 1) * z) = (a : ℂ) ^ (-(k : ℤ)) * z := by
      rw [← mul_assoc, ← zpow_one_add₀ haC]; ring_nf
    rw [← funnelToAnnulus_mul_scaling ha hpos, hstep, ih]

/-- Two points of the open upper half-plane have the same image under `funnelToAnnulus a` (`a > 1`)
if and only if they lie in the same orbit of the scaling group `⟨z ↦ a · z⟩`. -/
theorem funnelToAnnulus_eq_iff {a : ℝ} (ha : 1 < a) {z₁ z₂ : ℂ}
    (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    funnelToAnnulus a z₁ = funnelToAnnulus a z₂ ↔ ∃ n : ℤ, z₁ = (a : ℂ) ^ n * z₂ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hloga : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ha).ne'
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · intro h
    rw [funnelToAnnulus_def, funnelToAnnulus_def, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    have hlog : Complex.log z₁ = Complex.log z₂ + ((-k : ℤ) : ℂ) * (Real.log a : ℂ) := by
      have hmul := congrArg (fun ξ : ℂ ↦ ξ * ((Real.log a : ℂ) / (-2 * Real.pi * Complex.I))) hk
      have hneg : -(2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [neg_mul]
      have h1 : -2 * Real.pi * Complex.I * Complex.log z₁ / Real.log a *
          (Real.log a / (-2 * Real.pi * Complex.I)) = Complex.log z₁ := by field_simp
      have h2 : (-2 * Real.pi * Complex.I * Complex.log z₂ / Real.log a +
          k * (2 * Real.pi * Complex.I)) * (Real.log a / (-2 * Real.pi * Complex.I)) =
          Complex.log z₂ + ((-k : ℤ) : ℂ) * Real.log a := by
        push_cast; field_simp; ring
      rwa [h1, h2] at hmul
    have hz₁0 : z₁ ≠ 0 := fun h0 ↦ by simp [h0] at hz₁
    have hz₂0 : z₂ ≠ 0 := fun h0 ↦ by simp [h0] at hz₂
    calc z₁ = Complex.exp (Complex.log z₁) := (Complex.exp_log hz₁0).symm
      _ = Complex.exp (Complex.log z₂ + ((-k : ℤ) : ℂ) * Real.log a) := by rw [hlog]
      _ = Complex.exp (((-k : ℤ) : ℂ) * Real.log a) * Complex.exp (Complex.log z₂) := by
        rw [Complex.exp_add, mul_comm]
      _ = (Complex.exp (Real.log a)) ^ (-k : ℤ) * z₂ := by
        rw [exp_intCast_mul, Complex.exp_log hz₂0]
      _ = (a : ℂ) ^ (-k : ℤ) * z₂ := by rw [← Complex.ofReal_exp, Real.exp_log ha0]
  · rintro ⟨n, rfl⟩
    exact funnelToAnnulus_zpow_mul_scaling ha n hz₂

/-- Exact modulus of `funnelToAnnulus a z`: `‖funnelToAnnulus a z‖ = exp (2π arg z / log a)`. -/
@[simp]
theorem norm_funnelToAnnulus (a : ℝ) (z : ℂ) :
    ‖funnelToAnnulus a z‖ = Real.exp (2 * Real.pi * z.arg / Real.log a) := by
  rw [funnelToAnnulus_def, Complex.norm_exp]
  congr 1
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.log_im]
  ring

/-- `annulusToFunnel a` is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_annulusToFunnel (a : ℝ) :
    DifferentiableOn ℂ (annulusToFunnel a) Complex.slitPlane := fun w hw ↦ by
  have hinner : HasDerivAt (fun ζ : ℂ ↦ Complex.I * Real.log a * Complex.log ζ / (2 * Real.pi))
      (Complex.I * Real.log a * w⁻¹ / (2 * Real.pi)) w :=
    ((Complex.hasDerivAt_log hw).const_mul (Complex.I * Real.log a)).div_const (2 * Real.pi : ℂ)
  exact hinner.cexp.differentiableAt.differentiableWithinAt

/-- Imaginary part of the exponent in `annulusToFunnel a w`. -/
private theorem im_exponent_annulusToFunnel (a : ℝ) (w : ℂ) :
    (Complex.I * Real.log a * Complex.log w / (2 * Real.pi)).im =
      Real.log a * Real.log ‖w‖ / (2 * Real.pi) := by
  have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.log_re, zero_mul, one_mul, sub_zero]
  ring

/-- For `ζ : ℂ` with `0 < ζ.im < π`, `Complex.exp ζ` has positive imaginary part, argument `ζ.im`,
and principal logarithm `ζ`. -/
private theorem exp_im_arg_log_of_im_mem {ζ : ℂ} (hpos : 0 < ζ.im) (hlt : ζ.im < Real.pi) :
    0 < (Complex.exp ζ).im ∧ (Complex.exp ζ).arg = ζ.im ∧ Complex.log (Complex.exp ζ) = ζ := by
  have him : 0 < (Complex.exp ζ).im := by
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  have harg : (Complex.exp ζ).arg = ζ.im := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, ← Complex.ofReal_exp]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.exp_pos _) ⟨by linarith [Real.pi_pos], hlt.le⟩
  exact ⟨him, harg, Complex.log_exp (by linarith [Real.pi_pos]) hlt.le⟩

/-- For `a > 1`, `θ₀ ≤ π`, and `w` in the annulus `1 < ‖w‖ < exp (2π θ₀ / log a)`,
`annulusToFunnel a w` lies in the open sector `{z | 0 < z.im ∧ z.arg < θ₀}` and is a right inverse
of `funnelToAnnulus a`. -/
theorem annulusToFunnel_mem_sector_and_rightInv {a θ₀ : ℝ} (ha : 1 < a)
    (hθ₁ : θ₀ ≤ Real.pi) {w : ℂ} (hw₁ : 1 < ‖w‖)
    (hw₂ : ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a)) :
    0 < (annulusToFunnel a w).im ∧ (annulusToFunnel a w).arg < θ₀ ∧
      funnelToAnnulus a (annulusToFunnel a w) = w := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hlogw_lt : Real.log ‖w‖ < 2 * Real.pi * θ₀ / Real.log a := by
    have := Real.log_lt_log (zero_lt_one.trans hw₁) hw₂
    rwa [Real.log_exp] at this
  set ζ : ℂ := Complex.I * Real.log a * Complex.log w / (2 * Real.pi)
  have hζ_im : ζ.im = Real.log a * Real.log ‖w‖ / (2 * Real.pi) :=
    im_exponent_annulusToFunnel a w
  have hζ_pos : 0 < ζ.im := hζ_im ▸ div_pos (mul_pos hloga (Real.log_pos hw₁)) Real.two_pi_pos
  have hζ_lt_θ₀ : ζ.im < θ₀ := by
    rw [hζ_im, div_lt_iff₀ Real.two_pi_pos]
    have h1 : Real.log a * Real.log ‖w‖ < 2 * Real.pi * θ₀ := by
      rwa [lt_div_iff₀ hloga, mul_comm] at hlogw_lt
    linarith
  obtain ⟨him, harg, hlog_exp⟩ := exp_im_arg_log_of_im_mem hζ_pos (hζ_lt_θ₀.trans_le hθ₁)
  have hinv : funnelToAnnulus a (Complex.exp ζ) = w := by
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw₁).ne'
    have hlogaC : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hloga.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [funnelToAnnulus_def, hlog_exp]
    have hcancel : -2 * Real.pi * Complex.I * ζ / Real.log a = Complex.log w := by
      dsimp only [ζ]
      field_simp
      rw [Complex.I_sq]; ring
    rw [hcancel, Complex.exp_log hw0]
  rw [annulusToFunnel_def]
  exact ⟨him, harg ▸ hζ_lt_θ₀, hinv⟩

/-- **Image of an open sector under `funnelToAnnulus`.** For `a > 1` and `θ₀ ≤ π`,
`funnelToAnnulus a` maps the open sector `{z : ℂ | 0 < z.im ∧ z.arg < θ₀}` onto the open annulus
`{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < exp (2π θ₀ / log a)}`. -/
theorem image_funnelToAnnulus_sector {a θ₀ : ℝ} (ha : 1 < a) (hθ₁ : θ₀ ≤ Real.pi) :
    funnelToAnnulus a '' {z : ℂ | 0 < z.im ∧ z.arg < θ₀} =
      {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a)} := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  ext w
  constructor
  · rintro ⟨z, ⟨hz_im, hz_arg⟩, rfl⟩
    have harg_pos : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz_im.le)
      (fun h0 ↦ hz_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2)
    refine ⟨?_, ?_⟩
    · rw [norm_funnelToAnnulus]
      exact Real.one_lt_exp_iff.mpr (div_pos (mul_pos Real.two_pi_pos harg_pos) hloga)
    · rw [norm_funnelToAnnulus]
      exact Real.exp_lt_exp.mpr
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz_arg Real.two_pi_pos) hloga)
  · rintro ⟨hw₁, hw₂⟩
    obtain ⟨him, harg, hinv⟩ := annulusToFunnel_mem_sector_and_rightInv ha hθ₁ hw₁ hw₂
    exact ⟨annulusToFunnel a w, ⟨him, harg⟩, hinv⟩

/-- **Funnel-to-annulus image of the first quadrant.** For `a > 1`, `funnelToAnnulus a` maps the
open first quadrant `{z : ℂ | 0 < z.re ∧ 0 < z.im}` onto the open annulus
`{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < exp (π² / log a)}`. -/
theorem image_funnelToAnnulus_rightQuadrant {a : ℝ} (ha : 1 < a) :
    funnelToAnnulus a '' {z : ℂ | 0 < z.re ∧ 0 < z.im} =
      {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (Real.pi ^ 2 / Real.log a)} := by
  have hquad : {z : ℂ | 0 < z.re ∧ 0 < z.im} = {z : ℂ | 0 < z.im ∧ z.arg < Real.pi / 2} := by
    ext z
    constructor
    · rintro ⟨hre, him⟩; exact ⟨him, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
    · rintro ⟨him, harg⟩
      refine ⟨?_, him⟩
      rcases Complex.arg_lt_pi_div_two_iff.mp harg with hre | him' | hz0
      · exact hre
      · linarith
      · simp [hz0] at him
  have hexp : 2 * Real.pi * (Real.pi / 2) / Real.log a = Real.pi ^ 2 / Real.log a := by ring
  rw [hquad, image_funnelToAnnulus_sector ha (by linarith [Real.pi_pos]), hexp]

/-- Local inverse identity for a shifted branch `w ↦ z₀ * annulusToFunnel a (w / w₀)` centred at
any point `z₀` of the sector `{0 < z.im ∧ z.arg < θ₀}` with `w₀ = funnelToAnnulus a z₀`. -/
private theorem shifted_annulusToFunnel_mem_sector_and_rightInv {a θ₀ : ℝ} (ha : 1 < a)
    (hθ₁ : θ₀ ≤ Real.pi) {z₀ w : ℂ} (hz₀_im : 0 < z₀.im)
    (hw₁ : 1 < ‖w‖) (hw₂ : ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a)) :
    let w₀ := funnelToAnnulus a z₀
    let s := z₀ * annulusToFunnel a (w / w₀)
    0 < s.im ∧ s.arg < θ₀ ∧ funnelToAnnulus a s = w := by
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by simp [h] at hz₀_im
  set w₀ : ℂ := funnelToAnnulus a z₀
  have hw₀_ne : w₀ ≠ 0 := funnelToAnnulus_ne_zero a z₀
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hw₁).ne'
  set u : ℂ := Complex.I * Real.log a * Complex.log (w / w₀) / (2 * Real.pi)
  have hs_eq : z₀ * annulusToFunnel a (w / w₀) = Complex.exp (Complex.log z₀ + u) := by
    rw [annulusToFunnel_def, Complex.exp_add, Complex.exp_log hz₀_ne]
  have hnorm_w₀ : Real.log ‖w₀‖ = 2 * Real.pi * z₀.arg / Real.log a := by
    rw [norm_funnelToAnnulus, Real.log_exp]
  have hsum_im : (Complex.log z₀ + u).im = Real.log a * Real.log ‖w‖ / (2 * Real.pi) := by
    rw [Complex.add_im, Complex.log_im, im_exponent_annulusToFunnel, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hw_ne) (norm_ne_zero_iff.mpr hw₀_ne), hnorm_w₀]
    field_simp [hloga.ne', Real.two_pi_pos.ne']
    ring
  have hlogw_lt : Real.log ‖w‖ < 2 * Real.pi * θ₀ / Real.log a := by
    have := Real.log_lt_log (zero_lt_one.trans hw₁) hw₂
    rwa [Real.log_exp] at this
  have hsum_pos : 0 < (Complex.log z₀ + u).im :=
    hsum_im ▸ div_pos (mul_pos hloga (Real.log_pos hw₁)) Real.two_pi_pos
  have hsum_lt_θ₀ : (Complex.log z₀ + u).im < θ₀ := by
    rw [hsum_im, div_lt_iff₀ Real.two_pi_pos]
    have h1 : Real.log a * Real.log ‖w‖ < 2 * Real.pi * θ₀ := by
      rwa [lt_div_iff₀ hloga, mul_comm] at hlogw_lt
    linarith
  obtain ⟨him, harg, hlog_s⟩ := exp_im_arg_log_of_im_mem hsum_pos (hsum_lt_θ₀.trans_le hθ₁)
  have hinv : funnelToAnnulus a (Complex.exp (Complex.log z₀ + u)) = w := by
    have hlogaC : (Real.log a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hloga.ne'
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [funnelToAnnulus_def, hlog_s]
    have hsplit : -2 * Real.pi * Complex.I * (Complex.log z₀ + u) / Real.log a =
        -2 * Real.pi * Complex.I * Complex.log z₀ / Real.log a + Complex.log (w / w₀) := by
      dsimp only [u]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hsplit, Complex.exp_add, ← funnelToAnnulus_def,
      Complex.exp_log (div_ne_zero hw_ne hw₀_ne)]
    exact mul_div_cancel₀ w hw₀_ne
  dsimp only
  rw [hs_eq]
  exact ⟨him, harg ▸ hsum_lt_θ₀, hinv⟩

/-- **Explicit local holomorphic inverse for `funnelToAnnulus`.** Around every point `w₀` in the
annulus `{w | 1 < ‖w‖ < exp (2π θ₀ / log a)}` and for every branch choice `z₀` in the sector
`{z | 0 < z.im ∧ z.arg < θ₀}` with `funnelToAnnulus a z₀ = w₀`, the map
`s w = z₀ * annulusToFunnel a (w / w₀)` is holomorphic on an open neighbourhood `U` of `w₀`,
takes `w₀` to `z₀`, maps `U` into the sector, and satisfies `funnelToAnnulus a (s w) = w` on `U`. -/
theorem exists_local_holomorphic_inverse_funnelToAnnulus {a θ₀ : ℝ} (ha : 1 < a)
    (hθ₁ : θ₀ ≤ Real.pi) {z₀ : ℂ} (hz₀_im : 0 < z₀.im) (hz₀_arg : z₀.arg < θ₀) :
    ∃ U : Set ℂ, IsOpen U ∧ funnelToAnnulus a z₀ ∈ U ∧
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ s (funnelToAnnulus a z₀) = z₀ ∧
        Set.MapsTo s U {z : ℂ | 0 < z.im ∧ z.arg < θ₀} ∧
        ∀ w ∈ U, funnelToAnnulus a (s w) = w := by
  set w₀ : ℂ := funnelToAnnulus a z₀
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hw₀_ne : w₀ ≠ 0 := funnelToAnnulus_ne_zero a z₀
  have harg_pos : 0 < z₀.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz₀_im.le)
    (fun h ↦ hz₀_im.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  let U : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a) ∧
    w / w₀ ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (Complex.isOpen_slitPlane.preimage (continuous_id.div_const w₀)))
  have hw₀_mem : w₀ ∈ U := by
    refine ⟨?_, ?_, by simp [div_self hw₀_ne]⟩
    · rw [norm_funnelToAnnulus]
      exact Real.one_lt_exp_iff.mpr (div_pos (mul_pos Real.two_pi_pos harg_pos) hloga)
    · rw [norm_funnelToAnnulus]
      exact Real.exp_lt_exp.mpr
        (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz₀_arg Real.two_pi_pos) hloga)
  let s : ℂ → ℂ := fun w ↦ z₀ * annulusToFunnel a (w / w₀)
  have hs_diff : DifferentiableOn ℂ s U :=
    (differentiableOn_const z₀).mul ((differentiableOn_annulusToFunnel a).comp
      (differentiableOn_id.div_const w₀) (fun _ hw ↦ hw.2.2))
  refine ⟨U, hU_open, hw₀_mem, s, hs_diff, by simp [s, div_self hw₀_ne], ?_, ?_⟩
  · intro w hw
    obtain ⟨him, harg, -⟩ :=
      shifted_annulusToFunnel_mem_sector_and_rightInv ha hθ₁ hz₀_im hw.1 hw.2.1
    exact ⟨him, harg⟩
  · intro w hw
    exact (shifted_annulusToFunnel_mem_sector_and_rightInv ha hθ₁ hz₀_im hw.1 hw.2.1).2.2

/-- A continuous real-valued function taking only integer values composes with `round` to a
continuous `ℤ`-valued function. -/
private theorem continuous_round_of_int_valued {X : Type*} [TopologicalSpace X] {r : X → ℝ}
    (hr : Continuous r) (hint : ∀ x, ∃ n : ℤ, r x = n) : Continuous (fun x ↦ round (r x)) := by
  rw [continuous_discrete_rng]
  intro n
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨m, hm⟩ := hint x
  have hmn : m = n := by simpa [hm] using hx
  subst hmn
  have hopen : IsOpen (r ⁻¹' Set.Ioo ((m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2)) :=
    isOpen_Ioo.preimage hr
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
  · change (m : ℝ) - 1 / 2 < r x ∧ r x < (m : ℝ) + 1 / 2
    rw [hm]; constructor <;> linarith
  · intro x' hx'
    obtain ⟨k, hk⟩ := hint x'
    have h1 : m - 1 < k := by
      exact_mod_cast (show ((m - 1 : ℤ) : ℝ) < k by push_cast; linarith [hk ▸ hx'.1])
    have h2 : k < m + 1 := by
      exact_mod_cast (show (k : ℝ) < ((m + 1 : ℤ) : ℝ) by push_cast; linarith [hk ▸ hx'.2])
    have hkm : k = m := by omega
    change round (r x') = m
    rw [hk, hkm, round_intCast]

/-- **Covering map theorem for `funnelToAnnulus`.** For `a > 1` and `θ₀ ≤ π`, the restriction of
`funnelToAnnulus a` from the open sector `{z : ℂ | 0 < z.im ∧ z.arg < θ₀}` to the open annulus
`{w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < exp (2π θ₀ / log a)}` is a covering map with fiber `ℤ` (and hence an
open local homeomorphism). -/
theorem isCoveringMap_funnelToAnnulus_sector {a θ₀ : ℝ} (ha : 1 < a) (hθ₁ : θ₀ ≤ Real.pi) :
    IsCoveringMap (fun z : {z : ℂ | 0 < z.im ∧ z.arg < θ₀} ↦
      (⟨funnelToAnnulus a z.val, by
        have hmem : funnelToAnnulus a z.val ∈
            funnelToAnnulus a '' {z : ℂ | 0 < z.im ∧ z.arg < θ₀} := ⟨z.val, z.property, rfl⟩
        rwa [image_funnelToAnnulus_sector ha hθ₁] at hmem⟩ :
        {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a)})) := by
  let S := {z : ℂ | 0 < z.im ∧ z.arg < θ₀}
  let A := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * Real.pi * θ₀ / Real.log a)}
  let p : S → A := fun z ↦
    ⟨funnelToAnnulus a z.val, by
      have hmem : funnelToAnnulus a z.val ∈ funnelToAnnulus a '' S := ⟨z.val, z.property, rfl⟩
      rwa [image_funnelToAnnulus_sector ha hθ₁] at hmem⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hp_cont : Continuous p :=
    Continuous.subtype_mk (((differentiableOn_funnelToAnnulus a).continuousOn.mono
      fun _ (hz : _ ∈ S) ↦ hz.1).comp_continuous continuous_subtypeVal fun z ↦ z.property) _
  have hlog_ratio : ∀ (n : ℤ) {c : ℂ}, c ≠ 0 →
      (Real.log ‖(a : ℂ) ^ n * c‖ - Real.log ‖c‖) / Real.log a = n := by
    intro n c hc
    rw [norm_mul, norm_zpow, Complex.norm_of_nonneg ha0.le,
      Real.log_mul (zpow_pos ha0 n).ne' (norm_ne_zero_iff.mpr hc), Real.log_zpow]
    field_simp [hloga.ne']; ring
  intro w₀
  have hw₀_ne : w₀.val ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans w₀.property.1).ne'
  obtain ⟨hz₀_im, -, hz₀_inv⟩ :=
    annulusToFunnel_mem_sector_and_rightInv ha hθ₁ w₀.property.1 w₀.property.2
  set z₀ : ℂ := annulusToFunnel a w₀.val
  let U : Set A := {w : A | w.val / w₀.val ∈ Complex.slitPlane}
  have hU_open : IsOpen U :=
    Complex.isOpen_slitPlane.preimage (continuous_subtypeVal.div_const w₀.val)
  have hw₀_U : w₀ ∈ U := by change w₀.val / w₀.val ∈ Complex.slitPlane; simp [div_self hw₀_ne]
  have hpU_open : IsOpen (p ⁻¹' U) := hU_open.preimage hp_cont
  let sC : ℂ → ℂ := fun w ↦ z₀ * annulusToFunnel a (w / w₀.val)
  have hs_spec : ∀ w : U, 0 < (sC w.val.val).im ∧ (sC w.val.val).arg < θ₀ ∧
      funnelToAnnulus a (sC w.val.val) = w.val.val := fun w ↦ by
    simpa only [sC, hz₀_inv] using
      shifted_annulusToFunnel_mem_sector_and_rightInv ha hθ₁ hz₀_im w.val.property.1
        w.val.property.2
  have hsC_cont : Continuous (fun w : U ↦ sC w.val.val) :=
    continuous_const.mul ((differentiableOn_annulusToFunnel a).continuousOn.comp_continuous
      ((continuous_subtypeVal.comp continuous_subtypeVal).div_const _) fun w ↦ w.property)
  let ratio : p ⁻¹' U → ℝ := fun z ↦
    (Real.log ‖z.val.val‖ - Real.log ‖sC (p z.val).val‖) / Real.log a
  have hratio_cont : Continuous ratio := by
    have h1 : Continuous (fun z : p ⁻¹' U ↦ Real.log ‖z.val.val‖) :=
      (continuous_norm.comp (continuous_subtypeVal.comp continuous_subtypeVal)).log fun z ↦
        norm_ne_zero_iff.mpr fun h0 ↦ by
          have hz_im := z.val.property.1; change z.val.val = 0 at h0; simp [h0] at hz_im
    have h2 : Continuous (fun z : p ⁻¹' U ↦ Real.log ‖sC (p z.val).val‖) :=
      (continuous_norm.comp (hsC_cont.comp (Continuous.subtype_mk
        (hp_cont.comp continuous_subtypeVal) fun z ↦ z.property))).log fun z ↦
        norm_ne_zero_iff.mpr fun h0 ↦ by
          have h := (hs_spec ⟨p z.val, z.property⟩).1; change sC (p z.val).val =
            0 at h0; simp [h0] at h
    exact (h1.sub h2).div_const (Real.log a)
  have hratio_int : ∀ z : p ⁻¹' U, ∃ n : ℤ,
      z.val.val = (a : ℂ) ^ n * sC (p z.val).val ∧ ratio z = (n : ℝ) := fun z ↦ by
    have hspec := hs_spec ⟨p z.val, z.property⟩
    obtain ⟨n, hn⟩ := (funnelToAnnulus_eq_iff ha z.val.property.1 hspec.1).mp hspec.2.2.symm
    have hs_ne : sC (p z.val).val ≠ 0 := fun h0 ↦ by simp [h0] at hspec
    exact ⟨n, hn, by dsimp only [ratio]; rw [hn]; exact hlog_ratio n hs_ne⟩
  have hround_cont : Continuous (fun z : p ⁻¹' U ↦ round (ratio z)) :=
    continuous_round_of_int_valued hratio_cont fun z ↦ (hratio_int z).imp fun _ h ↦ h.2
  have hmem_S : ∀ (w : U) (n : ℤ), (a : ℂ) ^ n * sC w.val.val ∈ S := fun w n ↦ by
    have hspec := hs_spec w
    have hcast : (a : ℂ) ^ n = ((a ^ n : ℝ) : ℂ) := by norm_cast
    exact ⟨by rw [hcast, Complex.im_ofReal_mul]; exact mul_pos (zpow_pos ha0 n) hspec.1,
      by rw [hcast, Complex.arg_ofReal_mul (zpow_pos ha0 n) _]; exact hspec.2.1⟩
  have hp_inv : ∀ (w : U) (n : ℤ), p ⟨(a : ℂ) ^ n * sC w.val.val, hmem_S w n⟩ = w.val :=
    fun w n ↦ by
    apply Subtype.ext
    change funnelToAnnulus a ((a : ℂ) ^ n * sC w.val.val) = w.val.val
    rw [funnelToAnnulus_zpow_mul_scaling ha n (hs_spec w).1, (hs_spec w).2.2]
  let toFun : p ⁻¹' U → U × ℤ := fun z ↦ (⟨p z.val, z.property⟩, round (ratio z))
  let invFun : U × ℤ → p ⁻¹' U := fun wn ↦
    ⟨⟨(a : ℂ) ^ wn.2 * sC wn.1.val.val, hmem_S wn.1 wn.2⟩,
      by change p _ ∈ U; rw [hp_inv wn.1 wn.2]; exact wn.1.property⟩
  have hleft : Function.LeftInverse invFun toFun := fun z ↦ by
    obtain ⟨n, hn, hrat⟩ := hratio_int z
    apply Subtype.ext; apply Subtype.ext
    change (a : ℂ) ^ round (ratio z) * sC (p z.val).val = z.val.val
    rw [hrat, round_intCast, ← hn]
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨w, n⟩
    have hspec := hs_spec w
    refine Prod.ext (Subtype.ext (hp_inv w n)) ?_
    have hs_ne : sC w.val.val ≠ 0 := fun h0 ↦ by simp [h0] at hspec
    change round (ratio (invFun (w, n))) = n
    have hrat : ratio (invFun (w, n)) = n := by
      dsimp only [ratio]; rw [hp_inv w n]; exact hlog_ratio n hs_ne
    rw [hrat, round_intCast]
  have hto_cont : Continuous toFun :=
    (Continuous.subtype_mk (hp_cont.comp continuous_subtypeVal) fun z ↦
      z.property).prodMk hround_cont
  have hinv_cont : Continuous invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_of_discreteTopology.comp continuous_snd).mul
        (hsC_cont.comp continuous_fst)) _) _
  have hcov : IsEvenlyCovered p w₀ ℤ :=
    ⟨inferInstance, U, hw₀_U, hU_open, hpU_open,
      ⟨⟨toFun, invFun, hleft, hright⟩, hto_cont, hinv_cont⟩, fun _ ↦ rfl⟩
  exact hcov.to_isEvenlyCovered_preimage

/-! ### 4. Annulus Modulus–Length Bound -/

/-- **Pointwise modulus–length bound along the imaginary axis.** If `M > 0` and a holomorphic map
`f : ℍ → ℍ` conjugates the dilation `z ↦ exp (π / M) · z` to `g ∈ PSL(2, ℝ)`, then for every point
`z` on the imaginary axis (`z.re = 0`), `dist (g • f z) (f z) ≤ π / M`. -/
theorem dist_smul_apply_le_pi_div_modulus_of_re_eq_zero {M : ℝ} (hM : 0 < M)
    {g : PSL(2, ℝ)} {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hequiv : ∀ z : ℍ,
      f (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) =
        g • f z)
    {z : ℍ} (hz : z.re = 0) :
    dist (g • f z) (f z) ≤ Real.pi / M := by
  have hs : 0 < Real.pi / M := div_pos Real.pi_pos hM
  have hdist_dil :
      dist (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) z =
        Real.pi / M := by
    rw [UpperHalfPlane.pslMk_smul]
    have hcosh := Matrix.SpecialLinearGroup.cosh_dist_dilation_smul (Real.pi / M) z
    rw [hz, zero_div, zero_pow two_ne_zero, add_zero, mul_one, add_sub_cancel] at hcosh
    have hle := Real.cosh_le_cosh.mp hcosh.le
    have hge := Real.cosh_le_cosh.mp hcosh.ge
    rw [abs_of_nonneg dist_nonneg, abs_of_pos hs] at hle hge
    exact le_antisymm hle hge
  calc dist (g • f z) (f z)
      = dist (f (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z))
          (f z) := by rw [hequiv z]
    _ ≤ dist (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) z :=
        dist_map_le_of_mdifferentiable hf _ _
    _ = Real.pi / M := hdist_dil

/-- **Annulus modulus–length bound.** If `M > 0` and a holomorphic map `f : ℍ → ℍ` conjugates
the dilation `z ↦ exp (π / M) · z` to `g ∈ PSL(2, ℝ)`, then the translation length
`sInf {dist (g • w) w | w : ℍ}` of `g` is at most `π / M`. -/
theorem translationLength_le_pi_div_modulus {M : ℝ} (hM : 0 < M)
    {g : PSL(2, ℝ)} {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hequiv : ∀ z : ℍ,
      f (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) =
        g • f z) :
    sInf (Set.range fun w : ℍ ↦ dist (g • w) w) ≤ Real.pi / M := by
  have hbdd : BddBelow (Set.range fun w : ℍ ↦ dist (g • w) w) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact dist_nonneg⟩
  exact (csInf_le hbdd ⟨f UpperHalfPlane.I, rfl⟩).trans
    (dist_smul_apply_le_pi_div_modulus_of_re_eq_zero hM hf hequiv UpperHalfPlane.I_re)

/-- **Trace–modulus bound for hyperbolic elements.** Under the hypotheses of
`translationLength_le_pi_div_modulus`, any `SL(2, ℝ)` lift `A` of `g` with `2 ≤ |tr A|` satisfies
`2 * arcosh (|tr A| / 2) ≤ π / M`. -/
theorem two_mul_arcosh_abs_trace_div_two_le_pi_div_modulus {M : ℝ} (hM : 0 < M)
    {A : SL(2, ℝ)} {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hequiv : ∀ z : ℍ,
      f (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) =
        (A : PSL(2, ℝ)) • f z)
    (htr : 2 ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    2 * Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) ≤ Real.pi / M := by
  have hs : 0 < Real.pi / M := div_pos Real.pi_pos hM
  have hdist : dist (A • f UpperHalfPlane.I) (f UpperHalfPlane.I) ≤ Real.pi / M := by
    simpa [UpperHalfPlane.pslMk_smul] using
      dist_smul_apply_le_pi_div_modulus_of_re_eq_zero hM hf hequiv UpperHalfPlane.I_re
  have htr_le := Matrix.SpecialLinearGroup.trace_sq_sub_four_le A (f UpperHalfPlane.I)
  have hcosh_le : Real.cosh (dist (A • f UpperHalfPlane.I) (f UpperHalfPlane.I)) ≤
      Real.cosh (Real.pi / M) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg dist_nonneg, abs_of_pos hs] using hdist)
  have h1 : 1 ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2 := by linarith
  have hcosh_ell : Real.cosh (2 * Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2)) =
      (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 / 2 - 1 := by
    rw [Real.cosh_two_mul, Real.sinh_sq, Real.cosh_arcosh h1, div_pow, sq_abs]
    ring
  have hcosh_bound :
      Real.cosh (2 * Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2)) ≤
        Real.cosh (Real.pi / M) := by
    rw [hcosh_ell]; linarith
  have hnonneg : 0 ≤ 2 * Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) :=
    mul_nonneg zero_le_two (Real.arcosh_nonneg h1)
  have habs := Real.cosh_le_cosh.mp hcosh_bound
  rwa [abs_of_nonneg hnonneg, abs_of_pos hs] at habs

/-- **Non-hyperbolicity from arbitrarily large annulus moduli.** If for every `M > 0` there exists
a holomorphic map `f : ℍ → ℍ` conjugating the dilation `z ↦ exp (π / M) · z` to
`(A : PSL(2, ℝ))`, then `|tr A| ≤ 2`. -/
theorem abs_trace_le_two_of_arbitrary_modulus {A : SL(2, ℝ)}
    (h : ∀ M : ℝ, 0 < M → ∃ f : ℍ → ℍ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      ∀ z : ℍ,
        f (((Matrix.SpecialLinearGroup.dilation (Real.pi / M) : SL(2, ℝ)) : PSL(2, ℝ)) • z) =
          (A : PSL(2, ℝ)) • f z) :
    |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2 := by linarith
  have harc_pos : 0 < Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) := by
    have hne : Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) ≠ 0 := fun h0 ↦ by
      have hc := congrArg Real.cosh h0
      rw [Real.cosh_arcosh h1.le, Real.cosh_zero] at hc
      linarith
    exact lt_of_le_of_ne (Real.arcosh_nonneg h1.le) hne.symm
  set M : ℝ := Real.pi / Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2)
  have hM : 0 < M := div_pos Real.pi_pos harc_pos
  obtain ⟨f, hf, hequiv⟩ := h M hM
  have hle := two_mul_arcosh_abs_trace_div_two_le_pi_div_modulus hM hf hequiv hgt.le
  have hpiM : Real.pi / M = Real.arcosh (|(A : Matrix (Fin 2) (Fin 2) ℝ).trace| / 2) := by
    dsimp only [M]; field_simp [Real.pi_ne_zero]
  rw [hpiM] at hle
  linarith

end Fuchsian
