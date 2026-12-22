/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.Complex.Conformal.EntireInjection
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Classification of Biholomorphic Automorphisms of `ℍ` and `ℂ`

This module supplies two classical automorphism classifications used in Poincaré–Koebe
uniformization of Fuchsian Riemann surfaces:

1. **Automorphisms of the upper half-plane `ℍ`**:
   every biholomorphism `φ : ℍ ≃ₜ ℍ` with holomorphic forward and inverse maps
   (`MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ` and `MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm`) is given by the
   Möbius action `z ↦ g • z` of a unique element `g : PSL(2, ℝ)`.
   The proof conjugates `φ` to a biholomorphism of the open unit disc via the Cayley transform,
   applies `TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`, and explicitly
   exhibits a `GL(2, ℝ)⁺` matrix whose Möbius action agrees with the Cayley-conjugated standard
   disc automorphism.
2. **Fixed-point-free biholomorphisms of `ℂ`**:
   every injective entire function `φ : ℂ → ℂ` with no fixed points is a pure translation
   `z ↦ z + b`, deduced from `Differentiable.exists_eq_mul_add_of_injective`. In particular, any
   pair of holomorphic homeomorphisms of `ℂ` that belong to a freely acting group commute.

## Main declarations

* `Fuchsian.existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane` — every biholomorphism of `ℍ`
  equals `(g • ·)` for a unique `g : PSL(2, ℝ)`.
* `Fuchsian.exists_add_eq_of_mdifferentiable_fixedPointFree_complex` — a fixed-point-free
  biholomorphism of `ℂ` is a translation `z ↦ z + b`.
* `Fuchsian.commute_of_free_biholomorph_complex` — two biholomorphisms of `ℂ` whose non-identity
  combinations are fixed-point-free commute.

## Source correspondence

* Automorphism classification `Aut(ℍ) = PSL(2, ℝ)` and `Aut(ℂ) = Aff(ℂ)` used in uniformization of
  finite-type Fuchsian surfaces.
-/

@[expose] public section

noncomputable section

open Complex Matrix Metric Set Topology UpperHalfPlane
open scoped ComplexConjugate ContDiff Manifold MatrixGroups UpperHalfPlane

namespace Fuchsian

/-! ### 1. Biholomorphic Automorphisms of `ℍ` Equal `PSL(2, ℝ)` -/

/-- Algebraic identity: conjugating the standard unit-disc automorphism
`w ↦ u * ((w - a) / (1 - conj a * w))` (`‖u‖ = 1`, `‖a‖ < 1`) by the Cayley transform produces the
Möbius action of an explicit real matrix in `GL(2, ℝ)⁺`. -/
private theorem exists_psl_smul_eq_cayley_unitDiscStandard (u : Circle) (a : Complex.UnitDisc) :
    ∃ g : PSL(2, ℝ), ∀ τ : ℍ,
      ((g • τ : ℍ) : ℂ) =
        let w : ℂ := ((τ : ℂ) - Complex.I) / ((τ : ℂ) + Complex.I)
        let w' : ℂ := (u : ℂ) * ((w - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * w))
        Complex.I * (1 + w') / (1 - w') := by
  let uC : ℂ := (u : ℂ)
  let ζ : ℂ := Complex.exp (((uC.arg / 2 : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := by
    simpa [ζ] using Complex.norm_exp_ofReal_mul_I (uC.arg / 2)
  have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_norm]; exact one_ne_zero)
  have hu_norm : ‖uC‖ = 1 := by simp [uC]
  have hζ_sq : ζ * ζ = uC := by
    rw [← Complex.exp_add]
    have hsum : ((uC.arg / 2 : ℝ) : ℂ) * Complex.I + ((uC.arg / 2 : ℝ) : ℂ) * Complex.I =
        (uC.arg : ℂ) * Complex.I := by push_cast; ring
    rw [hsum]
    simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I uC
  have hζ_conj : (starRingEnd ℂ) ζ * ζ = 1 := by
    rw [Complex.conj_mul', hζ_norm]
    norm_num
  let p : ℂ := ζ
  let q : ℂ := -ζ * (a : ℂ)
  let a11 : ℝ := (p + q).re
  let a12 : ℝ := (p - q).im
  let a21 : ℝ := -(p + q).im
  let a22 : ℝ := (p - q).re
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![a11, a12], ![a21, a22]]
  have hdet_eq : A.det = 1 - ‖(a : ℂ)‖ ^ 2 := by
    rw [Matrix.det_fin_two]
    have hp_sq : p.re ^ 2 + p.im ^ 2 = 1 := by
      have := Complex.normSq_apply p
      rw [Complex.normSq_eq_norm_sq, show ‖p‖ = 1 from hζ_norm] at this
      linarith
    have hq_sq : q.re ^ 2 + q.im ^ 2 = ‖(a : ℂ)‖ ^ 2 := by
      have := Complex.normSq_apply q
      rw [Complex.normSq_eq_norm_sq, show ‖q‖ = ‖(a : ℂ)‖ by simp [q, hζ_norm]] at this
      linarith
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a11, a12, a21, a22, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hdet_pos : 0 < A.det := by
    rw [hdet_eq]
    have ha1 : ‖(a : ℂ)‖ < 1 := a.norm_lt_one
    nlinarith [norm_nonneg (a : ℂ)]
  let gGL : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet_pos.ne'
  let gPos : GL(2, ℝ)⁺ := ⟨gGL, by simpa [gGL] using hdet_pos⟩
  refine ⟨Matrix.GLPos.toPSL gPos, fun τ ↦ ?_⟩
  rw [Matrix.GLPos.toPSL_smul]
  dsimp only
  have hτ_add : (τ : ℂ) + Complex.I ≠ 0 :=
    TauCeti.add_I_ne_zero_of_im_nonneg τ.im_pos.le
  let w : ℂ := ((τ : ℂ) - Complex.I) / ((τ : ℂ) + Complex.I)
  have hw_lt : ‖w‖ < 1 := by
    have := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo τ.im_pos
    simpa [w, Metric.mem_ball, dist_zero_right] using this
  have hden_w : 1 - (starRingEnd ℂ) (a : ℂ) * w ≠ 0 := by
    intro h0
    have h1 : ‖(starRingEnd ℂ) (a : ℂ) * w‖ = 1 := by
      have : (starRingEnd ℂ) (a : ℂ) * w = 1 := by linear_combination -h0
      rw [this, norm_one]
    have hlt : ‖(starRingEnd ℂ) (a : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖(a : ℂ)‖ * ‖w‖ < 1 * 1 :=
            mul_lt_mul'' a.norm_lt_one hw_lt (norm_nonneg _) (norm_nonneg _)
        _ = 1 := one_mul 1
    linarith
  let w' : ℂ := uC * ((w - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * w))
  have hw'_lt : ‖w'‖ < 1 := by
    have hmb := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one a.norm_lt_one
      (show w ∈ Metric.ball (0 : ℂ) 1 by simpa [Metric.mem_ball, dist_zero_right] using hw_lt)
    rw [Metric.mem_ball, dist_zero_right] at hmb
    simpa [w', norm_mul, hu_norm] using hmb
  have h1_sub_w' : 1 - w' ≠ 0 := by
    intro h0
    have : w' = 1 := by linear_combination -h0
    rw [this, norm_one] at hw'_lt
    exact lt_irrefl 1 hw'_lt
  have hM_den : (starRingEnd ℂ) q * w + (starRingEnd ℂ) p ≠ 0 := by
    have hfac : (starRingEnd ℂ) q * w + (starRingEnd ℂ) p =
        (starRingEnd ℂ) ζ * (1 - (starRingEnd ℂ) (a : ℂ) * w) := by
      simp only [p, q, map_mul, map_neg]; ring
    rw [hfac]
    exact mul_ne_zero ((map_ne_zero _).mpr hζ_ne) hden_w
  have hw'_eq : w' = (p * w + q) / ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p) := by
    have hfac_num : p * w + q = ζ * (w - (a : ℂ)) := by simp only [p, q]; ring
    have hfac_den : (starRingEnd ℂ) q * w + (starRingEnd ℂ) p =
        (starRingEnd ℂ) ζ * (1 - (starRingEnd ℂ) (a : ℂ) * w) := by
      simp only [p, q, map_mul, map_neg]; ring
    rw [hfac_num, hfac_den]
    have hconj_ne : (starRingEnd ℂ) ζ ≠ 0 := (map_ne_zero _).mpr hζ_ne
    dsimp only [w']
    rw [mul_div_assoc', div_eq_div_iff hden_w (mul_ne_zero hconj_ne hden_w)]
    calc uC * (w - (a : ℂ)) * ((starRingEnd ℂ) ζ * (1 - (starRingEnd ℂ) (a : ℂ) * w))
        = (ζ * ζ) * (w - (a : ℂ)) * ((starRingEnd ℂ) ζ * (1 - (starRingEnd ℂ) (a : ℂ) * w)) := by
          rw [hζ_sq]
      _ = ζ * (w - (a : ℂ)) * (1 - (starRingEnd ℂ) (a : ℂ) * w) * ((starRingEnd ℂ) ζ * ζ) := by
          ring
      _ = ζ * (w - (a : ℂ)) * (1 - (starRingEnd ℂ) (a : ℂ) * w) * 1 := by rw [hζ_conj]
      _ = ζ * (w - (a : ℂ)) * (1 - (starRingEnd ℂ) (a : ℂ) * w) := mul_one _
  have hgl_eval : ((gPos • τ : ℍ) : ℂ) =
      ((a11 : ℂ) * (τ : ℂ) + (a12 : ℂ)) / ((a21 : ℂ) * (τ : ℂ) + (a22 : ℂ)) := by
    rw [Subgroup.smul_def, UpperHalfPlane.coe_smul_of_det_pos gPos.property]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gPos, gGL, A]
  have hden_gl : (a21 : ℂ) * (τ : ℂ) + (a22 : ℂ) ≠ 0 := by
    have hne := UpperHalfPlane.denom_ne_zero gPos τ
    simpa [UpperHalfPlane.denom, gPos, gGL, A] using hne
  rw [hgl_eval]
  have ha11 : (2 : ℂ) * (a11 : ℂ) = (p + q) + (starRingEnd ℂ) (p + q) := by
    simpa [a11, mul_comm] using (Complex.add_conj (p + q)).symm
  have ha12 : (2 : ℂ) * Complex.I * (a12 : ℂ) = (p - q) - (starRingEnd ℂ) (p - q) := by
    simpa [a12, mul_comm, mul_left_comm, mul_assoc] using (Complex.sub_conj (p - q)).symm
  have ha21 : (2 : ℂ) * Complex.I * (a21 : ℂ) = -((p + q) - (starRingEnd ℂ) (p + q)) := by
    have hsub := (Complex.sub_conj (p + q)).symm
    push_cast at hsub
    simp only [a21, Complex.ofReal_neg]
    linear_combination -hsub
  have ha22 : (2 : ℂ) * (a22 : ℂ) = (p - q) + (starRingEnd ℂ) (p - q) := by
    simpa [a22, mul_comm] using (Complex.add_conj (p - q)).symm
  change ((a11 : ℂ) * (τ : ℂ) + (a12 : ℂ)) / ((a21 : ℂ) * (τ : ℂ) + (a22 : ℂ)) =
    Complex.I * (1 + w') / (1 - w')
  rw [div_eq_div_iff hden_gl h1_sub_w']
  have h1pw' : 1 + w' = ((p + (starRingEnd ℂ) q) * w + (q + (starRingEnd ℂ) p)) /
      ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p) := by
    rw [hw'_eq, one_add_div hM_den]; ring
  have h1mw' : 1 - w' = (((starRingEnd ℂ) q - p) * w + ((starRingEnd ℂ) p - q)) /
      ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p) := by
    rw [hw'_eq, one_sub_div hM_den]; ring
  rw [h1pw', h1mw']
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2I
  apply mul_right_cancel₀ hM_den
  apply mul_right_cancel₀ hτ_add
  have hnum_id : (2 : ℂ) * Complex.I * ((a11 : ℂ) * (τ : ℂ) + (a12 : ℂ)) =
      Complex.I * ((p + (starRingEnd ℂ) q) * ((τ : ℂ) - Complex.I) +
        (q + (starRingEnd ℂ) p) * ((τ : ℂ) + Complex.I)) := by
    have hconj_add : (starRingEnd ℂ) (p + q) = (starRingEnd ℂ) p + (starRingEnd ℂ) q :=
      map_add _ _ _
    have hconj_sub : (starRingEnd ℂ) (p - q) = (starRingEnd ℂ) p - (starRingEnd ℂ) q :=
      map_sub _ _ _
    rw [hconj_add] at ha11
    rw [hconj_sub] at ha12
    linear_combination Complex.I * (τ : ℂ) * ha11 + ha12 +
      (p - q - (starRingEnd ℂ) p + (starRingEnd ℂ) q) * Complex.I_sq
  have hden_id : (2 : ℂ) * Complex.I * ((a21 : ℂ) * (τ : ℂ) + (a22 : ℂ)) =
      ((starRingEnd ℂ) q - p) * ((τ : ℂ) - Complex.I) +
        ((starRingEnd ℂ) p - q) * ((τ : ℂ) + Complex.I) := by
    have hconj_add : (starRingEnd ℂ) (p + q) = (starRingEnd ℂ) p + (starRingEnd ℂ) q :=
      map_add _ _ _
    have hconj_sub : (starRingEnd ℂ) (p - q) = (starRingEnd ℂ) p - (starRingEnd ℂ) q :=
      map_sub _ _ _
    rw [hconj_add] at ha21
    rw [hconj_sub] at ha22
    linear_combination (τ : ℂ) * ha21 + Complex.I * ha22
  have hw_mul : w * ((τ : ℂ) + Complex.I) = (τ : ℂ) - Complex.I := div_mul_cancel₀ _ hτ_add
  calc (2 : ℂ) * Complex.I *
        (((a11 : ℂ) * (τ : ℂ) + (a12 : ℂ)) *
          ((((starRingEnd ℂ) q - p) * w + ((starRingEnd ℂ) p - q)) /
            ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p))) *
        ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p) * ((τ : ℂ) + Complex.I)
      = (2 * Complex.I * ((a11 : ℂ) * (τ : ℂ) + (a12 : ℂ))) *
          (((starRingEnd ℂ) q - p) * (w * ((τ : ℂ) + Complex.I)) +
            ((starRingEnd ℂ) p - q) * ((τ : ℂ) + Complex.I)) := by
        field_simp
    _ = (Complex.I * ((p + (starRingEnd ℂ) q) * ((τ : ℂ) - Complex.I) +
          (q + (starRingEnd ℂ) p) * ((τ : ℂ) + Complex.I))) *
          (((starRingEnd ℂ) q - p) * ((τ : ℂ) - Complex.I) +
            ((starRingEnd ℂ) p - q) * ((τ : ℂ) + Complex.I)) := by
        rw [hnum_id, hw_mul]
    _ = Complex.I * ((p + (starRingEnd ℂ) q) * (w * ((τ : ℂ) + Complex.I)) +
          (q + (starRingEnd ℂ) p) * ((τ : ℂ) + Complex.I)) *
          ((2 : ℂ) * Complex.I * ((a21 : ℂ) * (τ : ℂ) + (a22 : ℂ))) := by
        rw [hw_mul, hden_id]
    _ = (2 : ℂ) * Complex.I *
        (Complex.I * (((p + (starRingEnd ℂ) q) * w + (q + (starRingEnd ℂ) p)) /
          ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p)) *
          ((a21 : ℂ) * (τ : ℂ) + (a22 : ℂ))) *
        ((starRingEnd ℂ) q * w + (starRingEnd ℂ) p) * ((τ : ℂ) + Complex.I) := by
        field_simp

/-- **Biholomorphic automorphisms of `ℍ` are `PSL(2, ℝ)`.**
Every homeomorphism `φ : ℍ ≃ₜ ℍ` whose forward and inverse maps are holomorphic equals the
Möbius action `z ↦ g • z` of a unique element `g : PSL(2, ℝ)`. -/
theorem existsUnique_psl_smul_eq_of_biholomorph_upperHalfPlane (φ : ℍ ≃ₜ ℍ)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφ_inv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ.symm) :
    ∃! g : PSL(2, ℝ), ∀ z : ℍ, g • z = φ z := by
  let F : ℂ → ℂ := fun ζ ↦ (φ (UpperHalfPlane.ofComplex ζ) : ℂ)
  let G : ℂ → ℂ := fun ζ ↦ (φ.symm (UpperHalfPlane.ofComplex ζ) : ℂ)
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (UpperHalfPlane.mdifferentiable_coe.comp hφ)
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (UpperHalfPlane.mdifferentiable_coe.comp hφ_inv)
  have hF_maps : Set.MapsTo F {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z _ ↦
    (φ (UpperHalfPlane.ofComplex z)).im_pos
  have hG_maps : Set.MapsTo G {z : ℂ | 0 < z.im} {z : ℂ | 0 < z.im} := fun z _ ↦
    (φ.symm (UpperHalfPlane.ofComplex z)).im_pos
  let c : ℂ → ℂ := fun z ↦ (z - Complex.I) / (z + Complex.I)
  let cinv : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
  let fD : ℂ → ℂ := fun w ↦ c (F (cinv w))
  let gD : ℂ → ℂ := fun w ↦ c (G (cinv w))
  have hc_maps : Set.MapsTo c {z : ℂ | 0 < z.im} (Metric.ball (0 : ℂ) 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
  have hcinv_maps : Set.MapsTo cinv (Metric.ball (0 : ℂ) 1) {z : ℂ | 0 < z.im} :=
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo
  have hc_diff : DifferentiableOn ℂ c {z : ℂ | 0 < z.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono fun z (hz : 0 < z.im) ↦ hz.le
  have hcinv_diff : DifferentiableOn ℂ cinv (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    exact (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hw1).differentiableAt.differentiableWithinAt
  have hfD_diff : DifferentiableOn ℂ fD (Metric.ball (0 : ℂ) 1) :=
    hc_diff.comp (hF_diff.comp hcinv_diff hcinv_maps) (hF_maps.comp hcinv_maps)
  have hgD_diff : DifferentiableOn ℂ gD (Metric.ball (0 : ℂ) 1) :=
    hc_diff.comp (hG_diff.comp hcinv_diff hcinv_maps) (hG_maps.comp hcinv_maps)
  have hfD_maps : Set.MapsTo fD (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hc_maps.comp (hF_maps.comp hcinv_maps)
  have hgD_maps : Set.MapsTo gD (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    hc_maps.comp (hG_maps.comp hcinv_maps)
  have hgf : Set.LeftInvOn gD fD (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hz : 0 < (cinv w).im := hcinv_maps hw
    have hFz : 0 < (F (cinv w)).im := hF_maps hz
    have hcinv_c : cinv (c (F (cinv w))) = F (cinv w) :=
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg hFz.le)
    have hGF : G (F (cinv w)) = cinv w := by
      simp only [F, G]
      rw [UpperHalfPlane.ofComplex_apply, φ.symm_apply_apply,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    simp only [gD, fD, hcinv_c, hGF]
    have h1w : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      simp [this] at hw
    dsimp only [c, cinv]
    have hden : Complex.I * (1 + w) / (1 - w) + Complex.I ≠ 0 :=
      TauCeti.add_I_ne_zero_of_im_nonneg hz.le
    field_simp
    ring
  have hfg : Set.RightInvOn gD fD (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hz : 0 < (cinv w).im := hcinv_maps hw
    have hGz : 0 < (G (cinv w)).im := hG_maps hz
    have hcinv_c : cinv (c (G (cinv w))) = G (cinv w) :=
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg hGz.le)
    have hFG : F (G (cinv w)) = cinv w := by
      simp only [F, G]
      rw [UpperHalfPlane.ofComplex_apply, φ.apply_symm_apply,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    simp only [gD, fD, hcinv_c, hFG]
    have h1w : 1 - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      simp [this] at hw
    dsimp only [c, cinv]
    have hden : Complex.I * (1 + w) / (1 - w) + Complex.I ≠ 0 :=
      TauCeti.add_I_ne_zero_of_im_nonneg hz.le
    field_simp
    ring
  obtain ⟨u, a, -, hform⟩ :=
    TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
      hfD_diff hgD_diff hfD_maps hgD_maps hgf hfg
  obtain ⟨g, hg⟩ := exists_psl_smul_eq_cayley_unitDiscStandard u a
  have hact : ∀ z : ℍ, g • z = φ z := fun z ↦ by
    apply UpperHalfPlane.ext
    rw [hg z]
    have hw_ball : c (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hc_maps z.im_pos
    have hw_lt : ‖c (z : ℂ)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
    let wD : Complex.UnitDisc := Complex.UnitDisc.mk (c (z : ℂ)) hw_lt
    have hfD_eq : fD (wD : ℂ) =
        (u : ℂ) * ((c (z : ℂ) - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * c (z : ℂ))) := by
      have := hform wD
      erw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at this
      simpa [wD] using this
    have hcinv_cz : cinv (c (z : ℂ)) = (z : ℂ) :=
      TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le)
    have hfD_val : fD (wD : ℂ) = c (φ z : ℂ) := by
      simp only [fD, wD, Complex.UnitDisc.coe_mk, hcinv_cz, F, UpperHalfPlane.ofComplex_apply]
    have hstep : Complex.I * (1 + fD (wD : ℂ)) / (1 - fD (wD : ℂ)) = (φ z : ℂ) := by
      rw [hfD_val]
      exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub
        (TauCeti.add_I_ne_zero_of_im_nonneg (φ z).im_pos.le)
    dsimp only
    rw [show ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) = c (z : ℂ) from rfl, ← hfD_eq]
    exact hstep
  exact ⟨g, hact, fun g' hg' ↦ eq_of_smul_eq_smul fun z ↦ (hg' z).trans (hact z).symm⟩

/-! ### 2. Fixed-Point-Free Biholomorphisms of `ℂ` Are Translations -/

/-- Every injective holomorphic self-map `φ : ℂ → ℂ` with no fixed points is a pure translation
`z ↦ z + b` with `b ≠ 0`. -/
theorem exists_add_eq_of_mdifferentiable_fixedPointFree_complex {φ : ℂ → ℂ}
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hinj : Function.Injective φ)
    (hfree : ∀ z : ℂ, φ z ≠ z) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ z : ℂ, φ z = z + b := by
  have hdiff : Differentiable ℂ φ := fun z ↦ by
    simpa [mdifferentiableAt_iff_differentiableAt] using hφ z
  obtain ⟨a, b, -, hab⟩ := hdiff.exists_eq_mul_add_of_injective hinj
  have ha1 : a = 1 := by
    by_contra hne
    have hsub : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let z₀ : ℂ := b / (1 - a)
    have hfix : φ z₀ = z₀ := by
      rw [hab z₀]
      dsimp only [z₀]
      field_simp
      ring
    exact hfree z₀ hfix
  refine ⟨b, ?_, fun z ↦ by rw [hab z, ha1, one_mul]⟩
  intro hb0
  exact hfree 0 (by rw [hab 0, ha1, hb0, one_mul, add_zero])

/-- If two biholomorphisms `φ, ψ : ℂ ≃ₜ ℂ` generate a group acting freely on `ℂ` (more weakly,
each of `φ` and `ψ` is either `id` or fixed-point-free), then `φ` and `ψ` commute. -/
theorem commute_of_free_biholomorph_complex {φ ψ : ℂ ≃ₜ ℂ}
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ)
    (hφ_free : (∀ z, φ z = z) ∨ (∀ z, φ z ≠ z))
    (hψ_free : (∀ z, ψ z = z) ∨ (∀ z, ψ z ≠ z)) :
    ∀ z : ℂ, φ (ψ z) = ψ (φ z) := by
  rcases hφ_free with hφ1 | hφf
  · intro z; rw [hφ1, hφ1]
  · rcases hψ_free with hψ1 | hψf
    · intro z; rw [hψ1, hψ1]
    · obtain ⟨b₁, -, hb₁⟩ :=
        exists_add_eq_of_mdifferentiable_fixedPointFree_complex hφ φ.injective hφf
      obtain ⟨b₂, -, hb₂⟩ :=
        exists_add_eq_of_mdifferentiable_fixedPointFree_complex hψ ψ.injective hψf
      intro z; rw [hb₁, hb₂, hb₂, hb₁]; ring

end Fuchsian
