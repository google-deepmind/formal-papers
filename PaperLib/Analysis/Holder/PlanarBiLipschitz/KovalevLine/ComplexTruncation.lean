/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import TauCeti.Analysis.Complex.Conformal.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Complex
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.ComplexTruncationField
public import PaperLib.Analysis.Holder.PlanarBiLipschitz.KovalevLine.LogStripDecay

/-!
# Complex-plane energy of truncated logarithmic sections

Conformal covariance of the Laplacian reduces the estimate to the real strip energy
identity.

This is a supporting module for L. V. Kovalev, *Sharp distortion growth for bilipschitz
extension of planar maps*, Conform. Geom. Dyn. **16** (2012), 124–131, Theorem 1.2
(doi:10.1090/s1088-4173-2012-00243-3).
-/

public section

open Set Filter Complex Metric MeasureTheory Topology InnerProductSpace
open scoped ContDiff Interval Topology Laplacian
open TauCeti

namespace PaperLib.EuclideanSpace.KovalevLine

/-- The Cartesian strip parametrization and its two coordinate derivatives. -/
private lemma log_strip_coordinate_properties (c : ℝ) :
    let z : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
    (∀ x y, (z x y).re = x) ∧
      MapsTo (Function.uncurry z) (Ioi c ×ˢ (univ : Set ℝ)) {w : ℂ | c < w.re} ∧
      Continuous (Function.uncurry z) ∧
      (∀ x y, HasDerivAt (fun t ↦ z t y) 1 x) ∧
      (∀ x y, HasDerivAt (z x) I y) := by
  let z : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  let W : Set ℂ := {w | c < w.re}
  have hzre (x y : ℝ) : (z x y).re = x := by simp [z, Complex.mul_re]
  have hmap : MapsTo (Function.uncurry z) (Ioi c ×ˢ (univ : Set ℝ)) W := by
    intro p hp
    change c < (z p.1 p.2).re
    rw [hzre]
    exact hp.1
  have hzC : Continuous (Function.uncurry z) := by unfold z Function.uncurry; fun_prop
  have h_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x :=
    by simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
  have hz₁ (x y : ℝ) : HasDerivAt (fun t ↦ z t y) 1 x :=
    (h_ofReal x).add_const ((y : ℂ) * I)
  have hz₂ (x y : ℝ) : HasDerivAt (z x) I y := by
    simpa [z] using ((h_ofReal y).mul_const I).const_add (x : ℂ)
  exact ⟨hzre, hmap, hzC, hz₁, hz₂⟩

/-- Express the Laplacian in the real and imaginary coordinate directions. -/
private lemma log_strip_laplacian_coordinates {u : ℂ → ℝ} {w : ℂ}
    (hD : DifferentiableAt ℝ (fderiv ℝ u) w) (hLap : 0 ≤ Δ u w) :
    0 ≤ fderiv ℝ (fun z ↦ fderiv ℝ u z 1) w 1 +
      fderiv ℝ (fun z ↦ fderiv ℝ u z I) w I := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply Complex.orthonormalBasisOneI hD,
    Fin.sum_univ_two] at hLap
  simpa [Complex.coe_orthonormalBasisOneI] using hLap

/-- A function identically zero near a point has zero value and vertical derivative. -/
private lemma zero_near_value_and_deriv {u : ℂ → ℝ} {w : ℂ}
    (hzero : u =ᶠ[𝓝 w] (fun _ ↦ 0)) :
    u w = 0 ∧ fderiv ℝ u w I = 0 := by
  refine ⟨hzero.eq_of_nhds, ?_⟩
  have hderiv := hzero.fderiv_eq (𝕜 := ℝ)
  simp [hderiv]

/-- First and second directional derivatives retain the required regularity on the strip. -/
private lemma strip_directional_regularity {c : ℝ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u {z : ℂ | c < z.re}) :
    let W : Set ℂ := {z | c < z.re}
    let D₁ : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
    let D₂ : ℂ → ℝ := fun w ↦ fderiv ℝ u w I
    let D₁₁ : ℂ → ℝ := fun w ↦ fderiv ℝ D₁ w 1
    let D₂₂ : ℂ → ℝ := fun w ↦ fderiv ℝ D₂ w I
    ContDiffOn ℝ 1 (fderiv ℝ u) W ∧ ContDiffOn ℝ 1 D₁ W ∧ ContDiffOn ℝ 1 D₂ W ∧
      ContDiffOn ℝ 0 D₁₁ W ∧ ContDiffOn ℝ 0 D₂₂ W := by
  let W : Set ℂ := {z | c < z.re}
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  let D₁ : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
  let D₂ : ℂ → ℝ := fun w ↦ fderiv ℝ u w I
  let D₁₁ : ℂ → ℝ := fun w ↦ fderiv ℝ D₁ w 1
  let D₂₂ : ℂ → ℝ := fun w ↦ fderiv ℝ D₂ w I
  have hD : ContDiffOn ℝ 1 (fderiv ℝ u) W := hu.fderiv_of_isOpen hWo (by norm_num)
  have hD₁ : ContDiffOn ℝ 1 D₁ W := hD.clm_apply contDiffOn_const
  have hD₂ : ContDiffOn ℝ 1 D₂ W := hD.clm_apply contDiffOn_const
  have hD₁₁ : ContDiffOn ℝ 0 D₁₁ W :=
    (hD₁.fderiv_of_isOpen hWo (by norm_num)).clm_apply contDiffOn_const
  have hD₂₂ : ContDiffOn ℝ 0 D₂₂ W :=
    (hD₂.fderiv_of_isOpen hWo (by norm_num)).clm_apply contDiffOn_const
  exact ⟨hD, hD₁, hD₂, hD₁₁, hD₂₂⟩

/-- Apply the assembled energy theorem to a real C² function on a complex
right half-plane. Its coordinate partial derivatives are the actual Fréchet
derivatives in the orthonormal directions 1 and i. -/
theorem log_strip_sq_decay_of_complex {c : ℝ} {G : Set ℂ} {u : ℂ → ℝ}
    (hExp : InjOn Complex.exp G)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | c < z.re})
    (hLap : ∀ z : ℂ, c < z.re → 0 ≤ Δ u z)
    (hB : ∀ z : ℂ, c < z.re → 0 ≤ u z ∧ u z ≤ 1)
    (hzero : ∀ z : ℂ, c < z.re → z ∉ G → u =ᶠ[𝓝 z] (fun _ ↦ 0))
    {b : ℝ} (hb : c < b) :
    Integrable (fun y : ℝ ↦ u ((b : ℂ) + (y : ℂ) * I) ^ 2) ∧
      (∫ y : ℝ, u ((b : ℂ) + (y : ℂ) * I) ^ 2) ≤ (2 * Real.pi) * Real.exp (-(b - c)) := by
  let W : Set ℂ := {z | c < z.re}
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  let z : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) + (y : ℂ) * I
  obtain ⟨hzre, hmap, hzC, hz₁, hz₂⟩ := log_strip_coordinate_properties c
  let D₁ : ℂ → ℝ := fun w ↦ fderiv ℝ u w 1
  let D₂ : ℂ → ℝ := fun w ↦ fderiv ℝ u w I
  let D₁₁ : ℂ → ℝ := fun w ↦ fderiv ℝ D₁ w 1
  let D₂₂ : ℂ → ℝ := fun w ↦ fderiv ℝ D₂ w I
  obtain ⟨hD, hD₁, hD₂, hD₁₁, hD₂₂⟩ := strip_directional_regularity hu
  have hmem (x : ℝ) (hx : c < x) (y : ℝ) : z x y ∈ W := by
    change c < (z x y).re
    rw [show (z x y).re = x from hzre x y]
    exact hx
  have hdU (x : ℝ) (hx : c < x) (y : ℝ) :
      HasFDerivAt u (fderiv ℝ u (z x y)) (z x y) :=
    ((hu.contDiffAt (hWo.mem_nhds (hmem x hx y))).differentiableAt (by norm_num)).hasFDerivAt
  have hd₁ (x : ℝ) (hx : c < x) (y : ℝ) :
      HasFDerivAt D₁ (fderiv ℝ D₁ (z x y)) (z x y) :=
    ((hD₁.contDiffAt (hWo.mem_nhds (hmem x hx y))).differentiableAt (by norm_num)).hasFDerivAt
  have hd₂ (x : ℝ) (hx : c < x) (y : ℝ) :
      HasFDerivAt D₂ (fderiv ℝ D₂ (z x y)) (z x y) :=
    ((hD₂.contDiffAt (hWo.mem_nhds (hmem x hx y))).differentiableAt (by norm_num)).hasFDerivAt
  apply log_strip_sq_decay (G := G) (h := fun x y ↦ u (z x y))
      (hx := fun x y ↦ D₁ (z x y)) (hy := fun x y ↦ D₂ (z x y))
      (hxx := fun x y ↦ D₁₁ (z x y)) (hyy := fun x y ↦ D₂₂ (z x y))
      hExp
      (hu.continuousOn.comp hzC.continuousOn hmap)
      (hD₁.continuousOn.comp hzC.continuousOn hmap)
      (hD₂.continuousOn.comp hzC.continuousOn hmap)
      (hD₁₁.continuousOn.comp hzC.continuousOn hmap)
      (hD₂₂.continuousOn.comp hzC.continuousOn hmap)
      (fun x hx y ↦ by simpa only [Function.comp_def, D₁] using
        (hdU x hx y).comp_hasDerivAt x (hz₁ x y))
      (fun x hx y ↦ by simpa only [Function.comp_def, D₁₁] using
        (hd₁ x hx y).comp_hasDerivAt x (hz₁ x y))
      (fun x hx y ↦ by simpa only [Function.comp_def, D₂] using
        (hdU x hx y).comp_hasDerivAt y (hz₂ x y))
      (fun x hx y ↦ by simpa only [Function.comp_def, D₂₂] using
        (hd₂ x hx y).comp_hasDerivAt y (hz₂ x y))
      (fun x hx y ↦ hB (z x y) (hmem x hx y)) ?_ ?_
      hb
  · intro x hx y
    exact log_strip_laplacian_coordinates
      ((hD.contDiffAt (hWo.mem_nhds (hmem x hx y))).differentiableAt (by norm_num))
      (hLap (z x y) (hmem x hx y))
  · intro x hx y hnonzero
    by_contra hzG
    obtain ⟨hvalue, hvertical⟩ := zero_near_value_and_deriv (hzero (z x y) (hmem x hx y) hzG)
    exact hnonzero.elim (fun h ↦ h hvalue) (fun h ↦ h hvertical)

end PaperLib.EuclideanSpace.KovalevLine
