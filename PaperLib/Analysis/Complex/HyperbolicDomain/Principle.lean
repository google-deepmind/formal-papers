/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HyperbolicDomain
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Covering.Homeomorph

/-!
# Hyperbolic Metric Principle and Closed-Form Evaluations

This module establishes the classical Hyperbolic Metric Principle (weak and strict domain
monotonicity) for curvature-`-1` hyperbolic distances `Complex.domainHyperbolicDist` on planar
hyperbolic domains, together with conformal invariance, hyperbolicity criteria for simply
connected and convex domains, and exact closed-form formulas for
`Real.tanh ((Complex.domainHyperbolicDist D u v).toReal / 2)` on disks and open half-planes
under standard Lean axioms.

## Main declarations

* `Complex.isHyperbolicDomain_of_isSimplyConnected_ne_univ`,
  `Complex.isHyperbolicDomain_ball`, `Complex.isHyperbolicDomain_posIm`,
  `Complex.isHyperbolicDomain_halfPlane`, `Complex.isHyperbolicDomain_rotatedHalfPlane`,
  `Complex.isHyperbolicDomain_of_convex_frontier_nonempty`.
* `Complex.domainHyperbolicDist_biholomorph`,
  `Complex.domainHyperbolicDist_eq_of_conformalMap_ball`,
  `Complex.tanh_half_domainHyperbolicDist_eq_of_conformalMap_ball`.
* `Complex.tanh_half_domainHyperbolicDist_ball_zero_one`,
  `Complex.tanh_half_domainHyperbolicDist_ball`,
  `Complex.tanh_half_domainHyperbolicDist_upperHalfPlane`,
  `Complex.tanh_half_domainHyperbolicDist_rotatedHalfPlane`,
  `Complex.tanh_half_domainHyperbolicDist_halfPlane`,
  `Complex.tanh_half_domainHyperbolicDist_halfPlane_reflection`.
* `Complex.domainHyperbolicDist_le_of_subset_domain`,
  `Complex.domainHyperbolicDist_lt_of_ssubset`.
* Concrete non-degenerate witnesses: `Complex.domainHyperbolicDist_ball_two_lt_ball_one`,
  `Complex.tanh_half_domainHyperbolicDist_upperHalfPlane_I_two_I`.

## References

* S. Nasyrov, *Distortion of the triangular ratio metric under Moebius transformations*,
  arXiv:2605.25779 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

/-! ### Section 1: Hyperbolicity of Simply Connected, Convex, and Model Domains -/

section DomainHyperbolicity

/-- Any open, simply connected proper subset `D ⊂ ℂ` is a hyperbolic domain. -/
theorem isHyperbolicDomain_of_isSimplyConnected_ne_univ {D : Set ℂ} (hDo : IsOpen D)
    (hDsc : IsSimplyConnected D) (hDne : D ≠ Set.univ) : IsHyperbolicDomain D := by
  obtain ⟨f, hfbij, hfdiff, hinvdiff, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hDo hDsc hDne
  have : SimplyConnectedSpace D := hDsc
  have hDc : IsConnected D := isConnected_iff_connectedSpace.mpr inferInstance
  let g : ℂ → ℂ := Function.invFunOn f D
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) D := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hfbij.surjOn hw
    change Function.invFunOn f D (f z) ∈ D
    rwa [hleft hz]
  let e : D ≃ₜ ball (0 : ℂ) 1 := DifferentiableOn.toHomeomorphOfBijOn hfdiff hDo hfbij
  have hcov : IsCoveringMap (hg_maps.restrict g (ball (0 : ℂ) 1) D) := by
    have heq : hg_maps.restrict g (ball (0 : ℂ) 1) D = e.symm := by
      ext w
      exact (DifferentiableOn.toHomeomorphOfBijOn_symm_apply hfdiff hDo hfbij w).symm
    rw [heq]
    exact e.symm.isCoveringMap
  exact ⟨hDo, hDc, g, hg_maps, hinvdiff, hcov⟩

/-- Every open convex nonempty planar set with nonempty frontier is a hyperbolic domain. -/
theorem isHyperbolicDomain_of_convex_frontier_nonempty {D : Set ℂ} (hDo : IsOpen D)
    (hDc : Convex ℝ D) (hDn : D.Nonempty) (hbd : (frontier D).Nonempty) :
    IsHyperbolicDomain D := by
  have hne : D ≠ Set.univ := by
    intro huniv
    rw [huniv, frontier_univ] at hbd
    exact Set.not_nonempty_empty hbd
  exact isHyperbolicDomain_of_isSimplyConnected_ne_univ hDo (hDc.isSimplyConnected hDn) hne

/-- Every open Euclidean disk `Metric.ball z₀ R` (`0 < R`) is a hyperbolic domain. -/
theorem isHyperbolicDomain_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) :
    IsHyperbolicDomain (ball z₀ R) := by
  have hne : ball z₀ R ≠ Set.univ := by
    intro huniv
    have hmem : z₀ + (R : ℂ) ∈ ball z₀ R := huniv ▸ mem_univ _
    simp only [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hR.le] at hmem
    exact lt_irrefl R hmem
  exact isHyperbolicDomain_of_isSimplyConnected_ne_univ isOpen_ball
    ((convex_ball z₀ R).isSimplyConnected ⟨z₀, mem_ball_self hR⟩) hne

/-- The open upper half-plane `{z : ℂ | 0 < z.im}` is a hyperbolic domain. -/
theorem isHyperbolicDomain_posIm : IsHyperbolicDomain {z : ℂ | 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ {z : ℂ | 0 < z.im} := fun z hz w hw a b ha hb hab ↦ by
    simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hz hw ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hne : {z : ℂ | 0 < z.im} ≠ Set.univ := by
    intro huniv
    have h0 : (0 : ℂ) ∈ {z : ℂ | 0 < z.im} := huniv ▸ mem_univ _
    simp at h0
  exact isHyperbolicDomain_of_isSimplyConnected_ne_univ hopen
    (hconv.isSimplyConnected ⟨Complex.I, by simp⟩) hne

/-- Every affine open half-plane `{z : ℂ | 0 < (a * z + b).re}` with `a ≠ 0` is a hyperbolic
domain. -/
theorem isHyperbolicDomain_halfPlane {a b : ℂ} (ha : a ≠ 0) :
    IsHyperbolicDomain {z : ℂ | 0 < (a * z + b).re} := by
  have hopen : IsOpen {z : ℂ | 0 < (a * z + b).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have hconv : Convex ℝ {z : ℂ | 0 < (a * z + b).re} := fun z hz w hw s t hs ht hst ↦ by
    simp only [mem_ofPred_eq] at hz hw ⊢
    have hlin : a * (s • z + t • w) + b =
        (s : ℂ) * (a * z + b) + (t : ℂ) * (a * w + b) := by
      have hstC : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      simp only [Complex.real_smul]
      calc a * ((s : ℂ) * z + (t : ℂ) * w) + b
          = a * ((s : ℂ) * z + (t : ℂ) * w) + ((s : ℂ) + (t : ℂ)) * b := by rw [hstC, one_mul]
        _ = (s : ℂ) * (a * z + b) + (t : ℂ) * (a * w + b) := by ring
    rw [hlin, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
    · nlinarith
  have hnonempty : {z : ℂ | 0 < (a * z + b).re}.Nonempty := by
    refine ⟨a⁻¹ * (1 - b), ?_⟩
    change 0 < (a * (a⁻¹ * (1 - b)) + b).re
    rw [mul_inv_cancel_left₀ ha, sub_add_cancel]
    simp
  have hne : {z : ℂ | 0 < (a * z + b).re} ≠ Set.univ := by
    intro huniv
    have hmem : a⁻¹ * (-b) ∈ {z : ℂ | 0 < (a * z + b).re} := huniv ▸ mem_univ _
    change 0 < (a * (a⁻¹ * (-b)) + b).re at hmem
    rw [mul_inv_cancel_left₀ ha, neg_add_cancel] at hmem
    simp at hmem
  exact isHyperbolicDomain_of_isSimplyConnected_ne_univ hopen
    (hconv.isSimplyConnected hnonempty) hne

/-- For every real angle `θ`, the rotated supporting half-plane
`{z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re}` is a hyperbolic domain. -/
theorem isHyperbolicDomain_rotatedHalfPlane (θ : ℝ) :
    IsHyperbolicDomain {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} := by
  have heq : {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} =
      {z : ℂ | 0 < (-Complex.exp (-Complex.I * θ) * z + 1).re} := by
    ext z
    simp [sub_eq_add_neg, add_comm]
  rw [heq]
  exact isHyperbolicDomain_halfPlane (neg_ne_zero.mpr (Complex.exp_ne_zero _))

end DomainHyperbolicity

/-! ### Section 2: Conformal Invariance and Pushforward to the Unit Disk -/

section ConformalInvariance

/-- **Conformal invariance of the hyperbolic distance**: every biholomorphism `g : D₁ → D₂`
between hyperbolic domains is an exact isometry for `Complex.domainHyperbolicDist`. -/
theorem domainHyperbolicDist_biholomorph {D₁ D₂ : Set ℂ}
    (hD₁ : IsHyperbolicDomain D₁) (hD₂ : IsHyperbolicDomain D₂)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g D₁) (hg_bij : BijOn g D₁ D₂)
    {u v : ℂ} (hu : u ∈ D₁) (hv : v ∈ D₁) :
    domainHyperbolicDist D₂ (g u) (g v) = domainHyperbolicDist D₁ u v := by
  have hle : domainHyperbolicDist D₂ (g u) (g v) ≤ domainHyperbolicDist D₁ u v :=
    domainHyperbolicDist_map_le hD₁.isHyperbolicOpen hD₂.isHyperbolicOpen hg_diff hg_bij.mapsTo hu v
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn g D₁) D₂ := by
    have h := DifferentiableOn.invFunOn hg_diff hD₁.isOpen hg_bij.injOn
    rwa [hg_bij.image_eq] at h
  have hinv_maps : MapsTo (Function.invFunOn g D₁) D₂ D₁ := fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := hg_bij.surjOn hw
    rwa [hg_bij.injOn.leftInvOn_invFunOn hz]
  have hge := domainHyperbolicDist_map_le hD₂.isHyperbolicOpen hD₁.isHyperbolicOpen
    hinv_diff hinv_maps (hg_bij.mapsTo hu) (g v)
  rw [hg_bij.injOn.leftInvOn_invFunOn hu, hg_bij.injOn.leftInvOn_invFunOn hv] at hge
  exact le_antisymm hle hge

/-- For any biholomorphism `f : D → Metric.ball (0 : ℂ) 1` from a hyperbolic domain `D` onto the
unit disk, `domainHyperbolicDist D u v` equals
`ENNReal.ofReal (2 * TauCeti.hyperbolicDist (f u) (f v))`. -/
theorem domainHyperbolicDist_eq_of_conformalMap_ball {D : Set ℂ} (hD : IsHyperbolicDomain D)
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f D) (hf_bij : BijOn f D (ball (0 : ℂ) 1))
    {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    domainHyperbolicDist D u v = ENNReal.ofReal (2 * TauCeti.hyperbolicDist (f u) (f v)) := by
  rw [← domainHyperbolicDist_biholomorph hD isHyperbolicDomain_ball_zero_one hf_diff hf_bij hu hv]
  exact domainHyperbolicDist_ball_zero_one (hf_bij.mapsTo hu) (hf_bij.mapsTo hv)

/-- For any biholomorphism `f : D → Metric.ball (0 : ℂ) 1` from a hyperbolic domain `D` onto the
unit disk, the half-distance hyperbolic tangent equals the pseudo-hyperbolic quotient of `f u`
and `f v`. -/
theorem tanh_half_domainHyperbolicDist_eq_of_conformalMap_ball {D : Set ℂ}
    (hD : IsHyperbolicDomain D) {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f D)
    (hf_bij : BijOn f D (ball (0 : ℂ) 1)) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    Real.tanh ((domainHyperbolicDist D u v).toReal / 2) =
      ‖f u - f v‖ / ‖1 - f u * starRingEnd ℂ (f v)‖ := by
  rw [domainHyperbolicDist_eq_of_conformalMap_ball hD hf_diff hf_bij hu hv]
  have hnn : 0 ≤ 2 * TauCeti.hyperbolicDist (f u) (f v) :=
    mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _)
  rw [ENNReal.toReal_ofReal hnn, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [TauCeti.tanh_hyperbolicDist (mem_ball_zero_iff.mp (hf_bij.mapsTo hu))
    (mem_ball_zero_iff.mp (hf_bij.mapsTo hv))]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, mul_comm (starRingEnd ℂ (f v)) (f u)]

end ConformalInvariance

/-! ### Section 3: Closed-Form Hyperbolic Metric Formulas on Disks and Half-Planes -/

section ClosedForms

/-- Closed-form pseudo-hyperbolic formula on the unit disk `Metric.ball (0 : ℂ) 1`. -/
theorem tanh_half_domainHyperbolicDist_ball_zero_one {u v : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    Real.tanh ((domainHyperbolicDist (ball (0 : ℂ) 1) u v).toReal / 2) =
      ‖u - v‖ / ‖1 - u * starRingEnd ℂ v‖ := by
  simpa using tanh_half_domainHyperbolicDist_eq_of_conformalMap_ball
    isHyperbolicDomain_ball_zero_one differentiableOn_id (bijOn_id (ball (0 : ℂ) 1)) hu hv

/-- Closed-form pseudo-hyperbolic formula on a general Euclidean disk `Metric.ball z₀ R`
(`0 < R`). -/
theorem tanh_half_domainHyperbolicDist_ball {z₀ : ℂ} {R : ℝ} (hR : 0 < R) {u v : ℂ}
    (hu : u ∈ ball z₀ R) (hv : v ∈ ball z₀ R) :
    Real.tanh ((domainHyperbolicDist (ball z₀ R) u v).toReal / 2) =
      R * ‖u - v‖ / ‖(R : ℂ) ^ 2 - (u - z₀) * starRingEnd ℂ (v - z₀)‖ := by
  let f : ℂ → ℂ := fun z ↦ (z - z₀) / (R : ℂ)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hR_norm : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hf_diff : DifferentiableOn ℂ f (ball z₀ R) :=
    (differentiableOn_id.sub (differentiableOn_const z₀)).div_const (R : ℂ)
  have hf_bij : BijOn f (ball z₀ R) (ball (0 : ℂ) 1) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_ball_zero_iff, norm_div, hR_norm, div_lt_one hR]
      simpa [mem_ball, dist_eq_norm] using hz
    · have h1 : z₁ - z₀ = z₂ - z₀ := (div_left_inj₀ hR_ne).mp heq
      linear_combination h1
    · refine ⟨z₀ + (R : ℂ) * w, ?_, by simp [f, mul_div_cancel_left₀ _ hR_ne]⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hR_norm]
      nlinarith [mem_ball_zero_iff.mp hw]
  rw [tanh_half_domainHyperbolicDist_eq_of_conformalMap_ball (isHyperbolicDomain_ball hR)
    hf_diff hf_bij hu hv]
  have hnum : f u - f v = (u - v) / (R : ℂ) := by
    simp only [f]
    ring
  have hden : (1 : ℂ) - f u * starRingEnd ℂ (f v) =
      ((R : ℂ) ^ 2 - (u - z₀) * starRingEnd ℂ (v - z₀)) / (R : ℂ) ^ 2 := by
    simp only [f, map_div₀, Complex.conj_ofReal]
    field_simp [hR_ne]
  rw [hnum, hden, norm_div, norm_div, norm_pow, hR_norm]
  have hR_pos_ne : R ≠ 0 := hR.ne'
  field_simp [hR_pos_ne]

/-- Closed-form pseudo-hyperbolic formula on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
theorem tanh_half_domainHyperbolicDist_upperHalfPlane {u v : ℂ}
    (hu : 0 < u.im) (hv : 0 < v.im) :
    Real.tanh ((domainHyperbolicDist {z : ℂ | 0 < z.im} u v).toReal / 2) =
      ‖u - v‖ / ‖u - starRingEnd ℂ v‖ := by
  let f : ℂ → ℂ := fun z ↦ (z - Complex.I) / (z + Complex.I)
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 < z.im} :=
    TauCeti.differentiableOn_sub_I_div_add_I.mono fun z hz ↦
      TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hf_bij : BijOn f {z : ℂ | 0 < z.im} (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  rw [tanh_half_domainHyperbolicDist_eq_of_conformalMap_ball isHyperbolicDomain_posIm
    hf_diff hf_bij hu hv]
  have hu_ne : u + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hu.le
  have hv_ne : v + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hv.le
  have hv_conj_ne : starRingEnd ℂ v - Complex.I ≠ 0 := by
    intro h
    have h1 : starRingEnd ℂ (v + Complex.I) = 0 := by
      simpa [map_add, Complex.conj_I, sub_eq_add_neg] using h
    exact hv_ne ((map_eq_zero (starRingEnd ℂ)).mp h1)
  have hnum : f u - f v = 2 * Complex.I * (u - v) / ((u + Complex.I) * (v + Complex.I)) :=
    TauCeti.sub_I_div_add_I_sub_sub_I_div_add_I hu_ne hv_ne
  have hden : (1 : ℂ) - f u * starRingEnd ℂ (f v) =
      2 * Complex.I * (starRingEnd ℂ v - u) /
        ((u + Complex.I) * (starRingEnd ℂ v - Complex.I)) := by
    have hfv : starRingEnd ℂ (f v) =
        (starRingEnd ℂ v + Complex.I) / (starRingEnd ℂ v - Complex.I) := by
      simp [f, map_div₀, map_add, Complex.conj_I, sub_eq_add_neg]
    rw [hfv]
    dsimp only [f]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hu_ne hv_conj_ne)]
    congr 1
    ring
  have hnorm_v : ‖starRingEnd ℂ v - Complex.I‖ = ‖v + Complex.I‖ := by
    have h1 : starRingEnd ℂ (v + Complex.I) = starRingEnd ℂ v - Complex.I := by
      simp [map_add, Complex.conj_I, sub_eq_add_neg]
    rw [← h1, Complex.norm_conj]
  have hnorm_sub : ‖starRingEnd ℂ v - u‖ = ‖u - starRingEnd ℂ v‖ := norm_sub_rev _ _
  have hu_norm_ne : ‖u + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hv_norm_ne : ‖v + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have hnorm_num : ‖f u - f v‖ = 2 * ‖u - v‖ / (‖u + Complex.I‖ * ‖v + Complex.I‖) := by
    rw [hnum, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hnorm_den : ‖(1 : ℂ) - f u * starRingEnd ℂ (f v)‖ =
      2 * ‖u - starRingEnd ℂ v‖ / (‖u + Complex.I‖ * ‖v + Complex.I‖) := by
    rw [hden, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      hnorm_sub, hnorm_v]
  rw [hnorm_num, hnorm_den]
  field_simp [hu_norm_ne, hv_norm_ne]

/-- Closed-form pseudo-hyperbolic formula on a general open half-plane
`{z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re}` (`ν ≠ 0`) with inward normal `ν` and boundary
point `p`. -/
theorem tanh_half_domainHyperbolicDist_halfPlane {p ν : ℂ} (hν : ν ≠ 0) {u v : ℂ}
    (hu : 0 < ((u - p) * starRingEnd ℂ ν).re) (hv : 0 < ((v - p) * starRingEnd ℂ ν).re) :
    Real.tanh ((domainHyperbolicDist
      {z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re} u v).toReal / 2) =
      ‖ν‖ * ‖u - v‖ /
        ‖(u - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν)‖ := by
  let H : Set ℂ := {z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re}
  have hH_eq : H = {z : ℂ | 0 < (starRingEnd ℂ ν * z + (-p * starRingEnd ℂ ν)).re} := by
    ext z
    change 0 < ((z - p) * starRingEnd ℂ ν).re ↔
      0 < (starRingEnd ℂ ν * z + (-p * starRingEnd ℂ ν)).re
    have hz_eq : (z - p) * starRingEnd ℂ ν = starRingEnd ℂ ν * z + (-p * starRingEnd ℂ ν) := by ring
    rw [hz_eq]
  have hH_hyp : IsHyperbolicDomain H := by
    rw [hH_eq]
    exact isHyperbolicDomain_halfPlane ((map_ne_zero (starRingEnd ℂ)).mpr hν)
  let g : ℂ → ℂ := fun z ↦ Complex.I * ((z - p) * starRingEnd ℂ ν)
  have hg_im : ∀ z : ℂ, (g z).im = ((z - p) * starRingEnd ℂ ν).re := fun z ↦ by
    simp [g]
  have hνc : starRingEnd ℂ ν ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hν
  have hg_diff : DifferentiableOn ℂ g H :=
    (((differentiableOn_id.sub (differentiableOn_const p)).mul
      (differentiableOn_const (starRingEnd ℂ ν))).const_mul Complex.I)
  have hg_bij : BijOn g H {w : ℂ | 0 < w.im} := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ heq ↦ ?_, fun w hw ↦ ?_⟩
    · change 0 < (g z).im
      rw [hg_im]
      exact hz
    · have h1 := mul_left_cancel₀ Complex.I_ne_zero heq
      have h2 := mul_right_cancel₀ hνc h1
      linear_combination h2
    · refine ⟨p + (-Complex.I * w) / starRingEnd ℂ ν, ?_, ?_⟩
      · have hval : (p + (-Complex.I * w) / starRingEnd ℂ ν - p) * starRingEnd ℂ ν =
            -Complex.I * w := by
          rw [add_sub_cancel_left, div_mul_cancel₀ _ hνc]
        change 0 < ((p + (-Complex.I * w) / starRingEnd ℂ ν - p) * starRingEnd ℂ ν).re
        rw [hval]
        simpa using hw
      · simp only [g, add_sub_cancel_left, div_mul_cancel₀ _ hνc]
        calc Complex.I * (-Complex.I * w) = -(Complex.I * Complex.I) * w := by ring
          _ = w := by simp
  rw [← domainHyperbolicDist_biholomorph hH_hyp isHyperbolicDomain_posIm
    hg_diff hg_bij hu hv]
  rw [tanh_half_domainHyperbolicDist_upperHalfPlane (by rw [hg_im]; exact hu)
    (by rw [hg_im]; exact hv)]
  have hnum : g u - g v = Complex.I * (u - v) * starRingEnd ℂ ν := by
    simp only [g]
    ring
  have hden : g u - starRingEnd ℂ (g v) =
      Complex.I * ((u - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν)) := by
    simp only [g, map_mul, Complex.conj_I]
    ring
  rw [hnum, hden, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
    Complex.norm_conj, mul_comm ‖u - v‖ ‖ν‖]

/-- Reflection form of the closed-form hyperbolic distance on the general open half-plane
`{z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re}` (`ν ≠ 0`): the denominator is the distance from
`u` to the Euclidean reflection of `v` across the boundary line
`{z | ((z - p) * conj ν).re = 0}`. -/
theorem tanh_half_domainHyperbolicDist_halfPlane_reflection {p ν : ℂ} (hν : ν ≠ 0) {u v : ℂ}
    (hu : 0 < ((u - p) * starRingEnd ℂ ν).re) (hv : 0 < ((v - p) * starRingEnd ℂ ν).re) :
    Real.tanh ((domainHyperbolicDist
      {z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re} u v).toReal / 2) =
      ‖u - v‖ /
        ‖u - (v - ((2 * ((v - p) * starRingEnd ℂ ν).re / ‖ν‖ ^ 2 : ℝ) : ℂ) * ν)‖ := by
  rw [tanh_half_domainHyperbolicDist_halfPlane hν hu hv]
  have hν_norm_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  have hν_sq_ne : ((‖ν‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hν_norm_pos.ne')
  have hν_mul : ν * starRingEnd ℂ ν = ((‖ν‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']
    push_cast
    rfl
  have h2re : (((2 * ((v - p) * starRingEnd ℂ ν).re : ℝ) : ℂ)) =
      (v - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν) := by
    rw [Complex.add_conj]
  have halg : (u - (v - ((2 * ((v - p) * starRingEnd ℂ ν).re / ‖ν‖ ^ 2 : ℝ) : ℂ) * ν)) *
      starRingEnd ℂ ν =
      (u - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν) := by
    calc (u - (v - ((2 * ((v - p) * starRingEnd ℂ ν).re / ‖ν‖ ^ 2 : ℝ) : ℂ) * ν)) *
          starRingEnd ℂ ν
        = (u - v) * starRingEnd ℂ ν +
            ((2 * ((v - p) * starRingEnd ℂ ν).re : ℝ) : ℂ) / ((‖ν‖ ^ 2 : ℝ) : ℂ) *
              (ν * starRingEnd ℂ ν) := by
          push_cast
          ring
      _ = (u - v) * starRingEnd ℂ ν + ((2 * ((v - p) * starRingEnd ℂ ν).re : ℝ) : ℂ) := by
          rw [hν_mul, div_mul_cancel₀ _ hν_sq_ne]
      _ = (u - v) * starRingEnd ℂ ν +
            ((v - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν)) := by
          rw [h2re]
      _ = (u - p) * starRingEnd ℂ ν + starRingEnd ℂ ((v - p) * starRingEnd ℂ ν) := by ring
  rw [← halg, norm_mul, Complex.norm_conj]
  have hν_ne : ‖ν‖ ≠ 0 := hν_norm_pos.ne'
  field_simp [hν_ne]

/-- Closed-form pseudo-hyperbolic formula on the rotated unit-disk supporting half-plane
`{z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re}` (`θ : ℝ`). -/
theorem tanh_half_domainHyperbolicDist_rotatedHalfPlane (θ : ℝ) {u v : ℂ}
    (hu : 0 < (1 - Complex.exp (-Complex.I * θ) * u).re)
    (hv : 0 < (1 - Complex.exp (-Complex.I * θ) * v).re) :
    Real.tanh ((domainHyperbolicDist
      {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} u v).toReal / 2) =
      ‖u - v‖ /
        ‖2 - Complex.exp (-Complex.I * θ) * u -
          Complex.exp (Complex.I * θ) * starRingEnd ℂ v‖ := by
  let p : ℂ := Complex.exp (Complex.I * θ)
  let ν : ℂ := -Complex.exp (Complex.I * θ)
  have hconj_exp : starRingEnd ℂ (Complex.exp (Complex.I * θ)) =
      Complex.exp (-Complex.I * θ) := by
    rw [← Complex.exp_conj]
    simp
  have hconj_exp_neg : starRingEnd ℂ (Complex.exp (-Complex.I * θ)) =
      Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_conj]
    simp
  have hexp_mul : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hident : ∀ z : ℂ, (z - p) * starRingEnd ℂ ν =
      1 - Complex.exp (-Complex.I * θ) * z := fun z ↦ by
    simp only [p, ν, map_neg, hconj_exp]
    calc (z - Complex.exp (Complex.I * θ)) * -Complex.exp (-Complex.I * θ)
        = Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) -
            Complex.exp (-Complex.I * θ) * z := by ring
      _ = 1 - Complex.exp (-Complex.I * θ) * z := by rw [hexp_mul]
  have hset : {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} =
      {z : ℂ | 0 < ((z - p) * starRingEnd ℂ ν).re} := by
    ext z
    simp [hident]
  have hν_norm : ‖ν‖ = 1 := by
    simp only [ν, norm_neg]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hν_ne : ν ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  rw [hset, tanh_half_domainHyperbolicDist_halfPlane hν_ne (by simpa [hident] using hu)
    (by simpa [hident] using hv), hν_norm, one_mul]
  congr 2
  rw [hident u, hident v, map_sub, map_one, map_mul, hconj_exp_neg]
  ring

end ClosedForms

/-! ### Section 4: Weak and Strict Hyperbolic Metric Principle -/

section HyperbolicMetricPrinciple

/-- **Weak Hyperbolic Metric Principle**: if `D₁ ⊆ D₂` are hyperbolic domains, then
`domainHyperbolicDist D₂ u v ≤ domainHyperbolicDist D₁ u v` for all `u, v ∈ ℂ`. -/
theorem domainHyperbolicDist_le_of_subset_domain {D₁ D₂ : Set ℂ}
    (hD₁ : IsHyperbolicDomain D₁) (hD₂ : IsHyperbolicDomain D₂) (hsub : D₁ ⊆ D₂) (u v : ℂ) :
    domainHyperbolicDist D₂ u v ≤ domainHyperbolicDist D₁ u v :=
  domainHyperbolicDist_le_of_subset hD₂.isHyperbolicOpen hD₁.isOpen hsub u v

/-- **Strict Hyperbolic Metric Principle**: if `D₁ ⊂ D₂` is a strict inclusion of hyperbolic
domains and `u, v ∈ D₁` are distinct, then
`domainHyperbolicDist D₂ u v < domainHyperbolicDist D₁ u v`. -/
theorem domainHyperbolicDist_lt_of_ssubset {D₁ D₂ : Set ℂ}
    (hD₁ : IsHyperbolicDomain D₁) (hD₂ : IsHyperbolicDomain D₂) (hsub : D₁ ⊂ D₂)
    {u v : ℂ} (hu : u ∈ D₁) (hv : v ∈ D₁) (huv : u ≠ v) :
    domainHyperbolicDist D₂ u v < domainHyperbolicDist D₁ u v := by
  have hle : domainHyperbolicDist D₂ u v ≤ domainHyperbolicDist D₁ u v :=
    domainHyperbolicDist_le_of_subset_domain hD₁ hD₂ hsub.subset u v
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hcc₁ : connectedComponentIn D₁ u = D₁ := hD₁.isPreconnected.connectedComponentIn hu
  have hcc₂ : connectedComponentIn D₂ u = D₂ :=
    hD₂.isPreconnected.connectedComponentIn (hsub.subset hu)
  have hD₁_cc : IsHyperbolicDomain (connectedComponentIn D₁ u) := by
    rw [hcc₁]
    exact hD₁
  have hD₂_cc : IsHyperbolicDomain (connectedComponentIn D₂ u) := by
    rw [hcc₂]
    exact hD₂
  obtain ⟨p₁, hmaps₁, hdiff₁, hcov₁, hp₁0⟩ := exists_isCoveringMap_zero_eq hD₁_cc
    (mem_connectedComponentIn hu)
  obtain ⟨p₂, hmaps₂, hdiff₂, hcov₂, hp₂0⟩ := exists_isCoveringMap_zero_eq hD₂_cc
    (mem_connectedComponentIn (hsub.subset hu))
  have hcc_sub : connectedComponentIn D₁ u ⊆ connectedComponentIn D₂ u := by
    rw [hcc₁, hcc₂]
    exact hsub.subset
  obtain ⟨φ, hφ_diff, hφ_maps, hφ0, hp₂φ⟩ :=
    exists_holomorphic_lift_ball_of_isCoveringMap isOpen_ball hdiff₁ hmaps₁ hcc_sub
      hmaps₂ hdiff₂ hcov₂ (mem_ball_self one_pos) (mem_ball_self one_pos)
      (hp₁0.trans hp₂0.symm)
  have hv_cc₁ : v ∈ connectedComponentIn D₁ u := by rw [hcc₁]; exact hv
  have hv_cc₂ : v ∈ connectedComponentIn D₂ u := by rw [hcc₂]; exact hsub.subset hv
  obtain ⟨w, hw, hp₁w, hdist₁⟩ := exists_hyperbolicDist_eq_domainHyperbolicDist hD₁_cc
    hv_cc₁ hdiff₁ hcov₁ (mem_ball_self one_pos) hp₁0
  have hw0 : (0 : ℂ) ≠ w := fun h0w ↦ huv (hp₁0.symm.trans ((congrArg p₁ h0w).trans hp₁w))
  have hdist₂_le : domainHyperbolicDist D₂ u v ≤
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 (φ w)) := by
    rw [domainHyperbolicDist_eq_iInf_right_of_isCoveringMap hD₂_cc
      hv_cc₂ hdiff₂ hcov₂ (mem_ball_self one_pos) hp₂0]
    exact iInf_le (fun z : {z : ℂ // z ∈ ball (0 : ℂ) 1 ∧ p₂ z = v} ↦
      ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 z.val))
      ⟨φ w, hφ_maps hw, (hp₂φ w hw).trans hp₁w⟩
  have hsp : TauCeti.hyperbolicDist (φ 0) (φ w) ≤ TauCeti.hyperbolicDist 0 w :=
    TauCeti.hyperbolicDist_map_le hφ_diff hφ_maps (mem_ball_self one_pos) hw
  have hge_real : 2 * TauCeti.hyperbolicDist 0 w ≤ 2 * TauCeti.hyperbolicDist 0 (φ w) := by
    have h1 : ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 w) ≤
        ENNReal.ofReal (2 * TauCeti.hyperbolicDist 0 (φ w)) := by
      rw [← hdist₁, ← heq]
      exact hdist₂_le
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by norm_num) (TauCeti.hyperbolicDist_nonneg _ _))).mp h1
  have hhd_eq : TauCeti.hyperbolicDist (φ 0) (φ w) = TauCeti.hyperbolicDist 0 w :=
    le_antisymm hsp (by rw [hφ0]; linarith)
  have hpse_eq : TauCeti.pseudoHyperbolicExpr (φ 0) (φ w) = TauCeti.pseudoHyperbolicExpr 0 w :=
    (TauCeti.pseudoHyperbolicExpr_eq_iff_hyperbolicDist_eq (hφ_maps (mem_ball_self one_pos))
      (hφ_maps hw) (mem_ball_self one_pos) hw).mpr hhd_eq
  have hφ_bij : BijOn φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.bijOn_ball_of_pseudoHyperbolicExpr_map_eq hφ_diff hφ_maps
      (mem_ball_self one_pos) hw hw0 hpse_eq
  obtain ⟨y, hy₂, hy₁⟩ := Set.exists_of_ssubset hsub
  have hy_cc₂ : y ∈ connectedComponentIn D₂ u := by rw [hcc₂]; exact hy₂
  obtain ⟨ζ, hζ, hp₂ζ⟩ := surjective_of_isCoveringMap_ball hD₂_cc.isConnected hcov₂ y hy_cc₂
  obtain ⟨ξ, hξ, hφξ⟩ := hφ_bij.surjOn hζ
  have hy_mem : y ∈ D₁ := by
    have hp₁ξ : p₁ ξ = y := ((hp₂φ ξ hξ).symm.trans (congrArg p₂ hφξ)).trans hp₂ζ
    rw [← hp₁ξ, ← hcc₁]
    exact hmaps₁ hξ
  exact hy₁ hy_mem

end HyperbolicMetricPrinciple

/-! ### Section 5: Non-Degenerate Concrete Witnesses -/

section Witnesses

/-- Concrete witness for the strict Hyperbolic Metric Principle on concentric disks
`Metric.ball (0 : ℂ) 1 ⊂ Metric.ball (0 : ℂ) 2`: the hyperbolic distance between `0` and `1/2`
strictly decreases. -/
theorem domainHyperbolicDist_ball_two_lt_ball_one :
    domainHyperbolicDist (ball (0 : ℂ) 2) 0 (1 / 2 : ℂ) <
      domainHyperbolicDist (ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) := by
  have hssub : ball (0 : ℂ) 1 ⊂ ball (0 : ℂ) 2 := by
    refine ⟨ball_subset_ball (by norm_num), fun h ↦ ?_⟩
    have hmem : (3 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := h (by
      rw [mem_ball_zero_iff]
      norm_num)
    rw [mem_ball_zero_iff] at hmem
    norm_num at hmem
  exact domainHyperbolicDist_lt_of_ssubset (isHyperbolicDomain_ball (by norm_num))
    (isHyperbolicDomain_ball (by norm_num)) hssub
    (mem_ball_self one_pos) (by rw [mem_ball_zero_iff]; norm_num) (by norm_num)

/-- Concrete numerical witness for the upper half-plane hyperbolic distance formula:
`Real.tanh ((domainHyperbolicDist {z : ℂ | 0 < z.im} Complex.I (2 * Complex.I)).toReal / 2)`
equals `1 / 3`. -/
theorem tanh_half_domainHyperbolicDist_upperHalfPlane_I_two_I :
    Real.tanh ((domainHyperbolicDist {z : ℂ | 0 < z.im} Complex.I (2 * Complex.I)).toReal / 2) =
      1 / 3 := by
  rw [tanh_half_domainHyperbolicDist_upperHalfPlane (by simp) (by simp)]
  have h1 : Complex.I - 2 * Complex.I = -Complex.I := by ring
  have h2 : Complex.I - starRingEnd ℂ (2 * Complex.I) = 3 * Complex.I := by
    rw [map_mul, Complex.conj_ofNat, Complex.conj_I]
    ring
  rw [h1, h2, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]

end Witnesses

end Complex
