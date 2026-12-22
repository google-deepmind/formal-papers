/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Analysis.Fourier.RadialBessel
import PaperLib.Analysis.Fourier.SphereFourier.Basic

/-!
# Multidimensional Slepian Concentration Kernels and Exact 1D/2D/3D Evaluations

This module defines the multidimensional frequency-domain Slepian reproducing kernel
`MeasureTheory.slepianFreqKernel` and dual spatial-domain kernel `MeasureTheory.slepianSpaceKernel`
on any finite-dimensional real inner product space `E`, establishes their general structural
properties (duality, conjugate symmetry, translation and orthogonal equivariance, direct-sum
factorization, diagonal trace, uniform $L^\infty$ bound, continuity, and $L^2(R \times R)$
Hilbert–Schmidt integrability), and derives exact closed-form kernel and trace formulas in
dimensions $1$, $2$, and $3$ (interval, disk, solid ball, rescaled spatial ball, spherical shell,
unit-sphere Helmholtz surface kernel, cuboid, and equal-volume cylinder).

## Main declarations

* `slepianFreqKernel`, `slepianSpaceKernel`, `slepianSpaceKernel_eq_slepianFreqKernel_swap`,
  `slepianFreqKernel_swap`, `slepianFreqKernel_withLp_prod`, `slepianFreqKernel_self`,
  `integral_slepianFreqKernel_self`, `norm_slepianFreqKernel_le`, `memLp_slepianFreqKernel`.
* `slepianFreqKernel_Icc_eq_sinc`, `slepianFreqKernel_Icc_of_ne`,
  `integral_slepianFreqKernel_Icc_self`, `slepianFreqKernel_fin_one_abs_le_eq`,
  `slepianFreqKernel_closedBall_fin_two`, `integral_slepianFreqKernel_closedBall_fin_two_self`.
* `slepianFreqKernel_closedBall_fin_three_eq_integral`, `slepianFreqKernel_closedBall_fin_three`,
  `integral_closedBall_fin_three_cexp_wavenumber`, `slepianFreqKernel_shell_of_ne`,
  `slepianSphereSurfaceKernel`, `slepianSphereSurfaceKernel_of_ne`,
  `slepianFreqKernel_cuboid_fin_three`, `volume_real_cylinder_eq_closedBall_fin_three`,
  `slepianFreqKernel_cylinder_fin_three_eq_mul`,
  `integral_slepianFreqKernel_cylinder_eq_closedBall_fin_three`.

## References

* Zhongzhichao Wan, Jieao Zhu, Yongli Yan, Linglong Dai, *A General DoF and Pattern Analyzing
  Scheme for Electromagnetic Information Theory*, arXiv:2504.08262 (2025) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section

open Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace MeasureTheory

private lemma norm_cexp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma isFiniteMeasure_restrict_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ ⊤) : IsFiniteMeasure (μ.restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hs.lt_top⟩

private lemma setIntegral_const_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : μ s ≠ ⊤) (c : ℝ) :
    ∫ _x in s, (c : ℂ) ∂μ = ((μ.real s * c : ℝ) : ℂ) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict_of_ne_top hs
  have hcomm := Complex.ofRealCLM.integral_comp_comm (integrable_const c (μ := μ.restrict s))
  change (∫ _x in s, Complex.ofRealCLM c ∂μ) = _
  rw [hcomm, Complex.ofRealCLM_apply, setIntegral_const, smul_eq_mul]

/-! ### Section 1: General Multidimensional Slepian Kernels on Inner Product Spaces -/

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Multidimensional frequency-domain Slepian reproducing kernel
`(2π)^(-dim E) ∫_{k ∈ K} exp(i ⟪k, x - x'⟫) dk` on a finite-dimensional real inner product space. -/
def slepianFreqKernel (K : Set E) (x x' : E) : ℂ :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
    ∫ k in K, Complex.exp (Complex.I * (⟪k, x - x'⟫_ℝ : ℂ))

/-- Unfolding formula for `MeasureTheory.slepianFreqKernel`. -/
theorem slepianFreqKernel_def (K : Set E) (x x' : E) :
    slepianFreqKernel K x x' = (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
      ∫ k in K, Complex.exp (Complex.I * (⟪k, x - x'⟫_ℝ : ℂ)) := by rfl

/-- Dual spatial-domain Slepian kernel `(2π)^(-dim E) ∫_{x ∈ R} exp(-i ⟪x, k - k'⟫) dx`. -/
def slepianSpaceKernel (R : Set E) (k k' : E) : ℂ :=
  (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
    ∫ x in R, Complex.exp (-Complex.I * (⟪x, k - k'⟫_ℝ : ℂ))

/-- Unfolding formula for `MeasureTheory.slepianSpaceKernel`. -/
theorem slepianSpaceKernel_def (R : Set E) (k k' : E) :
    slepianSpaceKernel R k k' = (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) *
      ∫ x in R, Complex.exp (-Complex.I * (⟪x, k - k'⟫_ℝ : ℂ)) := by rfl

@[simp, grind =]
theorem slepianFreqKernel_empty (x x' : E) : slepianFreqKernel (∅ : Set E) x x' = 0 := by
  simp [slepianFreqKernel_def]

/-- The spatial Slepian kernel on the empty set vanishes everywhere. -/
@[grind =]
theorem slepianSpaceKernel_empty (k k' : E) : slepianSpaceKernel (∅ : Set E) k k' = 0 := by
  simp [slepianSpaceKernel_def]

/-- Duality `slepianSpaceKernel R k k' = slepianFreqKernel R k' k` by swapping arguments. -/
@[simp, grind =]
theorem slepianSpaceKernel_eq_slepianFreqKernel_swap (R : Set E) (k k' : E) :
    slepianSpaceKernel R k k' = slepianFreqKernel R k' k := by
  rw [slepianSpaceKernel_def, slepianFreqKernel_def]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← neg_sub k k', inner_neg_right, Complex.ofReal_neg]; congr 1; ring

/-- Difference-only dependence `slepianFreqKernel K x x' = slepianFreqKernel K (x - x') 0`. -/
theorem slepianFreqKernel_eq_sub_zero (K : Set E) (x x' : E) :
    slepianFreqKernel K x x' = slepianFreqKernel K (x - x') 0 := by simp [slepianFreqKernel_def]

/-- Right translation invariance of `slepianFreqKernel`. -/
@[simp, grind =]
theorem slepianFreqKernel_add_right (K : Set E) (x x' v : E) :
    slepianFreqKernel K (x + v) (x' + v) = slepianFreqKernel K x x' := by
  rw [slepianFreqKernel_def, slepianFreqKernel_def, add_sub_add_right_eq_sub]

/-- Left translation invariance of `slepianFreqKernel`. -/
@[simp, grind =]
theorem slepianFreqKernel_add_left (K : Set E) (x x' v : E) :
    slepianFreqKernel K (v + x) (v + x') = slepianFreqKernel K x x' := by
  rw [slepianFreqKernel_def, slepianFreqKernel_def, add_sub_add_left_eq_sub]

/-- **Hermitian conjugate symmetry**: swapping `x` and `x'` conjugates `slepianFreqKernel`. -/
theorem slepianFreqKernel_swap (K : Set E) (x x' : E) :
    slepianFreqKernel K x' x = starRingEnd ℂ (slepianFreqKernel K x x') := by
  rw [slepianFreqKernel_def, slepianFreqKernel_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [← Complex.exp_conj, ← neg_sub x x', inner_neg_right, Complex.ofReal_neg]
  congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- The character `k ↦ exp(i ⟪k, v⟫)` is integrable on every finite-volume set `K`. -/
theorem integrableOn_cexp_inner_of_volume_ne_top {K : Set E} (hK : volume K ≠ ⊤) (v : E) :
    IntegrableOn (fun k : E ↦ Complex.exp (Complex.I * (⟪k, v⟫_ℝ : ℂ))) K volume := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_of_ne_top hK
  exact Integrable.of_bound (by fun_prop) 1
    (Eventually.of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le)

/-- **Diagonal evaluation**: for `volume K ≠ ⊤`, `slepianFreqKernel K x x = (2π)^(-dim E) * |K|`. -/
theorem slepianFreqKernel_self {K : Set E} (hK : volume K ≠ ⊤) (x : E) :
    slepianFreqKernel K x x =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real K : ℝ) : ℂ) := by
  rw [slepianFreqKernel_def, sub_self]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  change _ * ∫ _k in K, ((1 : ℝ) : ℂ) = _
  rw [setIntegral_const_ofReal hK 1, mul_one, Complex.ofReal_mul]

/-- **Diagonal trace identity** for finite-volume regions `R` and `K` in `E`. -/
theorem integral_slepianFreqKernel_self {R K : Set E} (hR : volume R ≠ ⊤) (hK : volume K ≠ ⊤) :
    ∫ x in R, slepianFreqKernel K x x =
      (((2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real R * volume.real K : ℝ) : ℂ) := by
  simp_rw [slepianFreqKernel_self hK]; rw [setIntegral_const_ofReal hR]; congr 1; ring

/-- **Uniform pointwise bound** on `slepianFreqKernel K x x'` for `volume K ≠ ⊤`. -/
theorem norm_slepianFreqKernel_le {K : Set E} (hK : volume K ≠ ⊤) (x x' : E) :
    ‖slepianFreqKernel K x x'‖ ≤ (2 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real K := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_of_ne_top hK
  have hpos : 0 ≤ (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) := by positivity
  rw [slepianFreqKernel_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans ?_) hpos
  refine (integral_mono (integrableOn_cexp_inner_of_volume_ne_top hK (x - x')).norm
    (integrable_const (1 : ℝ)) fun _ ↦ (norm_cexp_I_mul_ofReal _).le).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- **Joint continuity** of `(x, x') ↦ slepianFreqKernel K x x'` on `E × E`. -/
@[fun_prop]
theorem continuous_slepianFreqKernel (K : Set E) :
    Continuous (fun p : E × E ↦ slepianFreqKernel K p.1 p.2) := by
  by_cases hK : volume K = ⊤
  · have hzero : (fun p : E × E ↦ slepianFreqKernel K p.1 p.2) = 0 := by
      ext p; rw [Pi.zero_apply, slepianFreqKernel_def, integral_undef, mul_zero]; intro hint
      have hfin := hint.hasFiniteIntegral; rw [HasFiniteIntegral] at hfin
      have heq : (fun a : E ↦ ‖Complex.exp (Complex.I * (⟪a, p.1 - p.2⟫_ℝ : ℂ))‖ₑ) = fun _ ↦ 1 := by
        ext a; rw [← ofReal_norm, norm_cexp_I_mul_ofReal, ENNReal.ofReal_one]
      rw [heq, lintegral_const, one_mul, Measure.restrict_apply_univ, hK] at hfin
      exact lt_irrefl ⊤ hfin
    rw [hzero]; exact continuous_zero
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict_of_ne_top hK
    exact continuous_const.mul (continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun _ ↦ by fun_prop) (fun _ ↦ Eventually.of_forall fun _ ↦ (norm_cexp_I_mul_ofReal _).le)
      (integrable_const 1) (Eventually.of_forall fun _ ↦ by fun_prop))

/-- **Hilbert–Schmidt square-integrability** on `(volume.restrict R).prod (volume.restrict R)`
when `volume R ≠ ⊤` and `volume K ≠ ⊤`. -/
theorem memLp_slepianFreqKernel {R K : Set E} (hR : volume R ≠ ⊤) (hK : volume K ≠ ⊤) :
    MemLp (fun p : E × E ↦ slepianFreqKernel K p.1 p.2) 2
      ((volume.restrict R).prod (volume.restrict R)) := by
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict_of_ne_top hR
  exact MemLp.of_bound (continuous_slepianFreqKernel K).aestronglyMeasurable
    ((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * volume.real K)
    (Eventually.of_forall fun p ↦ norm_slepianFreqKernel_le hK p.1 p.2)
end General

section IsometryAndProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **Linear-isometry preimage equivariance** along `U : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =]
theorem slepianFreqKernel_preimage_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (K' : Set F) (x x' : E) :
    slepianFreqKernel (U ⁻¹' K') x x' = slepianFreqKernel K' (U x) (U x') := by
  rw [slepianFreqKernel_def, slepianFreqKernel_def, U.toLinearEquiv.finrank_eq]; congr 1
  rw [← U.measurePreserving.setIntegral_preimage_emb U.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_); dsimp only
  rw [← map_sub, U.inner_map_map]

/-- **Linear-isometry image equivariance** along `U : E ≃ₗᵢ[ℝ] F`. -/
@[simp, grind =]
theorem slepianFreqKernel_image_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] F) (K : Set E) (x x' : E) :
    slepianFreqKernel (U '' K) (U x) (U x') = slepianFreqKernel K x x' := by
  rw [← slepianFreqKernel_preimage_linearIsometryEquiv U (U '' K) x x', U.injective.preimage_image]

/-- Orthogonal symmetry invariance when `U '' K = K` (`U : E ≃ₗᵢ[ℝ] E`). -/
theorem slepianFreqKernel_map_linearIsometryEquiv_of_image_eq (U : E ≃ₗᵢ[ℝ] E) {K : Set E}
    (hK : U '' K = K) (x x' : E) :
    slepianFreqKernel K (U x) (U x') = slepianFreqKernel K x x' := by
  conv_lhs => rw [← hK]; exact slepianFreqKernel_image_linearIsometryEquiv U K x x'

/-- **Orthogonal direct-sum factorization** on `WithLp 2 (E × F)` over `K₁ ×ˢ K₂`. -/
theorem slepianFreqKernel_withLp_prod (K₁ : Set E) (K₂ : Set F) (x x' : WithLp 2 (E × F)) :
    slepianFreqKernel (WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂)) x x' =
      slepianFreqKernel K₁ x.fst x'.fst * slepianFreqKernel K₂ x.snd x'.snd := by
  have hpref : (2 * π) ^ (-(Module.finrank ℝ (WithLp 2 (E × F)) : ℝ)) =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * (2 * π) ^ (-(Module.finrank ℝ F : ℝ)) := by
    rw [(WithLp.linearEquiv 2 ℝ (E × F)).finrank_eq, Module.finrank_prod, Nat.cast_add, neg_add,
      Real.rpow_add Real.two_pi_pos]
  rw [slepianFreqKernel_def, slepianFreqKernel_def, slepianFreqKernel_def, hpref]
  have hint_emb := (WithLp.volume_preserving_toLp E F).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (E × F)).measurableEmbedding
    (fun k : WithLp 2 (E × F) ↦ Complex.exp (Complex.I * (⟪k, x - x'⟫_ℝ : ℂ)))
    (WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂))
  change _ * ∫ k in WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂), _ = _; rw [← hint_emb]
  have hpre : (@WithLp.toLp 2 (E × F)) ⁻¹' (WithLp.ofLp ⁻¹' (K₁ ×ˢ K₂)) = K₁ ×ˢ K₂ := rfl
  let f₁ : E → ℂ := fun k₁ ↦ Complex.exp (Complex.I * (⟪k₁, x.fst - x'.fst⟫_ℝ : ℂ))
  let f₂ : F → ℂ := fun k₂ ↦ Complex.exp (Complex.I * (⟪k₂, x.snd - x'.snd⟫_ℝ : ℂ))
  have hsplit : (fun p : E × F ↦ Complex.exp (Complex.I * (⟪WithLp.toLp 2 p, x - x'⟫_ℝ : ℂ))) =
      fun p : E × F ↦ f₁ p.1 * f₂ p.2 := by
    ext p; rw [WithLp.prod_inner_apply]
    change Complex.exp
        (Complex.I * ((⟪p.1, x.fst - x'.fst⟫_ℝ + ⟪p.2, x.snd - x'.snd⟫_ℝ : ℝ) : ℂ)) =
      f₁ p.1 * f₂ p.2
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [hpre, hsplit, Measure.volume_eq_prod, setIntegral_prod_mul f₁ f₂ K₁ K₂]; push_cast; ring
end IsometryAndProduct

/-! ### Section 2: One-Dimensional Symmetric Interval Kernel (`ℝ` and `EuclideanSpace ℝ (Fin 1)`) -/

section OneDim

private lemma integral_neg_to_pos_cos_mul {Ω s : ℝ} (hs : s ≠ 0) :
    ∫ ω in (-Ω)..Ω, Real.cos (ω * s) = 2 * Real.sin (Ω * s) / s := by
  have hd : ∀ ω ∈ uIcc (-Ω) Ω,
      HasDerivAt (fun u : ℝ ↦ Real.sin (u * s) / s) (Real.cos (ω * s)) ω := fun ω _ ↦
    ((((hasDerivAt_id' ω).mul_const s).sin).div_const s).congr_deriv
      (by rw [one_mul, mul_div_cancel_right₀ _ hs])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) (-Ω) Ω), neg_mul, Real.sin_neg]; ring

private lemma integral_neg_to_pos_sin_mul (Ω s : ℝ) : ∫ ω in (-Ω)..Ω, Real.sin (ω * s) = 0 := by
  by_cases hs : s = 0
  · simp [hs]
  · have hd : ∀ ω ∈ uIcc (-Ω) Ω,
        HasDerivAt (fun u : ℝ ↦ -Real.cos (u * s) / s) (Real.sin (ω * s)) ω := fun ω _ ↦
      (((((hasDerivAt_id' ω).mul_const s).cos).neg).div_const s).congr_deriv (by field_simp [hs])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) (-Ω) Ω), neg_mul, Real.cos_neg, sub_self]

/-- Exact evaluation `(2π)⁻¹ ∫_{ω ∈ [-Ω, Ω]} exp(i ω (t - t')) dω = (Ω / π) sinc(Ω (t - t'))`
for `0 ≤ Ω`. -/
theorem integral_Icc_cexp_eq_sinc {Ω : ℝ} (hΩ : 0 ≤ Ω) (t t' : ℝ) :
    ((2 * Real.pi)⁻¹ : ℂ) *
        (∫ ω in Set.Icc (-Ω) Ω, Complex.exp (Complex.I * (ω : ℂ) * ((t - t' : ℝ) : ℂ))) =
      ((Ω / Real.pi * Real.sinc (Ω * (t - t')) : ℝ) : ℂ) := by
  set s : ℝ := t - t'
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -Ω ≤ Ω)]
  rcases hΩ.eq_or_lt with rfl | hΩ_pos
  · simp
  by_cases hs : s = 0
  · simp only [hs, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Real.sinc_zero, mul_one,
      Complex.real_smul]; push_cast; field_simp [Real.pi_ne_zero]
  · have heuler : (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) =
        fun ω : ℝ ↦ (Real.cos (ω * s) : ℂ) + (Real.sin (ω * s) : ℂ) * Complex.I := funext fun ω ↦ by
      rw [show Complex.I * (ω : ℂ) * (s : ℂ) = ((ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    rw [heuler, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) (-Ω) Ω)
        (Continuous.intervalIntegrable (by fun_prop) (-Ω) Ω),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_neg_to_pos_cos_mul hs,
      integral_neg_to_pos_sin_mul, Complex.ofReal_zero, zero_mul, add_zero,
      Real.sinc_of_ne_zero (mul_ne_zero hΩ_pos.ne' hs)]
    push_cast; field_simp [Real.pi_ne_zero, hΩ_pos.ne', hs]

/-- **1D Slepian kernel exact `sinc` formula** on `ℝ` (`0 ≤ Ω`). -/
theorem slepianFreqKernel_Icc_eq_sinc {Ω : ℝ} (hΩ : 0 ≤ Ω) (t t' : ℝ) :
    slepianFreqKernel (Set.Icc (-Ω) Ω) t t' =
      ((Ω / Real.pi * Real.sinc (Ω * (t - t')) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_def, Module.finrank_self, Nat.cast_one, Real.rpow_neg_one,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  refine Eq.trans ?_ (integral_Icc_cexp_eq_sinc hΩ t t'); congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [RCLike.inner_apply]; simp only [starRingEnd_apply, star_trivial]
  congr 1; push_cast; ring

/-- **1D Slepian kernel off-diagonal formula** on `ℝ` (`0 ≤ Ω`, `t ≠ t'`). -/
theorem slepianFreqKernel_Icc_of_ne {Ω : ℝ} (hΩ : 0 ≤ Ω) {t t' : ℝ} (htt' : t ≠ t') :
    slepianFreqKernel (Set.Icc (-Ω) Ω) t t' =
      ((Real.sin (Ω * (t - t')) / (Real.pi * (t - t')) : ℝ) : ℂ) := by
  have hs : t - t' ≠ 0 := sub_ne_zero.mpr htt'
  rw [slepianFreqKernel_Icc_eq_sinc hΩ]; congr 1
  rcases hΩ.eq_or_lt with rfl | hΩ_pos
  · simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hΩ_pos.ne' hs)]
    field_simp [Real.pi_ne_zero, hΩ_pos.ne', hs]

/-- **1D Slepian kernel diagonal evaluation** on `ℝ` (`0 ≤ Ω`). -/
theorem slepianFreqKernel_Icc_self {Ω : ℝ} (hΩ : 0 ≤ Ω) (t : ℝ) :
    slepianFreqKernel (Set.Icc (-Ω) Ω) t t = ((Ω / Real.pi : ℝ) : ℂ) := by
  rw [slepianFreqKernel_Icc_eq_sinc hΩ, sub_self, mul_zero, Real.sinc_zero, mul_one]

/-- **1D Slepian trace formula** over `[-T, T]` (`0 ≤ Ω`, `0 ≤ T`). -/
theorem integral_slepianFreqKernel_Icc_self {Ω T : ℝ} (hΩ : 0 ≤ Ω) (hT : 0 ≤ T) :
    ∫ t in Set.Icc (-T) T, slepianFreqKernel (Set.Icc (-Ω) Ω) t t =
      ((2 * Ω * T / Real.pi : ℝ) : ℂ) := by
  simp_rw [slepianFreqKernel_Icc_self hΩ]
  rw [setIntegral_const_ofReal measure_Icc_lt_top.ne, Measure.real, Real.volume_Icc,
    sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by linarith)]; congr 1; ring

private def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]

/-- Bridge identifying `slepianFreqKernel` on `EuclideanSpace ℝ (Fin 1)` for `{k | |k 0| ≤ Ω}`
with `slepianFreqKernel (Set.Icc (-Ω) Ω)` on `ℝ`. -/
theorem slepianFreqKernel_fin_one_abs_le_eq (Ω : ℝ) (x x' : EuclideanSpace ℝ (Fin 1)) :
    slepianFreqKernel {k : EuclideanSpace ℝ (Fin 1) | |k 0| ≤ Ω} x x' =
      slepianFreqKernel (Set.Icc (-Ω) Ω) (x 0) (x' 0) := by
  have hset : {k : EuclideanSpace ℝ (Fin 1) | |k 0| ≤ Ω} = euclideanFinOneEquiv ⁻¹' Icc (-Ω) Ω := by
    ext k; exact abs_le (a := k 0) (b := Ω)
  rw [hset, slepianFreqKernel_preimage_linearIsometryEquiv]; rfl

/-- Exact `sinc` formula for `slepianFreqKernel` on `EuclideanSpace ℝ (Fin 1)` (`0 ≤ Ω`). -/
theorem slepianFreqKernel_fin_one_abs_le_eq_sinc {Ω : ℝ} (hΩ : 0 ≤ Ω)
    (x x' : EuclideanSpace ℝ (Fin 1)) :
    slepianFreqKernel {k : EuclideanSpace ℝ (Fin 1) | |k 0| ≤ Ω} x x' =
      ((Ω / Real.pi * Real.sinc (Ω * (x 0 - x' 0)) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_fin_one_abs_le_eq, slepianFreqKernel_Icc_eq_sinc hΩ]

/-- Off-diagonal formula on `EuclideanSpace ℝ (Fin 1)` (`0 ≤ Ω`, `x ≠ x'`). -/
theorem slepianFreqKernel_fin_one_abs_le_of_ne {Ω : ℝ} (hΩ : 0 ≤ Ω)
    {x x' : EuclideanSpace ℝ (Fin 1)} (hxx' : x ≠ x') :
    slepianFreqKernel {k : EuclideanSpace ℝ (Fin 1) | |k 0| ≤ Ω} x x' =
      ((Real.sin (Ω * (x 0 - x' 0)) / (Real.pi * (x 0 - x' 0)) : ℝ) : ℂ) := by
  have hx0 : x 0 ≠ x' 0 := fun h0 ↦ hxx' (by ext i; fin_cases i; exact h0)
  rw [slepianFreqKernel_fin_one_abs_le_eq, slepianFreqKernel_Icc_of_ne hΩ hx0]

/-- Non-vacuity and sign-change benchmark for the 1D Slepian kernel on `[-π, π]`. -/
theorem slepianFreqKernel_Icc_pi_benchmarks :
    slepianFreqKernel (Set.Icc (-Real.pi) Real.pi) (0 : ℝ) 0 = 1 ∧
      slepianFreqKernel (Set.Icc (-Real.pi) Real.pi) (1 : ℝ) 0 = 0 ∧
      (slepianFreqKernel (Set.Icc (-Real.pi) Real.pi) (3 / 2 : ℝ) 0).re < 0 := by
  have hpi : 0 ≤ π := Real.pi_pos.le
  refine ⟨by rw [slepianFreqKernel_Icc_self hpi, div_self Real.pi_ne_zero, Complex.ofReal_one],
    by rw [slepianFreqKernel_Icc_of_ne hpi one_ne_zero, sub_zero, mul_one, Real.sin_pi, zero_div,
      Complex.ofReal_zero], ?_⟩
  rw [slepianFreqKernel_Icc_of_ne hpi (by norm_num), sub_zero, Complex.ofReal_re,
    show π * (3 / 2 : ℝ) = π + π / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
end OneDim

/-! ### Section 3: Two-Dimensional Disk Kernel (`EuclideanSpace ℝ (Fin 2)`) -/

section TwoDim

local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma integrable_indicator_Iic_norm (n : ℕ) (R : ℝ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin n) ↦ (Iic R).indicator (fun _ ↦ (1 : ℂ)) ‖k‖)
      volume := by
  have hfun : (fun k : EuclideanSpace ℝ (Fin n) ↦ (Iic R).indicator (fun _ ↦ (1 : ℂ)) ‖k‖) =
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ (1 : ℂ)) := by
    ext k; by_cases hk : ‖k‖ ≤ R
    · rw [indicator_of_mem hk, indicator_of_mem (by simpa using hk)]
    · rw [indicator_of_notMem hk, indicator_of_notMem (by simpa using hk)]
  rw [hfun, integrable_indicator_iff isClosed_closedBall.measurableSet]
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)) :=
    isFiniteMeasure_restrict_of_ne_top measure_closedBall_lt_top.ne
  exact integrable_const (1 : ℂ)

private lemma setIntegral_closedBall_cexp_eq_indicator {n : ℕ} (R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    (∫ k in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Complex.exp (Complex.I * (⟪k, ξ⟫_ℝ : ℂ))) =
      ∫ k : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (⟪k, ξ⟫_ℝ : ℂ)) * (Iic R).indicator (fun _ ↦ (1 : ℂ)) ‖k‖ := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_); dsimp only; by_cases hk : ‖k‖ ≤ R
  · rw [indicator_of_mem (by simpa using hk), indicator_of_mem hk, mul_one]
  · rw [indicator_of_notMem (by simpa using hk), indicator_of_notMem hk, mul_zero]

private lemma setIntegral_Ioi_indicator_Iic_ofReal {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun _ ↦ (1 : ℂ)) r * (g r : ℂ) * (r : ℂ)) =
      ((∫ r in (0 : ℝ)..R, r * g r : ℝ) : ℂ) := by
  have hcongr : (∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun _ ↦ (1 : ℂ)) r * (g r : ℂ) * (r : ℂ)) =
      ∫ r in Ioi (0 : ℝ), (Iic R).indicator (fun u : ℝ ↦ ((u * g u : ℝ) : ℂ)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_; by_cases hr : r ≤ R
    · rw [indicator_of_mem hr, indicator_of_mem hr]; push_cast; ring
    · rw [indicator_of_notMem hr, indicator_of_notMem hr, zero_mul, zero_mul]
  rw [hcongr, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_ofReal]

/-- **2D disk Slepian kernel diagonal evaluation** (`0 ≤ K`). -/
theorem slepianFreqKernel_closedBall_fin_two_self {K : ℝ} (hK : 0 ≤ K) (x : E2) :
    slepianFreqKernel (Metric.closedBall (0 : E2) K) x x = ((K ^ 2 / (4 * Real.pi) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_self measure_closedBall_lt_top.ne, finrank_euclideanSpace_fin]
  have hvol : volume.real (closedBall (0 : E2) K) = K ^ 2 * π := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hK,
      ← ENNReal.ofReal_mul (pow_nonneg hK 2), ENNReal.toReal_ofReal (by positivity)]
  have hpow : (2 * π) ^ (-(((2 : ℕ) : ℝ))) = (4 * π ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_two]; ring
  rw [hvol, hpow]; congr 1; field_simp [Real.pi_ne_zero]

/-- **2D disk Slepian kernel radial Hankel integral representation** (`0 ≤ K`). -/
theorem slepianFreqKernel_closedBall_fin_two_eq_integral {K : ℝ} (hK : 0 ≤ K) (x x' : E2) :
    slepianFreqKernel (Metric.closedBall (0 : E2) K) x x' =
      (((2 * Real.pi)⁻¹ * ∫ r in (0 : ℝ)..K, r * Real.besselJ 0 (r * ‖x - x'‖) : ℝ) : ℂ) := by
  by_cases hxx' : x = x'
  · subst hxx'; rw [slepianFreqKernel_closedBall_fin_two_self hK]; congr 1
    simp only [sub_self, norm_zero, mul_zero, Real.besselJ_zero_zero, mul_one]
    have hd : ∀ r ∈ uIcc (0 : ℝ) K, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) r r := fun r _ ↦
      ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable continuous_id 0 K)]; ring
  · rw [slepianFreqKernel_def, finrank_euclideanSpace_fin,
      setIntegral_closedBall_cexp_eq_indicator K (x - x'),
      fourierPhys_pos_radial (n := 2) (by decide) (integrable_indicator_Iic_norm 2 K)
        (sub_ne_zero.mpr hxx')]
    have hpow2 : (2 * π) ^ (-(((2 : ℕ) : ℝ))) * (2 * π) = (2 * π)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_two]
      field_simp [Real.pi_ne_zero]
    have hpref : (2 * π) ^ (((2 : ℕ) : ℝ) / 2) *
        ‖x - x'‖ ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) = 2 * π := by
      rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show -((((2 : ℕ) : ℝ) - 2) / 2) = 0 by norm_num,
        Real.rpow_one, Real.rpow_zero, mul_one]
    rw [hpref, show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num]
    simp_rw [Real.rpow_one]
    rw [setIntegral_Ioi_indicator_Iic_ofReal hK (fun r ↦ Real.besselJ 0 (r * ‖x - x'‖)),
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, hpow2]

/-- **2D disk Slepian kernel off-diagonal Airy–Bessel formula** (`0 ≤ K`, `x ≠ x'`). -/
theorem slepianFreqKernel_closedBall_fin_two {K : ℝ} (hK : 0 ≤ K) {x x' : E2} (hxx' : x ≠ x') :
    slepianFreqKernel (Metric.closedBall (0 : E2) K) x x' =
      ((K / (2 * Real.pi) * (Real.besselJ 1 (K * ‖x - x'‖) / ‖x - x'‖) : ℝ) : ℂ) := by
  set s : ℝ := ‖x - x'‖; have hs : 0 < s := norm_sub_pos_iff.mpr hxx'
  rw [slepianFreqKernel_closedBall_fin_two_eq_integral hK]; congr 1
  have hcontJ0 : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_int 0
  have hd : ∀ r ∈ uIcc (0 : ℝ) K,
      HasDerivAt (fun u : ℝ ↦ u * s * Real.besselJ 1 (u * s) / s ^ 2)
        (r * Real.besselJ 0 (r * s)) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ u * s) s r := by simpa using (hasDerivAt_id' r).mul_const s
    exact (((Real.hasDerivAt_mul_besselJ_one (r * s)).comp r hlin).div_const (s ^ 2)).congr_deriv
      (by field_simp [hs.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable
    (continuous_id.mul (hcontJ0.comp (continuous_id.mul continuous_const))) 0 K)]
  simp only [zero_mul, zero_div, sub_zero]; field_simp [Real.pi_ne_zero, hs.ne']

/-- Diagonal continuity limit of the 2D disk Slepian kernel as `x' → x` (`0 ≤ K`). -/
theorem tendsto_slepianFreqKernel_closedBall_fin_two {K : ℝ} (hK : 0 ≤ K) (x : E2) :
    Tendsto (fun x' ↦ slepianFreqKernel (Metric.closedBall (0 : E2) K) x x')
      (𝓝 x) (𝓝 ((K ^ 2 / (4 * Real.pi) : ℝ) : ℂ)) := by
  rw [← slepianFreqKernel_closedBall_fin_two_self hK x]
  exact ((continuous_slepianFreqKernel _).comp (continuous_const.prodMk continuous_id)).tendsto x

/-- Punctured-neighborhood diagonal limit of `K / (2π) * (J_1(K ‖x - x'‖) / ‖x - x'‖)` (`0 ≤ K`). -/
theorem tendsto_besselJ_one_div_norm_fin_two {K : ℝ} (hK : 0 ≤ K) (x : E2) :
    Tendsto (fun x' : E2 ↦ K / (2 * Real.pi) * (Real.besselJ 1 (K * ‖x - x'‖) / ‖x - x'‖))
      (𝓝[≠] x) (𝓝 (K ^ 2 / (4 * Real.pi))) := by
  have h1 := (Complex.continuous_re.tendsto ((K ^ 2 / (4 * π) : ℝ) : ℂ)).comp
    ((tendsto_slepianFreqKernel_closedBall_fin_two hK x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ)))
  rw [Complex.ofReal_re] at h1; refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x' hx'; dsimp only [Function.comp_apply]
  rw [slepianFreqKernel_closedBall_fin_two hK (Ne.symm hx'), Complex.ofReal_re]

/-- **2D disk Slepian trace formula** over any finite-area spatial region `R` (`0 ≤ K`). -/
theorem integral_slepianFreqKernel_closedBall_fin_two_self {K : ℝ} (hK : 0 ≤ K)
    {R : Set E2} (hR : volume R ≠ ⊤) :
    ∫ x in R, slepianFreqKernel (Metric.closedBall (0 : E2) K) x x =
      ((K ^ 2 * volume.real R / (4 * Real.pi) : ℝ) : ℂ) := by
  simp_rw [slepianFreqKernel_closedBall_fin_two_self hK]
  rw [setIntegral_const_ofReal hR]; congr 1; ring

/-- Non-vacuity and Airy dark-ring nodal benchmark for the 2D unit-disk Slepian kernel (`K = 1`). -/
theorem slepianFreqKernel_closedBall_fin_two_benchmarks :
    0 < (slepianFreqKernel (Metric.closedBall (0 : E2) 1) 0 0).re ∧
      slepianFreqKernel (Metric.closedBall (0 : E2) 1)
        (EuclideanSpace.single 0 (Real.besselJOrderZero 1 1)) 0 = 0 := by
  have hj_pos : 0 < Real.besselJOrderZero 1 1 := Real.besselJOrderZero_pos (by norm_num) le_rfl
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (Real.besselJOrderZero 1 1)‖ =
      Real.besselJOrderZero 1 1 := by
    rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hj_pos]
  have hne : EuclideanSpace.single (0 : Fin 2) (Real.besselJOrderZero 1 1) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm; linarith
  refine ⟨?_, ?_⟩
  · rw [slepianFreqKernel_closedBall_fin_two_self zero_le_one, Complex.ofReal_re]; positivity
  · rw [slepianFreqKernel_closedBall_fin_two zero_le_one hne, sub_zero, hnorm, one_mul,
      Real.besselJ_besselJOrderZero (by norm_num) le_rfl, zero_div, mul_zero, Complex.ofReal_zero]
end TwoDim

/-! ### Section 4: Three-Dimensional Ball, Shell, Sphere Surface, Cuboid, and Cylinder Kernels -/

section ThreeDim
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private lemma integral_sinc_mul_sq_eq {k₀ s : ℝ} (hk₀ : 0 ≤ k₀) (hs : s ≠ 0) :
    (∫ k in (0 : ℝ)..k₀, (Real.sin (k * s) / (k * s)) * k ^ 2) =
      ∫ k in (0 : ℝ)..k₀, Real.sin (k * s) * k / s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with k hk; rw [uIoc_of_le hk₀] at hk; field_simp [hk.1.ne', hs]

/-- **3D ball Slepian kernel radial sinc integral representation** (`0 ≤ k₀`, `x ≠ x'`). -/
theorem slepianFreqKernel_closedBall_fin_three_eq_integral {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x x' : E3} (hxx' : x ≠ x') :
    slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x' =
      (((2 * Real.pi) ^ (-3 : ℤ) * (4 * Real.pi) *
        ∫ k in (0 : ℝ)..k₀, (Real.sin (k * ‖x - x'‖) / (k * ‖x - x'‖)) * k ^ 2 : ℝ) : ℂ) := by
  set s : ℝ := ‖x - x'‖; have hs : s ≠ 0 := (norm_sub_pos_iff.mpr hxx').ne'
  rw [slepianFreqKernel_def, finrank_euclideanSpace_fin,
    setIntegral_closedBall_cexp_eq_indicator k₀ (x - x'),
    fourierPhys_pos_radial_finThree (integrable_indicator_Iic_norm 3 k₀) (sub_ne_zero.mpr hxx'),
    show -(((3 : ℕ) : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    setIntegral_Ioi_indicator_Iic_ofReal hk₀ (fun r ↦ Real.sin (r * s)),
    integral_sinc_mul_sq_eq hk₀ hs, intervalIntegral.integral_div,
    intervalIntegral.integral_congr fun k _ ↦ mul_comm (Real.sin (k * s)) k]
  push_cast; ring

/-- **3D ball Slepian kernel exact closed form** (`0 ≤ k₀`, `x ≠ x'`). -/
theorem slepianFreqKernel_closedBall_fin_three {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {x x' : E3} (hxx' : x ≠ x') :
    slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x' =
      (((1 / (2 * Real.pi ^ 2)) *
        (Real.sin (k₀ * ‖x - x'‖) / ‖x - x'‖ ^ 3 -
          k₀ * Real.cos (k₀ * ‖x - x'‖) / ‖x - x'‖ ^ 2) : ℝ) : ℂ) := by
  set s : ℝ := ‖x - x'‖; have hs : 0 < s := norm_sub_pos_iff.mpr hxx'
  rw [slepianFreqKernel_closedBall_fin_three_eq_integral hk₀ hxx']; congr 1
  have hd : ∀ k ∈ uIcc (0 : ℝ) k₀,
      HasDerivAt (fun u : ℝ ↦ Real.sin (u * s) / s ^ 3 - u * Real.cos (u * s) / s ^ 2)
        (Real.sin (k * s) * k / s) k := fun k _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ u * s) s k := by simpa using (hasDerivAt_id' k).mul_const s
    exact ((hlin.sin.div_const (s ^ 3)).sub
      (((hasDerivAt_id' k).mul hlin.cos).div_const (s ^ 2))).congr_deriv
      (by field_simp [hs.ne']; ring)
  rw [integral_sinc_mul_sq_eq hk₀ hs.ne', intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 k₀)]
  simp only [zero_mul, Real.sin_zero, zero_div, sub_self, sub_zero]
  have hpref : (2 * π) ^ (-3 : ℤ) * (4 * π) = 1 / (2 * π ^ 2) := by
    rw [zpow_neg, zpow_ofNat]; field_simp [Real.pi_ne_zero]; ring
  rw [hpref]

/-- **3D ball Slepian kernel diagonal evaluation** (`0 ≤ k₀`). -/
theorem slepianFreqKernel_closedBall_fin_three_self {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (x : E3) :
    slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x =
      ((k₀ ^ 3 / (6 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_self measure_closedBall_lt_top.ne, finrank_euclideanSpace_fin]
  have hvol : volume.real (closedBall (0 : E3) k₀) = k₀ ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hk₀,
      ← ENNReal.ofReal_mul (pow_nonneg hk₀ 3), ENNReal.toReal_ofReal (by positivity)]
  have hpow : (2 * π) ^ (-(((3 : ℕ) : ℝ))) = (8 * π ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_ofNat]; ring
  rw [hvol, hpow]; congr 1; field_simp [Real.pi_ne_zero]; ring

/-- **3D ball Slepian trace formula** over any finite-volume spatial region `R` (`0 ≤ k₀`). -/
theorem integral_slepianFreqKernel_closedBall_fin_three_self {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {R : Set E3} (hR : volume R ≠ ⊤) :
    ∫ x in R, slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x =
      ((volume.real R / (6 * Real.pi ^ 2) * k₀ ^ 3 : ℝ) : ℂ) := by
  simp_rw [slepianFreqKernel_closedBall_fin_three_self hk₀]
  rw [setIntegral_const_ofReal hR]; congr 1; ring

/-- **Rescaled spatial-ball wavenumber kernel** in 3D (`0 < k₀`, `0 ≤ r₀`, `u ≠ u'`). -/
theorem integral_closedBall_fin_three_cexp_wavenumber {k₀ r₀ : ℝ} (hk₀ : 0 < k₀) (hr₀ : 0 ≤ r₀)
    {u u' : E3} (huu' : u ≠ u') :
    (2 * Real.pi) ^ (-3 : ℤ) *
        (∫ x in Metric.closedBall (0 : E3) r₀,
          Complex.exp (Complex.I * (k₀ : ℂ) * (⟪x, u - u'⟫_ℝ : ℂ))) =
      (((1 / (2 * Real.pi ^ 2)) *
        (Real.sin (r₀ * k₀ * ‖u - u'‖) / (k₀ ^ 3 * ‖u - u'‖ ^ 3) -
          r₀ * Real.cos (r₀ * k₀ * ‖u - u'‖) / (k₀ ^ 2 * ‖u - u'‖ ^ 2)) : ℝ) : ℂ) := by
  have hku : k₀ • u ≠ k₀ • u' := fun h ↦ huu' (smul_right_injective E3 hk₀.ne' h)
  have hbridge : (2 * Real.pi) ^ (-3 : ℤ) *
        (∫ x in closedBall (0 : E3) r₀, Complex.exp (Complex.I * (k₀ : ℂ) * (⟪x, u - u'⟫_ℝ : ℂ))) =
      slepianFreqKernel (closedBall (0 : E3) r₀) (k₀ • u) (k₀ • u') := by
    rw [slepianFreqKernel_def, finrank_euclideanSpace_fin]
    have hpow : (((2 * π) ^ (-(((3 : ℕ) : ℝ))) : ℝ) : ℂ) = (2 * Real.pi) ^ (-3 : ℤ) := by
      rw [show -(((3 : ℕ) : ℝ)) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; push_cast; rfl
    rw [hpow]; congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [← smul_sub, inner_smul_right, Complex.ofReal_mul]; ring_nf
  have hnorm : ‖k₀ • u - k₀ • u'‖ = k₀ * ‖u - u'‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk₀.le]
  rw [hbridge, slepianFreqKernel_closedBall_fin_three hr₀ hku, hnorm]
  congr 1; rw [mul_pow, mul_pow, ← mul_assoc]

/-! #### 3D Spherical Shell Kernel -/

private lemma volume_sphere_fin_three_eq_zero (r : ℝ) : volume (sphere (0 : E3) r) = 0 := by
  have hmeas := measure_union (μ := (volume : Measure E3))
    (s₁ := sphere 0 r) (s₂ := ball 0 r) sphere_disjoint_ball measurableSet_ball
  rw [sphere_union_ball, EuclideanSpace.volume_closedBall_fin_three,
    ← EuclideanSpace.volume_ball_fin_three] at hmeas
  have hzero : volume (sphere (0 : E3) r) + volume (ball (0 : E3) r) =
      0 + volume (ball (0 : E3) r) := by rw [zero_add, ← hmeas]
  exact (ENNReal.add_left_inj measure_ball_lt_top.ne).mp hzero

/-- **3D spherical-shell decomposition** (`k₁ ≤ k₀`) as difference of closed-ball kernels. -/
theorem slepianFreqKernel_shell_eq_sub {k₁ k₀ : ℝ} (hk : k₁ ≤ k₀) (x x' : E3) :
    slepianFreqKernel {k : E3 | k₁ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀} x x' =
      slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x' -
        slepianFreqKernel (Metric.closedBall (0 : E3) k₁) x x' := by
  set S : Set E3 := {k | k₁ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀}
  set f : E3 → ℂ := fun k ↦ Complex.exp (Complex.I * (⟪k, x - x'⟫_ℝ : ℂ))
  have hunion : S ∪ ball (0 : E3) k₁ = closedBall (0 : E3) k₀ := by
    ext k; simp only [S, mem_union, mem_ofPred_eq, mem_ball, mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ h.elim And.right fun hlt ↦ hlt.le.trans hk,
      fun hle ↦ (le_or_gt k₁ ‖k‖).imp (fun hge ↦ ⟨hge, hle⟩) id⟩
  have hdisj : Disjoint S (ball (0 : E3) k₁) :=
    disjoint_left.mpr fun _ hkS hkB ↦ not_lt_of_ge hkS.1 (by simpa [dist_zero_right] using hkB)
  have hint (r : ℝ) : IntegrableOn f (closedBall 0 r) volume :=
    integrableOn_cexp_inner_of_volume_ne_top measure_closedBall_lt_top.ne (x - x')
  have hsplit := setIntegral_union hdisj measurableSet_ball
    ((hint k₀).mono_set (by rw [← hunion]; exact subset_union_left))
    ((hint k₀).mono_set (by rw [← hunion]; exact subset_union_right))
  have hsp := setIntegral_union sphere_disjoint_ball measurableSet_ball
    ((hint k₁).mono_set sphere_subset_closedBall) ((hint k₁).mono_set ball_subset_closedBall)
  rw [sphere_union_ball, setIntegral_measure_zero _ (volume_sphere_fin_three_eq_zero k₁),
    zero_add] at hsp
  rw [hunion] at hsplit
  rw [slepianFreqKernel_def, slepianFreqKernel_def, slepianFreqKernel_def, ← mul_sub]
  congr 1; rw [hsplit, ← hsp, add_sub_cancel_right]

/-- Degenerate thin-shell vanishing (`k₁ = k₀`): volumetric Slepian kernel on a sphere is `0`. -/
@[simp]
theorem slepianFreqKernel_shell_same (k₀ : ℝ) (x x' : E3) :
    slepianFreqKernel {k : E3 | k₀ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀} x x' = 0 := by
  rw [slepianFreqKernel_shell_eq_sub le_rfl, sub_self]

/-- **3D spherical-shell Slepian kernel closed form** (`0 ≤ k₁`, `k₁ ≤ k₀`, `x ≠ x'`). -/
theorem slepianFreqKernel_shell_of_ne {k₁ k₀ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀)
    {x x' : E3} (hxx' : x ≠ x') :
    slepianFreqKernel {k : E3 | k₁ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀} x x' =
      (((1 / (2 * Real.pi ^ 2)) *
          (Real.sin (k₀ * ‖x - x'‖) / ‖x - x'‖ ^ 3 -
            k₀ * Real.cos (k₀ * ‖x - x'‖) / ‖x - x'‖ ^ 2) -
        (1 / (2 * Real.pi ^ 2)) *
          (Real.sin (k₁ * ‖x - x'‖) / ‖x - x'‖ ^ 3 -
            k₁ * Real.cos (k₁ * ‖x - x'‖) / ‖x - x'‖ ^ 2) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_shell_eq_sub hk,
    slepianFreqKernel_closedBall_fin_three (hk₁.trans hk) hxx',
    slepianFreqKernel_closedBall_fin_three hk₁ hxx', ← Complex.ofReal_sub]

/-- **3D spherical-shell Slepian kernel diagonal evaluation** (`0 ≤ k₁`, `k₁ ≤ k₀`). -/
theorem slepianFreqKernel_shell_self {k₁ k₀ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀) (x : E3) :
    slepianFreqKernel {k : E3 | k₁ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀} x x =
      (((k₀ ^ 3 - k₁ ^ 3) / (6 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_shell_eq_sub hk, slepianFreqKernel_closedBall_fin_three_self (hk₁.trans hk),
    slepianFreqKernel_closedBall_fin_three_self hk₁, ← Complex.ofReal_sub, sub_div]

/-- **3D spherical-shell Slepian trace formula** (`0 ≤ k₁`, `k₁ ≤ k₀`, `volume R ≠ ⊤`). -/
theorem integral_slepianFreqKernel_shell_self {k₁ k₀ : ℝ} (hk₁ : 0 ≤ k₁) (hk : k₁ ≤ k₀)
    {R : Set E3} (hR : volume R ≠ ⊤) :
    ∫ x in R, slepianFreqKernel {k : E3 | k₁ ≤ ‖k‖ ∧ ‖k‖ ≤ k₀} x x =
      ((volume.real R / (6 * Real.pi ^ 2) * (k₀ ^ 3 - k₁ ^ 3) : ℝ) : ℂ) := by
  simp_rw [slepianFreqKernel_shell_self hk₁ hk]; rw [setIntegral_const_ofReal hR]; congr 1; ring

/-! #### 3D Sphere Surface Helmholtz Kernel -/

/-- Single-frequency Helmholtz sphere-surface Slepian kernel on `EuclideanSpace ℝ (Fin 3)`
integrated against Mathlib's unit-sphere surface measure `volume.toSphere`. -/
def slepianSphereSurfaceKernel (k₀ : ℝ) (x x' : E3) : ℂ :=
  ((2 * Real.pi) ^ (-3 : ℤ) : ℂ) *
    ∫ u : Metric.sphere (0 : E3) 1,
      ((k₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (k₀ : ℂ) * (⟪(u : E3), x - x'⟫_ℝ : ℂ))
      ∂(volume : Measure E3).toSphere

/-- Unfolding formula for `MeasureTheory.slepianSphereSurfaceKernel`. -/
theorem slepianSphereSurfaceKernel_def (k₀ : ℝ) (x x' : E3) :
    slepianSphereSurfaceKernel k₀ x x' = ((2 * Real.pi) ^ (-3 : ℤ) : ℂ) *
      ∫ u : Metric.sphere (0 : E3) 1,
        ((k₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (k₀ : ℂ) * (⟪(u : E3), x - x'⟫_ℝ : ℂ))
        ∂(volume : Measure E3).toSphere := by rfl

private lemma toSphere_fin_three_real_univ :
    (volume : Measure E3).toSphere.real univ = 4 * π := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]; ring

/-- **3D sphere-surface Helmholtz kernel `sinc` formula** for all `k₀ : ℝ` and `x, x'`. -/
theorem slepianSphereSurfaceKernel_eq_sinc (k₀ : ℝ) (x x' : E3) :
    slepianSphereSurfaceKernel k₀ x x' =
      ((k₀ ^ 2 / (2 * Real.pi ^ 2) * Real.sinc (k₀ * ‖x - x'‖) : ℝ) : ℂ) := by
  by_cases hk₀ : k₀ = 0
  · subst hk₀; simp [slepianSphereSurfaceKernel_def]
  by_cases hxx' : x = x'
  · subst hxx'; rw [slepianSphereSurfaceKernel_def]
    simp only [sub_self, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, integral_const, norm_zero, Real.sinc_zero, Complex.real_smul]
    rw [toSphere_fin_three_real_univ, zpow_neg, zpow_ofNat]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  · set η : E3 := (-(k₀ / (2 * π))) • (x - x')
    have hη : η ≠ 0 := smul_ne_zero
      (neg_ne_zero.mpr (div_ne_zero hk₀ Real.two_pi_pos.ne')) (sub_ne_zero.mpr hxx')
    have hsmul : (volume : Measure E3).toSphere =
        (volume : Measure E3).toSphere univ • TauCeti.Probability.uniformSphereMeasure E3 := by
      rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
          (measure_ne_top _ _), one_smul]
    have hfour : ∫ u : sphere (0 : E3) 1,
          Complex.exp (Complex.I * (k₀ : ℂ) * (⟪(u : E3), x - x'⟫_ℝ : ℂ))
          ∂TauCeti.Probability.uniformSphereMeasure E3 = sphereMeasureFourier 3 η := by
      rw [sphereMeasureFourier_def]; refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only [η]; rw [real_inner_smul_left, real_inner_comm]; congr 1
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    have hnorm_η : 2 * π * ‖η‖ = |k₀ * ‖x - x'‖| := by
      dsimp only [η]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos Real.two_pi_pos, abs_mul,
        abs_norm]; field_simp [Real.pi_ne_zero]
    have hw_ne : |k₀ * ‖x - x'‖| ≠ 0 :=
      abs_ne_zero.mpr (mul_ne_zero hk₀ (norm_sub_pos_iff.mpr hxx').ne')
    have hsinc_abs : Real.sinc |k₀ * ‖x - x'‖| = Real.sinc (k₀ * ‖x - x'‖) := by
      rcases abs_choice (k₀ * ‖x - x'‖) with h | h <;> simp [h]
    rw [slepianSphereSurfaceKernel_def, integral_const_mul, hsmul, integral_smul_measure, hfour,
      sphereMeasureFourier_three hη, hnorm_η, ← Real.sinc_of_ne_zero hw_ne, hsinc_abs,
      Complex.real_smul]
    change ((2 * π) ^ (-3 : ℤ) : ℂ) * ((((k₀ ^ 2 : ℝ) : ℂ) *
      (((volume : Measure E3).toSphere.real univ : ℂ) * (Real.sinc (k₀ * ‖x - x'‖) : ℂ)))) = _
    rw [toSphere_fin_three_real_univ, zpow_neg, zpow_ofNat]
    push_cast; field_simp [Real.pi_ne_zero]; ring

/-- **3D sphere-surface Helmholtz kernel off-diagonal closed form** (`x ≠ x'`). -/
theorem slepianSphereSurfaceKernel_of_ne (k₀ : ℝ) {x x' : E3} (hxx' : x ≠ x') :
    slepianSphereSurfaceKernel k₀ x x' =
      (((1 / (2 * Real.pi ^ 2)) * (k₀ * Real.sin (k₀ * ‖x - x'‖) / ‖x - x'‖) : ℝ) : ℂ) := by
  have hs : ‖x - x'‖ ≠ 0 := (norm_sub_pos_iff.mpr hxx').ne'
  rw [slepianSphereSurfaceKernel_eq_sinc]; congr 1
  by_cases hk₀ : k₀ = 0
  · simp [hk₀]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hk₀ hs)]; field_simp [Real.pi_ne_zero, hk₀, hs]

/-- **3D sphere-surface Helmholtz kernel diagonal evaluation**: `k₀^2 / (2π^2)`. -/
@[simp, grind =]
theorem slepianSphereSurfaceKernel_self (k₀ : ℝ) (x : E3) :
    slepianSphereSurfaceKernel k₀ x x = ((k₀ ^ 2 / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [slepianSphereSurfaceKernel_eq_sinc, sub_self, norm_zero, mul_zero, Real.sinc_zero, mul_one]

/-- Joint continuity of `slepianSphereSurfaceKernel k₀`. -/
@[fun_prop]
theorem continuous_slepianSphereSurfaceKernel (k₀ : ℝ) :
    Continuous (fun p : E3 × E3 ↦ slepianSphereSurfaceKernel k₀ p.1 p.2) := by
  have hfun : (fun p : E3 × E3 ↦ slepianSphereSurfaceKernel k₀ p.1 p.2) =
      fun p ↦ ((k₀ ^ 2 / (2 * π ^ 2) * Real.sinc (k₀ * ‖p.1 - p.2‖) : ℝ) : ℂ) :=
    funext fun p ↦ slepianSphereSurfaceKernel_eq_sinc k₀ p.1 p.2
  rw [hfun]; fun_prop

/-- **3D sphere-surface Helmholtz trace formula** over any finite-volume region `R`. -/
theorem integral_slepianSphereSurfaceKernel_self (k₀ : ℝ) {R : Set E3} (hR : volume R ≠ ⊤) :
    ∫ x in R, slepianSphereSurfaceKernel k₀ x x =
      ((volume.real R / (2 * Real.pi ^ 2) * k₀ ^ 2 : ℝ) : ℂ) := by
  simp_rw [slepianSphereSurfaceKernel_self]; rw [setIntegral_const_ofReal hR]; congr 1; ring

/-! #### Orthotope / 3D Cuboid Slepian Kernel -/
/-- **`d`-dimensional orthotope / cuboid Slepian kernel factorization** (`∀ i, 0 ≤ a i`). -/
theorem slepianFreqKernel_cuboid_eq_prod_sinc {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (k k' : EuclideanSpace ℝ (Fin d)) :
    slepianFreqKernel {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i| ≤ a i} k k' =
      ∏ i : Fin d, ((a i / Real.pi * Real.sinc (a i * (k i - k' i)) : ℝ) : ℂ) := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, |x i| ≤ a i}
  have hK_meas : MeasurableSet K := by
    rw [show K = ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i| ≤ a i} by ext x; simp [K]]
    exact (isClosed_iInter fun i ↦ isClosed_le
      (continuous_abs.comp (PiLp.continuous_apply 2 _ i)) continuous_const).measurableSet
  have hpow : (((2 * π) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)) : ℝ) : ℂ) =
      ∏ _i : Fin d, ((2 * π)⁻¹ : ℂ) := by
    rw [finrank_euclideanSpace_fin, Real.rpow_neg Real.two_pi_pos.le, Real.rpow_natCast,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; push_cast; rw [inv_pow]
  rw [slepianFreqKernel_def, hpow, ← integral_indicator hK_meas,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hind : (fun y : Fin d → ℝ ↦
        K.indicator (fun x ↦ Complex.exp (Complex.I * (⟪x, k - k'⟫_ℝ : ℂ))) (WithLp.toLp 2 y)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, (Icc (-a i) (a i)).indicator
        (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((k i - k' i : ℝ) : ℂ))) (y i) := by
    ext y; by_cases hy : ∀ i, |y i| ≤ a i
    · rw [indicator_of_mem (show WithLp.toLp 2 y ∈ K from hy),
        Finset.prod_congr rfl fun i _ ↦ indicator_of_mem (mem_Icc.mpr (abs_le.mp (hy i))) _,
        ← Complex.exp_sum, PiLp.inner_apply]; congr 1
      rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [RCLike.inner_apply]
      simp only [starRingEnd_apply, star_trivial, PiLp.sub_apply]; push_cast; ring
    · rw [indicator_of_notMem (show WithLp.toLp 2 y ∉ K from hy)]
      push Not at hy; obtain ⟨i₀, hi₀⟩ := hy; symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (indicator_of_notMem (fun hm ↦ hi₀.not_ge (abs_le.mpr hm)) _)
  rw [hind, integral_fintype_prod_volume_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Icc, integral_Icc_cexp_eq_sinc (ha i) (k i) (k' i)]

/-- **3D cuboid Slepian kernel exact `sinc` product formula** (`∀ i, 0 ≤ a i`). -/
theorem slepianFreqKernel_cuboid_fin_three {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i) (k k' : E3) :
    slepianFreqKernel {x : E3 | ∀ i, |x i| ≤ a i} k k' =
      ∏ i : Fin 3, ((a i / Real.pi * Real.sinc (a i * (k i - k' i)) : ℝ) : ℂ) :=
  slepianFreqKernel_cuboid_eq_prod_sinc ha k k'

/-- **3D cuboid Slepian kernel off-coordinate-hyperplane formula** (`∀ i, 0 ≤ a i`,
`∀ i, k i ≠ k' i`). -/
theorem slepianFreqKernel_cuboid_fin_three_of_ne {a : Fin 3 → ℝ} (ha : ∀ i, 0 ≤ a i)
    {k k' : E3} (hkk' : ∀ i, k i ≠ k' i) :
    slepianFreqKernel {x : E3 | ∀ i, |x i| ≤ a i} k k' =
      ∏ i : Fin 3, ((Real.sin (a i * (k i - k' i)) / (Real.pi * (k i - k' i)) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_cuboid_fin_three ha]; refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1
  have hsub : k i - k' i ≠ 0 := sub_ne_zero.mpr (hkk' i)
  rcases (ha i).eq_or_lt with hai | hai
  · simp [← hai]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hai.ne' hsub)]
    field_simp [Real.pi_ne_zero, hai.ne', hsub]

/-! #### 3D Equal-Volume Cylinder vs Solid Ball Comparison -/
private def euclideanFinThreeSplit : E3 ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun k := WithLp.toLp 2 (WithLp.toLp 2 ![k 0, k 1], k 2)
  invFun p := WithLp.toLp 2 ![p.fst 0, p.fst 1, p.snd]
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  left_inv k := by ext i; fin_cases i <;> rfl
  right_inv _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  norm_map' k := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 ![k 0, k 1], k 2)‖ = ‖k‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.toLp 2 ![k 0, k 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + ‖k 2‖ ^ 2 = ‖k‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [add_assoc]

private lemma cylinder_fin_three_eq_preimage {k₀ : ℝ} (hk₀ : 0 ≤ k₀) :
    {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} =
      euclideanFinThreeSplit ⁻¹' (WithLp.ofLp ⁻¹'
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀ ×ˢ
          Icc (-((2 / 3 : ℝ) * k₀)) ((2 / 3 : ℝ) * k₀))) := by
  ext k; simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_closedBall, dist_zero_right]
  refine and_congr ?_ abs_le
  change k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ↔ ‖(WithLp.toLp 2 ![k 0, k 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ k₀
  rw [← sq_le_sq₀ (norm_nonneg _) hk₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Separable product factorization** of the 3D cylinder Slepian kernel (`0 ≤ k₀`). -/
theorem slepianFreqKernel_cylinder_fin_three_eq_mul {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (x x' : E3) :
    slepianFreqKernel {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} x x' =
      slepianFreqKernel (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k₀)
          (WithLp.toLp 2 ![x 0, x 1]) (WithLp.toLp 2 ![x' 0, x' 1]) *
        slepianFreqKernel (Set.Icc (-((2 / 3 : ℝ) * k₀)) ((2 / 3 : ℝ) * k₀)) (x 2) (x' 2) := by
  rw [cylinder_fin_three_eq_preimage hk₀, slepianFreqKernel_preimage_linearIsometryEquiv,
    slepianFreqKernel_withLp_prod]; rfl

/-- Pointwise diagonal value `k₀^3 / (6π^2)` of the 3D equal-volume cylinder kernel (`0 ≤ k₀`). -/
theorem slepianFreqKernel_cylinder_fin_three_self {k₀ : ℝ} (hk₀ : 0 ≤ k₀) (x : E3) :
    slepianFreqKernel {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} x x =
      ((k₀ ^ 3 / (6 * Real.pi ^ 2) : ℝ) : ℂ) := by
  rw [slepianFreqKernel_cylinder_fin_three_eq_mul hk₀ x x,
    slepianFreqKernel_closedBall_fin_two_self hk₀,
    slepianFreqKernel_Icc_self (by positivity : 0 ≤ (2 / 3 : ℝ) * k₀)]
  push_cast; field_simp [Real.pi_ne_zero]; ring

/-- **3D equal-volume cylinder volume evaluation** (`0 ≤ k₀`):
`volume.real = (4 / 3) * π * k₀^3`. -/
theorem volume_real_cylinder_fin_three {k₀ : ℝ} (hk₀ : 0 ≤ k₀) :
    volume.real {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} =
      (4 / 3 : ℝ) * Real.pi * k₀ ^ 3 := by
  set C : Set E3 := {k | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀}
  have hsub : C ⊆ closedBall (0 : E3) (2 * k₀) := fun k hk ↦ by
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
    have hk2 : k 2 ^ 2 ≤ ((2 / 3 : ℝ) * k₀) ^ 2 := by
      rw [← sq_abs (k 2)]; exact pow_le_pow_left₀ (abs_nonneg _) hk.2 2
    nlinarith [hk.1]
  have hfin : volume C ≠ ⊤ := (measure_lt_top_of_subset hsub measure_closedBall_lt_top.ne).ne
  have hdiag := congrArg Complex.re ((slepianFreqKernel_self hfin (0 : E3)).symm.trans
    (slepianFreqKernel_cylinder_fin_three_self hk₀ 0))
  rw [Complex.ofReal_re, Complex.ofReal_re, finrank_euclideanSpace_fin,
    Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_ofNat] at hdiag
  have hpi : (2 * π) ^ 3 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hpi] at hdiag ⊢; linarith

/-- **Equal-volume identity** between the 3D cylinder and `Metric.closedBall 0 k₀` (`0 ≤ k₀`). -/
theorem volume_real_cylinder_eq_closedBall_fin_three {k₀ : ℝ} (hk₀ : 0 ≤ k₀) :
    volume.real {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} =
      volume.real (Metric.closedBall (0 : E3) k₀) := by
  rw [volume_real_cylinder_fin_three hk₀, Measure.real,
    EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hk₀,
    ← ENNReal.ofReal_mul (pow_nonneg hk₀ 3), ENNReal.toReal_ofReal (by positivity)]; ring

/-- **Equal diagonal Slepian trace** of the 3D cylinder and the 3D solid ball (`0 ≤ k₀`). -/
theorem integral_slepianFreqKernel_cylinder_eq_closedBall_fin_three {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    {R : Set E3} (hR : volume R ≠ ⊤) :
    (∫ x in R,
        slepianFreqKernel {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} x x) =
      ((volume.real R / (6 * Real.pi ^ 2) * k₀ ^ 3 : ℝ) : ℂ) ∧
    (∫ x in R,
        slepianFreqKernel {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} x x) =
      ∫ x in R, slepianFreqKernel (Metric.closedBall (0 : E3) k₀) x x := by
  have heq : (∫ x in R, slepianFreqKernel
        {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ k₀ ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * k₀} x x) =
      ∫ x in R, slepianFreqKernel (closedBall (0 : E3) k₀) x x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [slepianFreqKernel_cylinder_fin_three_self hk₀,
        slepianFreqKernel_closedBall_fin_three_self hk₀])
  exact ⟨heq.trans (integral_slepianFreqKernel_closedBall_fin_three_self hk₀ hR), heq⟩

/-- Non-vacuity, sign-change, and cylinder-vs-ball anisotropy benchmarks in 3D (`k₀ = 1`). -/
theorem slepianFreqKernel_fin_three_benchmarks :
    (0 < (slepianSphereSurfaceKernel 1 0 0).re ∧
      slepianSphereSurfaceKernel 1 (EuclideanSpace.single 0 Real.pi) 0 = 0 ∧
      (slepianSphereSurfaceKernel 1 (EuclideanSpace.single 0 (3 * Real.pi / 2)) 0).re < 0) ∧
    (0 < (slepianFreqKernel (Metric.closedBall (0 : E3) 1) 0 0).re ∧
      (slepianFreqKernel (Metric.closedBall (0 : E3) 1)
        (EuclideanSpace.single 0 (2 * Real.pi)) 0).re < 0) ∧
    (slepianFreqKernel {k : E3 | k 0 ^ 2 + k 1 ^ 2 ≤ 1 ^ 2 ∧ |k 2| ≤ (2 / 3 : ℝ) * 1}
        (EuclideanSpace.single 2 (3 * Real.pi / 2)) 0 = 0 ∧
      slepianFreqKernel (Metric.closedBall (0 : E3) 1)
        (EuclideanSpace.single 2 (3 * Real.pi / 2)) 0 ≠ 0) := by
  have hns : ∀ (i : Fin 3) {r : ℝ}, 0 < r →
      ‖EuclideanSpace.single i r‖ = r ∧ EuclideanSpace.single i r ≠ 0 := fun i r hr ↦ by
    have hn : ‖EuclideanSpace.single i r‖ = r := by
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨hn, fun h0 ↦ by rw [h0, norm_zero] at hn; linarith⟩
  obtain ⟨hn_pi, hne_pi⟩ := hns 0 Real.pi_pos
  obtain ⟨hn_3pi2, hne_3pi2⟩ := hns 0 (by positivity : 0 < 3 * π / 2)
  obtain ⟨hn_2pi, hne_2pi⟩ := hns 0 Real.two_pi_pos
  obtain ⟨hn_z, hne_z⟩ := hns 2 (by positivity : 0 < 3 * π / 2)
  have hsin : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, Real.sin_add_pi_div_two, Real.cos_pi]
  have hcos : Real.cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π + π / 2 by ring, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [slepianSphereSurfaceKernel_self, Complex.ofReal_re]; positivity
  · rw [slepianSphereSurfaceKernel_of_ne 1 hne_pi, sub_zero, hn_pi, one_mul, one_mul, Real.sin_pi,
      zero_div, mul_zero, Complex.ofReal_zero]
  · rw [slepianSphereSurfaceKernel_of_ne 1 hne_3pi2, sub_zero, hn_3pi2, one_mul, one_mul, hsin,
      Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  · rw [slepianFreqKernel_closedBall_fin_three_self zero_le_one, Complex.ofReal_re]; positivity
  · rw [slepianFreqKernel_closedBall_fin_three zero_le_one hne_2pi, sub_zero, hn_2pi, one_mul,
      Real.sin_two_pi, Real.cos_two_pi, zero_div, zero_sub, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos (by positivity))
  · rw [slepianFreqKernel_cylinder_fin_three_eq_mul zero_le_one,
      slepianFreqKernel_Icc_eq_sinc (by positivity : 0 ≤ (2 / 3 : ℝ) * 1),
      show (EuclideanSpace.single (2 : Fin 3) (3 * π / 2)) 2 - (0 : E3) 2 = 3 * π / 2 by
        simp [EuclideanSpace.single],
      show (2 / 3 : ℝ) * 1 * (3 * π / 2) = π by ring, Real.sinc_of_ne_zero Real.pi_ne_zero,
      Real.sin_pi, zero_div, mul_zero, Complex.ofReal_zero, mul_zero]
  · rw [slepianFreqKernel_closedBall_fin_three zero_le_one hne_z, sub_zero, hn_z, one_mul, hsin,
      hcos, one_mul, zero_div, sub_zero, ne_eq, Complex.ofReal_eq_zero]
    exact mul_ne_zero (by positivity) (div_ne_zero (by norm_num) (by positivity))
end ThreeDim
end MeasureTheory
end
