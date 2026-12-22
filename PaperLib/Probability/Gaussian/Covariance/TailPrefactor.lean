/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Gaussian.Covariance.GradientNorm
public import PaperLib.Probability.Gaussian.Covariance.Interpolation

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Bobkov–Götze–Houdré Gaussian Tail Prefactor and Spectral Concentration

This module establishes the anisotropic Gaussian Poincaré inequality, centered positive-part first
moment bounds, the Bobkov–Götze–Houdré `1/x`-prefactor concentration inequality for Lipschitz
observables of multivariate Gaussian vectors `multivariateGaussian μ S`, and its weak-second-moment
spectral and strong-second-moment coordinate-maximum corollaries:

1. **Anisotropic Gaussian Poincaré and centered positive-part moment bounds**: variance bound
   `∫ (f - E[f])² ≤ covGradSupSq S f` via the covariance-interpolation identity on standard
   Gaussian pullbacks, together with `E[(f - E[f])⁺] ≤ √(covGradSupSq S f) / 2` and the
   Pisier–Maurey constant comparison `≤ (√π / (2 √2)) √(covGradSupSq S f)`.
2. **Bobkov–Götze–Houdré `1/x`-prefactor concentration**: insertion of the `C¹` smoothed
   truncated quadratic-exponential test family `ψ_δ` (with continuous derivative profile `ρ_δ`)
   into the Gaussian covariance representation yields
   `P(f(X) - E[f(X)] ≥ x) ≤ (E[(f(X) - E[f(X)])⁺] / x) exp(-x² / (2 covGradSupSq S f))` and its
   explicit `(√π / (2 √2 x)) √(covGradSupSq S f) exp(-x² / (2 covGradSupSq S f))` corollary.
3. **Spectral and coordinate-maximum `1/x`-prefactor concentration**: specialization to the
   unit-sphere Rayleigh supremum `maxEigenvalueQuad S` and the coordinate maximum `coordMax` with
   exact variance proxy `sup_i S_{ii}`.

## Main declarations

* `PaperLib.ProbabilityTheory.integral_sub_integral_sq_le_covGradSupSq`,
  `PaperLib.ProbabilityTheory.integral_posPart_sub_integral_le_half_sqrt`,
  `PaperLib.ProbabilityTheory.integral_posPart_sub_integral_le_sqrt_pi_prefactor`.
* `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_posPart_div_mul_exp`,
  `PaperLib.ProbabilityTheory.posPart_div_mul_exp_le_sqrt_pi_prefactor`,
  `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_sqrt_pi_prefactor`.
* `PaperLib.ProbabilityTheory.measureReal_sub_integral_ge_le_maxEigenvalueQuad_prefactor`,
  `PaperLib.ProbabilityTheory.measureReal_coordMax_sub_integral_ge_le_posPart_prefactor`,
  `PaperLib.ProbabilityTheory.measureReal_coordMax_sub_integral_ge_le_sqrt_pi_prefactor`.

## References

* S. G. Bobkov, F. Götze, and C. Houdré, *On Gaussian and Bernoulli Covariance Representations*,
  Bernoulli 7 (2001), 439–451, doi:10.2307/3318495.
* K. Tanguy, *Some superconcentration inequalities for extrema of stationary Gaussian processes*,
  Statistics & Probability Letters 106 (2015), 239–246, doi:10.1016/j.spl.2015.07.028.
* S. Chatterjee, *Superconcentration and Related Topics*, Springer, 2014,
  doi:10.1007/978-3-319-03886-5.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* Christian Houdré, *A covariance representation and an elementary proof of the Gaussian
  concentration inequality*, arXiv:2410.06937 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open EuclideanSpace Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Anisotropic Gaussian Poincaré and Centered Positive-Part Moment Bounds -/

section PullbackHelpers
variable {ι : Type*} [Fintype ι]
private lemma memLp_two_of_lipschitzWith {ν : Measure (EuclideanSpace ℝ ι)} [IsGaussian ν]
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) : MemLp f 2 ν := by
  refine ((memLp_const |f 0|).add
    (((IsGaussian.memLp_two_id (μ := ν)).norm).const_mul (K : ℝ))).mono'
    hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hd := hf.dist_le_mul x 0; rw [Real.dist_eq, dist_zero_right] at hd
  simp only [Real.norm_eq_abs, Pi.add_apply, id_eq]
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma integrable_of_lipschitzWith {ν : Measure (EuclideanSpace ℝ ι)} [IsGaussian ν]
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) : Integrable f ν :=
  (memLp_two_of_lipschitzWith hf).integrable one_le_two

private lemma integrable_posPart_of_lipschitzWith {ν : Measure (EuclideanSpace ℝ ι)} [IsGaussian ν]
    {K : ℝ≥0} {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    Integrable (fun x ↦ max (f x) 0) ν := by
  refine (integrable_of_lipschitzWith hf).norm.mono'
    (hf.continuous.max continuous_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

@[fun_prop] private lemma measurable_gradient_comp {α : Type*} [MeasurableSpace α]
    (f : EuclideanSpace ℝ ι → ℝ) {φ : α → EuclideanSpace ℝ ι} (hφ : Measurable φ) :
    Measurable (fun a ↦ gradient f (φ a)) :=
  (TauCeti.measurable_gradient f).comp hφ

private lemma one_toEuclideanLin_apply [DecidableEq ι] (u : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin u = u := by simp [Matrix.toEuclideanLin]

private lemma lipschitzWith_sub_const {X : Type*} [PseudoMetricSpace X] {K : ℝ≥0}
    {g : X → ℝ} (hg : LipschitzWith K g) (c : ℝ) : LipschitzWith K (fun z ↦ g z - c) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hg.dist_le_mul x y

private lemma measurePreserving_add_sqrt_multivariateGaussian [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    MeasurePreserving (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) (multivariateGaussian μ S) where
  measurable := by
    rw [show (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z) =
      fun z ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z from
      funext fun z ↦ by rw [Matrix.toEuclideanCLM_apply]]; fun_prop
  map_eq := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt S) μ
    have hsym : (CFC.sqrt S).transpose = CFC.sqrt S := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    simp only [map_zero, zero_add, Matrix.mul_one, hsym,
      CFC.sqrt_mul_sqrt_self S hS.nonneg] at haff
    simpa only [add_comm _ μ] using haff

private lemma intervalIntegral_unit_le_of_le {J : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ α ∈ Set.Icc (0 : ℝ) 1, J α ≤ C) : ∫ α in (0 : ℝ)..1, J α ≤ C := by
  by_cases hint : IntervalIntegrable J volume 0 1
  · exact (intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hJ).trans_eq
      (by simp)
  · rw [intervalIntegral.integral_undef hint]; exact hC
end PullbackHelpers

section PoincareAndPosPart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Anisotropic Gaussian Poincaré upper bound**: for any positive-semidefinite matrix `S` and
`K`-Lipschitz function `f : EuclideanSpace ℝ ι → ℝ`, the variance of `f` under
`multivariateGaussian μ S` is at most `covGradSupSq S f`. -/
theorem integral_sub_integral_sq_le_covGradSupSq (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    ∫ y, (f y - ∫ z, f z ∂multivariateGaussian μ S) ^ 2 ∂multivariateGaussian μ S ≤
      covGradSupSq S f := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let m : ℝ := ∫ z, f z ∂multivariateGaussian μ S; let V : ℝ := covGradSupSq S f
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z) - m
  have hV_nn : 0 ≤ V := covGradSupSq_nonneg S f
  have hcomp_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hh_lip := lipschitzWith_sub_const hcomp_lip m
  have hmp := measurePreserving_add_sqrt_multivariateGaussian μ hS
  have hm_eq : ∫ z, f (μ + (CFC.sqrt S).toEuclideanLin z) ∂ν = m :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hh_mean : ∫ z, h z ∂ν = 0 := by
    dsimp only [h]
    rw [integral_sub (integrable_of_lipschitzWith hcomp_lip) (integrable_const m), hm_eq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hsq_eq : ∫ y, (f y - m) ^ 2 ∂multivariateGaussian μ S = ∫ z, h z * h z ∂ν := by
    have hpull := hmp.hasLaw.integral_comp (f := fun y ↦ (f y - m) ^ 2)
      ((hf.continuous.sub continuous_const).pow 2).aestronglyMeasurable
    simpa only [Function.comp_def, h, sq] using hpull.symm
  have hcov := covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
    (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one hh_lip hh_lip
  rw [hh_mean, zero_mul, sub_zero] at hcov; rw [hsq_eq, hcov]
  refine intervalIntegral_unit_le_of_le hV_nn fun α _ ↦ ?_
  let Pα := gaussianInterpLaw (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) α
  have hprob : IsProbabilityMeasure Pα := by
    dsimp only [Pα]; rw [gaussianInterpLaw_def]; infer_instance
  have hgrad_le (z : EuclideanSpace ℝ ι) : ‖gradient h z‖ ≤ Real.sqrt V := by
    have hb := norm_gradient_le_of_lipschitzWith hh_lip z
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg V)] at hb
  have hmeas_inner : Measurable (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient h (sumEquivProd w).2⟫_ℝ) := by simp_rw [one_toEuclideanLin_apply]; fun_prop
  have hpt (w : EuclideanSpace ℝ (ι ⊕ ι)) :
      |⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient h (sumEquivProd w).2⟫_ℝ| ≤ V := by
    rw [one_toEuclideanLin_apply]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hgrad_le _) (hgrad_le _) (norm_nonneg _) (Real.sqrt_nonneg V)).trans_eq
        (Real.mul_self_sqrt hV_nn))
  have hint_inner : Integrable (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient h (sumEquivProd w).2⟫_ℝ) Pα :=
    Integrable.of_bound hmeas_inner.aestronglyMeasurable V
      (.of_forall fun w ↦ by simpa only [Real.norm_eq_abs] using hpt w)
  calc ∫ w, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
          gradient h (sumEquivProd w).2⟫_ℝ ∂Pα
      ≤ ∫ _, V ∂Pα :=
        integral_mono hint_inner (integrable_const V) fun w ↦ (le_abs_self _).trans (hpt w)
    _ = V := by simp

/-- Centered positive-part first-moment bound via Gaussian Poincaré: for positive-semidefinite `S`
and `K`-Lipschitz `f`, `E[(f(X) - E[f(X)])⁺] ≤ √(covGradSupSq S f) / 2`. -/
theorem integral_posPart_sub_integral_le_half_sqrt (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    ∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S ≤
      Real.sqrt (covGradSupSq S f) / 2 := by
  let P := multivariateGaussian μ S; let m : ℝ := ∫ z, f z ∂P
  let U : EuclideanSpace ℝ ι → ℝ := fun y ↦ f y - m
  have hU_lip : LipschitzWith K U := lipschitzWith_sub_const hf m
  have hU_mem : MemLp U 2 P := memLp_two_of_lipschitzWith hU_lip
  have hU_int : Integrable U P := hU_mem.integrable one_le_two
  have hU_mean : ∫ y, U y ∂P = 0 := by
    dsimp only [U]
    rw [integral_sub (integrable_of_lipschitzWith hf) (integrable_const m), integral_const,
      probReal_univ, one_smul, sub_self]
  have htwo_max : 2 * ∫ y, max (U y) 0 ∂P = ∫ y, |U y| ∂P := by
    rw [← integral_const_mul, show (fun y ↦ 2 * max (U y) 0) = fun y ↦ U y + |U y| from funext
      fun y ↦ by
        rcases le_total 0 (U y) with hnn | hnp
        · rw [max_eq_left hnn, abs_of_nonneg hnn]; ring
        · rw [max_eq_right hnp, abs_of_nonpos hnp]; ring,
      integral_add hU_int hU_int.abs, hU_mean, zero_add]
  let c : ℝ := ∫ y, |U y| ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have hc_sq : c ^ 2 ≤ ∫ y, U y ^ 2 ∂P := by
    have hdiff_nn : 0 ≤ ∫ y, (|U y| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y ↦ (|U y| - c) ^ 2) = fun y ↦ U y ^ 2 - 2 * c * |U y| + c ^ 2 := by
      ext y; rw [← sq_abs (U y)]; ring
    have hint1 : Integrable (fun y ↦ U y ^ 2 - 2 * c * |U y|) P :=
      hU_mem.integrable_sq.sub (hU_int.abs.const_mul (2 * c))
    rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
      integral_sub hU_mem.integrable_sq (hU_int.abs.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hdiff_nn
    dsimp only [c] at hdiff_nn ⊢; nlinarith
  have hc_le : c ≤ Real.sqrt (covGradSupSq S f) := by
    simpa only [Real.sqrt_sq hc_nn] using
      Real.sqrt_le_sqrt (hc_sq.trans (integral_sub_integral_sq_le_covGradSupSq μ hS hf))
  linarith

/-- Pisier–Maurey constant comparison for the centered positive-part expectation:
`E[(f(X) - E[f(X)])⁺] ≤ (√π / (2 √2)) √(covGradSupSq S f)`. -/
theorem integral_posPart_sub_integral_le_sqrt_pi_prefactor (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    ∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2)) * Real.sqrt (covGradSupSq S f) := by
  refine (integral_posPart_sub_integral_le_half_sqrt μ hS hf).trans ?_
  have hconst : (1 : ℝ) / 2 ≤ Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    linarith [Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ Real.pi)]
  exact (by ring : Real.sqrt (covGradSupSq S f) / 2 = (1 / 2) * Real.sqrt (covGradSupSq S f)) ▸
    mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

end PoincareAndPosPart

/-! ### 2. Bobkov–Götze–Houdré `1/x`-Prefactor Concentration Inequality -/

section BGHPrefactor
private def bghProfile (V x δ u : ℝ) : ℝ :=
  if u ≤ 0 then 0
  else if u ≤ x - δ then (u / V) * Real.exp (u ^ 2 / (2 * V))
  else if u ≤ x then ((x - δ) / V) * Real.exp ((x - δ) ^ 2 / (2 * V)) * ((x - u) / δ)
  else 0

private lemma continuous_bghProfile {V x δ : ℝ} (hδ : 0 < δ) (hδx : δ < x) :
    Continuous (bghProfile V x δ) := by
  have hf3 : Continuous (fun u : ℝ ↦
      if u ≤ x then ((x - δ) / V) * Real.exp ((x - δ) ^ 2 / (2 * V)) * ((x - u) / δ) else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun u hu ↦ by rw [hu, sub_self, zero_div, mul_zero])
  have hf2 : Continuous (fun u : ℝ ↦
      if u ≤ x - δ then (u / V) * Real.exp (u ^ 2 / (2 * V))
      else if u ≤ x then ((x - δ) / V) * Real.exp ((x - δ) ^ 2 / (2 * V)) * ((x - u) / δ)
      else 0) :=
    Continuous.if_le (by fun_prop) hf3 continuous_id continuous_const fun u hu ↦ by
      rw [hu]; split_ifs with h
      · rw [show x - (x - δ) = δ by ring, div_self hδ.ne', mul_one]
      · linarith
  exact Continuous.if_le continuous_const hf2 continuous_id continuous_const fun u hu ↦ by
    rw [hu]; split_ifs <;> first | linarith | simp

private lemma bghProfile_nonneg {V x δ : ℝ} (hV : 0 < V) (hδ : 0 < δ) (hδx : δ < x) (u : ℝ) :
    0 ≤ bghProfile V x δ u := by
  unfold bghProfile; split_ifs with h1 h2 h3
  · exact le_rfl
  · have hu : 0 < u := not_le.mp h1; positivity
  · have _hxd : 0 < x - δ := sub_pos.mpr hδx; have _hxu : 0 ≤ x - u := sub_nonneg.mpr h3; positivity
  · exact le_rfl

private lemma bghProfile_le_bound {V x δ : ℝ} (hV : 0 < V) (hδ : 0 < δ) (hδx : δ < x) (u : ℝ) :
    bghProfile V x δ u ≤ (x / V) * Real.exp (x ^ 2 / (2 * V)) := by
  have hx : 0 < x := hδ.trans hδx; unfold bghProfile; split_ifs with h1 h2 h3
  · positivity
  · have hu0 : 0 < u := not_le.mp h1; have hux : u ≤ x := h2.trans (by linarith)
    exact mul_le_mul (div_le_div_of_nonneg_right hux hV.le)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0.le hux 2)
        (by positivity))) (Real.exp_pos _).le (by positivity)
  · have hxd0 : 0 < x - δ := sub_pos.mpr hδx; have hxd_le : x - δ ≤ x := by linarith
    have hfrac : (x - u) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith [not_le.mp h2])
    exact ((mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq (mul_one _)).trans <|
      mul_le_mul (div_le_div_of_nonneg_right hxd_le hV.le)
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hxd0.le hxd_le 2)
          (by positivity))) (Real.exp_pos _).le (by positivity)
  · positivity

private def bghAntideriv (V x δ u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, bghProfile V x δ s

private lemma hasDerivAt_bghAntideriv {V x δ : ℝ} (hδ : 0 < δ) (hδx : δ < x) (u : ℝ) :
    HasDerivAt (bghAntideriv V x δ) (bghProfile V x δ u) u := by
  have hcont := continuous_bghProfile (V := V) hδ hδx
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

private lemma lipschitzWith_bghAntideriv {V x δ : ℝ} (hV : 0 < V) (hδ : 0 < δ) (hδx : δ < x) :
    LipschitzWith (Real.toNNReal ((x / V) * Real.exp (x ^ 2 / (2 * V))))
      (bghAntideriv V x δ) := by
  have hx : 0 < x := hδ.trans hδx
  have hC : 0 ≤ (x / V) * Real.exp (x ^ 2 / (2 * V)) := by positivity
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_bghAntideriv hδ hδx u).differentiableAt) fun u ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hC,
    (hasDerivAt_bghAntideriv hδ hδx u).deriv, Real.norm_eq_abs,
    abs_of_nonneg (bghProfile_nonneg hV hδ hδx u)]
  exact bghProfile_le_bound hV hδ hδx u

private lemma bghAntideriv_of_nonpos {V x δ u : ℝ} (hu : u ≤ 0) :
    bghAntideriv V x δ u = 0 := by
  unfold bghAntideriv
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
    rw [Set.uIcc_of_ge hu] at hs; simp [bghProfile, hs.2], intervalIntegral.integral_zero]

private lemma bghAntideriv_eq_exp_sub_one {V x δ u : ℝ} (hV : 0 < V) (hu0 : 0 ≤ u)
    (hux : u ≤ x - δ) : bghAntideriv V x δ u = Real.exp (u ^ 2 / (2 * V)) - 1 := by
  unfold bghAntideriv
  rw [intervalIntegral.integral_congr (g := fun s ↦ (s / V) * Real.exp (s ^ 2 / (2 * V)))
    fun s hs ↦ by
      rw [Set.uIcc_of_le hu0] at hs; unfold bghProfile
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · have hs_le : s ≤ x - δ := hs.2.trans hux; split_ifs <;> linarith]
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / (2 * V)) - 1)
      ((s / V) * Real.exp (s ^ 2 / (2 * V))) s := by
    have hq : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * V)) (s / V) s :=
      (((hasDerivAt_id s).pow 2).div_const (2 * V)).congr_deriv (by
        simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]; field_simp [hV.ne']; ring)
    simpa only [mul_comm (Real.exp _) (s / V), sub_zero] using hq.exp.sub_const (1 : ℝ)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
    (fun s _ ↦ hderiv s) (Continuous.intervalIntegrable (by fun_prop) 0 u)

private lemma exp_sub_one_le_bghAntideriv {V x δ u : ℝ} (hV : 0 < V) (hδ : 0 < δ)
    (hδx : δ < x) (hu : x - δ ≤ u) :
    Real.exp ((x - δ) ^ 2 / (2 * V)) - 1 ≤ bghAntideriv V x δ u := by
  have hcont := continuous_bghProfile (V := V) hδ hδx
  have hxd_nn : 0 ≤ x - δ := (sub_pos.mpr hδx).le
  have hadj : (∫ s in (0 : ℝ)..(x - δ), bghProfile V x δ s) +
      ∫ s in (x - δ)..u, bghProfile V x δ s = bghAntideriv V x δ u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (x - δ)) (hcont.intervalIntegrable (x - δ) u)
  have hrem_nn : 0 ≤ ∫ s in (x - δ)..u, bghProfile V x δ s :=
    intervalIntegral.integral_nonneg hu fun s _ ↦ bghProfile_nonneg hV hδ hδx s
  have hfirst := bghAntideriv_eq_exp_sub_one (δ := δ) hV hxd_nn le_rfl
  unfold bghAntideriv at hfirst; linarith

private lemma pointwise_bgh_ineq {V x δ : ℝ} (hV : 0 < V) (hδ : 0 < δ) (hδx : δ < x) (u : ℝ) :
    (if x ≤ u then x * Real.exp ((x - δ) ^ 2 / (2 * V)) else 0) - max u 0 ≤
      u * bghAntideriv V x δ u - V * bghProfile V x δ u := by
  have _hx : 0 < x := hδ.trans hδx
  rcases le_or_gt u 0 with hu0 | hu_pos
  · rw [max_eq_right hu0, bghAntideriv_of_nonpos hu0]; unfold bghProfile; split_ifs <;> linarith
  · rcases le_or_gt u (x - δ) with huxd | hgt_xd
    · rw [max_eq_left hu_pos.le, bghAntideriv_eq_exp_sub_one hV hu_pos.le huxd]
      have hprof : V * bghProfile V x δ u = u * Real.exp (u ^ 2 / (2 * V)) := by
        unfold bghProfile; split_ifs <;> first | linarith | field_simp [hV.ne']
      rw [hprof]; split_ifs <;> linarith
    · rcases lt_or_ge u x with hlt_x | hge_x
      · rw [max_eq_left hu_pos.le]
        have huψ := mul_le_mul_of_nonneg_left
          (exp_sub_one_le_bghAntideriv hV hδ hδx hgt_xd.le) hu_pos.le
        have hprof : V * bghProfile V x δ u ≤ u * Real.exp ((x - δ) ^ 2 / (2 * V)) := by
          unfold bghProfile; split_ifs
          · linarith
          · linarith
          · have hfrac : (x - u) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
            have _hxd_nn : 0 ≤ x - δ := (sub_pos.mpr hδx).le
            calc V * (((x - δ) / V) * Real.exp ((x - δ) ^ 2 / (2 * V)) * ((x - u) / δ))
                = (x - δ) * Real.exp ((x - δ) ^ 2 / (2 * V)) * ((x - u) / δ) := by
                  field_simp [hV.ne']
              _ ≤ (x - δ) * Real.exp ((x - δ) ^ 2 / (2 * V)) * 1 :=
                  mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ ≤ u * Real.exp ((x - δ) ^ 2 / (2 * V)) :=
                  (mul_one _).trans_le (mul_le_mul_of_nonneg_right hgt_xd.le (Real.exp_pos _).le)
          · linarith
        split_ifs <;> linarith
      · rw [max_eq_left hu_pos.le]
        have huψ := mul_le_mul_of_nonneg_left
          (exp_sub_one_le_bghAntideriv hV hδ hδx (by linarith)) hu_pos.le
        have hprof : bghProfile V x δ u = 0 := by
          unfold bghProfile; rcases eq_or_lt_of_le hge_x with rfl | hgt
          · split_ifs <;> first | linarith | simp
          · split_ifs <;> linarith
        have hxu := mul_le_mul_of_nonneg_right hge_x (Real.exp_pos ((x - δ) ^ 2 / (2 * V))).le
        rw [hprof, mul_zero, sub_zero]; split_ifs <;> linarith

private lemma integral_mul_bghAntideriv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V x δ : ℝ} (hV : 0 < V) (hδ : 0 < δ) (hδx : δ < x)
    {h : EuclideanSpace ℝ ι → ℝ} (hh_lip : LipschitzWith (Real.toNNReal (Real.sqrt V)) h)
    (hh_mean : ∫ z, h z ∂multivariateGaussian 0 (1 : Matrix ι ι ℝ) = 0) :
    ∫ z, h z * bghAntideriv V x δ (h z) ∂multivariateGaussian 0 (1 : Matrix ι ι ℝ) ≤
      V * ∫ z, bghProfile V x δ (h z) ∂multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let M : ℝ := (x / V) * Real.exp (x ^ 2 / (2 * V))
  have hx : 0 < x := hδ.trans hδx; have hM_nn : 0 ≤ M := by positivity
  have hψ_lip := lipschitzWith_bghAntideriv hV hδ hδx; have hψh_lip := hψ_lip.comp hh_lip
  have hcov := covariance_multivariateGaussian_eq_integral_inner_gradient_of_posDef
    (0 : EuclideanSpace ℝ ι) Matrix.PosDef.one hh_lip hψh_lip
  rw [hh_mean, zero_mul, sub_zero] at hcov
  change ∫ z, h z * (bghAntideriv V x δ ∘ h) z ∂ν ≤ V * ∫ z, bghProfile V x δ (h z) ∂ν; rw [hcov]
  have hcont_prof : Continuous (fun z : EuclideanSpace ℝ ι ↦ bghProfile V x δ (h z)) :=
    (continuous_bghProfile hδ hδx).comp hh_lip.continuous
  refine intervalIntegral_unit_le_of_le
    (mul_nonneg hV.le (integral_nonneg fun z ↦ bghProfile_nonneg hV hδ hδx (h z))) fun α hα ↦ ?_
  have hα' : α ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hα.1], hα.2⟩
  let Pα := gaussianInterpLaw (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) α
  have hprob : IsProbabilityMeasure Pα := by
    dsimp only [Pα]; rw [gaussianInterpLaw_def]; infer_instance
  have hν_ac : ν ≪ volume := by
    dsimp only [ν]; rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0]
    exact withDensity_absolutelyContinuous volume _
  have hae_chain_ν : ∀ᵐ z : EuclideanSpace ℝ ι ∂ν,
      gradient (bghAntideriv V x δ ∘ h) z = bghProfile V x δ (h z) • gradient h z :=
    hν_ac.ae_le (hh_lip.ae_differentiableAt.mono fun z hz ↦
      ((hasDerivAt_bghAntideriv hδ hδx (h z)).comp_hasGradientAt hz.hasGradientAt).gradient)
  have hmp2 := measurePreserving_snd_gaussianInterpLaw
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one hα'
  have hae_chain_Pα := hmp2.quasiMeasurePreserving.ae hae_chain_ν
  have hgrad_h (z : EuclideanSpace ℝ ι) : ‖gradient h z‖ ≤ Real.sqrt V := by
    have hb := norm_gradient_le_of_lipschitzWith hh_lip z
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg V)] at hb
  have hgrad_ψh (z : EuclideanSpace ℝ ι) :
      ‖gradient (bghAntideriv V x δ ∘ h) z‖ ≤ M * Real.sqrt V := by
    have hb := norm_gradient_le_of_lipschitzWith hψh_lip z; dsimp only [M] at hM_nn ⊢
    simpa only [NNReal.coe_mul, Real.coe_toNNReal _ hM_nn,
      Real.coe_toNNReal _ (Real.sqrt_nonneg V)] using hb
  have hmeas_lhs : Measurable (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient (bghAntideriv V x δ ∘ h) (sumEquivProd w).2⟫_ℝ) := by
    simp_rw [one_toEuclideanLin_apply]; fun_prop
  have hint_lhs : Integrable (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient (bghAntideriv V x δ ∘ h) (sumEquivProd w).2⟫_ℝ) Pα :=
    Integrable.of_bound hmeas_lhs.aestronglyMeasurable (Real.sqrt V * (M * Real.sqrt V))
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, one_toEuclideanLin_apply]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hgrad_h _) (hgrad_ψh _) (norm_nonneg _) (Real.sqrt_nonneg V)))
  have hint_rhs : Integrable (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      V * bghProfile V x δ (h (sumEquivProd w).2)) Pα :=
    Integrable.of_bound
      ((continuous_const.mul (hcont_prof.comp (by fun_prop))).aestronglyMeasurable) (V * M)
      (.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hV.le (bghProfile_nonneg hV hδ hδx _))]
        exact mul_le_mul_of_nonneg_left (bghProfile_le_bound hV hδ hδx _) hV.le)
  have hae_le : ∀ᵐ w : EuclideanSpace ℝ (ι ⊕ ι) ∂Pα,
      ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
        gradient (bghAntideriv V x δ ∘ h) (sumEquivProd w).2⟫_ℝ ≤
        V * bghProfile V x δ (h (sumEquivProd w).2) := by
    filter_upwards [hae_chain_Pα] with w hw
    rw [one_toEuclideanLin_apply, hw, real_inner_smul_right]
    have hinner : ⟪gradient h (sumEquivProd w).1, gradient h (sumEquivProd w).2⟫_ℝ ≤ V :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (hgrad_h _) (hgrad_h _) (norm_nonneg _) (Real.sqrt_nonneg V)).trans_eq
          (Real.mul_self_sqrt hV.le)))
    exact (mul_le_mul_of_nonneg_left hinner (bghProfile_nonneg hV hδ hδx _)).trans_eq (mul_comm _ _)
  calc ∫ w, ⟪(1 : Matrix ι ι ℝ).toEuclideanLin (gradient h (sumEquivProd w).1),
          gradient (bghAntideriv V x δ ∘ h) (sumEquivProd w).2⟫_ℝ ∂Pα
      ≤ ∫ w, V * bghProfile V x δ (h (sumEquivProd w).2) ∂Pα :=
        integral_mono_ae hint_lhs hint_rhs hae_le
    _ = V * ∫ z, bghProfile V x δ (h z) ∂ν := by
        rw [integral_const_mul]; dsimp only [Pα, ν]
        exact congrArg (V * ·) (hmp2.hasLaw.integral_comp hcont_prof.aestronglyMeasurable)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bobkov–Götze–Houdré `1/x`-prefactor Gaussian concentration inequality**: for
positive-semidefinite `S`, `K`-Lipschitz `f` with `0 < covGradSupSq S f`, and `x > 0`,
`P(f(X) - E[f(X)] ≥ x) ≤ (E[(f(X) - E[f(X)])⁺] / x) exp(-x² / (2 covGradSupSq S f))`. -/
theorem measureReal_sub_integral_ge_le_posPart_div_mul_exp (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f)
    {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      ((∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S) / x) *
        Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) := by
  let P := multivariateGaussian μ S
  let ν := multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)
  let m : ℝ := ∫ z, f z ∂P; let V : ℝ := covGradSupSq S f
  let h : EuclideanSpace ℝ ι → ℝ := fun z ↦ f (μ + (CFC.sqrt S).toEuclideanLin z) - m
  have hcomp_lip := lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
  have hh_lip : LipschitzWith (Real.toNNReal (Real.sqrt V)) h :=
    lipschitzWith_sub_const hcomp_lip m
  have hmp := measurePreserving_add_sqrt_multivariateGaussian μ hS
  have hm_eq : ∫ z, f (μ + (CFC.sqrt S).toEuclideanLin z) ∂ν = m :=
    hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
  have hh_mean : ∫ z, h z ∂ν = 0 := by
    dsimp only [h]
    rw [integral_sub (integrable_of_lipschitzWith hcomp_lip) (integrable_const m), hm_eq,
      integral_const, probReal_univ, one_smul, sub_self]
  have hmeas_y : MeasurableSet {y : EuclideanSpace ℝ ι | x ≤ f y - m} :=
    (isClosed_le continuous_const (hf.continuous.sub continuous_const)).measurableSet
  have hprob_eq : P.real {y | x ≤ f y - m} = ν.real {z | x ≤ h z} := by
    dsimp only [P, ν]
    rw [measureReal_def, measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hmeas_y]
    rfl
  have hposPart_eq : ∫ y, max (f y - m) 0 ∂P = ∫ z, max (h z) 0 ∂ν := by
    simpa only [Function.comp_def, h] using (hmp.hasLaw.integral_comp (f := fun y ↦ max (f y - m) 0)
      ((hf.continuous.sub continuous_const).max continuous_const).aestronglyMeasurable).symm
  rw [hprob_eq, hposPart_eq]
  have hh_mem : MemLp h 2 ν := memLp_two_of_lipschitzWith hh_lip
  have hmax_int : Integrable (fun z ↦ max (h z) 0) ν := integrable_posPart_of_lipschitzWith hh_lip
  have hmeas_z : MeasurableSet {z : EuclideanSpace ℝ ι | x ≤ h z} :=
    (isClosed_le continuous_const hh_lip.continuous).measurableSet
  have hstep (δ : ℝ) (hδ : 0 < δ) (hδx : δ < x) :
      ν.real {z | x ≤ h z} ≤
        ((∫ z, max (h z) 0 ∂ν) / x) * Real.exp (-(x - δ) ^ 2 / (2 * V)) := by
    let c : ℝ := x * Real.exp ((x - δ) ^ 2 / (2 * V))
    let M : ℝ := (x / V) * Real.exp (x ^ 2 / (2 * V))
    have hM_nn : 0 ≤ M := by positivity
    have hint_ind : Integrable (Set.indicator {z | x ≤ h z} (fun _ ↦ c)) ν :=
      (integrable_const c).indicator hmeas_z
    have hint_hψ : Integrable (fun z ↦ h z * bghAntideriv V x δ (h z)) ν := by
      have hψ_lip := lipschitzWith_bghAntideriv hpos hδ hδx
      refine (hh_mem.integrable_sq.const_mul M).mono'
        (hh_lip.continuous.mul ((hψ_lip.comp hh_lip).continuous)).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      have hd := hψ_lip.dist_le_mul (h z) 0
      rw [bghAntideriv_of_nonpos le_rfl, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero,
        Real.coe_toNNReal _ hM_nn] at hd
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (by rw [← sq_abs (h z)]; ring)
    have hint_prof : Integrable (fun z ↦ V * bghProfile V x δ (h z)) ν :=
      Integrable.of_bound ((continuous_const.mul ((continuous_bghProfile hδ hδx).comp
        hh_lip.continuous)).aestronglyMeasurable) (V * M) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos.le (bghProfile_nonneg hpos hδ hδx _))]
        exact mul_le_mul_of_nonneg_left (bghProfile_le_bound hpos hδ hδx _) hpos.le)
    have hmono := integral_mono (hint_ind.sub hmax_int) (hint_hψ.sub hint_prof) fun z ↦ by
      simpa only [Pi.sub_apply, Set.indicator_apply, Set.mem_ofPred_eq, c] using
        pointwise_bgh_ineq hpos hδ hδx (h z)
    dsimp only [Pi.sub_apply] at hmono
    rw [integral_sub hint_ind hmax_int, integral_indicator_const c hmeas_z, smul_eq_mul,
      integral_sub hint_hψ hint_prof, integral_const_mul] at hmono
    have hcov_le := integral_mul_bghAntideriv_le hpos hδ hδx hh_lip hh_mean
    have hprod_le : ν.real {z | x ≤ h z} * (x * Real.exp ((x - δ) ^ 2 / (2 * V))) ≤
        ∫ z, max (h z) 0 ∂ν := by dsimp only [c] at hmono; linarith
    rw [← le_div_iff₀ (by positivity : 0 < x * Real.exp ((x - δ) ^ 2 / (2 * V)))] at hprod_le
    exact hprod_le.trans_eq (by rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_div])
  let δseq : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      tendsto_const_nhds)
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      ((∫ z, max (h z) 0 ∂ν) / x) * Real.exp (-(x - δseq n) ^ 2 / (2 * V))) atTop
      (𝓝 (((∫ z, max (h z) 0 ∂ν) / x) * Real.exp (-x ^ 2 / (2 * V)))) := by
    have hcont : Continuous (fun s : ℝ ↦
        ((∫ z, max (h z) 0 ∂ν) / x) * Real.exp (-(x - s) ^ 2 / (2 * V))) := by fun_prop
    simpa only [Function.comp_def, sub_zero] using (hcont.tendsto 0).comp hδ_tend
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hrhs_tend fun n ↦ ?_
  exact hstep (δseq n) (div_pos hx (by positivity))
    (div_lt_self hx (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Comparison between the centered positive-part prefactor and the explicit `√π / (2 √2 x)`
prefactor in the Bobkov–Götze–Houdré tail inequality. -/
theorem posPart_div_mul_exp_le_sqrt_pi_prefactor (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) {x : ℝ} (hx : 0 < x) :
    ((∫ y, max (f y - ∫ z, f z ∂multivariateGaussian μ S) 0 ∂multivariateGaussian μ S) / x) *
        Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt (covGradSupSq S f) *
        Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) :=
  mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
    (integral_posPart_sub_integral_le_sqrt_pi_prefactor μ hS hf) hx.le).trans_eq (by ring))
    (Real.exp_pos _).le

/-- Explicit `(√π / (2 √2 x)) √(covGradSupSq S f)` prefactor form of the Bobkov–Götze–Houdré
Gaussian concentration inequality for `0 < covGradSupSq S f` and `x > 0`. -/
theorem measureReal_sub_integral_ge_le_sqrt_pi_prefactor (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) (hpos : 0 < covGradSupSq S f)
    {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt (covGradSupSq S f) *
        Real.exp (-x ^ 2 / (2 * covGradSupSq S f)) :=
  (measureReal_sub_integral_ge_le_posPart_div_mul_exp μ hS hf hpos hx).trans
    (posPart_div_mul_exp_le_sqrt_pi_prefactor μ hS hf hx)

end BGHPrefactor

/-! ### 3. Spectral and Coordinate-Maximum `1/x`-Prefactor Corollaries -/

section SpectralAndCoordMaxPrefactor

private lemma sqrt_iSup_norm_gradient_sq_eq {ι : Type*} [Fintype ι] {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f) :
    Real.sqrt (⨆ y : EuclideanSpace ℝ ι, ‖gradient f y‖ ^ 2) =
      ⨆ y : EuclideanSpace ℝ ι, ‖gradient f y‖ := by
  have hbdd : BddAbove (Set.range fun y : EuclideanSpace ℝ ι ↦ ‖gradient f y‖) :=
    ⟨(K : ℝ), by rintro _ ⟨y, rfl⟩; exact norm_gradient_le_of_lipschitzWith hf y⟩
  have hbdd_sq : BddAbove (Set.range fun y : EuclideanSpace ℝ ι ↦ ‖gradient f y‖ ^ 2) :=
    ⟨(K : ℝ) ^ 2, by
      rintro _ ⟨y, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_of_lipschitzWith hf y) 2⟩
  have hiSup_nn : 0 ≤ ⨆ y : EuclideanSpace ℝ ι, ‖gradient f y‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine le_antisymm ?_ (ciSup_le fun y ↦ by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (le_ciSup hbdd_sq y))
  have hsq_le : (⨆ y : EuclideanSpace ℝ ι, ‖gradient f y‖ ^ 2) ≤
      (⨆ y : EuclideanSpace ℝ ι, ‖gradient f y‖) ^ 2 :=
    ciSup_le fun y ↦ pow_le_pow_left₀ (norm_nonneg _) (le_ciSup hbdd y) 2
  simpa only [Real.sqrt_sq hiSup_nn] using Real.sqrt_le_sqrt hsq_le

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Weak-second-moment spectral `1/x`-prefactor concentration bound for `K`-Lipschitz `f` under
`multivariateGaussian μ S` when `0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2` and `x > 0`. -/
theorem measureReal_sub_integral_ge_le_maxEigenvalueQuad_prefactor
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {K : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : LipschitzWith K f)
    (hpos : 0 < maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real {y | x ≤ f y - ∫ z, f z ∂multivariateGaussian μ S} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt (maxEigenvalueQuad S) *
        (⨆ y, ‖gradient f y‖) *
        Real.exp (-x ^ 2 / (2 * (maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2))) := by
  let P := multivariateGaussian μ S; let V : ℝ := covGradSupSq S f
  let W : ℝ := maxEigenvalueQuad S * ⨆ y, ‖gradient f y‖ ^ 2
  have hsqrt_W : Real.sqrt W = Real.sqrt (maxEigenvalueQuad S) * ⨆ y, ‖gradient f y‖ := by
    dsimp only [W]
    rw [Real.sqrt_mul (maxEigenvalueQuad_nonneg hS), sqrt_iSup_norm_gradient_sq_eq hf]
  rcases eq_or_lt_of_le (covGradSupSq_nonneg S f) with hV0 | hV_pos
  · have hzero_lip : LipschitzWith 0
        (fun z : EuclideanSpace ℝ ι ↦ f (μ + (CFC.sqrt S).toEuclideanLin z)) := by
      simpa only [← hV0, Real.sqrt_zero, Real.toNNReal_zero] using
        lipschitzWith_comp_sqrt_of_lipschitzWith hS μ hf
    have hconst (z : EuclideanSpace ℝ ι) : f (μ + (CFC.sqrt S).toEuclideanLin z) = f μ := by
      have hd := hzero_lip.dist_le_mul z 0
      simpa only [NNReal.coe_zero, zero_mul, Real.dist_eq, map_zero, add_zero, abs_nonpos_iff,
        sub_eq_zero] using hd
    have hmp := measurePreserving_add_sqrt_multivariateGaussian μ hS
    have hm_eq : ∫ z, f z ∂P = f μ := by
      have hpull := hmp.hasLaw.integral_comp hf.continuous.aestronglyMeasurable
      simp only [Function.comp_def, hconst, integral_const, probReal_univ, one_smul] at hpull
      exact hpull.symm
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ ι | x ≤ f y - f μ} :=
      (isClosed_le continuous_const (hf.continuous.sub continuous_const)).measurableSet
    have hlhs_zero : P.real {y | x ≤ f y - ∫ z, f z ∂P} = 0 := by
      rw [hm_eq]; dsimp only [P]
      rw [measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hmeas]
      have hempty : (fun z : EuclideanSpace ℝ ι ↦ μ + (CFC.sqrt S).toEuclideanLin z) ⁻¹'
          {y | x ≤ f y - f μ} = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hconst z, sub_self,
          Set.mem_empty_iff_false, iff_false, not_le]; exact hx
      rw [hempty, measure_empty, ENNReal.toReal_zero]
    have _hsqrt_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hpos
    rw [hlhs_zero, mul_assoc _ (Real.sqrt (maxEigenvalueQuad S)), ← hsqrt_W]; positivity
  · have hVW : V ≤ W := covGradSupSq_le_maxEigenvalueQuad_mul hS hf
    have hexp_le : Real.exp (-x ^ 2 / (2 * V)) ≤ Real.exp (-x ^ 2 / (2 * W)) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
    calc P.real {y | x ≤ f y - ∫ z, f z ∂P}
        ≤ (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt V *
            Real.exp (-x ^ 2 / (2 * V)) :=
          measureReal_sub_integral_ge_le_sqrt_pi_prefactor μ hS hf hV_pos hx
      _ ≤ (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt W *
            Real.exp (-x ^ 2 / (2 * W)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVW) (by positivity))
            hexp_le (Real.exp_pos _).le (by positivity)
      _ = (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) * Real.sqrt (maxEigenvalueQuad S) *
            (⨆ y, ‖gradient f y‖) * Real.exp (-x ^ 2 / (2 * W)) := by rw [hsqrt_W]; ring

/-- Strong-second-moment `1/x`-prefactor concentration bound for the coordinate maximum `coordMax`
in terms of its centered positive-part expectation and maximum diagonal variance `sup_i S_{ii}`. -/
theorem measureReal_coordMax_sub_integral_ge_le_posPart_prefactor
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
        {y | x ≤ coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S} ≤
      ((∫ y, max (coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S) 0
          ∂multivariateGaussian μ S) / x) *
        Real.exp (-x ^ 2 / (2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)) := by
  have hcov : covGradSupSq S coordMax = Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i :=
    covGradSupSq_coordMax_eq_sup_diag hS
  have h := measureReal_sub_integral_ge_le_posPart_div_mul_exp μ hS lipschitzWith_coordMax
    (hcov.symm ▸ hpos) hx
  rwa [hcov] at h

/-- Explicit `(√π / (2 √2 x)) √(sup_i S_{ii})` prefactor concentration bound for the coordinate
maximum `coordMax` under `multivariateGaussian μ S`. -/
theorem measureReal_coordMax_sub_integral_ge_le_sqrt_pi_prefactor
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) {x : ℝ} (hx : 0 < x) :
    (multivariateGaussian μ S).real
        {y | x ≤ coordMax y - ∫ z, coordMax z ∂multivariateGaussian μ S} ≤
      (Real.sqrt Real.pi / (2 * Real.sqrt 2 * x)) *
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i) *
        Real.exp (-x ^ 2 / (2 * Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i)) := by
  have hcov : covGradSupSq S coordMax = Finset.univ.sup' Finset.univ_nonempty fun i ↦ S i i :=
    covGradSupSq_coordMax_eq_sup_diag hS
  have h := measureReal_sub_integral_ge_le_sqrt_pi_prefactor μ hS lipschitzWith_coordMax
    (hcov.symm ▸ hpos) hx
  rwa [hcov] at h

end SpectralAndCoordMaxPrefactor

end PaperLib.ProbabilityTheory
