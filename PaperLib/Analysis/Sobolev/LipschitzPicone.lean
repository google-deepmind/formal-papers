/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Sobolev.PiconeIdentity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Locally Lipschitz Euclidean Divergence and $C^{1,1}$ Weighted $L^1$-Hardy Inequalities

This module extends Euclidean divergence integration by parts, the weighted $L^1$
divergence-gradient inequality, and the weighted $L^1$-Hardy inequality from $C^1$/$C^2$ data to
locally Lipschitz vector fields and functions with locally Lipschitz gradients ($C^{1,1}$
regularity) on open subsets of a finite-dimensional real inner product space equipped with an
additive Haar measure.

## Mathematical summary

1. **Local integrability**: Rademacher's theorem (`LocallyLipschitzOn.ae_differentiableAt_of_mem`)
   and an orthonormal-basis expansion show `euclideanDiv F` is locally integrable on open `Ω` and
   `euclideanDiv F * φ` is integrable for compactly supported continuous `φ` with `tsupport φ ⊆ Ω`.
2. **Integration by parts and divergence vanishing**: McShane extension
   (`LipschitzOnWith.extend_real`), Lipschitz directional integration by parts
   (`LipschitzWith.integral_lineDeriv_mul_eq`), and Parseval's identity yield
   `∫ x in Ω, u x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient u x, F x⟫_ℝ ∂μ` and
   `∫ x in Ω, euclideanDiv F x ∂μ = 0` when `tsupport F ⊆ Ω` is compact.
3. **Weighted $L^1$ bounds**: Smooth regularization `u_n = √(u² + δ_n²) - δ_n` and dominated
   convergence yield the weighted $L^1$ divergence-gradient inequality for locally Lipschitz `F`
   (`‖F‖ ≤ 1`) and the $C^{1,1}$ weighted $L^1$-Hardy inequality for `F = -‖gradient f‖⁻¹ • ∇f`.
4. **Non-vacuity witnesses**: One-dimensional witnesses on `(-1, 1)` certify both bounds on
   strictly $C^{1,1} \setminus C^2$ and non-$C^1$ Lipschitz data with discontinuous divergence.

## Main declarations

* `MeasureTheory.locallyIntegrableOn_euclideanDiv_of_locallyLipschitzOn`,
  `MeasureTheory.integrableOn_euclideanDiv_mul_of_locallyLipschitzOn`
* `MeasureTheory.setIntegral_euclideanDiv_mul_eq_neg_inner_gradient_of_locallyLipschitzOn`,
  `MeasureTheory.setIntegral_euclideanDiv_eq_zero_of_locallyLipschitzOn`
* `MeasureTheory.setIntegral_mul_norm_gradient_ge_div_abs_of_locallyLipschitzOn`,
  `MeasureTheory.setIntegral_mul_norm_gradient_ge_hardy_one_of_locallyLipschitzOn`
* `MeasureTheory.setIntegral_deriv_abs_ge_hardy_one_locallyLipschitz_witness`,
  `MeasureTheory.setIntegral_deriv_abs_ge_div_abs_locallyLipschitz_witness`

## References

* Xia Huang, Dong Ye, *On Sharp Anisotropic Hardy Inequalities*, arXiv:2411.12322 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter Function InnerProductSpace Metric Set Topology
open scoped ContDiff Gradient NNReal RealInnerProductSpace

/-! ### 1. Local Lipschitz Closure and Support Helpers -/

section PrivateHelpers

private lemma locallyLipschitzOn_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → F} (hf : ContDiffOn ℝ 1 f Ω) : LocallyLipschitzOn Ω f := fun x hx ↦ by
  obtain ⟨K, t, ht, hKt⟩ := (hf.contDiffAt (hΩ.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hKt⟩

private lemma locallyLipschitzOn_neg {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {Ω : Set E} {f : E → F} (hf : LocallyLipschitzOn Ω f) :
    LocallyLipschitzOn Ω (fun x ↦ -f x) := fun x hx ↦ by
  obtain ⟨K, t, ht, hKt⟩ := hf hx
  exact ⟨K, t, ht, fun y hy z hz ↦ by simpa only [edist_neg_neg] using hKt hy hz⟩

private lemma locallyLipschitzOn_smul {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set E} {a : E → ℝ} {g : E → F} (ha : LocallyLipschitzOn Ω a)
    (hg : LocallyLipschitzOn Ω g) : LocallyLipschitzOn Ω (fun x ↦ a x • g x) := fun x hx ↦ by
  obtain ⟨Ka, ta, hta, hKa⟩ := ha hx
  obtain ⟨Kg, tg, htg, hKg⟩ := hg hx
  have hba := ha.continuousOn x hx (isOpen_ball.mem_nhds (mem_ball_self (x := a x) zero_lt_one))
  have hbg := hg.continuousOn x hx (isOpen_ball.mem_nhds (mem_ball_self (x := g x) zero_lt_one))
  let Ma : ℝ≥0 := ‖a x‖₊ + 1
  let Mg : ℝ≥0 := ‖g x‖₊ + 1
  refine ⟨Ka * Mg + Ma * Kg, ((ta ∩ tg) ∩ a ⁻¹' ball (a x) 1) ∩ g ⁻¹' ball (g x) 1,
    inter_mem (inter_mem (inter_mem hta htg) hba) hbg,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  have hgy : ‖g y‖ ≤ (Mg : ℝ) := by
    have h1 : ‖g y - g x‖ < 1 := by simpa [dist_eq_norm] using hy.2
    push_cast [Mg]; linarith [norm_sub_norm_le (g y) (g x)]
  have haz : ‖a z‖ ≤ (Ma : ℝ) := by
    have h1 : ‖a z - a x‖ < 1 := by simpa [dist_eq_norm] using hz.1.2
    push_cast [Ma]; linarith [norm_sub_norm_le (a z) (a x)]
  have hda : ‖a y - a z‖ ≤ Ka * dist y z := by
    rw [← dist_eq_norm]; exact hKa.dist_le_mul y hy.1.1.1 z hz.1.1.1
  have hdg : ‖g y - g z‖ ≤ Kg * dist y z := by
    rw [← dist_eq_norm]; exact hKg.dist_le_mul y hy.1.1.2 z hz.1.1.2
  calc dist (a y • g y) (a z • g z)
      = ‖(a y - a z) • g y + a z • (g y - g z)‖ := by rw [dist_eq_norm, sub_smul, smul_sub]; abel_nf
    _ ≤ ‖(a y - a z) • g y‖ + ‖a z • (g y - g z)‖ := norm_add_le _ _
    _ = ‖a y - a z‖ * ‖g y‖ + ‖a z‖ * ‖g y - g z‖ := by simp only [norm_smul]
    _ ≤ (Ka * dist y z) * Mg + Ma * (Kg * dist y z) := by gcongr
    _ = ↑(Ka * Mg + Ma * Kg) * dist y z := by push_cast; ring

private lemma locallyLipschitzOn_inv_norm {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {Ω : Set E} {g : E → F} (hg : LocallyLipschitzOn Ω g)
    (hg_ne : ∀ x ∈ Ω, g x ≠ 0) : LocallyLipschitzOn Ω (fun x ↦ (‖g x‖)⁻¹) := fun x hx ↦ by
  obtain ⟨Kg, tg, htg, hKg⟩ := hg hx
  have hgx_pos : 0 < ‖g x‖ := norm_pos_iff.mpr (hg_ne x hx)
  set r : ℝ := ‖g x‖ / 2
  have hr : 0 < r := half_pos hgx_pos
  have hbn : (fun y ↦ ‖g y‖) ⁻¹' Ioi r ∈ 𝓝[Ω] x :=
    hg.continuousOn.norm x hx (isOpen_Ioi.mem_nhds (half_lt_self hgx_pos))
  let r2 : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
  have hr2 : (r2 : ℝ) = r ^ 2 := rfl
  refine ⟨Kg / r2, tg ∩ (fun y ↦ ‖g y‖) ⁻¹' Ioi r, inter_mem htg hbn,
    lipschitzOnWith_iff_dist_le_mul.mpr fun y hy z hz ↦ ?_⟩
  have hgy_pos : 0 < ‖g y‖ := hr.trans hy.2
  have hgz_pos : 0 < ‖g z‖ := hr.trans hz.2
  have hdiff : |‖g z‖ - ‖g y‖| ≤ Kg * dist y z :=
    (abs_norm_sub_norm_le (g z) (g y)).trans <| by
      rw [← dist_eq_norm, dist_comm]; exact hKg.dist_le_mul y hy.1 z hz.1
  have hprod : r ^ 2 ≤ ‖g y‖ * ‖g z‖ := by
    rw [sq]; exact mul_le_mul hy.2.le hz.2.le hr.le hgy_pos.le
  calc dist (‖g y‖⁻¹) (‖g z‖⁻¹)
      = |(‖g z‖ - ‖g y‖) / (‖g y‖ * ‖g z‖)| := by
        rw [Real.dist_eq, inv_sub_inv hgy_pos.ne' hgz_pos.ne']
    _ = |‖g z‖ - ‖g y‖| / (‖g y‖ * ‖g z‖) := by rw [abs_div, abs_of_pos (mul_pos hgy_pos hgz_pos)]
    _ ≤ (Kg * dist y z) / r ^ 2 := div_le_div₀ (by positivity) hdiff (sq_pos_of_pos hr) hprod
    _ = ↑(Kg / r2) * dist y z := by rw [NNReal.coe_div, hr2]; ring

private lemma locallyLipschitzOn_inv_norm_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} {g : E → F}
    (hg : LocallyLipschitzOn Ω g) (hg_ne : ∀ x ∈ Ω, g x ≠ 0) :
    LocallyLipschitzOn Ω (fun x ↦ (‖g x‖)⁻¹ • g x) :=
  locallyLipschitzOn_smul (locallyLipschitzOn_inv_norm hg hg_ne) hg

private lemma locallyLipschitzOn_inner_const_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set E} {F : E → E} (hF : LocallyLipschitzOn Ω F) (v : E) :
    LocallyLipschitzOn Ω (fun y ↦ ⟪v, F y⟫_ℝ) := fun x hx ↦ by
  obtain ⟨K, t, ht, hKt⟩ := hF hx
  exact ⟨‖innerSL ℝ v‖₊ * K, t, ht, (innerSL ℝ v).lipschitzWith.comp_lipschitzOnWith hKt⟩

private lemma hasCompactSupport_of_vanish_of_eq_zero {E G H : Type*} [TopologicalSpace E]
    [Zero G] [Zero H] {u : E → G} {g : E → H} (hsupp : HasCompactSupport u)
    (hg : ∀ x, u x = 0 → g x = 0) : HasCompactSupport g :=
  hsupp.mono' fun x hx ↦ by_contra fun h ↦ hx (hg x (image_eq_zero_of_notMem_tsupport h))

private lemma tsupport_subset_of_vanish_of_eq_zero {E G H : Type*} [TopologicalSpace E]
    [Zero G] [Zero H] {u : E → G} {g : E → H} (hg : ∀ x, u x = 0 → g x = 0) :
    tsupport g ⊆ tsupport u :=
  closure_mono fun x hx ↦ by_contra fun hu ↦ hx (hg x (by simpa using hu))

private lemma integrableOn_of_continuousOn_of_vanish {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω K : Set E}
    (hK : IsCompact K) (hsub : K ⊆ Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (hvan : ∀ x, x ∉ K → g x = 0) : IntegrableOn g Ω μ := by
  have hind : Integrable (K.indicator g) μ :=
    (integrable_indicator_iff hK.measurableSet).mpr ((hg.mono hsub).integrableOn_compact hK)
  have heq : K.indicator g = g := funext fun x ↦ by by_cases hx : x ∈ K <;> simp [hx, hvan]
  exact (heq ▸ hind).integrableOn

private lemma integrableOn_mul_of_locallyIntegrableOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Set E} {g φ : E → ℝ}
    (hg : LocallyIntegrableOn g Ω μ) (hφ : ContinuousOn φ Ω) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ Ω) : IntegrableOn (fun x ↦ g x * φ x) Ω μ := by
  have hind : Integrable ((tsupport φ).indicator (fun x ↦ g x * φ x)) μ :=
    (integrable_indicator_iff hsupp.measurableSet).mpr
      ((hg.integrableOn_compact_subset hsub hsupp).mul_continuousOn (hφ.mono hsub) hsupp)
  have heq : (tsupport φ).indicator (fun x ↦ g x * φ x) = fun x ↦ g x * φ x :=
    funext fun x ↦ by by_cases hx : x ∈ tsupport φ <;> simp [hx, image_eq_zero_of_notMem_tsupport]
  exact (heq ▸ hind).integrableOn

end PrivateHelpers

/-! ### 2. Local Integrability and Integration by Parts for Locally Lipschitz Vector Fields -/

section LocallyLipschitzDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma locallyIntegrableOn_inner_fderiv {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : LocallyLipschitzOn Ω F) (v : E) :
    LocallyIntegrableOn (fun x ↦ ⟪v, fderiv ℝ F x v⟫_ℝ) Ω μ := by
  have hld : ∀ᵐ x ∂μ, x ∈ Ω →
      HasLineDerivAt ℝ (fun y ↦ ⟪v, F y⟫_ℝ) ⟪v, fderiv ℝ F x v⟫_ℝ x v := by
    filter_upwards [hF.ae_differentiableAt_of_mem hΩ] with x hx hxΩ
    exact ((innerSL ℝ v).hasFDerivAt.comp x (hx hxΩ).hasFDerivAt).hasLineDerivAt v
  exact (locallyLipschitzOn_inner_const_left hF v).locallyIntegrableOn_of_ae_hasLineDerivAt hΩ hld

private lemma setIntegral_mul_inner_fderiv_eq_neg {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : LocallyLipschitzOn Ω F) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (hsub : tsupport u ⊆ Ω) (v : E) :
    ∫ x in Ω, u x * ⟪v, fderiv ℝ F x v⟫_ℝ ∂μ = -∫ x in Ω, fderiv ℝ u x v * ⟪v, F x⟫_ℝ ∂μ := by
  set g : E → ℝ := fun y ↦ ⟪v, F y⟫_ℝ
  obtain ⟨δ, hδ, hδΩ⟩ := hsupp.exists_cthickening_subset_open hΩ hsub
  obtain ⟨C, hC⟩ := ((locallyLipschitzOn_inner_const_left hF v).mono
    hδΩ).exists_lipschitzOnWith_of_compact hsupp.cthickening
  obtain ⟨G, hG, hgG⟩ := hC.extend_real
  obtain ⟨D, hD⟩ := hu.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  have hGg : ∀ x ∈ tsupport u, G =ᶠ[𝓝 x] g := fun x hx ↦
    eventuallyEq_of_mem
      (mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ hx))
        (thickening_subset_cthickening _ _))
      hgG.symm
  have hlhs_global : ∫ x in Ω, u x * ⟪v, fderiv ℝ F x v⟫_ℝ ∂μ =
      ∫ x, u x * ⟪v, fderiv ℝ F x v⟫_ℝ ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsub h)]
  have h1 : ∫ x, u x * ⟪v, fderiv ℝ F x v⟫_ℝ ∂μ = ∫ x, lineDeriv ℝ G x v * u x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hF.ae_differentiableAt_of_mem hΩ] with x hx
    by_cases hxK : x ∈ tsupport u
    · have hld : HasLineDerivAt ℝ g ⟪v, fderiv ℝ F x v⟫_ℝ x v :=
        ((innerSL ℝ v).hasFDerivAt.comp x (hx (hsub hxK)).hasFDerivAt).hasLineDerivAt v
      rw [(hld.congr_of_eventuallyEq (hGg x hxK)).lineDeriv, mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hxK]
  have h2 : ∫ x, lineDeriv ℝ u x (-v) * G x ∂μ = -∫ x, fderiv ℝ u x v * g x ∂μ := by
    rw [← integral_neg]
    congr 1
    funext x
    rw [lineDeriv_neg, (hu.differentiable one_ne_zero x).lineDeriv_eq_fderiv, neg_mul]
    by_cases hxK : x ∈ tsupport u
    · have hGx : G x = g x := (hgG (self_subset_cthickening _ hxK)).symm
      rw [hGx]
    · simp [fderiv_of_notMem_tsupport ℝ hxK]
  have hrhs_global : ∫ x in Ω, fderiv ℝ u x v * g x ∂μ = ∫ x, fderiv ℝ u x v * g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsub h)]
  rw [hlhs_global, h1, hG.integral_lineDeriv_mul_eq (μ := μ) hD hsupp v, h2, hrhs_global]

/-- The Euclidean divergence of a locally Lipschitz vector field on an open set `Ω` is locally
integrable on `Ω` with respect to any additive Haar measure. -/
theorem locallyIntegrableOn_euclideanDiv_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : LocallyLipschitzOn Ω F) : LocallyIntegrableOn (euclideanDiv F) Ω μ := by
  set b := stdOrthonormalBasis ℝ E
  have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      LocallyIntegrableOn (fun x ↦ ∑ i ∈ s, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ) Ω μ := by
    intro s
    classical
    refine Finset.induction_on s (by simpa using locallyIntegrableOn_const (0 : ℝ))
      fun a s' ha ih ↦ ?_
    convert (locallyIntegrableOn_inner_fderiv (μ := μ) hΩ hF (b a)).add ih using 1
    exact funext fun x ↦ Finset.sum_insert ha
  have heq : euclideanDiv F = fun x ↦ ∑ i, ⟪b i, fderiv ℝ F x (b i)⟫_ℝ :=
    funext fun x ↦ euclideanDiv_eq_sum_inner b F x
  rw [heq]
  exact hsum Finset.univ

/-- For an open set `Ω`, a locally Lipschitz vector field `F` on `Ω`, and a compactly supported
function `φ : E → ℝ` that is continuous on `Ω` with `tsupport φ ⊆ Ω`, the product
`x ↦ euclideanDiv F x * φ x` is integrable on `Ω`. -/
theorem integrableOn_euclideanDiv_mul_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : LocallyLipschitzOn Ω F) {φ : E → ℝ} (hφ : ContinuousOn φ Ω)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    IntegrableOn (fun x ↦ euclideanDiv F x * φ x) Ω μ :=
  integrableOn_mul_of_locallyIntegrableOn
    (locallyIntegrableOn_euclideanDiv_of_locallyLipschitzOn hΩ hF) hφ hsupp hsub

/-- Integration by parts for Euclidean divergence of a locally Lipschitz vector field on an open
set `Ω`: for `F` locally Lipschitz on `Ω` and a compactly supported `C¹` test function `u` with
`tsupport u ⊆ Ω`,
`∫ x in Ω, u x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient u x, F x⟫_ℝ ∂μ`. -/
theorem setIntegral_euclideanDiv_mul_eq_neg_inner_gradient_of_locallyLipschitzOn {Ω : Set E}
    (hΩ : IsOpen Ω) {F : E → E} (hF : LocallyLipschitzOn Ω F) {u : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, u x * euclideanDiv F x ∂μ = -∫ x in Ω, ⟪gradient u x, F x⟫_ℝ ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hlhs_eq : (fun x ↦ u x * euclideanDiv F x) =
      fun x ↦ ∑ i, u x * ⟪b i, fderiv ℝ F x (b i)⟫_ℝ :=
    funext fun x ↦ by rw [euclideanDiv_eq_sum_inner b F x, Finset.mul_sum]
  have hrhs_eq : (fun x ↦ ⟪gradient u x, F x⟫_ℝ) =
      fun x ↦ ∑ i, fderiv ℝ u x (b i) * ⟪b i, F x⟫_ℝ := funext fun x ↦ by
    rw [← b.sum_inner_mul_inner (gradient u x) (F x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left]
  have hint_lhs : ∀ i, IntegrableOn (fun x ↦ u x * ⟪b i, fderiv ℝ F x (b i)⟫_ℝ) Ω μ := fun i ↦ by
    simpa only [mul_comm (u _)] using integrableOn_mul_of_locallyIntegrableOn
      (locallyIntegrableOn_inner_fderiv (μ := μ) hΩ hF (b i))
      hu.continuous.continuousOn hsupp hsub
  have hint_rhs : ∀ i, IntegrableOn (fun x ↦ fderiv ℝ u x (b i) * ⟪b i, F x⟫_ℝ) Ω μ := fun i ↦
    integrableOn_of_continuousOn_of_vanish hsupp hsub
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.mul
        (continuousOn_const.inner hF.continuousOn))
      fun x hx ↦ by simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [hlhs_eq, hrhs_eq, integral_finsetSum _ fun i _ ↦ hint_lhs i,
    integral_finsetSum _ fun i _ ↦ hint_rhs i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ setIntegral_mul_inner_fderiv_eq_neg hΩ hF hu hsupp hsub (b i)

/-- Compact-support divergence theorem on an open set `Ω` for locally Lipschitz vector fields: if
`F` is locally Lipschitz on `Ω` with compact support contained in `Ω`, then
`∫ x in Ω, euclideanDiv F x ∂μ = 0`. -/
theorem setIntegral_euclideanDiv_eq_zero_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (hF : LocallyLipschitzOn Ω F) (hsupp : HasCompactSupport F)
    (hsub : tsupport F ⊆ Ω) : ∫ x in Ω, euclideanDiv F x ∂μ = 0 := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ := hsupp.exists_contDiff_cutoff_eventuallyEq_one hΩ hsub
  have hibp := setIntegral_euclideanDiv_mul_eq_neg_inner_gradient_of_locallyLipschitzOn (μ := μ)
    hΩ hF (hχ.of_le (by simp)) hχc hχs
  have hlhs : ∫ x in Ω, χ x * euclideanDiv F x ∂μ = ∫ x in Ω, euclideanDiv F x ∂μ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ ?_
    by_cases hx : x ∈ tsupport F
    · rw [(hχ1 x hx).self_of_nhds, one_mul]
    · simp [euclideanDiv_eq_zero_of_notMem_tsupport hx]
  have hrhs : ∫ x in Ω, ⟪gradient χ x, F x⟫_ℝ ∂μ = 0 := by
    have hzero : ∀ x ∈ Ω, ⟪gradient χ x, F x⟫_ℝ = 0 := fun x _ ↦ by
      by_cases hx : x ∈ tsupport F
      · have hconst : χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := hχ1 x hx
        have hfd : fderiv ℝ χ x = 0 := by rw [hconst.fderiv_eq, fderiv_fun_const]
        simp [gradient, hfd]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [setIntegral_congr_fun hΩ.measurableSet hzero, integral_zero]
  rw [hlhs, hrhs, neg_zero] at hibp
  exact hibp

end LocallyLipschitzDivergence

/-! ### 3. Weighted $L^1$ Divergence-Gradient and $C^{1,1}$ Hardy Inequalities -/

section WeightedL1LocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Weighted $L^1$ divergence-gradient inequality on an open set `Ω` for locally Lipschitz vector
fields: for a nonnegative `C¹` weight `V`, a locally Lipschitz vector field `F` with `‖F x‖ ≤ 1` on
`Ω`, and a compactly supported `C¹` test function `u` with `tsupport u ⊆ Ω`,
`∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ ≤ ∫ x in Ω, V x * ‖gradient u x‖ ∂μ`. -/
theorem setIntegral_mul_norm_gradient_ge_div_abs_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {F : E → E} (hF : LocallyLipschitzOn Ω F) (hF_norm : ∀ x ∈ Ω, ‖F x‖ ≤ 1)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    ∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := by
  set G : E → E := fun y ↦ V y • F y
  have hG : LocallyLipschitzOn Ω G :=
    locallyLipschitzOn_smul (locallyLipschitzOn_of_contDiffOn hΩ hV) hF
  set δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ inv_pos.mpr (by positivity)
  set reg : ℕ → E → ℝ := fun n x ↦ √(u x ^ 2 + δ n ^ 2) - δ n
  have hreg_nonneg : ∀ n x, 0 ≤ reg n x := fun n x ↦ sub_nonneg.mpr <|
    (Real.sqrt_sq (hδ_pos n).le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg (u x)]))
  have hreg_le_abs : ∀ n x, reg n x ≤ |u x| := fun n x ↦ sub_le_iff_le_add.mpr <|
    (Real.sqrt_le_left (by positivity)).mpr <| by
      nlinarith [sq_abs (u x), abs_nonneg (u x), hδ_pos n]
  have hreg_zero : ∀ n x, u x = 0 → reg n x = 0 := fun n x hx ↦ by
    simp [reg, hx, Real.sqrt_sq (hδ_pos n).le]
  have hreg_cd : ∀ n, ContDiff ℝ 1 (reg n) := fun n ↦
    (((hu.pow 2).add contDiff_const).sqrt fun x ↦ by positivity [hδ_pos n]).sub contDiff_const
  have hreg_supp : ∀ n, HasCompactSupport (reg n) := fun n ↦
    hasCompactSupport_of_vanish_of_eq_zero hsupp (hreg_zero n)
  have hreg_sub : ∀ n, tsupport (reg n) ⊆ Ω := fun n ↦
    (tsupport_subset_of_vanish_of_eq_zero (hreg_zero n)).trans hsub
  have hreg_grad : ∀ n x,
      gradient (reg n) x = (u x / √(u x ^ 2 + δ n ^ 2)) • gradient u x := fun n x ↦ by
    have hpos : 0 < u x ^ 2 + δ n ^ 2 := by positivity [hδ_pos n]
    have hds : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 + δ n ^ 2) - δ n)
        (u x / √(u x ^ 2 + δ n ^ 2)) (u x) := by
      have hd := (((hasDerivAt_pow 2 (u x)).add_const (δ n ^ 2)).sqrt hpos.ne').sub_const (δ n)
      convert hd using 1
      field_simp [(Real.sqrt_pos.mpr hpos).ne']; norm_num; ring
    exact (hds.comp_hasGradientAt (hu.differentiable one_ne_zero x).hasGradientAt).gradient
  have hint_rhs : IntegrableOn (fun x ↦ V x * ‖gradient u x‖) Ω μ :=
    integrableOn_of_continuousOn_of_vanish hsupp hsub
      (hV.continuousOn.mul (hu.continuous_gradient one_ne_zero).continuousOn.norm)
      fun x hx ↦ by simp [TauCeti.gradient_of_notMem_tsupport hx]
  have hstep : ∀ n, ∫ x in Ω, euclideanDiv G x * reg n x ∂μ ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := fun n ↦ by
    have hibp := setIntegral_euclideanDiv_mul_eq_neg_inner_gradient_of_locallyLipschitzOn (μ := μ)
      hΩ hG (hreg_cd n) (hreg_supp n) (hreg_sub n)
    have hlhs : ∫ x in Ω, euclideanDiv G x * reg n x ∂μ =
        ∫ x in Ω, -⟪gradient (reg n) x, G x⟫_ℝ ∂μ := by
      rw [integral_neg, ← hibp]
      exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ mul_comm _ _
    have hint_lhs : IntegrableOn (fun x ↦ -⟪gradient (reg n) x, G x⟫_ℝ) Ω μ :=
      (integrableOn_of_continuousOn_of_vanish (hreg_supp n) (hreg_sub n)
        (((hreg_cd n).continuous_gradient one_ne_zero).continuousOn.inner hG.continuousOn)
        fun x hx ↦ by simp [TauCeti.gradient_of_notMem_tsupport hx]).neg
    rw [hlhs]
    refine setIntegral_mono_on hint_lhs hint_rhs hΩ.measurableSet fun x hx ↦ ?_
    have hnorm_grad : ‖gradient (reg n) x‖ ≤ ‖gradient u x‖ := by
      rw [hreg_grad n x, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity [hδ_pos n]))]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((div_le_one (Real.sqrt_pos.mpr (by positivity [hδ_pos n]))).mpr <|
          (Real.sqrt_sq_eq_abs (u x)).symm.trans_le
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg (δ n)])))
    have hcs : -⟪gradient (reg n) x, F x⟫_ℝ ≤ ‖gradient (reg n) x‖ * ‖F x‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (gradient (reg n) x) (F x))).1]
    calc -⟪gradient (reg n) x, G x⟫_ℝ
        = V x * (-⟪gradient (reg n) x, F x⟫_ℝ) := by simp only [G, real_inner_smul_right]; ring
      _ ≤ V x * (‖gradient (reg n) x‖ * ‖F x‖) := mul_le_mul_of_nonneg_left hcs (hV_nonneg x hx)
      _ ≤ V x * (‖gradient u x‖ * 1) := by gcongr; exacts [hV_nonneg x hx, hF_norm x hx]
      _ = V x * ‖gradient u x‖ := by ring
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun x ↦ |euclideanDiv G x| * |u x|)
    (fun n ↦ (integrableOn_euclideanDiv_mul_of_locallyLipschitzOn (μ := μ)
      hΩ hG (hreg_cd n).continuous.continuousOn (hreg_supp n) (hreg_sub n)).aestronglyMeasurable)
    (by simpa only [Real.norm_eq_abs, abs_mul] using
      (integrableOn_euclideanDiv_mul_of_locallyLipschitzOn (μ := μ)
        hΩ hG hu.continuous.continuousOn hsupp hsub).norm)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hreg_nonneg n x)]
      exact mul_le_mul_of_nonneg_left (hreg_le_abs n x) (abs_nonneg _))
    (.of_forall fun x ↦ tendsto_const_nhds.mul <| by
      rw [← Real.sqrt_sq_eq_abs (u x)]
      simpa [reg] using
        (((tendsto_const_nhds (x := u x ^ 2)).add (hδ_tendsto.pow 2)).sqrt.sub hδ_tendsto)))
    (.of_forall hstep)

/-- Weighted $L^1$ Hardy inequality on an open set `Ω` at $C^{1,1}$ regularity: specializing the
locally Lipschitz $L^1$ divergence-gradient bound to the unit vector field
`F x = -(‖gradient f x‖)⁻¹ • gradient f x` for any function `f : E → ℝ` whose gradient is locally
Lipschitz and nonvanishing on `Ω`. -/
theorem setIntegral_mul_norm_gradient_ge_hardy_one_of_locallyLipschitzOn {Ω : Set E} (hΩ : IsOpen Ω)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V Ω) (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x)
    {f : E → ℝ} (hgf : LocallyLipschitzOn Ω (gradient f))
    (hgrad_ne : ∀ x ∈ Ω, gradient f x ≠ 0)
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) :
    -(∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x| ∂μ) ≤
      ∫ x in Ω, V x * ‖gradient u x‖ ∂μ := by
  set F : E → E := fun y ↦ -(‖gradient f y‖⁻¹ • gradient f y)
  have hF : LocallyLipschitzOn Ω F :=
    locallyLipschitzOn_neg (locallyLipschitzOn_inv_norm_smul hgf hgrad_ne)
  have hF_norm : ∀ x ∈ Ω, ‖F x‖ ≤ 1 := fun x hx ↦ by
    have hpos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr (hgrad_ne x hx)
    simp only [F, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne', le_rfl]
  have hbound := setIntegral_mul_norm_gradient_ge_div_abs_of_locallyLipschitzOn (μ := μ)
    hΩ hV hV_nonneg hF hF_norm hu hsupp hsub
  have hdiv_eq : ∫ x in Ω, euclideanDiv (fun y ↦ V y • F y) x * |u x| ∂μ =
      -(∫ x in Ω, euclideanDiv (fun y ↦ (V y * ‖gradient f y‖⁻¹) • gradient f y) x * |u x| ∂μ) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hvf : (fun y ↦ V y • F y) =ᶠ[𝓝 x]
        fun y ↦ -((V y * ‖gradient f y‖⁻¹) • gradient f y) := by
      filter_upwards [hΩ.mem_nhds hx] with y _
      simp only [F, smul_neg, smul_smul]
    rw [euclideanDiv_congr_of_eventuallyEq hvf, euclideanDiv_neg, neg_mul]
  rwa [hdiv_eq] at hbound

end WeightedL1LocallyLipschitz

/-! ### 4. Non-Vacuity Witnesses Beyond $C^1$ and $C^2$ Regularity -/

section NonVacuityWitness

private lemma hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t * |t|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ -(t ^ 2) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht; rw [abs_of_neg ht]; ring
    exact (((hasDerivAt_pow 2 x).fun_neg).congr_deriv
      (by rw [abs_of_neg hx]; ring)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero, zero_add, sub_zero, smul_eq_mul]
    have hlim : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    field_simp [ht]
  · have hev : (fun t : ℝ ↦ t * |t|) =ᶠ[𝓝 x] fun t ↦ t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; rw [abs_of_pos ht]; ring
    exact ((hasDerivAt_pow 2 x).congr_deriv (by rw [abs_of_pos hx]; ring)).congr_of_eventuallyEq hev

private lemma tsupport_contDiffBump_subset_Ioo (b : ContDiffBump (0 : ℝ)) (hb : b.rOut < 1) :
    tsupport b ⊆ Ioo (-1 : ℝ) 1 := by
  rw [b.tsupport_eq]
  intro x hx
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
  exact ⟨by linarith, by linarith⟩

/-- Concrete one-dimensional $C^{1,1} \setminus C^2$ non-vacuity witness of the locally Lipschitz
weighted $L^1$-Hardy inequality: on `(-1, 1)`, `f x = x + (1 / 4) * x * |x|` has locally Lipschitz
nonvanishing gradient `1 + (1 / 2) * |x|` not differentiable at `0`, and pairing it with
`V x = 2 - x` yields `∫ x in Ioo (-1) 1, |b x| ≤ ∫ x in Ioo (-1) 1, (2 - x) * |deriv b x|` for
every smooth bump `b` centered at `0` with outer radius `< 1`. -/
theorem setIntegral_deriv_abs_ge_hardy_one_locallyLipschitz_witness
    (b : ContDiffBump (0 : ℝ)) (hb : b.rOut < 1) :
    (¬ DifferentiableAt ℝ (gradient fun x : ℝ ↦ x + (1 / 4) * x * |x|) 0) ∧
      ∫ x in Ioo (-1 : ℝ) 1, |b x| ≤ ∫ x in Ioo (-1 : ℝ) 1, (2 - x) * |deriv b x| := by
  set f : ℝ → ℝ := fun x ↦ x + (1 / 4) * x * |x|
  have hgrad_eq : gradient f = fun x : ℝ ↦ 1 + (1 / 2) * |x| := funext fun x ↦ by
    rw [gradient_eq_deriv']
    have hd : HasDerivAt f (1 + (1 / 2) * |x|) x := by
      convert (hasDerivAt_id x).fun_add ((hasDerivAt_mul_abs x).const_mul (1 / 4 : ℝ)) using 1
      · funext t; simp only [f, id_eq]; ring
      · ring
    exact hd.deriv
  have hnot_diff : ¬ DifferentiableAt ℝ (gradient f) 0 := by
    rw [hgrad_eq]
    exact fun hdiff ↦ not_differentiableAt_abs_zero <|
      ((hdiff.fun_sub (differentiableAt_const (1 : ℝ))).const_mul (2 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun x ↦ by ring)
  have hgf_lip : LocallyLipschitzOn (Ioo (-1 : ℝ) 1) (gradient f) := by
    rw [hgrad_eq]
    have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ 1 + (1 / 2) * |x|) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [Real.dist_eq, Real.dist_eq,
        show 1 + 1 / 2 * |x| - (1 + 1 / 2 * |y|) = (1 / 2) * (|x| - |y|) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      push_cast
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by positivity)
    exact hlip.locallyLipschitz.locallyLipschitzOn
  have hgrad_pos : ∀ x : ℝ, 0 < gradient f x := fun x ↦ by rw [hgrad_eq]; linarith [abs_nonneg x]
  have hhardy := setIntegral_mul_norm_gradient_ge_hardy_one_of_locallyLipschitzOn (μ := volume)
    isOpen_Ioo (V := fun x : ℝ ↦ 2 - x) (contDiff_const.sub contDiff_id).contDiffOn
    (fun x hx ↦ by linarith [hx.2]) hgf_lip (fun x _ ↦ (hgrad_pos x).ne')
    (b.contDiff (n := 1)) b.hasCompactSupport (tsupport_contDiffBump_subset_Ioo b hb)
  have hfield : (fun y : ℝ ↦ ((2 - y) * ‖gradient f y‖⁻¹) • gradient f y) =
      fun y : ℝ ↦ 2 - y := funext fun y ↦ by
    have hp := hgrad_pos y
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
  have hdiv : ∀ x : ℝ, euclideanDiv (fun y : ℝ ↦ 2 - y) x = -1 := fun x ↦ by
    change euclideanDiv (fun y : ℝ ↦ 2 - id y) x = -1
    rw [euclideanDiv_sub (differentiableAt_const (2 : ℝ)) differentiableAt_id,
      euclideanDiv_const, euclideanDiv_id_eq_finrank]; simp
  rw [hfield] at hhardy
  simp only [hdiv, neg_one_mul, integral_neg, neg_neg, gradient_eq_deriv',
    Real.norm_eq_abs] at hhardy
  exact ⟨hnot_diff, hhardy⟩

/-- Concrete one-dimensional non-$C^1$ witness of the locally Lipschitz weighted $L^1$
divergence-gradient inequality: on `(-1, 1)`, `F x = max x 0` is `1`-Lipschitz with `‖F x‖ ≤ 1`,
not differentiable at `0`, and has discontinuous divergence equal to `1` on `(0, 1)` and `0` on
`(-1, 0)`, yielding `∫ x in Ioo 0 1, |b x| ≤ ∫ x in Ioo (-1) 1, |deriv b x|` for every smooth bump
`b` centered at `0` with outer radius `< 1`. -/
theorem setIntegral_deriv_abs_ge_div_abs_locallyLipschitz_witness
    (b : ContDiffBump (0 : ℝ)) (hb : b.rOut < 1) :
    (¬ DifferentiableAt ℝ (fun x : ℝ ↦ max x 0) 0) ∧
      ∫ x in Ioo (0 : ℝ) 1, |b x| ≤ ∫ x in Ioo (-1 : ℝ) 1, |deriv b x| := by
  set F : ℝ → ℝ := fun x ↦ max x 0
  have hF_abs : ∀ x : ℝ, F x = (x + |x|) / 2 := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · simp only [F, max_eq_right hx, abs_of_nonpos hx]; ring
    · simp only [F, max_eq_left hx, abs_of_nonneg hx]; ring
  have hnot_diff : ¬ DifferentiableAt ℝ F 0 := fun hdiff ↦ not_differentiableAt_abs_zero <|
    ((hdiff.const_mul (2 : ℝ)).fun_sub differentiableAt_id).congr_of_eventuallyEq
      (.of_forall fun x ↦ by simp only [id_eq, hF_abs]; ring)
  have hF_lip : LocallyLipschitzOn (Ioo (-1 : ℝ) 1) F :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      exact abs_max_sub_max_le_abs x y 0).locallyLipschitz.locallyLipschitzOn
  have hF_norm : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖F x‖ ≤ 1 := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right x 0)]; exact max_le hx.2.le zero_le_one
  have hbound := setIntegral_mul_norm_gradient_ge_div_abs_of_locallyLipschitzOn (μ := volume)
    isOpen_Ioo (V := fun _ ↦ (1 : ℝ)) contDiffOn_const (fun _ _ ↦ zero_le_one)
    hF_lip hF_norm (b.contDiff (n := 1)) b.hasCompactSupport
    (tsupport_contDiffBump_subset_Ioo b hb)
  have hdiv_pos : ∀ x : ℝ, 0 < x → euclideanDiv (fun y : ℝ ↦ (1 : ℝ) • F y) x = 1 := fun x hx ↦ by
    have hev : (fun y : ℝ ↦ (1 : ℝ) • F y) =ᶠ[𝓝 x] (id : ℝ → ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; simp [F, max_eq_left (le_of_lt hy)]
    rw [euclideanDiv_congr_of_eventuallyEq hev, euclideanDiv_id_eq_finrank]; simp
  have hdiv_neg : ∀ x : ℝ, x < 0 → euclideanDiv (fun y : ℝ ↦ (1 : ℝ) • F y) x = 0 := fun x hx ↦ by
    have hev : (fun y : ℝ ↦ (1 : ℝ) • F y) =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with y hy; simp [F, max_eq_right (le_of_lt hy)]
    rw [euclideanDiv_congr_of_eventuallyEq hev, euclideanDiv_zero]
  have hlhs : ∫ x in Ioo (-1 : ℝ) 1, euclideanDiv (fun y : ℝ ↦ (1 : ℝ) • F y) x * |b x| =
      ∫ x in Ioo (0 : ℝ) 1, |b x| := by
    have hae : ∀ᵐ x ∂volume.restrict (Ioo (-1 : ℝ) 1),
        euclideanDiv (fun y : ℝ ↦ (1 : ℝ) • F y) x * |b x| =
          (Ioo (0 : ℝ) 1).indicator (fun y ↦ |b y|) x := by
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne0, ae_restrict_mem measurableSet_Ioo] with x hx0 hxI
      rcases lt_or_gt_of_ne hx0 with hx | hx
      · rw [hdiv_neg x hx, zero_mul, indicator_of_notMem (s := Ioo (0 : ℝ) 1)
          fun h ↦ not_lt.mpr h.1.le hx]
      · rw [hdiv_pos x hx, one_mul, indicator_of_mem (s := Ioo (0 : ℝ) 1) ⟨hx, hxI.2⟩]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo (by norm_num) le_rfl)]
  rw [hlhs] at hbound
  simp only [one_mul, gradient_eq_deriv', Real.norm_eq_abs] at hbound
  exact ⟨hnot_diff, hbound⟩

end NonVacuityWitness

end MeasureTheory
