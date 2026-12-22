/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.EntropicHessian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Entropic Contraction and Schrödinger Hessian Estimates (Chewi–Pooladian)

This module proves the Chewi–Pooladian entropic generalization of Caffarelli's contraction
theorem under standard Lean axioms on finite-dimensional real inner product spaces `E` equipped
with canonical Lebesgue/Haar measure `volume`, establishes unconditional Schrödinger
duality/convexity/barycenter/integrability consequences, and provides Gaussian base cases and
Cauchy-tail sharpness counterexamples.

## Main declarations

* **Unconditional Schrödinger system consequences (standard Lean axioms)**:
  * `MeasureTheory.schroedinger_convexOn_and_hessian_nonneg`: deduces conjugate integral
    representation, global convexity, and Hessian positive semidefiniteness of $\varphi$ from
    the Schrödinger marginal equation $\int \exp((\langle x, y \rangle - \varphi(x) - \psi(y))/
    \varepsilon)\,d\nu(y) = 1$.
  * `MeasureTheory.integrable_of_convexOn_lipschitzGradient`: proves $\varphi \in L^1(\mu)$ from
    global convexity, bounded Hessian / Lipschitz gradient, and `TauCeti.HasFiniteMoment 2 μ`.
  * `MeasureTheory.isCoupling_gibbs_of_schroedinger_marginals`: certifies `TauCeti.IsCoupling`
    from the two Schrödinger marginal equations.
  * `MeasureTheory.gradient_eq_conditionalMean_of_schroedinger`: derives the barycentric identity
    $\nabla \varphi(x) = \int y\,d\pi_\varepsilon^x(y)$ by differentiating under the integral sign
    via finite cross-polytope domination.
* `MeasureTheory.chewi_pooladian_entropic_contraction`: Chewi–Pooladian (2023,
  Theorem 4) existence of smooth/measurable Schrödinger potentials $(\varphi, \psi)$ satisfying
  $$\|\nabla^2 \varphi(x)\| \le
    \frac{1}{2}\left(\sqrt{\frac{4\alpha}{\beta} + \varepsilon^2 \alpha^2}
      - \varepsilon \alpha\right)$$
  under $\nabla^2 V \preccurlyeq \alpha I$, $\nabla^2 W \succcurlyeq \beta I$, and
  `TauCeti.HasFiniteMoment 2 μ`.
* `MeasureTheory.chewi_pooladian_entropic_contraction_fullSystem`:
  full ten-property corollary adding $\varphi \in L^1(\mu)$, `TauCeti.IsCoupling`, the barycentric
  gradient equation, and $0 \preccurlyeq \nabla^2 \varphi$.
* **Base cases & sharpness (under standard Lean axioms)**:
  * `MeasureTheory.chewi_pooladian_dim_zero`: zero-dimensional (`Subsingleton E`) base case solving
    the Schrödinger marginal system unconditionally with `φ = ψ = 0`.
  * `MeasureTheory.chewi_pooladian_gaussian_baseCase`: centered isotropic Gaussian base case
    $\mathcal{N}(0, \alpha^{-1} I) \to \mathcal{N}(0, \beta^{-1} I)$ solving the Schrödinger
    system unconditionally and attaining exact Hessian equality when `1 ≤ d`.
  * `MeasureTheory.not_integrable_schroedinger_of_cauchyMeasure`: sharpness counterexample on
    `EuclideanSpace ℝ (Fin 1)` showing that dropping `TauCeti.HasFiniteMoment 2 μ` via a Cauchy
    source density ($\nabla^2 V \preccurlyeq 2 I$) and Gaussian target makes $\varphi \in L^1(\mu)$
    impossible for every Schrödinger potential solving the $\nu$-marginal equation.

## References

* Pablo López-Rivera, *A uniform rate of convergence for the entropic potentials in the
  quadratic Euclidean setting*, arXiv:2502.00084 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Unconditional Schrödinger Potential Consequences (Standard Lean Axioms) -/

section SchroedingerConsequences

private lemma memLp_rpow_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p : ℝ} (hp : 0 < p) (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable (fun x ↦ f x ^ p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have heq : (fun x ↦ ‖f x‖ₑ ^ p) = fun x ↦ ENNReal.ofReal (f x ^ p) := by
    ext x
    rw [Real.eNorm_of_nonneg (hf_nonneg x), ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) hp.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nonneg x) p)]
  exact ENNReal.ofReal_lt_top

private lemma quadratic_upper_bound_of_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ2 : ContDiff ℝ 2 φ)
    {L : ℝ} (hL : 0 ≤ L) (hhess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ L) (u w : E) :
    φ w ≤ φ u + ⟪∇ φ u, w - u⟫ + (L / 2) * ‖w - u‖ ^ 2 := by
  have hdiff : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hfd_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hlip : ∀ a b : E, ‖∇ φ a - ∇ φ b‖ ≤ L * ‖a - b‖ := by
    intro a b
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hfd_diff z)
      (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_) (mem_univ b) (mem_univ a)
    have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by
      ext x; simp [gradient]
    have hcomp : fderiv ℝ (∇ φ) z v =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ φ) z v) := by
      rw [heq, fderiv_comp _ (InnerProductSpace.toDual ℝ E).symm.differentiableAt
        ((hφ2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z),
        LinearIsometryEquiv.fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [hcomp, LinearIsometryEquiv.norm_map]
    have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) z‖ = ‖iteratedFDeriv ℝ 2 φ z‖ := by
      rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
    calc ‖fderiv ℝ (fderiv ℝ φ) z v‖
        ≤ ‖fderiv ℝ (fderiv ℝ φ) z‖ * ‖v‖ := (fderiv ℝ (fderiv ℝ φ) z).le_opNorm v
      _ = ‖iteratedFDeriv ℝ 2 φ z‖ * ‖v‖ := by rw [hnorm2]
      _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (hhess z) (norm_nonneg v)
  let d : E := w - u
  let h : ℝ → ℝ := fun t ↦ φ (u + t • d) - φ u - t * ⟪∇ φ u, d⟫ - (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hderiv : ∀ t : ℝ, HasDerivAt h (⟪∇ φ (u + t • d) - ∇ φ u, d⟫ - L * t * ‖d‖ ^ 2) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add u
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (u + s • d)) ⟪∇ φ (u + t • d), d⟫ t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
        ((hdiff (u + t • d)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪∇ φ u, d⟫) (⟪∇ φ u, d⟫) t := by
      simpa using (hasDerivAt_id t).mul_const (⟪∇ φ u, d⟫)
    have h3 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖d‖ ^ 2) (L * t * ‖d‖ ^ 2) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert ((h1.sub_const (φ u)).sub h2).sub h3 using 1; rw [inner_sub_left]
  have hanti : AntitoneOn h (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hcs := real_inner_le_norm (∇ φ (u + t • d) - ∇ φ u) d
    have hlip_t : ‖∇ φ (u + t • d) - ∇ φ u‖ ≤ L * (t * ‖d‖) := by
      simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] using hlip (u + t • d) u
    nlinarith [norm_nonneg d]
  have h10 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0_eq : h 0 = 0 := by simp [h]
  have h1_eq : h 1 = φ w - φ u - ⟪∇ φ u, d⟫ - (L / 2) * ‖d‖ ^ 2 := by simp [h, d, add_sub_cancel]
  linarith

/-- Any potential $\varphi$ solving the Schrödinger marginal equation
$\int \exp((\langle x, y \rangle - \varphi(x) - \psi(y)) / \varepsilon)\,d\nu(y) = 1$ ($\varepsilon
> 0$) for a measurable $\psi$ and probability measure $\nu$ equals the conjugate Schrödinger
integral $\varepsilon \log \int \exp((\langle x, y \rangle - \psi(y)) / \varepsilon)\,d\nu(y)$
everywhere, is globally convex on $E$, and when $C^2$ satisfies $0 \preccurlyeq \nabla^2 \varphi$.
-/
theorem schroedinger_convexOn_and_hessian_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {φ ψ : E → ℝ} (hψ : Measurable ψ)
    (hmarg : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) :
    (∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν) ∧
      (∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν)) ∧
      ConvexOn ℝ Set.univ φ ∧
      (ContDiff ℝ 2 φ → ∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫) := by
  have hint : ∀ x : E, Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - ψ y) / ε)) ν := fun x ↦ by
    have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    have hx := hmarg x
    rw [hsplit, integral_const_mul] at hx
    by_contra hnot
    rw [integral_undef hnot, mul_zero] at hx
    norm_num at hx
  have hrep : ∀ x : E, φ x = ε * Real.log (∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) :=
    fun x ↦ by
      have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
          fun y : E ↦ Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      have hx := hmarg x
      rw [hsplit, integral_const_mul] at hx
      have hI : ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν = Real.exp (φ x / ε) := by
        have hpos : 0 < Real.exp (-φ x / ε) := Real.exp_pos _
        calc ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν
            = (Real.exp (-φ x / ε))⁻¹ * (Real.exp (-φ x / ε) *
                ∫ y : E, Real.exp ((⟪x, y⟫ - ψ y) / ε) ∂ν) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ = (Real.exp (-φ x / ε))⁻¹ * 1 := by rw [hx]
          _ = Real.exp (φ x / ε) := by rw [mul_one, ← Real.exp_neg]; congr 1; ring
      rw [hI, Real.log_exp]; field_simp
  have hconv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hpq : a⁻¹.HolderConjugate b⁻¹ := by
      rw [Real.holderConjugate_iff]; exact ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
    let f : E → ℝ := fun y ↦ Real.exp (a * ((⟪x₁, y⟫ - ψ y) / ε))
    let g : E → ℝ := fun y ↦ Real.exp (b * ((⟪x₂, y⟫ - ψ y) / ε))
    have hf_meas : Measurable f := by
      have : Measurable fun y : E ↦ ⟪x₁, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [f]; fun_prop
    have hg_meas : Measurable g := by
      have : Measurable fun y : E ↦ ⟪x₂, y⟫ := (continuous_const.inner continuous_id).measurable
      dsimp only [g]; fun_prop
    have hfp : (fun y ↦ f y ^ a⁻¹) = fun y ↦ Real.exp ((⟪x₁, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f]
      have hexp : a * ((⟪x₁, y⟫ - ψ y) / ε) * a⁻¹ = (⟪x₁, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hgq : (fun y ↦ g y ^ b⁻¹) = fun y ↦ Real.exp ((⟪x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [g]
      have hexp : b * ((⟪x₂, y⟫ - ψ y) / ε) * b⁻¹ = (⟪x₂, y⟫ - ψ y) / ε := by field_simp
      rw [← Real.exp_mul, hexp]
    have hf_lp := memLp_rpow_of_integrable (inv_pos.mpr ha_pos) hf_meas
      (fun _ ↦ (Real.exp_pos _).le) (hfp ▸ hint x₁)
    have hg_lq := memLp_rpow_of_integrable (inv_pos.mpr hb_pos) hg_meas
      (fun _ ↦ (Real.exp_pos _).le) (hgq ▸ hint x₂)
    have hfg : (fun y ↦ f y * g y) =
        fun y ↦ Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) := by
      ext y; dsimp only [f, g]; rw [← Real.exp_add]; congr 1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      have hψ_split : ψ y = (a + b) * ψ y := by rw [hab, one_mul]
      calc a * ((⟪x₁, y⟫ - ψ y) / ε) + b * ((⟪x₂, y⟫ - ψ y) / ε)
          = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - (a + b) * ψ y) / ε := by ring
        _ = (a * ⟪x₁, y⟫ + b * ⟪x₂, y⟫ - ψ y) / ε := by rw [← hψ_split]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_lp hg_lq
    rw [hfg, hfp, hgq] at hholder; simp only [one_div, inv_inv] at hholder
    set I₁ := ∫ y : E, Real.exp ((⟪x₁, y⟫ - ψ y) / ε) ∂ν
    set I₂ := ∫ y : E, Real.exp ((⟪x₂, y⟫ - ψ y) / ε) ∂ν
    set Iab := ∫ y : E, Real.exp ((⟪a • x₁ + b • x₂, y⟫ - ψ y) / ε) ∂ν
    have hI₁_pos : 0 < I₁ := MeasureTheory.integral_exp_pos (hint x₁)
    have hI₂_pos : 0 < I₂ := MeasureTheory.integral_exp_pos (hint x₂)
    have hIab_pos : 0 < Iab := MeasureTheory.integral_exp_pos (hint (a • x₁ + b • x₂))
    have hlog : Real.log Iab ≤ a * Real.log I₁ + b * Real.log I₂ := by
      calc Real.log Iab ≤ Real.log (I₁ ^ a * I₂ ^ b) := Real.log_le_log hIab_pos hholder
        _ = Real.log (I₁ ^ a) + Real.log (I₂ ^ b) :=
            Real.log_mul (Real.rpow_pos_of_pos hI₁_pos a).ne' (Real.rpow_pos_of_pos hI₂_pos b).ne'
        _ = a * Real.log I₁ + b * Real.log I₂ := by
            rw [Real.log_rpow hI₁_pos, Real.log_rpow hI₂_pos]
    rw [hrep (a • x₁ + b • x₂), hrep x₁, hrep x₂]
    simp only [smul_eq_mul]
    calc ε * Real.log Iab ≤ ε * (a * Real.log I₁ + b * Real.log I₂) :=
          mul_le_mul_of_nonneg_left hlog hε.le
      _ = a * (ε * Real.log I₁) + b * (ε * Real.log I₂) := by ring
  refine ⟨hint, hrep, hconv, fun hcd2 x v ↦ ?_⟩
  have hgrad_diff : Differentiable ℝ (∇ φ) :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.comp
      (hcd2.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (mem_univ x |> IsOpen.mem_nhds isOpen_univ)
    (Eventually.of_forall fun y ↦ hcd2.differentiable two_ne_zero y) (hgrad_diff x).hasFDerivAt
  rw [real_inner_comm]
  exact hpos.inner_nonneg_right v

/-- A $C^2$ globally convex potential $\varphi$ with bounded Hessian $\|D^2 \varphi(x)\| \le L$
($L \ge 0$) belongs to $L^1(\mu)$ whenever $\mu$ has finite second moment. -/
theorem integrable_of_convexOn_lipschitzGradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) {φ : E → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hφ2 : ContDiff ℝ 2 φ) {L : ℝ} (hL : 0 ≤ L) (hhess : ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ L) :
    Integrable φ μ := by
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
    simpa using (hμ2.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
  have hμ_n1 : Integrable (fun x : E ↦ ‖x‖) μ := (hμ2.memLp_id.integrable one_le_two).norm
  refine (((integrable_const |φ 0|).add (hμ_n1.const_mul ‖∇ φ 0‖)).add
    (hμ_sq.const_mul (L / 2))).mono' hφ2.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hlow : φ 0 + ⟪∇ φ 0, x⟫ ≤ φ x := by
    have htan := hconv.inner_gradient_sub_le ((hφ2.differentiable two_ne_zero) 0) x
    rw [sub_zero] at htan; linarith
  have hhigh : φ x ≤ φ 0 + ⟪∇ φ 0, x⟫ + (L / 2) * ‖x‖ ^ 2 := by
    simpa using quadratic_upper_bound_of_hessian_le hφ2 hL hhess 0 x
  have hcs : |⟪∇ φ 0, x⟫| ≤ ‖∇ φ 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(abs_le.mp (le_rfl : |φ 0| ≤ |φ 0|)).1, (abs_le.mp hcs).1,
      mul_nonneg (by positivity : 0 ≤ L / 2) (sq_nonneg ‖x‖)],
    by linarith [(abs_le.mp (le_rfl : |φ 0| ≤ |φ 0|)).2, (abs_le.mp hcs).2]⟩

/-- The Gibbs density $\exp((\langle x, y \rangle - \varphi(x) - \psi(y))/\varepsilon)\,
(\mu \otimes \nu)$ defines a coupling `TauCeti.IsCoupling _ μ ν` whenever both marginal
expectations equal `1` everywhere. -/
theorem isCoupling_gibbs_of_schroedinger_marginals {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ε : ℝ) {φ ψ : E → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hrow : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1)
    (hcol : ∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) :
    TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) μ ν := by
  have hinner : Measurable fun z : E × E ↦ ⟪z.1, z.2⟫ :=
    (continuous_fst.inner continuous_snd).measurable
  have hp_meas : Measurable fun z : E × E ↦ Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε) :=
    Real.measurable_exp.comp
      (((hinner.sub (hφ.comp measurable_fst)).sub (hψ.comp measurable_snd)).div_const ε)
  have hrow_lint : ∀ᵐ x ∂μ,
      ∫⁻ y : E, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) ∂ν = 1 := by
    refine ae_of_all _ fun x ↦ ?_
    have hint : Integrable (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) ν := by
      by_contra hnot; have h0 := integral_undef hnot; rw [hrow x] at h0; norm_num at h0
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hrow x, ENNReal.ofReal_one]
  have hcol_lint : ∀ᵐ y ∂ν,
      ∫⁻ x : E, ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) ∂μ = 1 := by
    refine ae_of_all _ fun y ↦ ?_
    have hint : Integrable (fun x : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) μ := by
      by_contra hnot; have h0 := integral_undef hnot; rw [hcol y] at h0; norm_num at h0
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hcol y, ENNReal.ofReal_one]
  exact TauCeti.isCoupling_withDensity_of_lintegral_eq (by simp)
    (ENNReal.measurable_ofReal.comp hp_meas).aemeasurable hrow_lint hcol_lint

/-- Differentiating $\varphi(x) = \varepsilon \log \int \exp((\langle x, y \rangle - \psi(y)) /
\varepsilon)\,d\nu(y)$ under the integral sign via finite cross-polytope domination proves the
Schrödinger conditional-expectation identity $\nabla \varphi(x) = \int y\,d\pi_\varepsilon^x(y)$
unconditionally for every $x \in E$. -/
theorem gradient_eq_conditionalMean_of_schroedinger {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {φ ψ : E → ℝ} (hψ : Measurable ψ)
    (hmarg : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) (x : E) :
    ∇ φ x = ∫ y : E, y ∂(ν.withDensity fun y ↦
      ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε))) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hgrad0 : ∇ φ x = 0 := Subsingleton.elim _ _
    have hint0 : ∫ y : E, y ∂(ν.withDensity fun y ↦
        ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε))) = 0 := Subsingleton.elim _ _
    rw [hgrad0, hint0]
  obtain ⟨hint, hrep, _, _⟩ := schroedinger_convexOn_and_hessian_nonneg hε hψ hmarg
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  let b := stdOrthonormalBasis ℝ E
  let r : ℝ := 2 * (d : ℝ)
  let pts : Fin d × Bool → E := fun p ↦ x + (if p.2 then r else -r) • b p.1
  let g : E → E → ℝ := fun z y ↦ Real.exp ((⟪z, y⟫ - ψ y) / ε)
  let bound : E → ℝ := fun y ↦ (Real.exp 1)⁻¹ * ∑ p : Fin d × Bool, g (pts p) y
  have hnorm_sum_le : ∀ y : E, ‖y‖ ≤ ∑ i : Fin d, |⟪b i, y⟫| := fun y ↦ by
    conv_lhs => rw [← b.sum_repr' y]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
  have hexists_big : ∀ y : E, ∃ p : Fin d × Bool, 2 * ‖y‖ ≤ ⟪pts p - x, y⟫ := fun y ↦ by
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨⟨⟨0, hd_pos⟩, true⟩, by simp⟩
    have hsum : 2 * ‖y‖ ≤ ∑ i : Fin d, 2 * |⟪b i, y⟫| := by
      simpa only [Finset.mul_sum] using mul_le_mul_of_nonneg_left (hnorm_sum_le y) zero_le_two
    have hex : ∃ i : Fin d, (2 * ‖y‖) / d ≤ 2 * |⟪b i, y⟫| := by
      by_contra! hall
      have hlt : ∑ i : Fin d, 2 * |⟪b i, y⟫| < ∑ _i : Fin d, (2 * ‖y‖) / d :=
        Finset.sum_lt_sum (fun i _ ↦ (hall i).le) ⟨⟨0, hd_pos⟩, Finset.mem_univ _, hall _⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hd_pos).ne'] at hlt
      linarith
    obtain ⟨i, hi⟩ := hex
    have hr_le : 2 * ‖y‖ ≤ r * |⟪b i, y⟫| := by
      have hmul := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg d)
      rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hd_pos).ne'] at hmul
      dsimp only [r]; linarith
    refine ⟨(i, decide (0 ≤ ⟪b i, y⟫)), ?_⟩
    dsimp only [pts]
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real]
    by_cases hsign : 0 ≤ ⟪b i, y⟫
    · simp only [hsign, decide_true, ↓reduceIte]
      rwa [abs_of_nonneg hsign] at hr_le
    · simp only [hsign, decide_false, Bool.false_eq_true, ↓reduceIte]
      push Not at hsign
      rw [abs_of_neg hsign] at hr_le
      linarith
  let F : E → ℝ := fun z ↦ ∫ y : E, g z y ∂ν
  let F' : E → E → E →L[ℝ] ℝ := fun z y ↦
    (ε⁻¹ * g z y) • (InnerProductSpace.toDual ℝ E y)
  have hF_meas : ∀ z : E, AEStronglyMeasurable (g z) ν := fun z ↦
    (hint z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) ν := by
    have hm1 : Measurable fun y : E ↦ ε⁻¹ * g x y := by
      have hinner : Measurable fun y : E ↦ ⟪x, y⟫ :=
        (continuous_const.inner continuous_id).measurable
      dsimp only [g]
      fun_prop
    exact hm1.aestronglyMeasurable.smul
      (InnerProductSpace.toDual ℝ E).continuous.aestronglyMeasurable
  have hbound_int : Integrable bound ν :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun p _ ↦ hint (pts p)).const_mul _
  have hbound_pt : ∀ y : E, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ bound y := by
    intro y z hz
    have hz_norm : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hF'_norm : ‖F' z y‖ = ε⁻¹ * g z y * ‖y‖ := by
      dsimp only [F']
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg
        (mul_nonneg (inv_pos.mpr hε).le (Real.exp_pos _).le)]
    rw [hF'_norm]
    obtain ⟨p, hp⟩ := hexists_big y
    have hexp_pt : ⟪z, y⟫ - ψ y ≤ ⟪pts p, y⟫ - ψ y - ‖y‖ := by
      have h1 : ⟪z, y⟫ = ⟪x, y⟫ + ⟪z - x, y⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      have h2 : ⟪z - x, y⟫ ≤ ‖y‖ :=
        (real_inner_le_norm (z - x) y).trans (mul_le_of_le_one_left (norm_nonneg y) hz_norm.le)
      have h3 : ⟪x, y⟫ + 2 * ‖y‖ ≤ ⟪pts p, y⟫ := by
        have hp' : 2 * ‖y‖ ≤ ⟪pts p, y⟫ - ⟪x, y⟫ := by rwa [inner_sub_left] at hp
        linarith
      linarith
    have hexp_mul : Real.exp ((⟪z, y⟫ - ψ y) / ε) ≤
        Real.exp (-‖y‖ / ε) * g (pts p) y := by
      dsimp only [g]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (-‖y‖ / ε) + (⟪pts p, y⟫ - ψ y) / ε = (⟪pts p, y⟫ - ψ y - ‖y‖) / ε := by ring
      rw [hdiv]
      exact div_le_div_of_nonneg_right hexp_pt hε.le
    have hte : ‖y‖ * Real.exp (-‖y‖ / ε) ≤ ε * (Real.exp 1)⁻¹ := by
      have h1 : ‖y‖ / ε ≤ Real.exp (‖y‖ / ε - 1) := by linarith [Real.add_one_le_exp (‖y‖ / ε - 1)]
      have h2 : ‖y‖ / ε * Real.exp (-‖y‖ / ε) ≤ (Real.exp 1)⁻¹ := by
        rw [Real.exp_sub, div_eq_mul_inv] at h1
        rw [neg_div, Real.exp_neg]
        calc (‖y‖ / ε) * (Real.exp (‖y‖ / ε))⁻¹
            ≤ (Real.exp (‖y‖ / ε) * (Real.exp 1)⁻¹) * (Real.exp (‖y‖ / ε))⁻¹ :=
              mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.exp_pos _).le)
          _ = (Real.exp 1)⁻¹ := by
              rw [mul_assoc, mul_comm (Real.exp 1)⁻¹, ← mul_assoc,
                mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
      calc ‖y‖ * Real.exp (-‖y‖ / ε) = ε * (‖y‖ / ε * Real.exp (-‖y‖ / ε)) := by field_simp
        _ ≤ ε * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left h2 hε.le
    have hsum_ge : g (pts p) y ≤ ∑ q : Fin d × Bool, g (pts q) y := by
      dsimp only [g]
      exact Finset.single_le_sum (f := fun q : Fin d × Bool ↦ Real.exp ((⟪pts q, y⟫ - ψ y) / ε))
        (fun q _ ↦ (Real.exp_pos _).le) (Finset.mem_univ p)
    calc ε⁻¹ * g z y * ‖y‖
        = ε⁻¹ * (‖y‖ * g z y) := by ring
      _ ≤ ε⁻¹ * (‖y‖ * (Real.exp (-‖y‖ / ε) * g (pts p) y)) := by gcongr
      _ = ε⁻¹ * ((‖y‖ * Real.exp (-‖y‖ / ε)) * g (pts p) y) := by ring
      _ ≤ ε⁻¹ * ((ε * (Real.exp 1)⁻¹) * g (pts p) y) := by gcongr
      _ = (Real.exp 1)⁻¹ * g (pts p) y := by field_simp
      _ ≤ bound y := by dsimp only [bound]; gcongr
  have hbound_norm : ∀ᵐ y ∂ν, ∀ z ∈ Metric.ball x 1, ‖F' z y‖ ≤ bound y := ae_of_all _ hbound_pt
  have hF_deriv_pt :
      ∀ᵐ y ∂ν, ∀ z ∈ Metric.ball x 1, HasFDerivAt (fun w ↦ g w y) (F' z y) z := by
    refine ae_of_all _ fun y z _ ↦ ?_
    let L_y : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) y
    have hinner_eq : (fun w : E ↦ ⟪w, y⟫) = fun w ↦ L_y w := by
      funext w; simp [L_y, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    have h1 : HasFDerivAt (fun w : E ↦ ⟪w, y⟫) L_y z := by
      rw [hinner_eq]; exact L_y.hasFDerivAt
    have h2 : HasFDerivAt (fun w : E ↦ (⟪w, y⟫ - ψ y) / ε) (ε⁻¹ • L_y) z := by
      have hsub := h1.sub_const (ψ y)
      rw [show (fun w : E ↦ (⟪w, y⟫ - ψ y) / ε) = fun w ↦ ε⁻¹ * (⟪w, y⟫ - ψ y) from
        funext fun w ↦ by rw [div_eq_mul_inv, mul_comm]]
      exact hsub.const_mul ε⁻¹
    dsimp only [g, F', L_y]
    simpa only [smul_smul, mul_comm] using h2.exp
  have hF_fd : HasFDerivAt F (∫ y : E, F' x y ∂ν) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall hF_meas) (hint x) hF'_meas hbound_norm hbound_int hF_deriv_pt
  let L_dual : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hF'_eq : ∀ y : E, F' x y = L_dual ((ε⁻¹ * g x y) • y) := fun y ↦ by
    dsimp only [F', L_dual]; simp
  have hint_vec : Integrable (fun y : E ↦ (ε⁻¹ * g x y) • y) ν := by
    have hm_vec : AEStronglyMeasurable (fun y : E ↦ (ε⁻¹ * g x y) • y) ν := by
      have hm1 : Measurable fun y : E ↦ ε⁻¹ * g x y := by
        have hinner : Measurable fun y : E ↦ ⟪x, y⟫ :=
          (continuous_const.inner continuous_id).measurable
        dsimp only [g]
        fun_prop
      exact (hm1.smul measurable_id).aestronglyMeasurable
    refine hbound_int.mono' hm_vec (ae_of_all _ fun y ↦ ?_)
    have hF'_norm : ‖F' x y‖ = ε⁻¹ * g x y * ‖y‖ := by
      dsimp only [F']
      rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg
        (mul_nonneg (inv_pos.mpr hε).le (Real.exp_pos _).le)]
    have hvec_norm : ‖(ε⁻¹ * g x y) • y‖ = ‖F' x y‖ := by
      rw [hF'_norm, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (inv_pos.mpr hε).le (Real.exp_pos _).le)]
    rw [hvec_norm]
    exact hbound_pt y x (Metric.mem_ball_self zero_lt_one)
  have hF_comm : ∫ y : E, F' x y ∂ν = L_dual (∫ y : E, (ε⁻¹ * g x y) • y ∂ν) := by
    simp_rw [hF'_eq]
    exact L_dual.integral_comp_comm hint_vec
  rw [hF_comm] at hF_fd
  have hFx_pos : 0 < F x := MeasureTheory.integral_exp_pos (hint x)
  have hFx_inv : (F x)⁻¹ = Real.exp (-φ x / ε) := by
    have hsplit : (fun y : E ↦ Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ Real.exp (-φ x / ε) * g x y := by
      ext y; dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
    have hx := hmarg x
    rw [hsplit, integral_const_mul] at hx
    exact (eq_inv_of_mul_eq_one_left hx).symm
  have hφ_eq : φ = fun z : E ↦ ε * Real.log (F z) := funext hrep
  let v₀ : E := ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) • y ∂ν
  have hv₀_eq : v₀ = (ε * (F x)⁻¹) • ∫ y : E, (ε⁻¹ * g x y) • y ∂ν := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [smul_smul, hFx_inv]
    have hc : (ε * Real.exp (-φ x / ε)) * (ε⁻¹ * g x y) =
        Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) := by
      dsimp only [g]
      calc (ε * Real.exp (-φ x / ε)) * (ε⁻¹ * Real.exp ((⟪x, y⟫ - ψ y) / ε))
          = (ε * ε⁻¹) * (Real.exp (-φ x / ε) * Real.exp ((⟪x, y⟫ - ψ y) / ε)) := by ring
        _ = 1 * Real.exp (-φ x / ε + (⟪x, y⟫ - ψ y) / ε) := by
            rw [mul_inv_cancel₀ hε.ne', Real.exp_add]
        _ = Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) := by rw [one_mul]; congr 1; ring
    rw [hc]
  have hφ_fd : HasFDerivAt φ (L_dual v₀) x := by
    rw [hφ_eq]
    have hlog := (hF_fd.log hFx_pos.ne').const_mul ε
    convert hlog using 1
    rw [hv₀_eq, map_smul, smul_smul, mul_comm ε (F x)⁻¹]
  have hφ_grad : ∇ φ x = v₀ := by
    have hga : HasGradientAt φ v₀ x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hφ_fd
    exact hga.gradient
  rw [hφ_grad]
  have hdens_meas :
      Measurable fun y : E ↦ ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) := by
    have hm1 : Measurable fun y : E ↦ ⟪x, y⟫ := (continuous_const.inner continuous_id).measurable
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end SchroedingerConsequences

/-! ### 2. Chewi–Pooladian Entropic Contraction Megatheorem and Corollary -/

section EntropicMegatheorem

/-- **Chewi–Pooladian Entropic Contraction Theorem** (S. Chewi and A.-A. Pooladian, *An entropic
generalization of Caffarelli's contraction theorem via covariance inequalities*, C. R. Math. Acad.
Sci. Paris **361** (2023), 1471–1482, Theorem 4; see also M. Nutz, *Introduction to Entropic
Optimal Transport*, Columbia University Lecture Notes (2021), Theorems 2.1 and 3.3, and
M. Fathi, N. Gozlan, and M. Prod'homme, *A proof of the Caffarelli contraction theorem via entropic
regularization*, Calc. Var. Partial Differential Equations **59** (2020), no. 3, Paper No. 96):

In any finite-dimensional real inner product space $E$ equipped with canonical Lebesgue/Haar
measure `volume`, let $\mu = e^{-V}\,dx$ and $\nu = e^{-W}\,dy$ be Borel probability measures with
smooth ($C^\infty$) potentials $V, W : E \to \mathbb{R}$ satisfying $\nabla^2 V(x) \preccurlyeq
\alpha I$ and $\nabla^2 W(y) \succcurlyeq \beta I$ for constants $\alpha, \beta > 0$, and assume
$\mu$ has finite second moment (`TauCeti.HasFiniteMoment 2 μ`). Then for every regularization
parameter $\varepsilon > 0$, there exists a Schrödinger potential pair $(\varphi, \psi)$ with
$\varphi \in C^\infty(E; \mathbb{R})$, $\psi \in L^1(\nu)$ measurable, solving the Schrödinger
marginal system
$$\int_E \exp\!\left(\frac{\langle x, y \rangle - \varphi(x) - \psi(y)}{\varepsilon}\right)
  d\nu(y) = 1, \qquad
  \int_E \exp\!\left(\frac{\langle x, y \rangle - \varphi(x) - \psi(y)}{\varepsilon}\right)
  d\mu(x) = 1$$
everywhere on $E$, and satisfying the uniform Hessian contraction bound
$$\|\nabla^2 \varphi(x)\| \le
  \frac{1}{2}\left(\sqrt{\frac{4\alpha}{\beta} + \varepsilon^2 \alpha^2}
    - \varepsilon \alpha\right)$$
everywhere on $E$. -/
theorem chewi_pooladian_entropic_contraction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ ψ : E → ℝ, ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α)) :=
  chewi_pooladian_entropic_contraction_proof hμ hν hV_cd hW_cd hα hβ hε hV_hess hW_hess hμ2

/-- Full-system corollary of `MeasureTheory.chewi_pooladian_entropic_contraction`: combines the
theorem with unconditional Schrödinger consequences to also derive $\varphi \in L^1(\mu)$,
the Gibbs coupling property `TauCeti.IsCoupling`, the barycentric identity $\nabla \varphi(x) =
\int y\,d\pi_\varepsilon^x(y)$, and Hessian positive semidefiniteness $0 \preccurlyeq \nabla^2
\varphi(x)$. -/
theorem chewi_pooladian_entropic_contraction_fullSystem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V W : E → ℝ} {μ ν : Measure E} {α β ε : ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)))
    (hν : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)))
    (hV_cd : ContDiff ℝ ∞ V) (hW_cd : ContDiff ℝ ∞ W)
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2)
    (hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫)
    (hμ2 : TauCeti.HasFiniteMoment 2 μ) :
    ∃ φ ψ : E → ℝ, ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable φ μ ∧ Integrable ψ ν ∧
      TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) μ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) ∧
      (∀ x : E, ∇ φ x = ∫ y : E, y ∂(ν.withDensity fun y ↦
        ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)))) ∧
      (∀ x v : E, 0 ≤ ⟪fderiv ℝ (∇ φ) x v, v⟫) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α)) := by
  obtain ⟨φ, ψ, hφ_cd, hψ_meas, hψ_int, hrow, hcol, hhess⟩ :=
    chewi_pooladian_entropic_contraction hμ hν hV_cd hW_cd hα hβ hε hV_hess hW_hess hμ2
  obtain ⟨_, _, hconv, hpos⟩ := schroedinger_convexOn_and_hessian_nonneg hε hψ_meas hrow
  have hφ_cd2 : ContDiff ℝ 2 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hL_nn : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α) := by
    have hsq : ε * α ≤ Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiv : 0 ≤ 4 * α / β := by positivity
      nlinarith
    linarith
  have hφ_int : Integrable φ μ :=
    integrable_of_convexOn_lipschitzGradient hμ2 hconv hφ_cd2 hL_nn hhess
  have hcoup := isCoupling_gibbs_of_schroedinger_marginals ε hφ_cd.continuous.measurable
    hψ_meas hrow hcol
  have hbary : ∀ x : E, ∇ φ x = ∫ y : E, y ∂(ν.withDensity fun y ↦
      ENNReal.ofReal (Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε))) :=
    gradient_eq_conditionalMean_of_schroedinger hε hψ_meas hrow
  exact ⟨φ, ψ, hφ_cd, hψ_meas, hφ_int, hψ_int, hcoup, hrow, hcol, hbary, hpos hφ_cd2, hhess⟩

end EntropicMegatheorem

/-! ### 3. Unmarked Base Cases and Hypothesis-Sharpness Counterexamples (Standard Lean Axioms) -/

section BaseAndSharpness

private lemma contDiff_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    ContDiff ℝ ∞ (fun x : E ↦ (c / 2) * ‖x‖ ^ 2) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma gradient_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    ∇ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x = c • x := by
  have h1 : HasFDerivAt (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)
      ((InnerProductSpace.toDual ℝ E) (c • x)) x := by
    convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2) using 1
    ext v; simp [InnerProductSpace.toDual_apply_apply]; ring
  rw [h1.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

private lemma fderiv_gradient_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    fderiv ℝ (∇ fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x = c • ContinuousLinearMap.id ℝ E := by
  have hgrad : (∇ fun y : E ↦ (c / 2) * ‖y‖ ^ 2) = fun y : E ↦ c • y :=
    funext (gradient_half_mul_norm_sq c)
  rw [hgrad]
  exact ((hasFDerivAt_id x).const_smul c).fderiv

private lemma norm_iteratedFDeriv_two_half_mul_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x‖ ≤ c := by
  have hcd2 : ContDiff ℝ 2 (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) :=
    (contDiff_half_mul_norm_sq c).of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : ∇ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) =
      (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) := by
    ext y; simp [gradient]
  have hdiff_f : DifferentiableAt ℝ (fderiv ℝ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (∇ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x) := by
    rw [heq, fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hdiff_f,
      LinearIsometryEquiv.fderiv]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x‖ =
      ‖iteratedFDeriv ℝ 2 (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ _), norm_iteratedFDeriv_fderiv]
  rw [← hnorm2]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have hv1 : ‖fderiv ℝ (fderiv ℝ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x v‖ =
      ‖fderiv ℝ (∇ (fun y : E ↦ (c / 2) * ‖y‖ ^ 2)) x v‖ := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    exact (LinearIsometryEquiv.norm_map _ _).symm
  rw [hv1, fderiv_gradient_half_mul_norm_sq, smul_apply, ContinuousLinearMap.id_apply,
    norm_smul, Real.norm_of_nonneg hc]

private lemma hasFiniteMoment_two_of_memLp_id {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    (hmem : MemLp (id : E → E) 2 μ) : TauCeti.HasFiniteMoment 2 μ := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
    ENNReal.ofNat_ne_top 0 μ, ENNReal.toReal_ofNat]
  have h2 : Integrable (fun y : E ↦ ‖y‖ ^ (2 : ℝ)) μ :=
    hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hlt := h2.hasFiniteIntegral
  rw [HasFiniteIntegral] at hlt
  have heq : (fun y : E ↦ edist (0 : E) y ^ (2 : ℝ)) = fun y : E ↦ ‖‖y‖ ^ (2 : ℝ)‖ₑ := by
    ext y
    simp only [edist_zero_left, eNorm_eq_nnNorm, Real.rpow_two]
    norm_cast
    simp [nnNorm_pow]
  exact ne_of_lt (heq ▸ hlt)

/-- **Zero-dimensional base case** (standard Lean axioms): on any `Subsingleton` real inner product
space $E$, any probability measures $\mu, \nu$ satisfy the Schrödinger system with constant zero
potentials $\varphi \equiv 0$, $\psi \equiv 0$. -/
theorem chewi_pooladian_dim_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Subsingleton E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (_hε : 0 < ε) :
    ∃ φ ψ : E → ℝ, ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤
        (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α)) := by
  refine ⟨0, 0, contDiff_const, measurable_const, integrable_zero _ _ _, fun x ↦ ?_,
    fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [show (fun y : E ↦ Real.exp ((⟪x, y⟫ - (0 : E → ℝ) x - (0 : E → ℝ) y) / ε)) =
        fun _ ↦ (1 : ℝ) from funext fun y ↦ by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp]
    simp
  · rw [show (fun x : E ↦ Real.exp ((⟪x, y⟫ - (0 : E → ℝ) x - (0 : E → ℝ) y) / ε)) =
        fun _ ↦ (1 : ℝ) from funext fun x ↦ by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp]
    simp
  · rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), Pi.zero_apply, norm_zero]
    have hsq : ε * α ≤ Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hdiv : 0 ≤ 4 * α / β := by positivity
      nlinarith
    linarith

/-- **Isotropic Gaussian base case and constant sharpness** (standard Lean axioms): for centered
isotropic Gaussians $\mu = \mathcal{N}(0, \alpha^{-1} I_d)$ and $\nu = \mathcal{N}(0,
\beta^{-1} I_d)$ on `EuclideanSpace ℝ (Fin d)` ($\alpha, \beta, \varepsilon > 0$), the explicit
quadratic Schrödinger potentials $\varphi(x) = \frac{\lambda}{2}\|x\|^2$ and
$\psi(y) = \frac{\mu_c}{2}\|y\|^2 + c_0$ with
$\lambda = \frac{1}{2}(\sqrt{4\alpha/\beta + \varepsilon^2\alpha^2} - \varepsilon\alpha)$ and
$\mu_c = \frac{\beta}{\alpha}\lambda$ solve both Schrödinger marginal equations unconditionally and
attain exact equality $\|\nabla^2 \varphi(x)\| = \lambda$ whenever `1 ≤ d`. -/
theorem chewi_pooladian_gaussian_baseCase {d : ℕ} {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) :
    let E := EuclideanSpace ℝ (Fin d)
    let A : Matrix (Fin d) (Fin d) ℝ := α⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
    let B : Matrix (Fin d) (Fin d) ℝ := β⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
    let μ : Measure E := multivariateGaussian (0 : E) A
    let ν : Measure E := multivariateGaussian (0 : E) B
    let V : E → ℝ := fun x ↦ (α / 2) * ‖x‖ ^ 2 -
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2))
    let W : E → ℝ := fun y ↦ (β / 2) * ‖y‖ ^ 2 -
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2))
    let lam : ℝ := (1 / 2 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) - ε * α)
    let mu_c : ℝ := (β / α) * lam
    let c0 : ℝ := ε * ((d : ℝ) / 2) * Real.log (ε * β * lam)
    let φ : E → ℝ := fun x ↦ (lam / 2) * ‖x‖ ^ 2
    let ψ : E → ℝ := fun y ↦ (mu_c / 2) * ‖y‖ ^ 2 + c0
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))) ∧
      (ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2) ∧
      (∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) ∧
      TauCeti.HasFiniteMoment 2 μ ∧ ContDiff ℝ ∞ φ ∧ Measurable ψ ∧ Integrable ψ ν ∧
      (∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1) ∧
      (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) ∧
      (∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ lam) ∧
      (1 ≤ d → ∀ x : E, ‖iteratedFDeriv ℝ 2 φ x‖ = lam) := by
  intro E A B μ ν V W lam mu_c c0 φ ψ
  have hA_posDef : A.PosDef := (Matrix.PosDef.one).smul (inv_pos.mpr hα)
  have hB_posDef : B.PosDef := (Matrix.PosDef.one).smul (inv_pos.mpr hβ)
  have hA_inv : A⁻¹ = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv; simp [A, smul_smul, hα.ne']
  have hB_inv : B⁻¹ = β • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv; simp [B, smul_smul, hβ.ne']
  have hA_det : A.det = α⁻¹ ^ d := by simp [A, Fintype.card_fin]
  have hB_det : B.det = β⁻¹ ^ d := by simp [B, Fintype.card_fin]
  have hCA_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by
    have := hA_posDef.det_pos; positivity
  have hCB_pos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2) := by
    have := hB_posDef.det_pos; positivity
  have hμ_dens : μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)) := by
    change multivariateGaussian 0 A = _
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hA_posDef 0]
    congr 1 with x
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hinner : -⟪x - 0, A⁻¹.toEuclideanLin (x - 0)⟫ / 2 = -((α / 2) * ‖x‖ ^ 2) := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
        change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) x = x
        rw [Matrix.toLpLin_one, LinearMap.id_apply]
      rw [sub_zero, hA_inv, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simp only [Fintype.card_fin, V]
    rw [hinner, neg_sub, Real.exp_sub, Real.exp_log hCA_pos, Real.exp_neg]
    simp only [div_eq_mul_inv]
  have hν_dens : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)) := by
    change multivariateGaussian 0 B = _
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hB_posDef 0]
    congr 1 with y
    rw [TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hinner : -⟪y - 0, B⁻¹.toEuclideanLin (y - 0)⟫ / 2 = -((β / 2) * ‖y‖ ^ 2) := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin y = y := by
        change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) y = y
        rw [Matrix.toLpLin_one, LinearMap.id_apply]
      rw [sub_zero, hB_inv, map_smul, LinearMap.smul_apply, h1, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simp only [Fintype.card_fin, W]
    rw [hinner, neg_sub, Real.exp_sub, Real.exp_log hCB_pos, Real.exp_neg]
    simp only [div_eq_mul_inv]
  have hV_cd : ContDiff ℝ ∞ V := (contDiff_half_mul_norm_sq α).sub contDiff_const
  have hW_cd : ContDiff ℝ ∞ W := (contDiff_half_mul_norm_sq β).sub contDiff_const
  have hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ α * ‖v‖ ^ 2 := fun x v ↦ by
    have hgradV : ∇ V = ∇ (fun z : E ↦ (α / 2) * ‖z‖ ^ 2) := by
      ext z; simp [V, gradient, fderiv_sub_const]
    rw [hgradV, fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  have hW_hess : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫ := fun y v ↦ by
    have hgradW : ∇ W = ∇ (fun z : E ↦ (β / 2) * ‖z‖ ^ 2) := by
      ext z; simp [W, gradient, fderiv_sub_const]
    rw [hgradW, fderiv_gradient_half_mul_norm_sq, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
  have hμ_memLp2 : MemLp (id : E → E) 2 μ :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hν_memLp2 : MemLp (id : E → E) 2 ν :=
    ProbabilityTheory.IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hμ2 : TauCeti.HasFiniteMoment 2 μ := hasFiniteMoment_two_of_memLp_id hμ_memLp2
  have hrad_pos : 0 < 4 * α / β + ε ^ 2 * α ^ 2 := by positivity
  have hlam_pos : 0 < lam := by
    have hlt : ε * α < Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) := by
      rw [Real.lt_sqrt (mul_nonneg hε.le hα.le)]
      have hpos : 0 < 4 * α / β := by positivity
      linarith
    dsimp only [lam]; linarith
  have hmu_c_pos : 0 < mu_c := by dsimp only [mu_c]; positivity
  have hlam_quad : lam ^ 2 + ε * α * lam = α / β := by
    have hsq : Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) ^ 2 = 4 * α / β + ε ^ 2 * α ^ 2 :=
      Real.sq_sqrt hrad_pos.le
    calc lam ^ 2 + ε * α * lam
        = (1 / 4 : ℝ) * (Real.sqrt (4 * α / β + ε ^ 2 * α ^ 2) ^ 2 - ε ^ 2 * α ^ 2) := by
          dsimp only [lam]; ring
      _ = α / β := by rw [hsq]; ring
  have hKy_pos : 0 < β + mu_c / ε := by positivity
  have hKx_pos : 0 < α + lam / ε := by positivity
  have hKy_eq : ε * lam * (β + mu_c / ε) = 1 := by
    have h1 : ε * lam * (β + mu_c / ε) = (β / α) * (ε * α * lam + lam ^ 2) := by
      dsimp only [mu_c]; field_simp
    rw [h1, add_comm, hlam_quad]; field_simp
  have hKx_eq : ε * mu_c * (α + lam / ε) = 1 := by
    have h1 : ε * mu_c * (α + lam / ε) = (β / α) * (ε * α * lam + lam ^ 2) := by
      dsimp only [mu_c]; field_simp
    rw [h1, add_comm, hlam_quad]; field_simp
  have hdetA_pow : A.det ^ (-(1 : ℝ) / 2) = α ^ ((d : ℝ) / 2) := by
    rw [hA_det, ← Real.rpow_natCast α⁻¹ d, Real.inv_rpow hα.le, ← Real.rpow_neg hα.le,
      ← Real.rpow_mul hα.le]
    congr 1; ring
  have hdetB_pow : B.det ^ (-(1 : ℝ) / 2) = β ^ ((d : ℝ) / 2) := by
    rw [hB_det, ← Real.rpow_natCast β⁻¹ d, Real.inv_rpow hβ.le, ← Real.rpow_neg hβ.le,
      ← Real.rpow_mul hβ.le]
    congr 1; ring
  have hfinrank : (Module.finrank ℝ E : ℝ) / 2 = (d : ℝ) / 2 := by
    rw [finrank_euclideanSpace_fin]
  have hrow : ∀ x : E, ∫ y : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂ν = 1 := fun x ↦ by
    let K_y : ℝ := β + mu_c / ε
    have hdens_meas : Measurable fun y : E ↦ ENNReal.ofReal (Real.exp (-W y)) := by
      have hm := hW_cd.continuous.neg.measurable; fun_prop
    rw [hν_dens, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let m_x : E := (ε * K_y)⁻¹ • x
    let C_B : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2)
    have hrew : (fun y : E ↦ (ENNReal.ofReal (Real.exp (-W y))).toReal •
          Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun y : E ↦ (C_B * Real.exp (-c0 / ε)) * Real.exp (-(K_y / 2) * ‖y - m_x‖ ^ 2) := by
      ext y
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      have hW_id : Real.exp (-W y) = C_B * Real.exp (-(β / 2) * ‖y‖ ^ 2) := by
        dsimp only [W, C_B]
        rw [neg_sub, Real.exp_sub, Real.exp_log hCB_pos, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; ring
      have hexp_id : -(β / 2) * ‖y‖ ^ 2 + (⟪x, y⟫ - φ x - ψ y) / ε =
          (-c0 / ε) + (-(K_y / 2) * ‖y - m_x‖ ^ 2) := by
        have hnorm_sub : ‖y - m_x‖ ^ 2 =
            ‖y‖ ^ 2 - 2 * (ε * K_y)⁻¹ * ⟪x, y⟫ + (ε * K_y)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
          dsimp only [m_x]
          rw [norm_sub_sq_real, inner_smul_right, real_inner_comm y x, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (mul_pos hε hKy_pos)).le]
          ring
        have hnorm_x_coeff : (K_y / 2) * (ε * K_y)⁻¹ ^ 2 = lam / (2 * ε) := by
          calc (K_y / 2) * (ε * K_y)⁻¹ ^ 2
              = (1 / (2 * ε)) * (ε * K_y)⁻¹ := by field_simp
            _ = (1 / (2 * ε)) * lam := by
                have hinv : (ε * K_y)⁻¹ = lam := by
                  have h' : ε * K_y * lam = 1 := by linarith [hKy_eq]
                  exact inv_eq_of_mul_eq_one_right h'
                rw [hinv]
            _ = lam / (2 * ε) := by ring
        rw [hnorm_sub]
        dsimp only [K_y, φ, ψ]
        calc -(β / 2) * ‖y‖ ^ 2 + (⟪x, y⟫ - lam / 2 * ‖x‖ ^ 2 - (mu_c / 2 * ‖y‖ ^ 2 + c0)) / ε
            = (-c0 / ε) - ((β + mu_c / ε) / 2) * ‖y‖ ^ 2 + ε⁻¹ * ⟪x, y⟫ -
                (lam / (2 * ε)) * ‖x‖ ^ 2 := by ring
          _ = (-c0 / ε) + (-((β + mu_c / ε) / 2) * ‖y‖ ^ 2 +
                (β + mu_c / ε) * (ε * (β + mu_c / ε))⁻¹ * ⟪x, y⟫ -
                (((β + mu_c / ε) / 2) * (ε * (β + mu_c / ε))⁻¹ ^ 2) * ‖x‖ ^ 2) := by
              rw [show (β + mu_c / ε) = K_y from rfl, hnorm_x_coeff]
              have hne : K_y ≠ 0 := hKy_pos.ne'
              field_simp
              ring
          _ = (-c0 / ε) + (-((β + mu_c / ε) / 2) * (‖y‖ ^ 2 -
                2 * (ε * (β + mu_c / ε))⁻¹ * ⟪x, y⟫ + (ε * (β + mu_c / ε))⁻¹ ^ 2 * ‖x‖ ^ 2)) := by
              ring
      rw [hW_id, mul_assoc, ← Real.exp_add, hexp_id, Real.exp_add, ← mul_assoc]
    rw [hrew, integral_const_mul]
    have hshift : ∫ y : E, Real.exp (-(K_y / 2) * ‖y - m_x‖ ^ 2) ∂volume =
        ∫ u : E, Real.exp (-(K_y / 2) * ‖u‖ ^ 2) ∂volume := by
      simpa only [sub_eq_add_neg] using
        MeasureTheory.integral_add_right_eq_self
          (fun u : E ↦ Real.exp (-(K_y / 2) * ‖u‖ ^ 2)) (-m_x)
    rw [hshift, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hKy_pos), hfinrank]
    have hCB_id : C_B * (Real.pi / (K_y / 2)) ^ ((d : ℝ) / 2) =
        (ε * β * lam) ^ ((d : ℝ) / 2) := by
      have h2pi : (Real.pi / (K_y / 2)) = (2 * Real.pi) * K_y⁻¹ := by field_simp
      dsimp only [C_B]
      rw [hdetB_pow, h2pi, Real.mul_rpow (by positivity) (inv_pos.mpr hKy_pos).le,
        Real.inv_rpow hKy_pos.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hmul : ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * β ^ ((d : ℝ) / 2) *
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * (K_y ^ ((d : ℝ) / 2))⁻¹) =
          (β * K_y⁻¹) ^ ((d : ℝ) / 2) := by
        rw [Real.mul_rpow hβ.le (inv_pos.mpr hKy_pos).le, Real.inv_rpow hKy_pos.le]
        have hpos : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
        calc ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * β ^ ((d : ℝ) / 2) *
                ((2 * Real.pi) ^ ((d : ℝ) / 2) * (K_y ^ ((d : ℝ) / 2))⁻¹)
            = (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
                (β ^ ((d : ℝ) / 2) * (K_y ^ ((d : ℝ) / 2))⁻¹) := by ring
          _ = β ^ ((d : ℝ) / 2) * (K_y ^ ((d : ℝ) / 2))⁻¹ := by
              rw [inv_mul_cancel₀ hpos, one_mul]
      have hrate : β * K_y⁻¹ = ε * β * lam := by
        have hinv : K_y⁻¹ = ε * lam := inv_eq_of_mul_eq_one_right (by linarith [hKy_eq])
        rw [hinv]; ring
      rw [hmul, hrate]
    have hc0_exp : Real.exp (-c0 / ε) = ((ε * β * lam) ^ ((d : ℝ) / 2))⁻¹ := by
      have hpos : 0 < ε * β * lam := by positivity
      dsimp only [c0]
      rw [show -(ε * ((d : ℝ) / 2) * Real.log (ε * β * lam)) / ε =
          -((d : ℝ) / 2) * Real.log (ε * β * lam) by field_simp,
        mul_comm (-((d : ℝ) / 2)), Real.exp_mul, Real.exp_log hpos, Real.rpow_neg hpos.le]
    change C_B * Real.exp (-c0 / ε) * (Real.pi / (K_y / 2)) ^ ((d : ℝ) / 2) = 1
    rw [mul_right_comm C_B, hCB_id, hc0_exp, mul_inv_cancel₀ (by positivity)]
  have hcol : ∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1 := fun y ↦ by
    let K_x : ℝ := α + lam / ε
    have hdens_meas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-V x)) := by
      have hm := hV_cd.continuous.neg.measurable; fun_prop
    rw [hμ_dens, integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    let n_y : E := (ε * K_x)⁻¹ • y
    let C_A : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2)
    have hrew : (fun x : E ↦ (ENNReal.ofReal (Real.exp (-V x))).toReal •
          Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε)) =
        fun x : E ↦ (C_A * Real.exp (-c0 / ε)) * Real.exp (-(K_x / 2) * ‖x - n_y‖ ^ 2) := by
      ext x
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      have hV_id : Real.exp (-V x) = C_A * Real.exp (-(α / 2) * ‖x‖ ^ 2) := by
        dsimp only [V, C_A]
        rw [neg_sub, Real.exp_sub, Real.exp_log hCA_pos, div_eq_mul_inv, ← Real.exp_neg]
        congr 2; ring
      have hexp_id : -(α / 2) * ‖x‖ ^ 2 + (⟪x, y⟫ - φ x - ψ y) / ε =
          (-c0 / ε) + (-(K_x / 2) * ‖x - n_y‖ ^ 2) := by
        have hnorm_sub : ‖x - n_y‖ ^ 2 =
            ‖x‖ ^ 2 - 2 * (ε * K_x)⁻¹ * ⟪x, y⟫ + (ε * K_x)⁻¹ ^ 2 * ‖y‖ ^ 2 := by
          dsimp only [n_y]
          rw [norm_sub_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (mul_pos hε hKx_pos)).le]
          ring
        have hnorm_y_coeff : (K_x / 2) * (ε * K_x)⁻¹ ^ 2 = mu_c / (2 * ε) := by
          calc (K_x / 2) * (ε * K_x)⁻¹ ^ 2
              = (1 / (2 * ε)) * (ε * K_x)⁻¹ := by field_simp
            _ = (1 / (2 * ε)) * mu_c := by
                have hinv : (ε * K_x)⁻¹ = mu_c := by
                  have h' : ε * K_x * mu_c = 1 := by linarith [hKx_eq]
                  exact inv_eq_of_mul_eq_one_right h'
                rw [hinv]
            _ = mu_c / (2 * ε) := by ring
        rw [hnorm_sub]
        dsimp only [K_x, φ, ψ]
        calc -(α / 2) * ‖x‖ ^ 2 + (⟪x, y⟫ - lam / 2 * ‖x‖ ^ 2 - (mu_c / 2 * ‖y‖ ^ 2 + c0)) / ε
            = (-c0 / ε) - ((α + lam / ε) / 2) * ‖x‖ ^ 2 + ε⁻¹ * ⟪x, y⟫ -
                (mu_c / (2 * ε)) * ‖y‖ ^ 2 := by ring
          _ = (-c0 / ε) + (-((α + lam / ε) / 2) * ‖x‖ ^ 2 +
                (α + lam / ε) * (ε * (α + lam / ε))⁻¹ * ⟪x, y⟫ -
                (((α + lam / ε) / 2) * (ε * (α + lam / ε))⁻¹ ^ 2) * ‖y‖ ^ 2) := by
              rw [show (α + lam / ε) = K_x from rfl, hnorm_y_coeff]
              have hne : K_x ≠ 0 := hKx_pos.ne'
              field_simp
              ring
          _ = (-c0 / ε) + (-((α + lam / ε) / 2) * (‖x‖ ^ 2 -
                2 * (ε * (α + lam / ε))⁻¹ * ⟪x, y⟫ + (ε * (α + lam / ε))⁻¹ ^ 2 * ‖y‖ ^ 2)) := by
              ring
      rw [hV_id, mul_assoc, ← Real.exp_add, hexp_id, Real.exp_add, ← mul_assoc]
    rw [hrew, integral_const_mul]
    have hshift : ∫ x : E, Real.exp (-(K_x / 2) * ‖x - n_y‖ ^ 2) ∂volume =
        ∫ u : E, Real.exp (-(K_x / 2) * ‖u‖ ^ 2) ∂volume := by
      simpa only [sub_eq_add_neg] using
        MeasureTheory.integral_add_right_eq_self
          (fun u : E ↦ Real.exp (-(K_x / 2) * ‖u‖ ^ 2)) (-n_y)
    rw [hshift, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos hKx_pos), hfinrank]
    have hCA_id : C_A * (Real.pi / (K_x / 2)) ^ ((d : ℝ) / 2) =
        (ε * β * lam) ^ ((d : ℝ) / 2) := by
      have h2pi : (Real.pi / (K_x / 2)) = (2 * Real.pi) * K_x⁻¹ := by field_simp
      dsimp only [C_A]
      rw [hdetA_pow, h2pi, Real.mul_rpow (by positivity) (inv_pos.mpr hKx_pos).le,
        Real.inv_rpow hKx_pos.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hmul : ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * α ^ ((d : ℝ) / 2) *
          ((2 * Real.pi) ^ ((d : ℝ) / 2) * (K_x ^ ((d : ℝ) / 2))⁻¹) =
          (α * K_x⁻¹) ^ ((d : ℝ) / 2) := by
        rw [Real.mul_rpow hα.le (inv_pos.mpr hKx_pos).le, Real.inv_rpow hKx_pos.le]
        have hpos : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
        calc ((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * α ^ ((d : ℝ) / 2) *
                ((2 * Real.pi) ^ ((d : ℝ) / 2) * (K_x ^ ((d : ℝ) / 2))⁻¹)
            = (((2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹ * (2 * Real.pi) ^ ((d : ℝ) / 2)) *
                (α ^ ((d : ℝ) / 2) * (K_x ^ ((d : ℝ) / 2))⁻¹) := by ring
          _ = α ^ ((d : ℝ) / 2) * (K_x ^ ((d : ℝ) / 2))⁻¹ := by
              rw [inv_mul_cancel₀ hpos, one_mul]
      have hrate : α * K_x⁻¹ = ε * β * lam := by
        have hinv : K_x⁻¹ = ε * mu_c := inv_eq_of_mul_eq_one_right (by linarith [hKx_eq])
        rw [hinv]; dsimp only [mu_c]; field_simp
      rw [hmul, hrate]
    have hc0_exp : Real.exp (-c0 / ε) = ((ε * β * lam) ^ ((d : ℝ) / 2))⁻¹ := by
      have hpos : 0 < ε * β * lam := by positivity
      dsimp only [c0]
      rw [show -(ε * ((d : ℝ) / 2) * Real.log (ε * β * lam)) / ε =
          -((d : ℝ) / 2) * Real.log (ε * β * lam) by field_simp,
        mul_comm (-((d : ℝ) / 2)), Real.exp_mul, Real.exp_log hpos, Real.rpow_neg hpos.le]
    change C_A * Real.exp (-c0 / ε) * (Real.pi / (K_x / 2)) ^ ((d : ℝ) / 2) = 1
    rw [mul_right_comm C_A, hCA_id, hc0_exp, mul_inv_cancel₀ (by positivity)]
  have hψ_cd : ContDiff ℝ ∞ ψ := (contDiff_half_mul_norm_sq mu_c).add contDiff_const
  have hψ_int : Integrable ψ ν := by
    have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν := by
      simpa using (hν_memLp2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
    exact (hν_sq.const_mul (mu_c / 2)).add (integrable_const c0)
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_half_mul_norm_sq lam
  refine ⟨inferInstance, inferInstance, hμ_dens, hν_dens, hV_cd, hW_cd, hV_hess, hW_hess,
    hμ2, hφ_cd, hψ_cd.continuous.measurable, hψ_int, hrow, hcol,
    norm_iteratedFDeriv_two_half_mul_norm_sq_le hlam_pos.le, fun hd x ↦ ?_⟩
  refine le_antisymm (norm_iteratedFDeriv_two_half_mul_norm_sq_le hlam_pos.le x) ?_
  have hcd2 : ContDiff ℝ 2 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have heq : ∇ φ = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ φ := by ext y; simp [gradient]
  have hdiff_f : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hcomp : fderiv ℝ (∇ φ) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ φ) x) := by
    rw [heq, fderiv_comp x (InnerProductSpace.toDual ℝ E).symm.differentiableAt hdiff_f,
      LinearIsometryEquiv.fderiv]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ φ), norm_iteratedFDeriv_fderiv]
  rw [← hnorm2]
  have heval_norm : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖fderiv ℝ (∇ φ) x‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_)
    · have hv1 : ‖fderiv ℝ (fderiv ℝ φ) x v‖ = ‖fderiv ℝ (∇ φ) x v‖ := by
        rw [hcomp, ContinuousLinearMap.comp_apply]
        exact (LinearIsometryEquiv.norm_map _ _).symm
      rw [hv1]; exact (fderiv ℝ (∇ φ) x).le_opNorm v
    · have hv1 : ‖fderiv ℝ (∇ φ) x v‖ = ‖fderiv ℝ (fderiv ℝ φ) x v‖ := by
        rw [hcomp, ContinuousLinearMap.comp_apply]
        exact LinearIsometryEquiv.norm_map _ _
      rw [hv1]; exact (fderiv ℝ (fderiv ℝ φ) x).le_opNorm v
  rw [heval_norm, fderiv_gradient_half_mul_norm_sq]
  let e₀ : E := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hle := (lam • ContinuousLinearMap.id ℝ E).le_opNorm e₀
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, he₀, mul_one,
    Real.norm_of_nonneg hlam_pos.le] at hle
  simpa [he₀] using hle

/-- **Sharpness of the finite second-moment hypothesis** (standard Lean axioms): on
$E = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`), taking the Cauchy source measure
$d\mu(x) = (\pi (1 + \|x\|^2))^{-1}\,dx$ (so $V(x) = \log(\pi (1 + \|x\|^2)) \in C^\infty$
satisfies $\nabla^2 V(x) \preccurlyeq 2 I$ everywhere, failing finite second moment) and Gaussian
target $\nu = \mathcal{N}(0, 1)$ ($W \in C^\infty$, $\nabla^2 W = I$), no measurable pair
$(\varphi, \psi)$ solving the $\mu$-marginal Schrödinger equation can satisfy
$\varphi \in L^1(\mu)$. -/
theorem not_integrable_schroedinger_of_cauchyMeasure :
    let E := EuclideanSpace ℝ (Fin 1)
    let V : E → ℝ := fun x ↦ Real.log (Real.pi * (1 + ‖x‖ ^ 2))
    let W : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2 + (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    let μ : Measure E := volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x))
    let ν : Measure E := stdGaussian E
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y))) ∧
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ W ∧
      (∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ 2 * ‖v‖ ^ 2) ∧
      (∀ y v : E, 1 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫) ∧
      ∀ ε > 0, ¬ ∃ φ ψ : E → ℝ, Measurable φ ∧ Measurable ψ ∧ Integrable φ μ ∧
        (∀ y : E, ∫ x : E, Real.exp ((⟪x, y⟫ - φ x - ψ y) / ε) ∂μ = 1) := by
  intro E V W μ ν
  have h1sq_pos : ∀ x : E, 0 < 1 + ‖x‖ ^ 2 := fun x ↦ by positivity
  have hg_pos : ∀ x : E, 0 < Real.pi * (1 + ‖x‖ ^ 2) := fun x ↦ by positivity
  have hV_cd : ContDiff ℝ ∞ V :=
    (contDiff_const.mul (contDiff_const.add (contDiff_norm_sq ℝ))).log fun x ↦ (hg_pos x).ne'
  have hW_cd : ContDiff ℝ ∞ W := by
    have hW_eq : W = fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2 + (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
      ext y; simp only [W]; ring
    rw [hW_eq]
    exact (contDiff_half_mul_norm_sq 1).add contDiff_const
  let e₁ : E ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  let e₂ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : E ≃ᵐ ℝ := e₁.trans e₂
  have he_apply : ∀ x : E, e x = x 0 := fun _ ↦ rfl
  have he_norm : ∀ x : E, ‖x‖ = |e x| := fun x ↦ by
    have hsq : ‖x‖ ^ 2 = |e x| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, he_apply, Real.norm_eq_abs]
    nlinarith [norm_nonneg x, abs_nonneg (e x), sq_abs (e x)]
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  have hexpV_eq : ∀ x : E, Real.exp (-V x) = Real.pi⁻¹ * (1 + (e x) ^ 2)⁻¹ := fun x ↦ by
    dsimp only [V]
    rw [Real.exp_neg, Real.exp_log (hg_pos x), he_norm, sq_abs, mul_inv]
  have hV_int : Integrable (fun x : E ↦ Real.exp (-V x)) volume := by
    have hint_real : Integrable (fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul Real.pi⁻¹
    have he_int : Integrable (fun x : E ↦ Real.pi⁻¹ * (1 + (e x) ^ 2)⁻¹) volume :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint_real
    exact he_int.congr (ae_of_all _ fun x ↦ (hexpV_eq x).symm)
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-V x)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have htot : ∫ x : E, Real.exp (-V x) ∂volume = 1 := by
      have he_eq : (fun x : E ↦ Real.exp (-V x)) = fun x ↦ Real.pi⁻¹ * (1 + (e x) ^ 2)⁻¹ :=
        funext hexpV_eq
      rw [he_eq, he_mp.integral_comp' (fun t : ℝ ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹),
        integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      htot, ENNReal.ofReal_one]
  have hν_dens : ν = volume.withDensity fun y ↦ ENNReal.ofReal (Real.exp (-W y)) := by
    rw [show ν = stdGaussian E from rfl, TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    congr 1 with y
    have hfin : Module.finrank ℝ E = 1 := finrank_euclideanSpace_fin
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow : Real.exp (-((1 / 2 : ℝ) * Real.log (2 * Real.pi))) =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos h2pi]; ring_nf
    simp only [W, hfin, Nat.cast_one]
    rw [neg_add, Real.exp_add, hpow]
    congr 1; ring_nf
  have hV_hess : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫ ≤ 2 * ‖v‖ ^ 2 := fun x v ↦ by
    let g : E → ℝ := fun z ↦ 1 + ‖z‖ ^ 2
    have hgrad_V : ∇ V = fun z : E ↦ (2 * (g z)⁻¹) • z := by
      funext z
      have hfd_inner : HasFDerivAt (fun w : E ↦ Real.pi * (1 + ‖w‖ ^ 2))
          ((2 * Real.pi) • (InnerProductSpace.toDual ℝ E z)) z := by
        have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_add 1
        convert h1.const_mul Real.pi using 1
        ext w; simp [InnerProductSpace.toDual_apply_apply]; ring
      have hfd_log : HasFDerivAt V
          ((Real.pi * g z)⁻¹ • ((2 * Real.pi) • (InnerProductSpace.toDual ℝ E z))) z :=
        hfd_inner.log (hg_pos z).ne'
      have hga : HasGradientAt V ((2 * (g z)⁻¹) • z) z := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd_log using 1
        ext w
        simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
          RCLike.conj_to_real, smul_eq_mul]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      exact hga.gradient
    have hg_fd : HasFDerivAt g ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • x)) x := by
      convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1 using 1
      ext w; simp [InnerProductSpace.toDual_apply_apply]
    have hinv_fd : HasFDerivAt (fun z : E ↦ 2 * (g z)⁻¹)
        ((-(2 : ℝ) * (g x)⁻¹ ^ 2) • ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • x))) x := by
      have h1 := ((hasFDerivAt_inv (h1sq_pos x).ne').comp x hg_fd).const_mul 2
      refine h1.congr_fderiv ?_
      ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, g]
      rw [← inv_pow]
      ring
    have hfd_gradV : HasFDerivAt (∇ V)
        ((2 * (g x)⁻¹) • ContinuousLinearMap.id ℝ E +
          ((-(2 : ℝ) * (g x)⁻¹ ^ 2) •
            ((InnerProductSpace.toDual ℝ E) ((2 : ℝ) • x))).smulRight x) x := by
      rw [hgrad_V]; exact hinv_fd.smul (hasFDerivAt_id x)
    rw [hfd_gradV.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul,
      real_inner_self_eq_norm_sq]
    have hg1 : 1 ≤ g x := by dsimp only [g]; linarith [sq_nonneg ‖x‖]
    have hinv_le : (g x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1
    have hneg_sq : -(2 : ℝ) * (g x)⁻¹ ^ 2 * (2 * ⟪x, v⟫) * ⟪x, v⟫ ≤ 0 := by
      have : 0 ≤ (g x)⁻¹ ^ 2 * ⟪x, v⟫ ^ 2 := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖v‖)]
  have hW_hess : ∀ y v : E, 1 * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫ := fun y v ↦ by
    have hgradW : ∇ W = ∇ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
      ext z; simp [W, gradient, fderiv_add_const]; ring_nf
    rw [hgradW, fderiv_gradient_half_mul_norm_sq, smul_apply, ContinuousLinearMap.id_apply,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  refine ⟨hμ_prob, inferInstance, hν_dens, hV_cd, hW_cd, hV_hess, hW_hess, ?_⟩
  rintro ε hε ⟨φ, ψ, hφ_meas, hψ_meas, hφ_int, hcol⟩
  let e₀ : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀_inner : ∀ x : E, ⟪x, e₀⟫ = e x := fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [e₀, he_apply]
  have hint_pos : Integrable (fun x : E ↦ Real.exp ((⟪x, e₀⟫ - φ x - ψ e₀) / ε)) μ := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hcol e₀] at h0
    norm_num at h0
  have hint_neg : Integrable (fun x : E ↦ Real.exp ((⟪x, -e₀⟫ - φ x - ψ (-e₀)) / ε)) μ := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hcol (-e₀)] at h0
    norm_num at h0
  have hnorm_int : Integrable (fun x : E ↦ ‖x‖) μ := by
    have hdom : Integrable (fun x : E ↦
        |φ x| + |ψ e₀| + |ψ (-e₀)| +
          ε * Real.exp ((⟪x, e₀⟫ - φ x - ψ e₀) / ε) +
          ε * Real.exp ((⟪x, -e₀⟫ - φ x - ψ (-e₀)) / ε)) μ :=
      ((((hφ_int.norm.add (integrable_const |ψ e₀|)).add (integrable_const |ψ (-e₀)|)).add
        (hint_pos.const_mul ε)).add (hint_neg.const_mul ε))
    refine hdom.mono' continuous_norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1 : (⟪x, e₀⟫ - φ x - ψ e₀) ≤ ε * Real.exp ((⟪x, e₀⟫ - φ x - ψ e₀) / ε) := by
      have hlin := Real.add_one_le_exp ((⟪x, e₀⟫ - φ x - ψ e₀) / ε)
      have hε1 := mul_le_mul_of_nonneg_left hlin hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hε1
      linarith [hε]
    have h2 : (⟪x, -e₀⟫ - φ x - ψ (-e₀)) ≤ ε * Real.exp ((⟪x, -e₀⟫ - φ x - ψ (-e₀)) / ε) := by
      have hlin := Real.add_one_le_exp ((⟪x, -e₀⟫ - φ x - ψ (-e₀)) / ε)
      have hε1 := mul_le_mul_of_nonneg_left hlin hε.le
      rw [mul_add, mul_div_cancel₀ _ hε.ne'] at hε1
      linarith [hε]
    rw [inner_neg_right] at h2
    have hnorm_eq : ‖x‖ = |⟪x, e₀⟫| := by rw [he_norm, he₀_inner]
    rw [Real.norm_of_nonneg (norm_nonneg x), hnorm_eq]
    rw [inner_neg_right]
    have hnn1 : 0 ≤ ε * Real.exp ((⟪x, e₀⟫ - φ x - ψ e₀) / ε) :=
      mul_nonneg hε.le (Real.exp_pos _).le
    have hnn2 : 0 ≤ ε * Real.exp ((-⟪x, e₀⟫ - φ x - ψ (-e₀)) / ε) :=
      mul_nonneg hε.le (Real.exp_pos _).le
    rcases abs_choice (⟪x, e₀⟫) with hpos | hneg
    · rw [hpos]
      linarith [neg_abs_le (φ x), neg_abs_le (ψ e₀), neg_abs_le (ψ (-e₀)),
        le_abs_self (φ x), le_abs_self (ψ e₀), le_abs_self (ψ (-e₀)), hnn1, hnn2]
    · rw [hneg]
      linarith [neg_abs_le (φ x), neg_abs_le (ψ e₀), neg_abs_le (ψ (-e₀)),
        le_abs_self (φ x), le_abs_self (ψ e₀), le_abs_self (ψ (-e₀)), hnn1, hnn2]
  have hdens_meas : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-V x)) := by
    have hm := hV_cd.continuous.neg.measurable; fun_prop
  have hnorm_vol : Integrable (fun x : E ↦ ‖x‖ * Real.exp (-V x)) volume := by
    have h := (integrable_withDensity_iff_integrable_smul' hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hnorm_int
    exact h.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm])
  have hreal_int : Integrable (fun t : ℝ ↦ |t| * (Real.pi * (1 + t ^ 2))⁻¹) volume := by
    have hrew : (fun x : E ↦ ‖x‖ * Real.exp (-V x)) =
        fun x : E ↦ |e x| * (Real.pi * (1 + (e x) ^ 2))⁻¹ := by
      ext x; rw [he_norm, hexpV_eq, mul_inv]
    rw [hrew] at hnorm_vol
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mp hnorm_vol
  let M : ℝ := ∫ t : ℝ, |t| * (Real.pi * (1 + t ^ 2))⁻¹ ∂volume
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2 * Real.pi * (max M 0 + 1)))
  have hN1 : (1 : ℝ) ≤ N := by
    have hexp1 : 1 ≤ Real.exp (2 * Real.pi * (max M 0 + 1)) :=
      Real.one_le_exp (by positivity)
    exact hexp1.trans hN.le
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hlog_gt : 2 * Real.pi * (max M 0 + 1) < Real.log N := by
    calc 2 * Real.pi * (max M 0 + 1)
        = Real.log (Real.exp (2 * Real.pi * (max M 0 + 1))) := (Real.log_exp _).symm
      _ < Real.log N := Real.log_lt_log (Real.exp_pos _) hN
  have hInv_ii : IntervalIntegrable (fun t : ℝ ↦ (2 * Real.pi)⁻¹ * t⁻¹) volume 1 N := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 N :=
      intervalIntegral.intervalIntegrable_inv
        (fun t ht ↦ by rw [Set.uIcc_of_le hN1, Set.mem_Icc] at ht; linarith) continuousOn_id
    exact h1.const_mul (2 * Real.pi)⁻¹
  have hCauchy_ii : IntervalIntegrable (fun t : ℝ ↦ |t| * (Real.pi * (1 + t ^ 2))⁻¹) volume 1 N :=
    hreal_int.intervalIntegrable
  have hmono_ii : ∫ t in (1 : ℝ)..N, (2 * Real.pi)⁻¹ * t⁻¹ ≤
      ∫ t in (1 : ℝ)..N, |t| * (Real.pi * (1 + t ^ 2))⁻¹ := by
    refine intervalIntegral.integral_mono_on hN1 hInv_ii hCauchy_ii fun t ht ↦ ?_
    have ht1 : 1 ≤ t := ht.1
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [abs_of_pos ht0]
    have hden_le : 1 + t ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have h1 : (2 * t)⁻¹ ≤ t * (1 + t ^ 2)⁻¹ := by
      have hden_pos : 0 < 1 + t ^ 2 := by positivity
      rw [inv_eq_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
      calc 1 = (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := (mul_inv_cancel₀ hden_pos.ne').symm
        _ ≤ (2 * t ^ 2) * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hden_le (by positivity)
        _ = (t * (1 + t ^ 2)⁻¹) * (2 * t) := by ring
    calc (2 * Real.pi)⁻¹ * t⁻¹
        = Real.pi⁻¹ * (2 * t)⁻¹ := by ring
      _ ≤ Real.pi⁻¹ * (t * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = t * (Real.pi * (1 + t ^ 2))⁻¹ := by rw [mul_inv]; ring
  have hlog_eq : ∫ t in (1 : ℝ)..N, (2 * Real.pi)⁻¹ * t⁻¹ = (2 * Real.pi)⁻¹ * Real.log N := by
    rw [intervalIntegral.integral_const_mul, _root_.integral_inv
      (fun ht ↦ by rw [Set.uIcc_of_le hN1, Set.mem_Icc] at ht; linarith), div_one]
  have hle_M : ∫ t in (1 : ℝ)..N, |t| * (Real.pi * (1 + t ^ 2))⁻¹ ≤ M := by
    rw [intervalIntegral.integral_of_le hN1]
    exact setIntegral_le_integral hreal_int (ae_of_all _ fun _ ↦ by positivity)
  have hcontr : max M 0 + 1 < M := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h1 : max M 0 + 1 < (2 * Real.pi)⁻¹ * Real.log N := by
      calc max M 0 + 1 = (2 * Real.pi)⁻¹ * (2 * Real.pi * (max M 0 + 1)) := by field_simp
        _ < (2 * Real.pi)⁻¹ * Real.log N := mul_lt_mul_of_pos_left hlog_gt (inv_pos.mpr h2pi_pos)
    linarith
  linarith [le_max_left M 0]

end BaseAndSharpness

end MeasureTheory
