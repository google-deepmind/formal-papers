/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSemigroup

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Dodziuk Parabolic Comparison and Minimality for the Dirichlet Heat Semigroup

This module establishes the parabolic comparison principle and Dodziuk minimality for the spectral
Dirichlet heat semigroup `dirichletHeatSemigroup` on nonempty precompact open domains `Ω : Opens M`
of a smooth boundaryless Riemannian manifold `(M, g)`: for any smooth strictly positive
supersolution (in particular, any smooth strictly positive solution) `q : M × (0, ∞) → ℝ` of the
heat equation `∂_t q ≥ Δ q` and any `f ∈ DomainSmoothCompact I Ω` with `f ≤ q(·, ε)` (`ε > 0`),
one has `P_t^Ω f ≤ q(·, t + ε)` almost everywhere on `Ω` for all `t > 0`, under standard Lean
axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Smooth Convex Quadratic-Ramp Energy Cutoff -/

section QuadRamp

private def quadRamp (δ r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * smoothRamp δ r ^ 2

private def quadRampDeriv (δ r : ℝ) : ℝ :=
  smoothRamp δ r * Real.smoothTransition (r / δ)

private def quadRampDeriv2 (δ r : ℝ) : ℝ :=
  Real.smoothTransition (r / δ) ^ 2 +
    smoothRamp δ r * (deriv Real.smoothTransition (r / δ) / δ)

private lemma quadRamp_eq_zero_of_nonpos {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : r ≤ 0) :
    quadRamp δ r = 0 := by
  simp [quadRamp, smoothRamp_eq_zero_of_nonpos hδ hr]

private lemma quadRamp_nonneg (δ r : ℝ) : 0 ≤ quadRamp δ r := by
  unfold quadRamp; positivity

private lemma quadRamp_le_half_sq {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    quadRamp δ r ≤ (1 / 2 : ℝ) * r ^ 2 := by
  unfold quadRamp
  have h1 : smoothRamp δ r ≤ |r| :=
    (smoothRamp_le_max hδ r).trans (max_le (le_abs_self r) (abs_nonneg r))
  have hsq : smoothRamp δ r ^ 2 ≤ r ^ 2 := by
    calc smoothRamp δ r ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ (smoothRamp_nonneg hδ r) h1 2
      _ = r ^ 2 := sq_abs r
  linarith

private lemma quadRamp_le_half_sub_sq_of_nonpos {δ : ℝ} (hδ : 0 < δ) {a b : ℝ} (ha : a ≤ 0) :
    quadRamp δ b ≤ (1 / 2 : ℝ) * (b - a) ^ 2 := by
  unfold quadRamp
  have h1 : smoothRamp δ b ≤ |b - a| := by
    refine (smoothRamp_le_max hδ b).trans (max_le ?_ (abs_nonneg _))
    exact (show b ≤ b - a by linarith).trans (le_abs_self _)
  have hsq : smoothRamp δ b ^ 2 ≤ (b - a) ^ 2 := by
    calc smoothRamp δ b ^ 2 ≤ |b - a| ^ 2 := pow_le_pow_left₀ (smoothRamp_nonneg hδ b) h1 2
      _ = (b - a) ^ 2 := sq_abs _
  linarith

private lemma quadRampDeriv_eq_zero_of_nonpos {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : r ≤ 0) :
    quadRampDeriv δ r = 0 := by
  simp [quadRampDeriv, smoothRamp_eq_zero_of_nonpos hδ hr]

private lemma quadRampDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    0 ≤ quadRampDeriv δ r :=
  mul_nonneg (smoothRamp_nonneg hδ r) (Real.smoothTransition.nonneg _)

private lemma abs_quadRampDeriv_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    |quadRampDeriv δ r| ≤ |r| := by
  rw [abs_of_nonneg (quadRampDeriv_nonneg hδ r)]
  unfold quadRampDeriv
  calc smoothRamp δ r * Real.smoothTransition (r / δ)
      ≤ smoothRamp δ r * 1 :=
        mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (smoothRamp_nonneg hδ r)
    _ = smoothRamp δ r := mul_one _
    _ ≤ max r 0 := smoothRamp_le_max hδ r
    _ ≤ |r| := max_le (le_abs_self r) (abs_nonneg r)

private lemma contDiff_quadRampDeriv (δ : ℝ) : ContDiff ℝ ∞ (quadRampDeriv δ) :=
  (contDiff_smoothRamp δ).mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ))

private lemma hasDerivAt_quadRamp (δ r : ℝ) :
    HasDerivAt (quadRamp δ) (quadRampDeriv δ r) r := by
  have h1 := ((hasDerivAt_smoothRamp δ r).pow 2).const_mul (1 / 2 : ℝ)
  convert h1 using 1
  · ext y; simp [quadRamp]
  · unfold quadRampDeriv; ring

private lemma hasDerivAt_quadRampDeriv (δ r : ℝ) :
    HasDerivAt (quadRampDeriv δ) (quadRampDeriv2 δ r) r := by
  have h1 := hasDerivAt_smoothRamp δ r
  have h2 := ((hasDerivAt_id r).div_const δ).smoothTransition
  convert h1.mul h2 using 1
  · ext y; simp [quadRampDeriv]
  · unfold quadRampDeriv2; simp only [id_eq]; ring

private lemma quadRampDeriv2_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    0 ≤ quadRampDeriv2 δ r := by
  unfold quadRampDeriv2
  refine add_nonneg (sq_nonneg _) (mul_nonneg (smoothRamp_nonneg hδ r) (div_nonneg ?_ hδ.le))
  exact Real.smoothTransition.monotone.deriv_nonneg

private lemma exists_quadRampDeriv2_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {δ : ℝ}, 0 < δ → ∀ r : ℝ, quadRampDeriv2 δ r ≤ L := by
  obtain ⟨M₀, hM₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨1 + max M₀ 0, by linarith [le_max_right M₀ 0], fun {δ} hδ r ↦ ?_⟩
  unfold quadRampDeriv2
  have h1 : Real.smoothTransition (r / δ) ^ 2 ≤ 1 := by
    have hle := Real.smoothTransition.le_one (r / δ)
    have hnn := Real.smoothTransition.nonneg (r / δ)
    nlinarith
  have h2 : smoothRamp δ r * (deriv Real.smoothTransition (r / δ) / δ) ≤ max M₀ 0 := by
    by_cases hr0 : r ≤ 0
    · rw [smoothRamp_eq_zero_of_nonpos hδ hr0, zero_mul]
      exact le_max_right M₀ 0
    · push Not at hr0
      by_cases hrδ : δ < r
      · rw [Real.smoothTransition.deriv_of_one_le ((one_lt_div hδ).mpr hrδ).le, zero_div, mul_zero]
        exact le_max_right M₀ 0
      · push Not at hrδ
        have hsr : smoothRamp δ r ≤ δ :=
          (smoothRamp_le_max hδ r).trans (by rw [max_eq_left hr0.le]; exact hrδ)
        have hder_nn : 0 ≤ deriv Real.smoothTransition (r / δ) :=
          Real.smoothTransition.monotone.deriv_nonneg
        have hder_le : deriv Real.smoothTransition (r / δ) ≤ max M₀ 0 := by
          have := hM₀ (r / δ)
          rw [Real.norm_eq_abs, abs_of_nonneg hder_nn] at this
          exact this.trans (le_max_left M₀ 0)
        calc smoothRamp δ r * (deriv Real.smoothTransition (r / δ) / δ)
            = (smoothRamp δ r / δ) * deriv Real.smoothTransition (r / δ) := by ring
          _ ≤ 1 * max M₀ 0 :=
              mul_le_mul ((div_le_one hδ).mpr hsr) hder_le hder_nn zero_le_one
          _ = max M₀ 0 := one_mul _
  linarith

private lemma abs_quadRampDeriv_sub_le {δ L : ℝ} (hδ : 0 < δ) (hL : ∀ r, quadRampDeriv2 δ r ≤ L)
    (a b : ℝ) :
    |quadRampDeriv δ b - quadRampDeriv δ a| ≤ L * |b - a| := by
  have hL0 : 0 ≤ L := (quadRampDeriv2_nonneg hδ 0).trans (hL 0)
  have hstep : ∀ {x y : ℝ}, x < y → |quadRampDeriv δ y - quadRampDeriv δ x| ≤ L * (y - x) := by
    intro x y hxy
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (quadRampDeriv δ) (quadRampDeriv2 δ) hxy
      (fun u _ ↦ (hasDerivAt_quadRampDeriv δ u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_quadRampDeriv δ u)
    have hsub : quadRampDeriv δ y - quadRampDeriv δ x = quadRampDeriv2 δ ξ * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      field_simp [hne] at hξ
      linarith
    rw [hsub, abs_mul, abs_of_nonneg (quadRampDeriv2_nonneg hδ ξ), abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right (hL ξ) (sub_pos.mpr hxy).le
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact hstep hlt
  · simp
  · rw [abs_sub_comm (quadRampDeriv δ b), abs_sub_comm b a, abs_of_pos (sub_pos.mpr hgt)]
    exact hstep hgt

private lemma abs_quadRamp_taylor_le {δ L : ℝ} (hδ : 0 < δ) (hL : ∀ r, quadRampDeriv2 δ r ≤ L)
    (a b : ℝ) :
    |quadRamp δ b - quadRamp δ a - quadRampDeriv δ a * (b - a)| ≤ L * (b - a) ^ 2 := by
  have hstep : ∀ {x y : ℝ}, x < y →
      |quadRamp δ y - quadRamp δ x - quadRampDeriv δ x * (y - x)| ≤ L * (y - x) ^ 2 := by
    intro x y hxy
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (quadRamp δ) (quadRampDeriv δ) hxy
      (fun u _ ↦ (hasDerivAt_quadRamp δ u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_quadRamp δ u)
    have hsub : quadRamp δ y - quadRamp δ x = quadRampDeriv δ ξ * (y - x) := by
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
      field_simp [hne] at hξ
      linarith
    rw [hsub, ← sub_mul, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    have h1 := abs_quadRampDeriv_sub_le hδ hL x ξ
    have h2 : |ξ - x| ≤ y - x := by
      rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]
      linarith [hξ_mem.2]
    have hL0 : 0 ≤ L := (quadRampDeriv2_nonneg hδ 0).trans (hL 0)
    calc |quadRampDeriv δ ξ - quadRampDeriv δ x| * (y - x)
        ≤ (L * |ξ - x|) * (y - x) := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hxy).le
      _ ≤ (L * (y - x)) * (y - x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL0) (sub_pos.mpr hxy).le
      _ = L * (y - x) ^ 2 := by ring
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact hstep hlt
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (quadRamp δ) (quadRampDeriv δ) hgt
      (fun u _ ↦ (hasDerivAt_quadRamp δ u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_quadRamp δ u)
    have hsub : quadRamp δ b - quadRamp δ a = quadRampDeriv δ ξ * (b - a) := by
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hgt.ne'
      field_simp [hne] at hξ
      linarith
    rw [hsub, ← sub_mul, abs_mul]
    have h1 := abs_quadRampDeriv_sub_le hδ hL a ξ
    have h2 : |ξ - a| ≤ |b - a| := by
      rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg (sub_neg.mpr hgt)]
      linarith [hξ_mem.1]
    have hL0 : 0 ≤ L := (quadRampDeriv2_nonneg hδ 0).trans (hL 0)
    calc |quadRampDeriv δ ξ - quadRampDeriv δ a| * |b - a|
        ≤ (L * |ξ - a|) * |b - a| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (L * |b - a|) * |b - a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hL0) (abs_nonneg _)
      _ = L * |b - a| ^ 2 := by ring
      _ = L * (b - a) ^ 2 := by rw [sq_abs]

end QuadRamp

/-! ### Section 2: `L²` Energy Functional Differentiability -/

section EnergyDeriv

private lemma memLp_quadRampDeriv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) (v : Lp ℝ 2 μ) :
    MemLp (fun x ↦ quadRampDeriv δ (v x)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ quadRampDeriv δ (v x)) μ :=
    (contDiff_quadRampDeriv δ).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  refine (Lp.memLp v).mono hmeas (Eventually.of_forall fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_quadRampDeriv_le hδ (v x)

private lemma integrable_quadRamp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) (v : Lp ℝ 2 μ) :
    Integrable (fun x ↦ quadRamp δ (v x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ quadRamp δ (v x)) μ :=
    ((contDiff_smoothRamp δ).continuous.pow 2).const_mul (1 / 2 : ℝ)
      |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have hsq : Integrable (fun x ↦ (1 / 2 : ℝ) * v x ^ 2) μ :=
    ((Lp.memLp v).integrable_sq).const_mul (1 / 2 : ℝ)
  refine hsq.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (quadRamp_nonneg δ (v x))]
  exact quadRamp_le_half_sq hδ (v x)

private lemma hasDerivAt_integral_quadRamp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) {v : ℝ → Lp ℝ 2 μ} {v' : Lp ℝ 2 μ} {s : ℝ}
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ ∫ x, quadRamp δ (v τ x) ∂μ)
      ⟪(memLp_quadRampDeriv hδ (v s)).toLp (fun x ↦ quadRampDeriv δ (v s x)), v'⟫_ℝ s := by
  obtain ⟨L, hL1, hL⟩ := exists_quadRampDeriv2_le
  have hL0 : 0 ≤ L := by linarith
  let φ : Lp ℝ 2 μ := (memLp_quadRampDeriv hδ (v s)).toLp (fun x ↦ quadRampDeriv δ (v s x))
  have hφ_ae : (φ : α → ℝ) =ᵐ[μ] fun x ↦ quadRampDeriv δ (v s x) :=
    (memLp_quadRampDeriv hδ (v s)).coeFn_toLp
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (v (s + h) - v s)) (𝓝[≠] 0) (𝓝 v') :=
    hasDerivAt_iff_tendsto_slope_zero.mp hv
  have hdiff : Tendsto (fun h : ℝ ↦ v (s + h) - v s) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Tendsto (fun h : ℝ ↦ v (s + h)) (𝓝[≠] 0) (𝓝 (v s)) := by
      have hadd : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 s) := by
        simpa only [add_zero] using (continuous_const_add s).continuousAt (x := (0 : ℝ)) |>.tendsto
      exact (hv.continuousAt.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using hcont.sub (tendsto_const_nhds (x := v s))
  have hbound_tend : Tendsto (fun h : ℝ ↦
      L * ‖h⁻¹ • (v (s + h) - v s)‖ * ‖v (s + h) - v s‖ +
        ‖φ‖ * ‖h⁻¹ • (v (s + h) - v s) - v'‖) (𝓝[≠] 0) (𝓝 0) := by
    have hn : Tendsto (fun h : ℝ ↦ ‖v (s + h) - v s‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero] using hdiff.norm
    have h1 : Tendsto (fun h : ℝ ↦ L * ‖h⁻¹ • (v (s + h) - v s)‖ * ‖v (s + h) - v s‖)
        (𝓝[≠] 0) (𝓝 (L * ‖v'‖ * 0)) :=
      (hslope.norm.const_mul L).mul hn
    have h2 : Tendsto (fun h : ℝ ↦ ‖φ‖ * ‖h⁻¹ • (v (s + h) - v s) - v'‖)
        (𝓝[≠] 0) (𝓝 (‖φ‖ * ‖v' - v'‖)) :=
      ((hslope.sub tendsto_const_nhds).norm.const_mul ‖φ‖)
    simpa only [mul_zero, sub_self, norm_zero, add_zero] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_tend
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  let d : Lp ℝ 2 μ := v (s + h) - v s
  have hd_ae : (d : α → ℝ) =ᵐ[μ] fun x ↦ v (s + h) x - v s x := Lp.coeFn_sub (v (s + h)) (v s)
  have hinner_d : ⟪φ, d⟫_ℝ = ∫ x, quadRampDeriv δ (v s x) * (v (s + h) x - v s x) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_ae, hd_ae] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hInt_prod : Integrable (fun x ↦ quadRampDeriv δ (v s x) * (v (s + h) x - v s x)) μ := by
    have h1 : Integrable (fun x ↦ φ x * d x) μ := (Lp.memLp φ).integrable_mul (Lp.memLp d)
    refine h1.congr ?_
    filter_upwards [hφ_ae, hd_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hInt_sq : ∫ x, (v (s + h) x - v s x) ^ 2 ∂μ = ‖d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  have hInt_sq_int : Integrable (fun x ↦ L * (v (s + h) x - v s x) ^ 2) μ := by
    have h1 : Integrable (fun x ↦ L * d x ^ 2) μ := ((Lp.memLp d).integrable_sq).const_mul L
    refine h1.congr ?_
    filter_upwards [hd_ae] with x hx
    rw [hx]
  have hI_diff : Integrable (fun x ↦ quadRamp δ (v (s + h) x) - quadRamp δ (v s x)) μ :=
    (integrable_quadRamp hδ (v (s + h))).sub (integrable_quadRamp hδ (v s))
  have hrem_le : |(∫ x, quadRamp δ (v (s + h) x) ∂μ) - (∫ x, quadRamp δ (v s x) ∂μ) -
      ⟪φ, d⟫_ℝ| ≤ L * ‖d‖ ^ 2 := by
    rw [hinner_d, ← integral_sub (integrable_quadRamp hδ (v (s + h)))
        (integrable_quadRamp hδ (v s)),
      ← integral_sub hI_diff hInt_prod]
    calc |∫ x, (quadRamp δ (v (s + h) x) - quadRamp δ (v s x) -
            quadRampDeriv δ (v s x) * (v (s + h) x - v s x)) ∂μ|
        ≤ ∫ x, |quadRamp δ (v (s + h) x) - quadRamp δ (v s x) -
            quadRampDeriv δ (v s x) * (v (s + h) x - v s x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, L * (v (s + h) x - v s x) ^ 2 ∂μ :=
          integral_mono (hI_diff.sub hInt_prod).abs hInt_sq_int fun x ↦
            abs_quadRamp_taylor_le hδ (hL hδ) (v s x) (v (s + h) x)
      _ = L * ‖d‖ ^ 2 := by rw [integral_const_mul, hInt_sq]
  have hsplit : h⁻¹ • ((∫ x, quadRamp δ (v (s + h) x) ∂μ) - ∫ x, quadRamp δ (v s x) ∂μ) -
        ⟪φ, v'⟫_ℝ =
      h⁻¹ * ((∫ x, quadRamp δ (v (s + h) x) ∂μ) - (∫ x, quadRamp δ (v s x) ∂μ) - ⟪φ, d⟫_ℝ) +
        ⟪φ, h⁻¹ • d - v'⟫_ℝ := by
    rw [inner_sub_right (x := φ) (y := h⁻¹ • d) (z := v'), real_inner_smul_right, smul_eq_mul]
    ring
  rw [Real.norm_eq_abs, hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_real_inner_le_norm φ (h⁻¹ • d - v')))
  rw [abs_mul, abs_inv]
  calc |h|⁻¹ * |(∫ x, quadRamp δ (v (s + h) x) ∂μ) - (∫ x, quadRamp δ (v s x) ∂μ) - ⟪φ, d⟫_ℝ|
      ≤ |h|⁻¹ * (L * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr (abs_nonneg _))
    _ = L * (|h|⁻¹ * ‖d‖) * ‖d‖ := by ring
    _ = L * ‖h⁻¹ • d‖ * ‖d‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv]

end EnergyDeriv

/-! ### Section 3: Time Regularity of Smooth Heat Solutions in `L²(Ω)` -/

section SmoothTimeLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_space_of_smooth_prod
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ q x τ) :=
  hq_smooth.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun x ↦ ⟨mem_univ x, hτ⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SecondCountableTopology M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma contDiffOn_time_of_smooth_prod
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ))) (x : M) :
    ContDiffOn ℝ ∞ (fun τ ↦ q x τ) (Set.Ioi (0 : ℝ)) := by
  have h := hq_smooth.comp (s := Set.Ioi (0 : ℝ))
    (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun τ (hτ : τ ∈ Set.Ioi (0 : ℝ)) ↦ ⟨mem_univ x, hτ⟩)
  exact contMDiffOn_iff_contDiffOn.mp h

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma continuousOn_deriv_and_deriv2_time
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ))) :
    ContinuousOn (fun p : M × ℝ ↦ deriv (fun τ ↦ q p.1 τ) p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
    ContinuousOn (fun p : M × ℝ ↦ deriv (fun σ ↦ deriv (fun τ ↦ q p.1 τ) σ) p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hU_open : IsOpen (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (M × ℝ)) :=
    isOpen_univ.prod isOpen_Ioi
  suffices hloc : ∀ p₀ : M × ℝ, p₀ ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) →
      ContinuousAt (fun p : M × ℝ ↦ deriv (fun τ ↦ q p.1 τ) p.2) p₀ ∧
      ContinuousAt (fun p : M × ℝ ↦ deriv (fun σ ↦ deriv (fun τ ↦ q p.1 τ) σ) p.2) p₀ by
    exact ⟨fun p hp ↦ (hloc p hp).1.continuousWithinAt,
      fun p hp ↦ (hloc p hp).2.continuousWithinAt⟩
  rintro ⟨x₀, s₀⟩ ⟨_, hs₀⟩
  let e := extChartAt I x₀
  let Q : E × ℝ → ℝ := fun y ↦ q (e.symm y.1) y.2
  have hAt : ContMDiffAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2) (x₀, s₀) :=
    hq_smooth.contMDiffAt (hU_open.mem_nhds ⟨mem_univ x₀, hs₀⟩)
  have hQ_cd : ContDiffAt ℝ ∞ Q (e x₀, s₀) := by
    have h1 : ContDiffAt ℝ ∞
        (writtenInExtChartAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (x₀, s₀) (fun p : M × ℝ ↦ q p.1 p.2))
        (e x₀, s₀) := by
      simpa only [extChartAt_prod, PartialEquiv.prod_coe, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, id_eq, e] using hAt.contDiffAt_writtenInExtChartAt
    have hQ_eq : Q =ᶠ[𝓝 (e x₀, s₀)]
        writtenInExtChartAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (x₀, s₀) (fun p : M × ℝ ↦ q p.1 p.2) :=
      Eventually.of_forall fun y ↦ by
        dsimp only [Q, writtenInExtChartAt, Function.comp_apply]
        rw [extChartAt_prod, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
        rfl
    exact h1.congr_of_eventuallyEq hQ_eq
  let v₀ : E × ℝ := (0, 1)
  let Q₁ : E × ℝ → ℝ := fun y ↦ fderiv ℝ Q y v₀
  let Q₂ : E × ℝ → ℝ := fun y ↦ fderiv ℝ Q₁ y v₀
  have hQ₁_cd : ContDiffAt ℝ ∞ Q₁ (e x₀, s₀) :=
    (hQ_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const
  have hQ₂_cont : ContinuousAt Q₂ (e x₀, s₀) :=
    ((hQ₁_cd.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hQ_diff_nhds : ∀ᶠ y in 𝓝 (e x₀, s₀), DifferentiableAt ℝ Q y :=
    ((hQ_cd.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  have hQ₁_diff_nhds : ∀ᶠ y in 𝓝 (e x₀, s₀), DifferentiableAt ℝ Q₁ y :=
    ((hQ₁_cd.of_le (m := (1 : ℕ∞ω)) (by simp)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  have he_cont : ContinuousAt (fun p : M × ℝ ↦ (e p.1, p.2)) (x₀, s₀) :=
    (continuousAt_extChartAt (I := I) x₀).prodMap continuousAt_id
  have h1_eq : (fun p : M × ℝ ↦ deriv (fun τ ↦ q p.1 τ) p.2) =ᶠ[𝓝 (x₀, s₀)]
      fun p : M × ℝ ↦ Q₁ (e p.1, p.2) := by
    have hsrc : {p : M × ℝ | p.1 ∈ e.source} ∈ 𝓝 (x₀, s₀) :=
      Filter.mem_of_superset
        (prod_mem_nhds
          ((isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
          univ_mem)
        fun _ hp ↦ hp.1
    filter_upwards [hsrc, he_cont.eventually hQ_diff_nhds] with ⟨x, s⟩ hx hQd
    have hfun : (fun τ ↦ q x τ) = fun τ ↦ Q (e x, τ) := funext fun τ ↦ by
      simp [Q, e.left_inv hx]
    rw [hfun]
    have hlin : HasDerivAt (fun τ : ℝ ↦ (e x, τ)) v₀ s :=
      (hasDerivAt_const s (e x)).prodMk (hasDerivAt_id s)
    exact (hQd.hasFDerivAt.comp_hasDerivAt s hlin).deriv
  have h2_eq : (fun p : M × ℝ ↦ deriv (fun σ ↦ deriv (fun τ ↦ q p.1 τ) σ) p.2) =ᶠ[𝓝 (x₀, s₀)]
      fun p : M × ℝ ↦ Q₂ (e p.1, p.2) := by
    have hsrc : {p : M × ℝ | p.1 ∈ e.source} ∈ 𝓝 (x₀, s₀) :=
      Filter.mem_of_superset
        (prod_mem_nhds
          ((isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source (I := I) x₀))
          univ_mem)
        fun _ hp ↦ hp.1
    obtain ⟨U₁, hU₁_sub, hU₁_open, hU₁_mem⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hsrc (he_cont.eventually hQ_diff_nhds))
    filter_upwards [hU₁_open.mem_nhds hU₁_mem, he_cont.eventually hQ₁_diff_nhds] with ⟨x,
      s⟩ hxs hQ₁d
    have hinner_ev : (fun σ ↦ deriv (fun τ ↦ q x τ) σ) =ᶠ[𝓝 s] fun σ ↦ Q₁ (e x, σ) := by
      have hopen_s : IsOpen {σ : ℝ | (x, σ) ∈ U₁} :=
        hU₁_open.preimage (continuous_const.prodMk continuous_id)
      filter_upwards [hopen_s.mem_nhds hxs] with σ hσ
      obtain ⟨hx, hQd⟩ := hU₁_sub hσ
      have hfun : (fun τ ↦ q x τ) = fun τ ↦ Q (e x, τ) := funext fun τ ↦ by
        simp [Q, e.left_inv hx]
      rw [hfun]
      have hlin : HasDerivAt (fun τ : ℝ ↦ (e x, τ)) v₀ σ :=
        (hasDerivAt_const σ (e x)).prodMk (hasDerivAt_id σ)
      exact (hQd.hasFDerivAt.comp_hasDerivAt σ hlin).deriv
    rw [hinner_ev.deriv_eq]
    have hlin : HasDerivAt (fun σ : ℝ ↦ (e x, σ)) v₀ s :=
      (hasDerivAt_const s (e x)).prodMk (hasDerivAt_id s)
    exact (hQ₁d.hasFDerivAt.comp_hasDerivAt s hlin).deriv
  have h1_cont : ContinuousAt (fun p : M × ℝ ↦ Q₁ (e p.1, p.2)) (x₀, s₀) :=
    ContinuousAt.comp (g := Q₁) (f := fun p : M × ℝ ↦ (e p.1, p.2)) hQ₁_cd.continuousAt he_cont
  have h2_cont : ContinuousAt (fun p : M × ℝ ↦ Q₂ (e p.1, p.2)) (x₀, s₀) :=
    ContinuousAt.comp (g := Q₂) (f := fun p : M × ℝ ↦ (e p.1, p.2)) hQ₂_cont he_cont
  exact ⟨h1_cont.congr h1_eq.symm, h2_cont.congr h2_eq.symm⟩

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma memLp_of_continuousOn_closure {Ω : Opens M} (hΩ : IsCompact (closure (Ω : Set M)))
    {g : M → ℝ} (hg : ContinuousOn g (closure (Ω : Set M))) :
    MemLp g 2 ((riemannianVolume I M).restrict (Ω : Set M)) := by
  have _ : IsFiniteMeasure ((riemannianVolume I M).restrict (Ω : Set M)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hΩ.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hg
  refine MemLp.of_bound ((hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet) C ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma hasDerivAt_smooth_time_lp {Ω : Opens M} (hΩ : IsCompact (closure (Ω : Set M)))
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    {qLp : ℝ → Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hqLp : ∀ τ, 0 < τ →
      (qLp τ : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] fun x ↦ q x τ)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    {qtLp : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hqtLp : (qtLp : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun x ↦ deriv (fun σ ↦ q x σ) τ₀) :
    HasDerivAt qLp qtLp τ₀ := by
  let μΩ := (riemannianVolume I M).restrict (Ω : Set M)
  have hμ_fin : μΩ Set.univ < ⊤ := by
    simpa only [μΩ, Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hΩ.measure_lt_top
  obtain ⟨_, hcont2⟩ := continuousOn_deriv_and_deriv2_time I hq_smooth
  let K : Set (M × ℝ) := closure (Ω : Set M) ×ˢ Icc (τ₀ / 2) (2 * τ₀)
  have hK_comp : IsCompact K := hΩ.prod isCompact_Icc
  have hK_sub : K ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) := fun p hp ↦
    ⟨mem_univ p.1, lt_of_lt_of_le (half_pos hτ₀) hp.2.1⟩
  obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn (hcont2.mono hK_sub)
  let C : ℝ := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC_bd : ∀ x ∈ closure (Ω : Set M), ∀ σ ∈ Icc (τ₀ / 2) (2 * τ₀),
      |deriv (fun u ↦ deriv (fun r ↦ q x r) u) σ| ≤ C := fun x hx σ hσ ↦ by
    have := hC₀ (x, σ) ⟨hx, hσ⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hpt_taylor : ∀ x ∈ closure (Ω : Set M), ∀ h : ℝ, |h| ≤ τ₀ / 2 →
      |q x (τ₀ + h) - q x τ₀ - deriv (fun σ ↦ q x σ) τ₀ * h| ≤ C * h ^ 2 := by
    intro x hx h hh
    have hcd : ContDiffOn ℝ ∞ (fun σ ↦ q x σ) (Set.Ioi (0 : ℝ)) :=
      contDiffOn_time_of_smooth_prod I hq_smooth x
    have hdiff1 : ∀ σ ∈ Icc (τ₀ / 2) (2 * τ₀),
        HasDerivAt (fun u ↦ q x u) (deriv (fun u ↦ q x u) σ) σ := fun σ hσ ↦
      ((hcd.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (half_pos hτ₀) hσ.1))).differentiableAt
        (by simp)).hasDerivAt
    have hdiff2 : ∀ σ ∈ Icc (τ₀ / 2) (2 * τ₀),
        HasDerivAt (fun u ↦ deriv (fun r ↦ q x r) u)
          (deriv (fun u ↦ deriv (fun r ↦ q x r) u) σ) σ := fun σ hσ ↦ by
      have hcd1 : ContDiffAt ℝ 1 (fun u ↦ deriv (fun r ↦ q x r) u) σ := by
        have hAt := hcd.contDiffAt (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (half_pos hτ₀) hσ.1))
        exact hAt.derivWithin (m := (1 : ℕ∞ω)) (by simp)
      exact (hcd1.differentiableAt one_ne_zero).hasDerivAt
    have hd_lip : ∀ a ∈ Icc (τ₀ / 2) (2 * τ₀), ∀ b ∈ Icc (τ₀ / 2) (2 * τ₀),
        |deriv (fun u ↦ q x u) b - deriv (fun u ↦ q x u) a| ≤ C * |b - a| := by
      intro a ha b hb
      have hstep : ∀ {u v : ℝ}, u ∈ Icc (τ₀ / 2) (2 * τ₀) → v ∈ Icc (τ₀ / 2) (2 * τ₀) → u < v →
          |deriv (fun r ↦ q x r) v - deriv (fun r ↦ q x r) u| ≤ C * (v - u) := by
        intro u v hu hv huv
        obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (fun r ↦ deriv (fun w ↦ q x w) r)
          (fun r ↦ deriv (fun w ↦ deriv (fun z ↦ q x z) w) r) huv
          (fun r hr ↦ (hdiff2 r ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ hdiff2 r ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩)
        have hsub : deriv (fun r ↦ q x r) v - deriv (fun r ↦ q x r) u =
            deriv (fun w ↦ deriv (fun z ↦ q x z) w) ξ * (v - u) := by
          have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
          field_simp [hne] at hξ; linarith
        rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr huv)]
        exact mul_le_mul_of_nonneg_right
          (hC_bd x hx ξ ⟨hu.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hv.2⟩) (sub_pos.mpr huv).le
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hstep ha hb hlt
      · simp
      · rw [abs_sub_comm (deriv _ b), abs_sub_comm b a, abs_of_pos (sub_pos.mpr hgt)]
        exact hstep hb ha hgt
    have hτ_mem : τ₀ ∈ Icc (τ₀ / 2) (2 * τ₀) := ⟨by linarith, by linarith⟩
    have hτh_mem : τ₀ + h ∈ Icc (τ₀ / 2) (2 * τ₀) := by
      have hab := abs_le.mp hh
      exact ⟨by linarith, by linarith⟩
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (fun u ↦ q x u)
        (fun u ↦ deriv (fun r ↦ q x r) u) (show τ₀ + h < τ₀ by linarith)
        (fun r hr ↦ (hdiff1 r ⟨hτh_mem.1.trans hr.1,
          hr.2.trans hτ_mem.2⟩).continuousAt.continuousWithinAt)
        (fun r hr ↦ hdiff1 r ⟨hτh_mem.1.trans hr.1.le, hr.2.le.trans hτ_mem.2⟩)
      have hsub : q x (τ₀ + h) - q x τ₀ = deriv (fun r ↦ q x r) ξ * h := by
        have hne : τ₀ - (τ₀ + h) ≠ 0 := by linarith
        field_simp [hne] at hξ; linarith
      rw [hsub, ← sub_mul, abs_mul]
      have hξ_Icc : ξ ∈ Icc (τ₀ / 2) (2 * τ₀) :=
        ⟨hτh_mem.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hτ_mem.2⟩
      have h1 := hd_lip τ₀ hτ_mem ξ hξ_Icc
      have h2 : |ξ - τ₀| ≤ |h| := by
        rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg hneg]; linarith [hξ_mem.1]
      calc |deriv (fun r ↦ q x r) ξ - deriv (fun r ↦ q x r) τ₀| * |h|
          ≤ (C * |ξ - τ₀|) * |h| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (C * |h|) * |h| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) (abs_nonneg _)
        _ = C * |h| ^ 2 := by ring
        _ = C * h ^ 2 := by rw [sq_abs]
    · simp
    · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (fun u ↦ q x u)
        (fun u ↦ deriv (fun r ↦ q x r) u) (show τ₀ < τ₀ + h by linarith)
        (fun r hr ↦ (hdiff1 r ⟨hτ_mem.1.trans hr.1,
          hr.2.trans hτh_mem.2⟩).continuousAt.continuousWithinAt)
        (fun r hr ↦ hdiff1 r ⟨hτ_mem.1.trans hr.1.le, hr.2.le.trans hτh_mem.2⟩)
      have hsub : q x (τ₀ + h) - q x τ₀ = deriv (fun r ↦ q x r) ξ * h := by
        have hne : τ₀ + h - τ₀ ≠ 0 := by linarith
        field_simp [hne] at hξ; linarith
      rw [hsub, ← sub_mul, abs_mul, abs_of_pos hpos]
      have hξ_Icc : ξ ∈ Icc (τ₀ / 2) (2 * τ₀) :=
        ⟨hτ_mem.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hτh_mem.2⟩
      have h1 := hd_lip τ₀ hτ_mem ξ hξ_Icc
      have h2 : |ξ - τ₀| ≤ h := by
        rw [abs_of_pos (sub_pos.mpr hξ_mem.1)]; linarith [hξ_mem.2]
      calc |deriv (fun r ↦ q x r) ξ - deriv (fun r ↦ q x r) τ₀| * h
          ≤ (C * |ξ - τ₀|) * h := mul_le_mul_of_nonneg_right h1 hpos.le
        _ ≤ (C * h) * h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC0) hpos.le
        _ = C * h ^ 2 := by ring
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun h : ℝ ↦ C * Real.sqrt (μΩ Set.univ).toReal * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h0.const_mul (C * Real.sqrt (μΩ Set.univ).toReal)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (half_pos hτ₀)),
    self_mem_nhdsWithin] with h hab (hh : h ≠ 0)
  have hle : |h| ≤ τ₀ / 2 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hab; exact hab.le
  have hτh_pos : 0 < τ₀ + h := by linarith [(abs_le.mp hle).1]
  let w : Lp ℝ 2 μΩ := h⁻¹ • (qLp (τ₀ + h) - qLp τ₀) - qtLp
  have hw_ae : ∀ᵐ x ∂μΩ, |w x| ≤ C * |h| := by
    filter_upwards [Lp.coeFn_sub (h⁻¹ • (qLp (τ₀ + h) - qLp τ₀)) qtLp,
      Lp.coeFn_smul h⁻¹ (qLp (τ₀ + h) - qLp τ₀), Lp.coeFn_sub (qLp (τ₀ + h)) (qLp τ₀),
      hqLp (τ₀ + h) hτh_pos, hqLp τ₀ hτ₀, hqtLp, ae_restrict_mem Ω.isOpen.measurableSet] with
      x h1 h2 h3 h4 h5 h6 hxΩ
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6]
    have hpt := hpt_taylor x (subset_closure hxΩ) h hle
    have hmul : h⁻¹ * (q x (τ₀ + h) - q x τ₀) - deriv (fun σ ↦ q x σ) τ₀ =
        h⁻¹ * (q x (τ₀ + h) - q x τ₀ - deriv (fun σ ↦ q x σ) τ₀ * h) := by
      field_simp [hh]
    rw [hmul, abs_mul, abs_inv]
    calc |h|⁻¹ * |q x (τ₀ + h) - q x τ₀ - deriv (fun σ ↦ q x σ) τ₀ * h|
        ≤ |h|⁻¹ * (C * h ^ 2) := mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr (abs_nonneg _))
      _ = |h|⁻¹ * (C * |h| ^ 2) := by rw [sq_abs]
      _ = C * |h| := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
          field_simp [habs]
  have hsq_le : ‖w‖ ^ 2 ≤ (C * Real.sqrt (μΩ Set.univ).toReal * |h|) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hle_int : ∫ x, inner ℝ (w x) (w x) ∂μΩ ≤ ∫ _x, (C * |h|) ^ 2 ∂μΩ := by
      have hint_l : Integrable (fun x ↦ inner ℝ (w x) (w x)) μΩ := by
        simpa only [RCLike.inner_apply, conj_trivial, ← sq] using (Lp.memLp w).integrable_sq
      have _ : IsFiniteMeasure μΩ := ⟨hμ_fin⟩
      refine integral_mono_ae hint_l (integrable_const _) ?_
      filter_upwards [hw_ae] with x hx
      rw [RCLike.inner_apply, conj_trivial, ← sq, ← sq_abs (w x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    refine hle_int.trans ?_
    rw [integral_const, smul_eq_mul]
    simp only [Measure.real, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    exact le_of_eq (by ring)
  exact le_of_sq_le_sq hsq_le (by positivity)

end SmoothTimeLp

/-! ### Section 4: Dissipation Sign and Dodziuk Parabolic Comparison -/

section DomainMinimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma dissipation_nonpos (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hq_pos : ∀ z s, 0 < s → 0 < q z s)
    (hq_super : ∀ z s, 0 < s →
      laplaceBeltrami I (fun w ↦ q w s) z ≤ deriv (fun τ ↦ q z τ) s)
    {ε δ s : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hs : 0 < s)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))
    (qLp_s qtLp_s : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))
    (hqLp_s : (qLp_s : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun z ↦ q z (s + ε))
    (hqtLp_s : (qtLp_s : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun z ↦ deriv (fun τ ↦ q z τ) (s + ε)) :
    ⟪(memLp_quadRampDeriv hδ
        (dirichletHeatSemigroup I hdim Ω hne hΩ s f - qLp_s)).toLp
        (fun x ↦ quadRampDeriv δ ((dirichletHeatSemigroup I hdim Ω hne hΩ s f - qLp_s) x)),
      deriv (fun τ ↦ dirichletHeatSemigroup I hdim Ω hne hΩ τ f) s - qtLp_s⟫_ℝ ≤ 0 := by
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  have hsε : 0 < s + ε := by linarith
  let qs : M → ℝ := fun x ↦ q x (s + ε)
  have hqs_cd : ContMDiff I 𝓘(ℝ) ∞ qs := contMDiff_space_of_smooth_prod I hq_smooth hsε
  let uH : DomainH10 I Ω := dirichletHeatSemigroupH10 I hdim Ω hne hΩ s hs f
  let u : Lp ℝ 2 μΩ := dirichletHeatSemigroup I hdim Ω hne hΩ s f
  let u' : Lp ℝ 2 μΩ := deriv (fun τ ↦ dirichletHeatSemigroup I hdim Ω hne hΩ τ f) s
  let φ : Lp ℝ 2 μΩ := (memLp_quadRampDeriv hδ (u - qLp_s)).toLp
    (fun x ↦ quadRampDeriv δ ((u - qLp_s) x))
  have hφ_ae : (φ : M → ℝ) =ᵐ[μΩ] fun x ↦ quadRampDeriv δ (u x - qs x) := by
    filter_upwards [(memLp_quadRampDeriv hδ (u - qLp_s)).coeFn_toLp,
      Lp.coeFn_sub u qLp_s, hqLp_s] with x h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]
  obtain ⟨L, hL1, hL⟩ := exists_quadRampDeriv2_le
  have hL0 : 0 ≤ L := by linarith
  have hseq : ∀ k : ℕ, ∃ w : DomainSmoothCompact I Ω,
      dist (DomainH10.ofSmoothCompact w) uH < 1 / ((k : ℝ) + 1) := fun k ↦ by
    simpa only [dist_comm] using
      Metric.denseRange_iff.mp DomainH10.denseRange_ofSmoothCompact uH (1 / ((k : ℝ) + 1))
        (by positivity)
  choose w hw_dist using hseq
  have hw_tend : Tendsto (fun k ↦ DomainH10.ofSmoothCompact (w k)) atTop (𝓝 uH) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hw_dist k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hwk_norm_bdd : ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ k, ‖DomainH10.ofSmoothCompact (w k)‖ ≤ Cw := by
    obtain ⟨C0, hC0⟩ := (isBounded_range_of_tendsto _ hw_tend).subset_closedBall 0
    refine ⟨max C0 0, le_max_right _ _, fun k ↦ ?_⟩
    exact (show ‖DomainH10.ofSmoothCompact (w k)‖ ≤ C0 by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC0 (mem_range_self k)).trans
      (le_max_left _ _)
  obtain ⟨Cw, hCw0, hCw⟩ := hwk_norm_bdd
  obtain ⟨Cq0, hCq0⟩ := hΩ.exists_bound_of_continuousOn hqs_cd.continuous.continuousOn
  obtain ⟨Cg0, hCg0⟩ := hΩ.exists_bound_of_continuousOn
    (continuous_norm_mgradient (hqs_cd.of_le (by norm_num))).continuousOn
  let Mq : ℝ := max Cq0 0
  let Mg : ℝ := max Cg0 0
  have hMq : ∀ x ∈ closure (Ω : Set M), |qs x| ≤ Mq := fun x hx ↦
    (show |qs x| ≤ Cq0 by simpa [Real.norm_eq_abs] using hCq0 x hx).trans (le_max_left _ _)
  have hMg : ∀ x ∈ closure (Ω : Set M), ‖mgradient I qs x‖ ≤ Mg := fun x hx ↦
    (show ‖mgradient I qs x‖ ≤ Cg0 by
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hCg0 x hx).trans
      (le_max_left _ _)
  let g : ℕ → M → ℝ := fun k x ↦ w k x - qs x
  have hg_cd : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (g k) := fun k ↦ (w k).contMDiff.sub hqs_cd
  have hz_cd : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ quadRampDeriv δ (g k x)) := fun k ↦
    ((contDiff_quadRampDeriv δ).contMDiff).comp (hg_cd k)
  have hz_tsupp : ∀ k, tsupport (fun x ↦ quadRampDeriv δ (g k x)) ⊆
      tsupport (w k : M → ℝ) := fun k ↦
    closure_minimal (fun x hx ↦ by
      by_contra hnot
      have hw0 : w k x = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hg_neg : g k x ≤ 0 := by
        dsimp only [g, qs]; rw [hw0]; linarith [hq_pos x (s + ε) hsε]
      exact hx (quadRampDeriv_eq_zero_of_nonpos hδ hg_neg)) (isClosed_tsupport _)
  let z : ℕ → DomainSmoothCompact I Ω := fun k ↦
    DomainSmoothCompact.mk ⟨fun x ↦ quadRampDeriv δ (g k x), hz_cd k⟩
      ((w k).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hz_tsupp k))
      ((hz_tsupp k).trans (w k).tsupport_subset)
  have hz_apply : ∀ k x, z k x = quadRampDeriv δ (g k x) := fun k x ↦
    congrFun (DomainSmoothCompact.coe_mk _ _ _) x
  have hgrad_g : ∀ k x,
      mgradient I (g k) x = mgradient I (w k : M → ℝ) x - mgradient I qs x := fun k x ↦ by
    have hfun : g k = (w k : M → ℝ) + (-1 : ℝ) • qs := by ext y; simp [g]; ring
    have hw1 := ((w k).contMDiff.of_le (by simp)).mdifferentiable one_ne_zero
    have hq1 := (hqs_cd.of_le (by simp)).mdifferentiable one_ne_zero
    rw [hfun, mgradient_add hw1 (hq1.const_smul (-1 : ℝ)), Pi.add_apply, mgradient_smul,
      Pi.smul_apply, neg_one_smul, sub_eq_add_neg]
  have hgrad_z : ∀ k x,
      mgradient I (z k : M → ℝ) x = quadRampDeriv2 δ (g k x) • mgradient I (g k) x := fun k x ↦ by
    have hfun : (z k : M → ℝ) = quadRampDeriv δ ∘ g k := funext (hz_apply k)
    rw [hfun]
    exact mgradient_comp_hasDerivAt (hasDerivAt_quadRampDeriv δ (g k x))
      (((hg_cd k).of_le (by simp)).mdifferentiable one_ne_zero x)
  have hμcl : μ (closure (Ω : Set M)) < ⊤ := hΩ.measure_lt_top
  let B : ℝ := Real.sqrt (2 * L ^ 2 * Cw ^ 2 +
    2 * (Mq ^ 2 + L ^ 2 * Mg ^ 2) * (μ (closure (Ω : Set M))).toReal)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hz_norm_le : ∀ k, ‖DomainH10.ofSmoothCompact (z k)‖ ≤ B := fun k ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [DomainH10.norm_ofSmoothCompact_sq]
    have hI_w : Integrable (fun x ↦ w k x * w k x) μ :=
      ((w k).continuous.mul (w k).continuous).integrable_of_hasCompactSupport
        (w k).hasCompactSupport.mul_right
    have hI_gw : Integrable
        (fun x ↦ ⟪mgradient I (w k : M → ℝ) x, mgradient I (w k : M → ℝ) x⟫_ℝ) μ :=
      (continuous_inner_mgradient ((w k).contMDiff.of_le (by simp))
        ((w k).contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        ((w k).hasCompactSupport.inner_mgradient (I := I) _)
    have hI_z : Integrable (fun x ↦ z k x * z k x) μ :=
      ((z k).continuous.mul (z k).continuous).integrable_of_hasCompactSupport
        (z k).hasCompactSupport.mul_right
    have hI_gz : Integrable
        (fun x ↦ ⟪mgradient I (z k : M → ℝ) x, mgradient I (z k : M → ℝ) x⟫_ℝ) μ :=
      (continuous_inner_mgradient ((z k).contMDiff.of_le (by simp))
        ((z k).contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        ((z k).hasCompactSupport.inner_mgradient (I := I) _)
    have hsq_add : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    have hz_int1 : ∫ x, z k x * z k x ∂μ ≤
        2 * (∫ x, w k x * w k x ∂μ) + 2 * Mq ^ 2 * (μ (closure (Ω : Set M))).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure (Ω : Set M)) fun x hx ↦ by
        have h0 : z k x = 0 := (z k).eq_zero_of_notMem fun h ↦ hx (subset_closure h)
        simp [h0]]
      have hR : IntegrableOn (fun x ↦ 2 * (w k x * w k x) + 2 * Mq ^ 2) (closure (Ω : Set M)) μ :=
        (hI_w.const_mul 2).integrableOn.add (integrableOn_const hμcl.ne)
      refine (setIntegral_mono_on hI_z.integrableOn hR isClosed_closure.measurableSet fun x hx ↦ ?_
        ).trans ?_
      · have h1 : |z k x| ≤ |w k x| + Mq := by
          rw [hz_apply k x]
          exact (abs_quadRampDeriv_le hδ (g k x)).trans
            ((abs_sub (w k x) (qs x)).trans (add_le_add le_rfl (hMq x hx)))
        have h2 : z k x * z k x ≤ (|w k x| + Mq) ^ 2 := by
          rw [← sq, ← sq_abs (z k x)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 := hsq_add |w k x| Mq
        rw [sq_abs, sq] at h3
        linarith
      · rw [integral_add (hI_w.const_mul 2).integrableOn (integrableOn_const hμcl.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        have hsub : ∫ x in closure (Ω : Set M), w k x * w k x ∂μ = ∫ x, w k x * w k x ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            simp [(w k).eq_zero_of_notMem fun h ↦ hx (subset_closure h)]
        rw [hsub]; simp only [Measure.real]; ring_nf; exact le_rfl
    have hz_int2 : ∫ x, ⟪mgradient I (z k : M → ℝ) x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ ≤
        2 * L ^ 2 * (∫ x, ⟪mgradient I (w k : M → ℝ) x, mgradient I (w k : M → ℝ) x⟫_ℝ ∂μ) +
          2 * L ^ 2 * Mg ^ 2 * (μ (closure (Ω : Set M))).toReal := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure (Ω : Set M)) fun x hx ↦ by
        have hev : (z k : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦
            (z k).eq_zero_of_notMem fun h ↦ hy (subset_closure h)
        have h0 : mgradient I (z k : M → ℝ) x = 0 :=
          mgradient_eq_zero_iff.mpr (hev.mvfderiv_eq.trans (mvfderiv_const (I := I) (0 : ℝ)))
        simp [h0]]
      have hR : IntegrableOn
          (fun x ↦ 2 * L ^ 2 * ⟪mgradient I (w k : M → ℝ) x, mgradient I (w k : M → ℝ) x⟫_ℝ +
            2 * L ^ 2 * Mg ^ 2) (closure (Ω : Set M)) μ :=
        (hI_gw.const_mul (2 * L ^ 2)).integrableOn.add (integrableOn_const hμcl.ne)
      refine (setIntegral_mono_on hI_gz.integrableOn hR isClosed_closure.measurableSet fun x hx ↦ ?_
        ).trans ?_
      · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hgrad_z k x, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (quadRampDeriv2_nonneg hδ (g k x)), mul_pow]
        have hq2 : quadRampDeriv2 δ (g k x) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (quadRampDeriv2_nonneg hδ (g k x)) (hL hδ (g k x)) 2
        have hng : ‖mgradient I (g k) x‖ ≤ ‖mgradient I (w k : M → ℝ) x‖ + Mg := by
          rw [hgrad_g k x]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (hMg x hx))
        have hng2 : ‖mgradient I (g k) x‖ ^ 2 ≤ 2 * ‖mgradient I (w k : M →
          ℝ) x‖ ^ 2 + 2 * Mg ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hng 2).trans (hsq_add _ _)
        calc quadRampDeriv2 δ (g k x) ^ 2 * ‖mgradient I (g k) x‖ ^ 2
            ≤ L ^ 2 * (2 * ‖mgradient I (w k : M → ℝ) x‖ ^ 2 + 2 * Mg ^ 2) :=
              mul_le_mul hq2 hng2 (sq_nonneg _) (sq_nonneg _)
          _ = 2 * L ^ 2 * ‖mgradient I (w k : M → ℝ) x‖ ^ 2 + 2 * L ^ 2 * Mg ^ 2 := by ring
      · rw [integral_add (hI_gw.const_mul (2 * L ^ 2)).integrableOn (integrableOn_const hμcl.ne),
          integral_const_mul, setIntegral_const, smul_eq_mul]
        have hsub : ∫ x in closure (Ω : Set M),
              ⟪mgradient I (w k : M → ℝ) x, mgradient I (w k : M → ℝ) x⟫_ℝ ∂μ =
            ∫ x, ⟪mgradient I (w k : M → ℝ) x, mgradient I (w k : M → ℝ) x⟫_ℝ ∂μ :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            have hev : (w k : M → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦
                (w k).eq_zero_of_notMem fun h ↦ hy (subset_closure h)
            have h0 : mgradient I (w k : M → ℝ) x = 0 :=
              mgradient_eq_zero_iff.mpr (hev.mvfderiv_eq.trans (mvfderiv_const (I := I) (0 : ℝ)))
            simp [h0]
        rw [hsub]; simp only [Measure.real]; ring_nf; exact le_rfl
    have hwn : ‖DomainH10.ofSmoothCompact (w k)‖ ^ 2 ≤ Cw ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCw k) 2
    rw [DomainH10.norm_ofSmoothCompact_sq] at hwn
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have h1_nn : 0 ≤ ∫ x, w k x * w k x ∂μ := integral_nonneg fun _ ↦ mul_self_nonneg _
    nlinarith
  have hz_lp_tend : Tendsto (fun k ↦ DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)))
      atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hwk_lp : Tendsto (fun k ↦
        ‖DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (w k)) - u‖) atTop (𝓝 0) := by
      have h1 := ((DomainH10.toLpRestrict I Ω).continuous.continuousAt.tendsto.comp hw_tend)
      rw [toLpRestrict_dirichletHeatSemigroupH10] at h1
      exact tendsto_iff_norm_sub_tendsto_zero.mp h1
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [mul_zero] using hwk_lp.const_mul L)
    let a : Lp ℝ 2 μΩ := DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)) - φ
    let b : Lp ℝ 2 μΩ := DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (w k)) - u
    have ha_le : ∀ᵐ x ∂μΩ, |a x| ≤ L * |b x| := by
      filter_upwards [Lp.coeFn_sub (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k))) φ,
        DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (z k), hφ_ae,
        Lp.coeFn_sub (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (w k))) u,
        DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (w k)] with x h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, h3, hz_apply k x, h4, Pi.sub_apply, h5]
      have hlip := abs_quadRampDeriv_sub_le hδ (hL hδ) (u x - qs x) (w k x - qs x)
      simpa only [g, sub_sub_sub_cancel_right] using hlip
    have hsq : ‖a‖ ^ 2 ≤ (L * ‖b‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
        L2.inner_def, ← integral_const_mul]
      have hint_a : Integrable (fun x ↦ inner ℝ (a x) (a x)) μΩ := by
        simpa only [RCLike.inner_apply, conj_trivial, ← sq] using (Lp.memLp a).integrable_sq
      have hint_b : Integrable (fun x ↦ L ^ 2 * inner ℝ (b x) (b x)) μΩ := by
        simpa only [RCLike.inner_apply, conj_trivial, ← sq] using
          ((Lp.memLp b).integrable_sq).const_mul (L ^ 2)
      refine integral_mono_ae hint_a hint_b ?_
      filter_upwards [ha_le] with x hx
      rw [RCLike.inner_apply, conj_trivial, RCLike.inner_apply, conj_trivial, ← sq, ← sq,
        ← sq_abs (a x), ← sq_abs (b x), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact le_of_sq_le_sq hsq (mul_nonneg hL0 (norm_nonneg _))
  have htoLp_le : ∀ x : DomainH10 I Ω, ‖DomainH10.toLp x‖ ≤ ‖x‖ := fun x ↦ by
    have hnn := DomainH10.dirichletForm_self_nonneg x
    rw [DomainH10.dirichletForm_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hnn
    exact le_of_sq_le_sq (by linarith) (norm_nonneg x)
  have hdir_le : ∀ x y : DomainH10 I Ω, |DomainH10.dirichletForm x y| ≤ 2 * ‖x‖ * ‖y‖ :=
    fun x y ↦ by
      rw [DomainH10.dirichletForm_apply]
      calc |⟪x, y⟫_ℝ - ⟪DomainH10.toLp x, DomainH10.toLp y⟫_ℝ|
          ≤ |⟪x, y⟫_ℝ| + |⟪DomainH10.toLp x, DomainH10.toLp y⟫_ℝ| := abs_sub _ _
        _ ≤ ‖x‖ * ‖y‖ + ‖DomainH10.toLp x‖ * ‖DomainH10.toLp y‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ ‖x‖ * ‖y‖ + ‖x‖ * ‖y‖ :=
            add_le_add le_rfl (mul_le_mul (htoLp_le x) (htoLp_le y) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖x‖ * ‖y‖ := by ring
  have hstep_le : ∀ k,
      ⟪DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)), u' - qtLp_s⟫_ℝ ≤
        2 * ‖uH - DomainH10.ofSmoothCompact (w k)‖ * B := fun k ↦ by
    rw [inner_sub_right]
    have h1 : ⟪DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)), u'⟫_ℝ =
        -DomainH10.dirichletForm uH (DomainH10.ofSmoothCompact (z k)) := by
      rw [real_inner_comm]
      exact inner_deriv_dirichletHeatSemigroup_eq_neg_dirichletForm I hdim Ω hne hΩ hs f
        (DomainH10.ofSmoothCompact (z k))
    have hI_zlap : Integrable (fun x ↦ z k x * laplaceBeltrami I qs x) μ :=
      ((z k).continuous.mul (continuous_laplaceBeltrami (hqs_cd.of_le (by norm_num)))
        ).integrable_of_hasCompactSupport (z k).hasCompactSupport.mul_right
    have hI_zqt : Integrable (fun x ↦ z k x * deriv (fun τ ↦ q x τ) (s + ε)) μ := by
      obtain ⟨hcont1, _⟩ := continuousOn_deriv_and_deriv2_time I hq_smooth
      have hqt_cont : Continuous (fun x ↦ deriv (fun τ ↦ q x τ) (s + ε)) := by
        have h := hcont1.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ x, hsε⟩)
        exact h
      exact ((z k).continuous.mul hqt_cont).integrable_of_hasCompactSupport
        (z k).hasCompactSupport.mul_right
    have h2 : ∫ x, z k x * laplaceBeltrami I qs x ∂μ ≤
        ⟪DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)), qtLp_s⟫_ℝ := by
      rw [L2.inner_def]
      have heq : ∫ x in (Ω : Set M),
            inner ℝ (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)) x) (qtLp_s x) ∂μ =
          ∫ x, z k x * deriv (fun τ ↦ q x τ) (s + ε) ∂μ := by
        have hcongr : ∫ x in (Ω : Set M),
              inner ℝ (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)) x) (qtLp_s x)
                ∂μ =
            ∫ x in (Ω : Set M), z k x * deriv (fun τ ↦ q x τ) (s + ε) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (z k), hqtLp_s] with
            x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hcongr]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [(z k).eq_zero_of_notMem hx]
      rw [heq]
      refine integral_mono hI_zlap hI_zqt fun x ↦ ?_
      rw [hz_apply k x]
      exact mul_le_mul_of_nonneg_left (hq_super x (s + ε) hsε)
        (quadRampDeriv_nonneg hδ (g k x))
    have hgreen : ∫ x, z k x * laplaceBeltrami I qs x ∂μ =
        -∫ x, ⟪mgradient I (z k : M → ℝ) x, mgradient I qs x⟫_ℝ ∂μ :=
      integral_mul_laplaceBeltrami ((z k).contMDiff.of_le (by simp)) (z k).hasCompactSupport
        (hqs_cd.of_le (by norm_num))
    have hI_gwz : Integrable
        (fun x ↦ ⟪mgradient I (w k : M → ℝ) x, mgradient I (z k : M → ℝ) x⟫_ℝ) μ :=
      (continuous_inner_mgradient ((w k).contMDiff.of_le (by simp))
        ((z k).contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
        ((w k).hasCompactSupport.inner_mgradient (I := I) _)
    have hI_gqz : Integrable (fun x ↦ ⟪mgradient I qs x, mgradient I (z k : M → ℝ) x⟫_ℝ) μ := by
      have hcs : HasCompactSupport (fun x ↦ ⟪mgradient I qs x, mgradient I (z k : M → ℝ) x⟫_ℝ) := by
        have hcomm : (fun x ↦ ⟪mgradient I qs x, mgradient I (z k : M → ℝ) x⟫_ℝ) =
            fun x ↦ ⟪mgradient I (z k : M → ℝ) x, mgradient I qs x⟫_ℝ :=
          funext fun x ↦ real_inner_comm _ _
        rw [hcomm]
        exact (z k).hasCompactSupport.inner_mgradient (I := I) _
      exact (continuous_inner_mgradient (hqs_cd.of_le (by simp))
        ((z k).contMDiff.of_le (by simp))).integrable_of_hasCompactSupport hcs
    have hdir_split : -DomainH10.dirichletForm uH (DomainH10.ofSmoothCompact (z k)) =
        -DomainH10.dirichletForm (uH - DomainH10.ofSmoothCompact (w k))
          (DomainH10.ofSmoothCompact (z k)) -
          ∫ x, ⟪mgradient I (w k : M → ℝ) x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ := by
      have hsub := congrArg (fun T : DomainH10 I Ω →L[ℝ] ℝ ↦ T (DomainH10.ofSmoothCompact (z k)))
        (map_sub (DomainH10.dirichletForm (I := I) (Ω := Ω)) uH (DomainH10.ofSmoothCompact (w k)))
      simp only [sub_apply, DomainH10.dirichletForm_ofSmoothCompact] at hsub
      linarith
    have hcomm_q : ∫ x, ⟪mgradient I (z k : M → ℝ) x, mgradient I qs x⟫_ℝ ∂μ =
        ∫ x, ⟪mgradient I qs x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_comm _ _)
    have hgrad_nn : 0 ≤ ∫ x, ⟪mgradient I (g k) x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ :=
      integral_nonneg fun x ↦ by
        rw [hgrad_z k x, inner_smul_right]
        exact mul_nonneg (quadRampDeriv2_nonneg hδ (g k x)) real_inner_self_nonneg
    have hgrad_diff : (∫ x, ⟪mgradient I (w k : M → ℝ) x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ) -
        (∫ x, ⟪mgradient I qs x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ) =
        ∫ x, ⟪mgradient I (g k) x, mgradient I (z k : M → ℝ) x⟫_ℝ ∂μ := by
      rw [← integral_sub hI_gwz hI_gqz]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hgrad_g k x, inner_sub_left]
    have hbd : -DomainH10.dirichletForm (uH - DomainH10.ofSmoothCompact (w k))
          (DomainH10.ofSmoothCompact (z k)) ≤
        2 * ‖uH - DomainH10.ofSmoothCompact (w k)‖ * B := by
      calc -DomainH10.dirichletForm (uH - DomainH10.ofSmoothCompact (w k))
              (DomainH10.ofSmoothCompact (z k))
          ≤ |DomainH10.dirichletForm (uH - DomainH10.ofSmoothCompact (w k))
              (DomainH10.ofSmoothCompact (z k))| := neg_le_abs _
        _ ≤ 2 * ‖uH - DomainH10.ofSmoothCompact (w k)‖ *
              ‖DomainH10.ofSmoothCompact (z k)‖ :=
            hdir_le _ _
        _ ≤ 2 * ‖uH - DomainH10.ofSmoothCompact (w k)‖ * B :=
            mul_le_mul_of_nonneg_left (hz_norm_le k) (by positivity)
    linarith only [h1, h2, hgreen, hdir_split, hcomm_q, hgrad_nn, hgrad_diff, hbd]
  have hlhs_tend : Tendsto (fun k ↦
      ⟪DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact (z k)), u' - qtLp_s⟫_ℝ)
      atTop (𝓝 ⟪φ, u' - qtLp_s⟫_ℝ) :=
    hz_lp_tend.inner tendsto_const_nhds
  have hrhs_tend : Tendsto (fun k ↦
      2 * ‖uH - DomainH10.ofSmoothCompact (w k)‖ * B) atTop (𝓝 0) := by
    have hdiff_tend : Tendsto (fun k ↦ ‖uH - DomainH10.ofSmoothCompact (w k)‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := uH)).sub hw_tend).norm
    simpa only [mul_zero, zero_mul] using (hdiff_tend.const_mul 2).mul_const B
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep_le)

/-- **Parabolic comparison principle for the Dirichlet heat semigroup** against smooth strictly
positive supersolutions of the heat equation: if `q : M × (0, ∞) → ℝ` is smooth, strictly positive,
and satisfies `Δ q ≤ ∂_t q`, and `f ∈ DomainSmoothCompact I Ω` satisfies `f ≤ q(·, ε)` for some
`ε > 0`, then `P_t^Ω f ≤ q(·, t + ε)` almost everywhere on `Ω` for every `t > 0`. -/
theorem dirichletHeatSemigroup_le_of_heat_supersolution
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : IsCompact (closure (Ω : Set M)))
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hq_pos : ∀ z s, 0 < s → 0 < q z s)
    (hq_super : ∀ z s, 0 < s →
      laplaceBeltrami I (fun w ↦ q w s) z ≤ deriv (fun τ ↦ q z τ) s)
    {ε : ℝ} (hε : 0 < ε)
    (f : DomainSmoothCompact I Ω) (hf_le : ∀ z, f z ≤ q z ε)
    {t : ℝ} (ht : 0 < t) :
    (dirichletHeatSemigroup I hdim Ω hne hΩ t
        (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact f)) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] fun z ↦ q z (t + ε) := by
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  let fLp : Lp ℝ 2 μΩ := DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact f)
  let u : ℝ → Lp ℝ 2 μΩ := fun s ↦ dirichletHeatSemigroup I hdim Ω hne hΩ s fLp
  let qLp : ℝ → Lp ℝ 2 μΩ := fun τ ↦
    if hτ : 0 < τ then
      (memLp_of_continuousOn_closure I hΩ
        (contMDiff_space_of_smooth_prod I hq_smooth hτ).continuous.continuousOn).toLp
        (fun z ↦ q z τ)
    else 0
  have hqLp_ae : ∀ τ, 0 < τ → (qLp τ : M → ℝ) =ᵐ[μΩ] fun z ↦ q z τ := fun τ hτ ↦ by
    dsimp only [qLp]; split_ifs
    exact (memLp_of_continuousOn_closure I hΩ
      (contMDiff_space_of_smooth_prod I hq_smooth hτ).continuous.continuousOn).coeFn_toLp
  obtain ⟨hcont1, _⟩ := continuousOn_deriv_and_deriv2_time I hq_smooth
  let qtLp : ℝ → Lp ℝ 2 μΩ := fun τ ↦
    if hτ : 0 < τ then
      (memLp_of_continuousOn_closure I hΩ
        (hcont1.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ x, hτ⟩)).continuousOn).toLp (fun z ↦ deriv (fun σ ↦ q z σ) τ)
    else 0
  have hqtLp_ae : ∀ τ, 0 < τ → (qtLp τ : M → ℝ) =ᵐ[μΩ] fun z ↦ deriv (fun σ ↦ q z σ) τ :=
    fun τ hτ ↦ by
      dsimp only [qtLp]; split_ifs
      exact (memLp_of_continuousOn_closure I hΩ
        (hcont1.comp_continuous (continuous_id.prodMk continuous_const)
          (fun x ↦ ⟨mem_univ x, hτ⟩)).continuousOn).coeFn_toLp
  have hqLp_deriv : ∀ τ, 0 < τ → HasDerivAt qLp (qtLp τ) τ := fun τ hτ ↦
    hasDerivAt_smooth_time_lp I hΩ hq_smooth hqLp_ae hτ (hqtLp_ae τ hτ)
  let v : ℝ → Lp ℝ 2 μΩ := fun s ↦ u s - qLp (s + ε)
  have hv_zero : Tendsto v (𝓝[>] 0) (𝓝 (fLp - qLp ε)) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 fLp) :=
      (tendsto_dirichletHeatSemigroup_zero I hdim Ω hne hΩ fLp).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hq0 : Tendsto (fun s ↦ qLp (s + ε)) (𝓝[>] 0) (𝓝 (qLp ε)) := by
      have hadd : Tendsto (fun s : ℝ ↦ s + ε) (𝓝 0) (𝓝 ε) := by
        simpa only [zero_add] using (continuous_add_const ε).continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ((hqLp_deriv ε hε).continuousAt.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
    exact hu0.sub hq0
  have hδ_bound : ∀ {δ : ℝ}, 0 < δ →
      ∀ᵐ z ∂μΩ, u t z - q z (t + ε) ≤ δ := by
    intro δ hδ
    let E : ℝ → ℝ := fun s ↦ ∫ z, quadRamp δ (v s z) ∂μΩ
    have hE_deriv : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt E
          ⟪(memLp_quadRampDeriv hδ (v s)).toLp (fun x ↦ quadRampDeriv δ (v s x)),
            deriv u s - qtLp (s + ε)⟫_ℝ s := fun s (hs : 0 < s) ↦ by
      have hu_d : HasDerivAt u (deriv u s) s :=
        hasDerivAt_dirichletHeatSemigroup I hdim Ω hne hΩ hs fLp
      have hq_d : HasDerivAt (fun τ ↦ qLp (τ + ε)) (qtLp (s + ε)) s :=
        (hqLp_deriv (s + ε) (by linarith)).comp_add_const s ε
      exact hasDerivAt_integral_quadRamp hδ (hu_d.sub hq_d)
    have hE_anti : AntitoneOn E (Ioi (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hE_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hs' : 0 < s := interior_subset hs
      rw [(hE_deriv s hs').deriv]
      exact dissipation_nonpos I hdim Ω hne hΩ hq_smooth hq_pos hq_super hε hδ hs' fLp
        (qLp (s + ε)) (qtLp (s + ε)) (hqLp_ae (s + ε) (by linarith))
        (hqtLp_ae (s + ε) (by linarith))
    have hE_zero : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      have hv_norm : Tendsto (fun s ↦ (1 / 2 : ℝ) * ‖v s - (fLp - qLp ε)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s ↦ ‖v s - (fLp - qLp ε)‖) (𝓝[>] 0) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hv_zero
        simpa only [zero_pow two_ne_zero, mul_zero] using (h1.pow 2).const_mul (1 / 2 : ℝ)
      refine squeeze_zero (fun s ↦ integral_nonneg fun _ ↦ quadRamp_nonneg δ _) (fun s ↦ ?_) hv_norm
      let d : Lp ℝ 2 μΩ := v s - (fLp - qLp ε)
      have hnorm_sq : (1 / 2 : ℝ) * ‖d‖ ^ 2 = ∫ z, (1 / 2 : ℝ) * d z ^ 2 ∂μΩ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq]
      rw [hnorm_sq]
      refine integral_mono_ae (integrable_quadRamp hδ (v s))
        (((Lp.memLp d).integrable_sq).const_mul (1 / 2 : ℝ)) ?_
      filter_upwards [Lp.coeFn_sub (v s) (fLp - qLp ε), Lp.coeFn_sub fLp (qLp ε),
        DomainH10.toLpRestrict_ofSmoothCompact_ae_eq f, hqLp_ae ε hε] with z h1 h2 h3 h4
      have ha : (fLp - qLp ε) z ≤ 0 := by
        rw [h2, Pi.sub_apply, h3, h4]; linarith [hf_le z]
      dsimp only [d]
      simpa only [h1, Pi.sub_apply] using quadRamp_le_half_sub_sq_of_nonpos hδ ha
    have hEt_le : E t ≤ 0 := by
      refine ge_of_tendsto hE_zero ?_
      have hIoo : Ioo (0 : ℝ) t ∈ 𝓝[>] (0 : ℝ) :=
        inter_mem_nhdsWithin (Ioi 0) (isOpen_Iio.mem_nhds ht)
      filter_upwards [hIoo] with s hs
      exact hE_anti hs.1 ht hs.2.le
    have hEt_eq : E t = 0 := le_antisymm hEt_le (integral_nonneg fun _ ↦ quadRamp_nonneg δ _)
    have hae_zero : ∀ᵐ z ∂μΩ, quadRamp δ (v t z) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ quadRamp_nonneg δ _)
        (integrable_quadRamp hδ (v t))).mp hEt_eq
    filter_upwards [hae_zero, Lp.coeFn_sub (u t) (qLp (t + ε)),
      hqLp_ae (t + ε) (by linarith)] with z hz hsub hqt
    have hsr0 : smoothRamp δ (v t z) = 0 := by
      unfold quadRamp at hz
      have hsq : smoothRamp δ (v t z) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    have h1 := max_sub_le_smoothRamp hδ (v t z)
    have h2 := le_max_left (v t z) 0
    dsimp only [v] at hsr0 h1 h2
    rw [hsub, Pi.sub_apply, hqt] at hsr0 h1 h2
    linarith
  have hall : ∀ᵐ z ∂μΩ, ∀ m : ℕ, u t z - q z (t + ε) ≤ 1 / ((m : ℝ) + 1) :=
    ae_all_iff.mpr fun m ↦ hδ_bound (by positivity)
  filter_upwards [hall] with z hz
  have hle0 := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hz
  linarith

/-- **Dodziuk parabolic minimality for the Dirichlet heat semigroup**: for any smooth strictly
positive solution `q : M × (0, ∞) → ℝ` of the heat equation `∂_t q = Δ q` and any compactly
supported smooth initial datum `f ∈ DomainSmoothCompact I Ω` with `f ≤ q(·, ε)` (`ε > 0`), one has
`P_t^Ω f ≤ q(·, t + ε)` almost everywhere on `Ω` for every `t > 0`. -/
theorem dirichletHeatSemigroup_le_of_heat_eq
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : IsCompact (closure (Ω : Set M)))
    {q : M → ℝ → ℝ}
    (hq_smooth : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ q p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)))
    (hq_pos : ∀ z s, 0 < s → 0 < q z s)
    (hq_heat : ∀ z s, 0 < s → deriv (fun τ ↦ q z τ) s = laplaceBeltrami I (fun w ↦ q w s) z)
    {ε : ℝ} (hε : 0 < ε)
    (f : DomainSmoothCompact I Ω) (hf_le : ∀ z, f z ≤ q z ε)
    {t : ℝ} (ht : 0 < t) :
    (dirichletHeatSemigroup I hdim Ω hne hΩ t
        (DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact f)) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] fun z ↦ q z (t + ε) :=
  dirichletHeatSemigroup_le_of_heat_supersolution I hdim Ω hne hΩ hq_smooth hq_pos
    (fun z s hs ↦ (hq_heat z s hs).symm.le) hε f hf_le ht

end DomainMinimality

end PaperLib.RiemannianGeometry
