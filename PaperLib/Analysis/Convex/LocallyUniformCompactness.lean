/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Quantitative Local Bounds and Sequential Compactness of Convex Functions

Quantitative local `L¹`-to-`L^∞` and Lipschitz estimates, pointwise gradient convergence, and
sequential Arzelà–Ascoli compactness for finite-valued convex functions on finite-dimensional real
spaces:

1. **Quantitative local `L¹`-to-`L^∞` estimates**: for any convex function `u : E → ℝ` on a
   finite-dimensional real normed space `E` equipped with an additive Haar measure `μ` (in
   particular `volume` on a finite-dimensional real inner product space), `u` is continuous on `E`
   (`ConvexOn.continuous_of_univ`), automatically integrable (together with `|u|`) on every open
   ball (`ConvexOn.integrableOn_ball`, `ConvexOn.integrableOn_abs_ball`), bounded above on
   `Metric.ball 0 (3 * R)` by `A / μ.real (Metric.ball 0 R)` whenever
   `∫ x in Metric.ball 0 (4 * R), |u x| ∂μ ≤ A` (`ConvexOn.le_div_measureReal_ball_of_integral_le`),
   and bounded in absolute value on `Metric.ball 0 (2 * R)` by
   `A / μ.real (Metric.ball 0 R) + 2 * A / μ.real (Metric.ball 0 (R / 2))`
   (`ConvexOn.abs_le_of_integral_abs_ball_le`).
2. **Quantitative subgradient, gradient, and local Lipschitz bounds**: if `u : E → ℝ` is convex and
   satisfies `|u z| ≤ C` on `Metric.ball 0 (2 * R)` (`0 < R`), then every subgradient `p` of `u`
   at `x ∈ Metric.ball 0 R` — and in particular every gradient `HasGradientAt u p x` — satisfies
   `‖p‖ ≤ 2 * C / R` (`ConvexOn.norm_subgradient_le_of_abs_le_ball`,
   `ConvexOn.norm_hasGradientAt_le_of_abs_le_ball`, `ConvexOn.norm_gradient_le_of_abs_le_ball`),
   and `u` is `(2 * C / R)`-Lipschitz on `Metric.ball 0 R` and `Metric.closedBall 0 R`
   (`ConvexOn.lipschitzOnWith_ball_of_abs_le`, `ConvexOn.lipschitzOnWith_closedBall_of_abs_le`).
3. **Gradient convergence under pointwise and locally uniform convergence**: if convex functions
   `u n : E → ℝ` converge pointwise (or locally uniformly) to a convex function `u : E → ℝ` on a
   finite-dimensional real inner product space `E`, then at every point `x` where all `u n` and `u`
   are differentiable, `gradient (u n) x → gradient u x`
   (`ConvexOn.tendsto_hasGradientAt_of_tendsto`, `ConvexOn.tendsto_gradient_of_tendsto`,
   `ConvexOn.tendsto_gradient_of_tendstoLocallyUniformly`).
4. **Sequential Arzelà–Ascoli compactness**: every sequence `u : ℕ → E → ℝ` of convex functions on
   a finite-dimensional real inner product space `E` with uniformly bounded `L¹` norms on centered
   open balls admits a strictly monotone subsequence converging locally uniformly (hence uniformly
   on every compact set) to a continuous convex limit `uLim`, with gradient convergence at every
   common point of differentiability as well as `volume`-almost everywhere and `ρ`-almost everywhere
   for every measure `ρ ≪ volume` (`ConvexOn.exists_subseq_tendstoLocallyUniformly`,
   `ConvexOn.ae_tendsto_gradient_of_tendsto`,
   `ConvexOn.ae_tendsto_gradient_of_absolutelyContinuous`).
5. **Non-vacuity witness and hypothesis sharpness**: smoothed Euclidean norms
   `x ↦ √(‖x‖ ^ 2 + (n + 1 : ℝ)⁻¹)` give an active `[Nontrivial]` witness converging locally
   uniformly to `‖·‖` with gradients converging to `‖x‖⁻¹ • x` at every `x ≠ 0`
   (`ConvexOn.tendstoLocallyUniformly_sqrt_norm_sq_add_inv`,
   `ConvexOn.exists_nonzero_tendsto_gradient_sqrt_norm_sq_add_inv`); dropping local `L¹`
   boundedness destroys subsequential convergence for the constant convex sequence `u n x = n`
   (`ConvexOn.not_exists_subseq_tendsto_natCast`); and dropping differentiability of the limit at
   `0` destroys derivative convergence for the smooth convex sequence
   `u n x = √((x + (n + 1 : ℝ)⁻¹) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 4)` converging uniformly to `|·|` on `ℝ`
   (`ConvexOn.exists_smooth_tendstoUniformly_abs_deriv_zero_tendsto_one`).

## Main declarations

* Local `L¹`-to-`L^∞` bounds: `ConvexOn.continuous_of_univ`, `ConvexOn.integrableOn_ball`,
  `ConvexOn.integrableOn_abs_ball`, `ConvexOn.le_div_measureReal_ball_of_integral_le`,
  `ConvexOn.abs_le_of_integral_abs_ball_le`
* Subgradient, gradient, and Lipschitz bounds: `ConvexOn.norm_subgradient_le_of_abs_le_ball`,
  `ConvexOn.norm_hasGradientAt_le_of_abs_le_ball`, `ConvexOn.norm_gradient_le_of_abs_le_ball`,
  `ConvexOn.lipschitzOnWith_ball_of_abs_le`, `ConvexOn.lipschitzOnWith_closedBall_of_abs_le`
* Gradient convergence: `ConvexOn.tendsto_hasGradientAt_of_tendsto`,
  `ConvexOn.tendsto_gradient_of_tendsto`,
  `ConvexOn.tendsto_gradient_of_tendstoLocallyUniformly`,
  `ConvexOn.ae_tendsto_gradient_of_tendsto`,
  `ConvexOn.ae_tendsto_gradient_of_absolutelyContinuous`
* Sequential compactness: `ConvexOn.exists_subseq_tendstoLocallyUniformly`
* Witnesses and sharpness: `ConvexOn.convexOn_sqrt_norm_sq_add`,
  `ConvexOn.tendstoLocallyUniformly_sqrt_norm_sq_add_inv`,
  `ConvexOn.tendsto_gradient_sqrt_norm_sq_add_inv`,
  `ConvexOn.exists_nonzero_tendsto_gradient_sqrt_norm_sq_add_inv`,
  `ConvexOn.not_exists_subseq_tendsto_natCast`,
  `ConvexOn.exists_smooth_tendstoUniformly_abs_deriv_zero_tendsto_one`
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal RealInnerProductSpace

namespace ConvexOn

/-! ### 1. Quantitative local `L¹`-to-`L^∞` estimates on balls -/

section LocalSupBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite-valued function convex on all of a finite-dimensional real normed space is continuous
everywhere. -/
theorem continuous_of_univ {u : E → ℝ} (hu : ConvexOn ℝ univ u) : Continuous u := by
  rw [← continuousOn_univ, ← interior_univ]
  exact hu.continuousOn_interior

section AddHaar

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every globally convex real-valued function on a finite-dimensional real normed space is
integrable on any open ball with respect to any additive Haar measure. -/
theorem integrableOn_ball {u : E → ℝ} (hu : ConvexOn ℝ univ u) (x : E) (R : ℝ) :
    IntegrableOn u (ball x R) μ :=
  (hu.continuous_of_univ.locallyIntegrable.integrableOn_isCompact
    (isCompact_closedBall x R)).mono_set ball_subset_closedBall

/-- For every globally convex real-valued function `u` on a finite-dimensional real normed space,
`|u|` is integrable on any open ball with respect to any additive Haar measure. -/
theorem integrableOn_abs_ball {u : E → ℝ} (hu : ConvexOn ℝ univ u) (x : E) (R : ℝ) :
    IntegrableOn (fun y ↦ |u y|) (ball x R) μ :=
  (hu.integrableOn_ball x R).norm

/-- Quantitative local upper bound for a convex function from an `L¹` bound on `ball 0 (4 * R)`:
if `u : E → ℝ` is convex on `univ`, `0 < R`, and `∫ y in ball 0 (4 * R), |u y| ∂μ ≤ A`, then
`u x ≤ A / μ.real (ball 0 R)` for every `x ∈ ball 0 (3 * R)`. -/
theorem le_div_measureReal_ball_of_integral_le {u : E → ℝ} (hu : ConvexOn ℝ univ u) {R A : ℝ}
    (hR : 0 < R) (hA : ∫ y in ball (0 : E) (4 * R), |u y| ∂μ ≤ A) {x : E}
    (hx : x ∈ ball (0 : E) (3 * R)) :
    u x ≤ A / μ.real (ball (0 : E) R) := by
  have hVpos : 0 < μ.real (ball (0 : E) R) := measureReal_ball_pos μ 0 hR
  rw [le_div_iff₀ hVpos, mul_comm]
  have hsub : ∀ z ∈ ball (0 : E) R, z + x ∈ ball (0 : E) (4 * R) ∧ -z + x ∈ ball (0 : E) (4 * R) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hx hz
      refine ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩
      · calc ‖z + x‖ ≤ ‖z‖ + ‖x‖ := norm_add_le z x
          _ < R + 3 * R := add_lt_add hz hx
          _ = 4 * R := by ring
      · calc ‖-z + x‖ ≤ ‖-z‖ + ‖x‖ := norm_add_le (-z) x
          _ = ‖z‖ + ‖x‖ := by rw [norm_neg]
          _ < R + 3 * R := add_lt_add hz hx
          _ = 4 * R := by ring
  have hmid : ∀ z ∈ ball (0 : E) R, u x ≤ (|u (z + x)| + |u (-z + x)|) / 2 := fun z _ ↦ by
    have hconv := hu.2 (mem_univ (z + x)) (mem_univ (-z + x))
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (z + x) + (1 / 2 : ℝ) • (-z + x) = x := by module
    rw [hpt] at hconv
    simp only [smul_eq_mul] at hconv
    linarith [le_abs_self (u (z + x)), le_abs_self (u (-z + x))]
  have hcont_abs : Continuous fun y ↦ |u y| := hu.continuous_of_univ.abs
  have hint_pos : IntegrableOn (fun z ↦ |u (z + x)|) (ball (0 : E) R) μ :=
    ((hcont_abs.comp (continuous_id.add continuous_const)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hint_neg : IntegrableOn (fun z ↦ |u (-z + x)|) (ball (0 : E) R) μ :=
    ((hcont_abs.comp (continuous_neg.add continuous_const)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun z ↦ (|u (z + x)| + |u (-z + x)|) / 2) (ball (0 : E) R) μ :=
    (hint_pos.add hint_neg).div_const 2
  have hle_int := setIntegral_mono_on (integrableOn_const (C := u x) measure_ball_lt_top.ne)
    hint_rhs measurableSet_ball hmid
  rw [setIntegral_const, smul_eq_mul] at hle_int
  have hneg_eq : ∫ z in ball (0 : E) R, |u (-z + x)| ∂μ =
      ∫ z in ball (0 : E) R, |u (z + x)| ∂μ := by
    have hpre : (fun z : E ↦ -z) ⁻¹' ball (0 : E) R = ball (0 : E) R := by
      ext z; simp
    simpa [hpre] using ((Measure.measurePreserving_neg μ).setIntegral_preimage_emb
      (MeasurableEquiv.neg E).measurableEmbedding (fun z ↦ |u (z + x)|) (ball (0 : E) R))
  have hball_sub : ball x R ⊆ ball (0 : E) (4 * R) := fun y hy ↦ by
    have hz : y - x ∈ ball (0 : E) R := by simpa [mem_ball, dist_eq_norm] using hy
    simpa only [sub_add_cancel] using (hsub (y - x) hz).1
  have hshift : ∫ z in ball (0 : E) R, |u (z + x)| ∂μ ≤ A := by
    rw [← TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (fun y ↦ |u y|) x R]
    refine (setIntegral_mono_set (hu.integrableOn_abs_ball 0 (4 * R))
      (ae_of_all _ fun y ↦ abs_nonneg (u y)) hball_sub.eventuallySubset).trans hA
  calc μ.real (ball (0 : E) R) * u x
      ≤ ∫ z in ball (0 : E) R, (|u (z + x)| + |u (-z + x)|) / 2 ∂μ := hle_int
    _ = ((∫ z in ball (0 : E) R, |u (z + x)| ∂μ) +
          ∫ z in ball (0 : E) R, |u (-z + x)| ∂μ) / 2 := by
        rw [integral_div, integral_add hint_pos hint_neg]
    _ = ∫ z in ball (0 : E) R, |u (z + x)| ∂μ := by rw [hneg_eq]; ring
    _ ≤ A := hshift

/-- Quantitative two-sided local `L^∞` bound for a convex function from an `L¹` bound on
`ball 0 (4 * R)`: if `u : E → ℝ` is convex on `univ`, `0 < R`, and
`∫ y in ball 0 (4 * R), |u y| ∂μ ≤ A`, then for every `x ∈ ball 0 (2 * R)`,
`|u x| ≤ A / μ.real (ball 0 R) + 2 * A / μ.real (ball 0 (R / 2))`. -/
theorem abs_le_of_integral_abs_ball_le {u : E → ℝ} (hu : ConvexOn ℝ univ u) {R A : ℝ}
    (hR : 0 < R) (hA : ∫ y in ball (0 : E) (4 * R), |u y| ∂μ ≤ A) {x : E}
    (hx : x ∈ ball (0 : E) (2 * R)) :
    |u x| ≤ A / μ.real (ball (0 : E) R) + 2 * A / μ.real (ball (0 : E) (R / 2)) := by
  have hA_nn : 0 ≤ A :=
    (setIntegral_nonneg measurableSet_ball fun y _ ↦ abs_nonneg (u y)).trans hA
  set U : ℝ := A / μ.real (ball (0 : E) R)
  have hVhalf : 0 < μ.real (ball (0 : E) (R / 2)) := measureReal_ball_pos μ 0 (half_pos hR)
  have hextra_nn : 0 ≤ 2 * A / μ.real (ball (0 : E) (R / 2)) := by positivity
  have hx3 : x ∈ ball (0 : E) (3 * R) :=
    ball_subset_ball (by linarith : 2 * R ≤ 3 * R) hx
  have hup : u x ≤ U := hu.le_div_measureReal_ball_of_integral_le hR hA hx3
  by_cases hlow : -U ≤ u x
  · exact (abs_le.2 ⟨hlow, hup⟩).trans (by linarith)
  · push Not at hlow
    have hpt : ∀ y ∈ ball x (R / 2), (-u x - U) / 2 ≤ |u y| := fun y hy ↦ by
      have hrefl : (2 : ℝ) • y - x ∈ ball (0 : E) (3 * R) := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [mem_ball, dist_eq_norm] at hy
        have hdecomp : (2 : ℝ) • y - x = x + (2 : ℝ) • (y - x) := by module
        rw [hdecomp]
        calc ‖x + (2 : ℝ) • (y - x)‖ ≤ ‖x‖ + ‖(2 : ℝ) • (y - x)‖ := norm_add_le _ _
          _ = ‖x‖ + 2 * ‖y - x‖ := by rw [norm_smul, Real.norm_ofNat]
          _ < 2 * R + 2 * (R / 2) := by linarith
          _ = 3 * R := by ring
      have hrefl_up : u ((2 : ℝ) • y - x) ≤ U :=
        hu.le_div_measureReal_ball_of_integral_le hR hA hrefl
      have hmid := hu.2 (mem_univ x) (mem_univ ((2 : ℝ) • y - x))
        (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hy_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • y - x) = y := by module
      rw [hy_eq] at hmid
      simp only [smul_eq_mul] at hmid
      linarith [neg_le_abs (u y)]
    have hsub_4R : ball x (R / 2) ⊆ ball (0 : E) (4 * R) := fun y hy ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      rw [mem_ball, dist_eq_norm] at hy
      calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ < 2 * R + R / 2 := add_lt_add hx hy
        _ < 4 * R := by linarith
    have hint_le : μ.real (ball x (R / 2)) * ((-u x - U) / 2) ≤ A := by
      calc μ.real (ball x (R / 2)) * ((-u x - U) / 2)
          = ∫ _ in ball x (R / 2), ((-u x - U) / 2) ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ y in ball x (R / 2), |u y| ∂μ :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              (hu.integrableOn_abs_ball x (R / 2)) measurableSet_ball hpt
        _ ≤ ∫ y in ball (0 : E) (4 * R), |u y| ∂μ :=
            setIntegral_mono_set (hu.integrableOn_abs_ball 0 (4 * R))
              (ae_of_all _ fun y ↦ abs_nonneg (u y)) hsub_4R.eventuallySubset
        _ ≤ A := hA
    have hcenter : μ.real (ball x (R / 2)) = μ.real (ball (0 : E) (R / 2)) := by
      simp only [measureReal_def, Measure.addHaar_ball_center]
    rw [hcenter] at hint_le
    have hneg_le : -u x - U ≤ 2 * A / μ.real (ball (0 : E) (R / 2)) := by
      rw [le_div_iff₀ hVhalf]
      linarith
    have hU_nn : 0 ≤ U := by positivity
    rw [abs_of_neg (by linarith : u x < 0)]
    linarith

end AddHaar

end LocalSupBounds

/-! ### 2. Quantitative subgradient, gradient, and local Lipschitz bounds -/

section SubgradientLipschitz

/-- Quantitative local Lipschitz bound for a convex function on an open ball in any real normed
space: if `u : E → ℝ` is convex on `ball 0 (2 * R)`, `0 < R`, and `|u z| ≤ C` for all
`z ∈ ball 0 (2 * R)`, then `u` is `Real.toNNReal (2 * C / R)`-Lipschitz on `ball 0 R`. -/
theorem lipschitzOnWith_ball_of_abs_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {R C : ℝ} (hu : ConvexOn ℝ (ball (0 : E) (2 * R)) u) (hR : 0 < R)
    (hC : ∀ z ∈ ball (0 : E) (2 * R), |u z| ≤ C) :
    LipschitzOnWith (Real.toNNReal (2 * C / R)) u (ball (0 : E) R) := by
  have hC_nn : 0 ≤ C :=
    (abs_nonneg (u 0)).trans (hC 0 (mem_ball_self (by positivity)))
  have hK : ((Real.toNNReal (2 * C / R) : ℝ≥0) : ℝ) = 2 * C / R :=
    Real.coe_toNNReal _ (by positivity)
  have hone_side : ∀ {x y : E}, x ∈ ball (0 : E) R → y ∈ ball (0 : E) R →
      u y - u x ≤ 2 * C / R * ‖y - x‖ := by
    intro x y hx hy
    by_cases hxy : y = x
    · subst hxy; simp
    have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    set d : ℝ := ‖y - x‖
    set z : E := y + (R / d) • (y - x)
    have hx2 : x ∈ ball (0 : E) (2 * R) := ball_subset_ball (by linarith) hx
    have hz2 : z ∈ ball (0 : E) (2 * R) := by
      rw [mem_ball_zero_iff] at hy ⊢
      have hstep : ‖(R / d) • (y - x)‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (div_pos hR hd).le, div_mul_cancel₀ R hd.ne']
      calc ‖z‖ ≤ ‖y‖ + ‖(R / d) • (y - x)‖ := norm_add_le _ _
        _ < R + R := by rw [hstep]; linarith
        _ = 2 * R := by ring
    have hdR : 0 < R + d := add_pos hR hd
    have hcomb : (R / (R + d)) • x + (d / (R + d)) • z = y := by
      have hmul : d / (R + d) * (R / d) = R / (R + d) := by field_simp [hd.ne', hdR.ne']
      have hsum : R / (R + d) + d / (R + d) = 1 := by field_simp [hdR.ne']
      simp only [z, smul_add, smul_smul, hmul, smul_sub]
      calc (R / (R + d)) • x + ((d / (R + d)) • y + ((R / (R + d)) • y - (R / (R + d)) • x))
          = (R / (R + d) + d / (R + d)) • y := by rw [add_smul]; abel
        _ = y := by rw [hsum, one_smul]
    have hconv := hu.2 hx2 hz2 (by positivity : (0 : ℝ) ≤ R / (R + d))
      (by positivity : (0 : ℝ) ≤ d / (R + d)) (by field_simp [hdR.ne'])
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hdiff_le : u y - u x ≤ d / (R + d) * (u z - u x) := by
      have hid : R / (R + d) * u x + d / (R + d) * u z - u x =
          d / (R + d) * (u z - u x) := by
        field_simp [hdR.ne']
        ring
      linarith
    have huzx : u z - u x ≤ 2 * C := by
      linarith [(abs_le.1 (hC z hz2)).2, (abs_le.1 (hC x hx2)).1]
    have hfrac : d / (R + d) ≤ d / R :=
      div_le_div_of_nonneg_left hd.le hR (by linarith)
    calc u y - u x ≤ d / (R + d) * (u z - u x) := hdiff_le
      _ ≤ d / (R + d) * (2 * C) := mul_le_mul_of_nonneg_left huzx (by positivity)
      _ ≤ d / R * (2 * C) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = 2 * C / R * d := by ring
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [hK, Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, ?_⟩
  · have h := hone_side hx hy
    rw [norm_sub_rev] at h
    linarith
  · exact hone_side hy hx

/-- Quantitative local Lipschitz bound on `closedBall 0 R` for a globally convex function on a
finite-dimensional real normed space satisfying `|u z| ≤ C` on `ball 0 (2 * R)` (`0 < R`). -/
theorem lipschitzOnWith_closedBall_of_abs_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : E → ℝ} {R C : ℝ}
    (hu : ConvexOn ℝ univ u) (hR : 0 < R) (hC : ∀ z ∈ ball (0 : E) (2 * R), |u z| ≤ C) :
    LipschitzOnWith (Real.toNNReal (2 * C / R)) u (closedBall (0 : E) R) := by
  rw [← closure_ball (0 : E) hR.ne']
  exact ((hu.subset (subset_univ _) (convex_ball 0 (2 * R))).lipschitzOnWith_ball_of_abs_le
    hR hC).closure hu.continuous_of_univ.continuousOn

/-- Quantitative subgradient norm bound on `ball 0 R`: if `u : E → ℝ` satisfies `|u z| ≤ C` on
`ball 0 (2 * R)` (`0 < R`) and `p ∈ TauCeti.subdifferential (innerₗ E) (u · : EReal) x` at
`x ∈ ball 0 R`, then `‖p‖ ≤ 2 * C / R`. -/
theorem norm_subgradient_le_of_abs_le_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E → ℝ} {R C : ℝ} (hR : 0 < R)
    (hC : ∀ z ∈ ball (0 : E) (2 * R), |u z| ≤ C) {x p : E} (hx : x ∈ ball (0 : E) R)
    (hp : p ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (u z : EReal)) x) :
    ‖p‖ ≤ 2 * C / R := by
  have hC_nn : 0 ≤ C :=
    (abs_nonneg (u 0)).trans (hC 0 (mem_ball_self (by positivity)))
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [norm_zero]; positivity
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp0
  set e : E := ‖p‖⁻¹ • p
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  have hx_add : x + R • e ∈ ball (0 : E) (2 * R) := by
    rw [mem_ball_zero_iff] at hx ⊢
    calc ‖x + R • e‖ ≤ ‖x‖ + ‖R • e‖ := norm_add_le _ _
      _ = ‖x‖ + R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he_norm, mul_one]
      _ < 2 * R := by linarith
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) u).1 hp (x + R • e)
  simp only [innerₗ_apply_apply, add_sub_cancel_left, e, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hsub
  have hprod : R * (‖p‖⁻¹ * ‖p‖ ^ 2) = R * ‖p‖ := by field_simp [hp_pos.ne']
  rw [hprod] at hsub
  have hx2 : x ∈ ball (0 : E) (2 * R) := ball_subset_ball (by linarith) hx
  rw [le_div_iff₀ hR]
  linarith [(abs_le.1 (hC (x + R • e) hx_add)).2, (abs_le.1 (hC x hx2)).1]

/-- Quantitative gradient norm bound on `ball 0 R` (`HasGradientAt` form): if `u : E → ℝ` is
convex on `univ` on a real Hilbert space, `0 < R`, `|u z| ≤ C` on `ball 0 (2 * R)`,
`x ∈ ball 0 R`, and `HasGradientAt u p x`, then `‖p‖ ≤ 2 * C / R`. -/
theorem norm_hasGradientAt_le_of_abs_le_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : ConvexOn ℝ univ u) {R C : ℝ}
    (hR : 0 < R) (hC : ∀ z ∈ ball (0 : E) (2 * R), |u z| ≤ C) {x p : E}
    (hx : x ∈ ball (0 : E) R) (hp : HasGradientAt u p x) :
    ‖p‖ ≤ 2 * C / R := by
  have hmem : p ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (u z : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hle := hu.inner_gradient_sub_le hp.differentiableAt y
    rw [hp.gradient, real_inner_comm] at hle
    rw [innerₗ_apply_apply]
    linarith
  exact norm_subgradient_le_of_abs_le_ball hR hC hx hmem

/-- Quantitative gradient norm bound on `ball 0 R`: if `u : E → ℝ` is convex on `univ` on a real
Hilbert space, `0 < R`, and `|u z| ≤ C` on `ball 0 (2 * R)`, then `‖gradient u x‖ ≤ 2 * C / R` for
every `x ∈ ball 0 R`. -/
theorem norm_gradient_le_of_abs_le_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : E → ℝ} (hu : ConvexOn ℝ univ u) {R C : ℝ}
    (hR : 0 < R) (hC : ∀ z ∈ ball (0 : E) (2 * R), |u z| ≤ C) {x : E}
    (hx : x ∈ ball (0 : E) R) :
    ‖gradient u x‖ ≤ 2 * C / R := by
  by_cases hd : DifferentiableAt ℝ u x
  · exact hu.norm_hasGradientAt_le_of_abs_le_ball hR hC hx hd.hasGradientAt
  · have hC_nn : 0 ≤ C :=
      (abs_nonneg (u 0)).trans (hC 0 (mem_ball_self (by positivity)))
    rw [gradient_eq_zero_of_not_differentiableAt hd, norm_zero]
    positivity

end SubgradientLipschitz

/-! ### 3. Gradient convergence under pointwise and locally uniform convergence -/

section GradientConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional inner-product convergence of gradients for a pointwise convergent sequence of
convex functions at a common point of differentiability (valid in any complete real inner product
space). -/
private lemma tendsto_inner_hasGradientAt_of_tendsto [CompleteSpace E] {uSeq : ℕ → E → ℝ}
    {u : E → ℝ} (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hpt : ∀ y, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (u y))) {x : E} {pSeq : ℕ → E} {p : E}
    (hpSeq : ∀ n, HasGradientAt (uSeq n) (pSeq n) x) (hp : HasGradientAt u p x) (v : E) :
    Tendsto (fun n ↦ ⟪pSeq n, v⟫) atTop (𝓝 ⟪p, v⟫) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hline_pos : HasDerivAt (fun t : ℝ ↦ u (x + t • v)) ⟪p, v⟫ 0 := by
    have hdir : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hp0 : HasFDerivAt u (InnerProductSpace.toDual ℝ E p) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hp.hasFDerivAt
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hp0.comp_hasDerivAt (0 : ℝ) hdir
  have hslope_pos : Tendsto (fun t : ℝ ↦ (u (x + t • v) - u x) / t) (𝓝[>] 0) (𝓝 ⟪p, v⟫) := by
    simpa [slope_def_field, div_eq_inv_mul] using hline_pos.tendsto_slope_zero_right
  have hslope_neg : Tendsto (fun t : ℝ ↦ (u x - u (x - t • v)) / t) (𝓝[>] 0) (𝓝 ⟪p, v⟫) := by
    have hdir : HasDerivAt (fun t : ℝ ↦ x - t • v) (-v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (-v)) (-v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-v)).const_add x
      simpa only [smul_neg, ← sub_eq_add_neg] using h1
    have hp0 : HasFDerivAt u (InnerProductSpace.toDual ℝ E p) (x - (0 : ℝ) • v) := by
      simpa only [zero_smul, sub_zero] using hp.hasFDerivAt
    have hline_neg : HasDerivAt (fun t : ℝ ↦ u (x - t • v)) (-⟪p, v⟫) 0 := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hp0.comp_hasDerivAt (0 : ℝ) hdir
    have hlim : Tendsto (fun t : ℝ ↦ -(t⁻¹ * (u (x - t • v) - u x))) (𝓝[>] 0) (𝓝 ⟪p, v⟫) := by
      simpa only [neg_neg, zero_add, zero_smul, sub_zero, smul_eq_mul] using
        hline_neg.tendsto_slope_zero_right.neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    ring
  have hev_pos := hslope_pos.eventually (gt_mem_nhds (by linarith : ⟪p, v⟫ < ⟪p, v⟫ + ε / 2))
  have hev_neg := hslope_neg.eventually (lt_mem_nhds (by linarith : ⟪p, v⟫ - ε / 2 < ⟪p, v⟫))
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧
      (u (x + t • v) - u x) / t < ⟪p, v⟫ + ε / 2 ∧
      ⟪p, v⟫ - ε / 2 < (u x - u (x - t • v)) / t := by
    filter_upwards [self_mem_nhdsWithin, hev_pos, hev_neg] with t ht0 htu htl
    exact ⟨ht0, htu, htl⟩
  obtain ⟨t, ht_pos, ht_up, ht_lo⟩ := hmem.exists
  have hq_up : Tendsto (fun n ↦ (uSeq n (x + t • v) - uSeq n x) / t) atTop
      (𝓝 ((u (x + t • v) - u x) / t)) :=
    ((hpt (x + t • v)).sub (hpt x)).div_const t
  have hq_lo : Tendsto (fun n ↦ (uSeq n x - uSeq n (x - t • v)) / t) atTop
      (𝓝 ((u x - u (x - t • v)) / t)) :=
    ((hpt x).sub (hpt (x - t • v))).div_const t
  have hevN := (hq_up.eventually (gt_mem_nhds (by linarith :
      (u (x + t • v) - u x) / t < ⟪p, v⟫ + ε))).and
    (hq_lo.eventually (lt_mem_nhds (by linarith :
      ⟪p, v⟫ - ε < (u x - u (x - t • v)) / t)))
  rw [eventually_atTop] at hevN
  obtain ⟨N, hN⟩ := hevN
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_up, hn_lo⟩ := hN n hn
  have hsub_pos : ⟪pSeq n, v⟫ ≤ (uSeq n (x + t • v) - uSeq n x) / t := by
    rw [le_div_iff₀ ht_pos, mul_comm]
    have h := (huSeq n).inner_gradient_sub_le (hpSeq n).differentiableAt (x + t • v)
    simpa [(hpSeq n).gradient, add_sub_cancel_left, inner_smul_right] using h
  have hsub_neg : (uSeq n x - uSeq n (x - t • v)) / t ≤ ⟪pSeq n, v⟫ := by
    rw [div_le_iff₀ ht_pos, mul_comm]
    have h := (huSeq n).inner_gradient_sub_le (hpSeq n).differentiableAt (x - t • v)
    rw [(hpSeq n).gradient, show x - t • v - x = -(t • v) by abel, inner_neg_right,
      inner_smul_right] at h
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ E]

/-- Gradient convergence for pointwise convergent convex functions (`HasGradientAt` form): on a
finite-dimensional real inner product space `E`, if convex functions `uSeq n : E → ℝ` converge
pointwise to `u : E → ℝ` (which is then automatically convex), and
`HasGradientAt (uSeq n) (pSeq n) x` for every `n` together with `HasGradientAt u p x`, then
`pSeq n → p`. -/
theorem tendsto_hasGradientAt_of_tendsto {uSeq : ℕ → E → ℝ} {u : E → ℝ}
    (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hpt : ∀ y, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (u y))) {x : E} {pSeq : ℕ → E} {p : E}
    (hpSeq : ∀ n, HasGradientAt (uSeq n) (pSeq n) x) (hp : HasGradientAt u p x) :
    Tendsto pSeq atTop (𝓝 p) := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i, Tendsto (fun n ↦ ⟪b i, pSeq n⟫ • b i) atTop (𝓝 (⟪b i, p⟫ • b i)) :=
    fun i ↦ by
    refine Tendsto.smul_const ?_ (b i)
    simpa only [real_inner_comm] using
      tendsto_inner_hasGradientAt_of_tendsto huSeq hpt hpSeq hp (b i)
  have hsum : Tendsto (fun n ↦ ∑ i, ⟪b i, pSeq n⟫ • b i) atTop
      (𝓝 (∑ i, ⟪b i, p⟫ • b i)) := by
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
        simpa only [Finset.sum_cons] using (hcoord a).add ih
  simpa only [b.sum_repr'] using hsum

/-- Gradient convergence for pointwise convergent convex functions: on a finite-dimensional real
inner product space `E`, if convex functions `uSeq n : E → ℝ` converge pointwise to
`u : E → ℝ`, and all `uSeq n` as well as `u` are differentiable at `x`, then
`gradient (uSeq n) x → gradient u x`. -/
theorem tendsto_gradient_of_tendsto {uSeq : ℕ → E → ℝ} {u : E → ℝ}
    (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hpt : ∀ y, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (u y))) {x : E}
    (hdSeq : ∀ n, DifferentiableAt ℝ (uSeq n) x) (hd : DifferentiableAt ℝ u x) :
    Tendsto (fun n ↦ gradient (uSeq n) x) atTop (𝓝 (gradient u x)) :=
  tendsto_hasGradientAt_of_tendsto huSeq hpt
    (fun n ↦ (hdSeq n).hasGradientAt) hd.hasGradientAt

/-- Gradient convergence for locally uniformly convergent convex functions: on a finite-dimensional
real inner product space `E`, if convex functions `uSeq n : E → ℝ` converge locally uniformly to
`u : E → ℝ`, and all `uSeq n` as well as `u` are differentiable at `x`, then
`gradient (uSeq n) x → gradient u x`. -/
theorem tendsto_gradient_of_tendstoLocallyUniformly {uSeq : ℕ → E → ℝ} {u : E → ℝ}
    (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hloc : TendstoLocallyUniformly uSeq u atTop) {x : E}
    (hdSeq : ∀ n, DifferentiableAt ℝ (uSeq n) x) (hd : DifferentiableAt ℝ u x) :
    Tendsto (fun n ↦ gradient (uSeq n) x) atTop (𝓝 (gradient u x)) :=
  tendsto_hasGradientAt_of_tendsto huSeq
    (fun y ↦ hloc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
    (fun n ↦ (hdSeq n).hasGradientAt) hd.hasGradientAt

/-- Rademacher almost-everywhere differentiability and gradient convergence for a pointwise
convergent sequence of convex functions on a finite-dimensional real inner product space. -/
theorem ae_tendsto_gradient_of_tendsto [MeasurableSpace E] [BorelSpace E] {uSeq : ℕ → E → ℝ}
    {u : E → ℝ} (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hpt : ∀ y, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (u y))) :
    ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ u x ∧
      (∀ n, DifferentiableAt ℝ (uSeq n) x) ∧
      Tendsto (fun n ↦ gradient (uSeq n) x) atTop (𝓝 (gradient u x)) := by
  have hu : ConvexOn ℝ univ u :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall huSeq) fun y _ ↦ hpt y
  have hae_u : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ u x :=
    (hu.ae_differentiableAt_of_mem (μ := volume)).mono fun x hx ↦ hx (mem_univ x)
  have hae_seq : ∀ᵐ x ∂(volume : Measure E), ∀ n, DifferentiableAt ℝ (uSeq n) x :=
    ae_all_iff.2 fun n ↦
      ((huSeq n).ae_differentiableAt_of_mem (μ := volume)).mono fun x hx ↦ hx (mem_univ x)
  filter_upwards [hae_u, hae_seq] with x hdu hdn
  exact ⟨hdu, hdn, tendsto_hasGradientAt_of_tendsto huSeq hpt
    (fun n ↦ (hdn n).hasGradientAt) hdu.hasGradientAt⟩

/-- Almost-everywhere differentiability and gradient convergence with respect to any measure
`ρ ≪ volume` for a pointwise convergent sequence of convex functions on a finite-dimensional real
inner product space. -/
theorem ae_tendsto_gradient_of_absolutelyContinuous [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} (hρ : ρ ≪ volume) {uSeq : ℕ → E → ℝ} {u : E → ℝ}
    (huSeq : ∀ n, ConvexOn ℝ univ (uSeq n))
    (hpt : ∀ y, Tendsto (fun n ↦ uSeq n y) atTop (𝓝 (u y))) :
    ∀ᵐ x ∂ρ, DifferentiableAt ℝ u x ∧
      (∀ n, DifferentiableAt ℝ (uSeq n) x) ∧
      Tendsto (fun n ↦ gradient (uSeq n) x) atTop (𝓝 (gradient u x)) :=
  hρ.ae_le (ae_tendsto_gradient_of_tendsto huSeq hpt)

end GradientConvergence

/-! ### 4. Sequential Arzelà–Ascoli compactness of locally `L¹`-bounded convex functions -/

section SequentialCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sequential compactness of locally `L¹`-bounded convex functions.** Let `u : ℕ → E → ℝ` be a
sequence of convex functions on a finite-dimensional real inner product space `E` whose `L¹` norms
on every centered open ball `ball 0 R` (`0 < R`) are uniformly bounded. Then there exist a strictly
monotone index sequence `φ : ℕ → ℕ` and a function `uLim : E → ℝ` such that:
1. `uLim` is convex on `univ` and continuous;
2. `u ∘ φ` converges locally uniformly to `uLim` (and uniformly on every compact set `K`);
3. at every point `x` where `uLim` and all `u (φ k)` are differentiable,
   `gradient (u (φ k)) x → gradient uLim x`;
4. for `volume`-almost every `x` (and `ρ`-almost every `x` for every measure `ρ ≪ volume`), `uLim`
   and all `u (φ k)` are differentiable at `x` and `gradient (u (φ k)) x → gradient uLim x`. -/
theorem exists_subseq_tendstoLocallyUniformly {u : ℕ → E → ℝ}
    (hu : ∀ n, ConvexOn ℝ univ (u n))
    (hbdd : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ n, ∫ x in ball (0 : E) R, |u n x| ∂volume ≤ A) :
    ∃ (φ : ℕ → ℕ) (uLim : E → ℝ),
      StrictMono φ ∧
      ConvexOn ℝ univ uLim ∧
      Continuous uLim ∧
      TendstoLocallyUniformly (fun k ↦ u (φ k)) uLim atTop ∧
      (∀ K : Set E, IsCompact K → TendstoUniformlyOn (fun k ↦ u (φ k)) uLim atTop K) ∧
      (∀ x : E, DifferentiableAt ℝ uLim x → (∀ k, DifferentiableAt ℝ (u (φ k)) x) →
        Tendsto (fun k ↦ gradient (u (φ k)) x) atTop (𝓝 (gradient uLim x))) ∧
      (∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ uLim x ∧
        (∀ k, DifferentiableAt ℝ (u (φ k)) x) ∧
        Tendsto (fun k ↦ gradient (u (φ k)) x) atTop (𝓝 (gradient uLim x))) ∧
      (∀ ρ : Measure E, ρ ≪ volume → ∀ᵐ x ∂ρ, DifferentiableAt ℝ uLim x ∧
        (∀ k, DifferentiableAt ℝ (u (φ k)) x) ∧
        Tendsto (fun k ↦ gradient (u (φ k)) x) atTop (𝓝 (gradient uLim x))) := by
  have hunif_ball : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ x ∈ ball (0 : E) R, |u n x| ≤ C) ∧
      (∀ n, LipschitzOnWith (Real.toNNReal (2 * C / R)) (u n) (ball (0 : E) R)) := by
    intro R hR
    obtain ⟨A, hA⟩ := hbdd (4 * R) (by positivity)
    set C : ℝ := A / volume.real (ball (0 : E) R) + 2 * A / volume.real (ball (0 : E) (R / 2))
    have hsup : ∀ n, ∀ z ∈ ball (0 : E) (2 * R), |u n z| ≤ C := fun n z hz ↦
      (hu n).abs_le_of_integral_abs_ball_le hR (hA n) hz
    have hC_nn : 0 ≤ C := (abs_nonneg (u 0 0)).trans (hsup 0 0 (mem_ball_self (by positivity)))
    refine ⟨C, hC_nn, fun n x hx ↦ hsup n x (ball_subset_ball (by linarith) hx),
      fun n ↦ ((hu n).subset (subset_univ _) (convex_ball 0 (2 * R))).lipschitzOnWith_ball_of_abs_le
        hR (hsup n)⟩
  let F : ℕ → C(E, ℝ) := fun n ↦ ⟨u n, (hu n).continuous_of_univ⟩
  have hequi : Equicontinuous fun n ↦ ⇑(F n) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    set R : ℝ := ‖x₀‖ + 1
    have hR : 0 < R := by positivity
    obtain ⟨C, hC_nn, -, hlip⟩ := hunif_ball R hR
    set L : ℝ := 2 * C / R + 1
    have hL : 0 < L := by positivity
    set δ : ℝ := min 1 (ε / L)
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hL)
    refine ⟨δ, hδ, fun x hx n ↦ ?_⟩
    have hx₀_ball : x₀ ∈ ball (0 : E) R := by
      simp only [mem_ball_zero_iff, R]; linarith
    have hx_ball : x ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff]
      have hx1 : dist x x₀ < 1 := hx.trans_le (min_le_left _ _)
      rw [dist_eq_norm] at hx1
      calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < ‖x₀‖ + 1 := by linarith
    have hd := (hlip n).dist_le_mul x₀ hx₀_ball x hx_ball
    rw [Real.coe_toNNReal _ (by positivity)] at hd
    have hxL : dist x x₀ < ε / L := hx.trans_le (min_le_right _ _)
    calc dist (F n x₀) (F n x)
        ≤ 2 * C / R * dist x₀ x := hd
      _ = 2 * C / R * dist x x₀ := by rw [dist_comm]
      _ ≤ L * dist x x₀ := mul_le_mul_of_nonneg_right (by simp [L]) dist_nonneg
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hxL hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hpt_cpt : ∀ x : E, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n, F n x ∈ Q := fun x ↦ by
    obtain ⟨C, -, hsup, -⟩ := hunif_ball (‖x‖ + 1) (by positivity)
    refine ⟨Icc (-C) C, isCompact_Icc, fun n ↦ ?_⟩
    exact abs_le.1 (hsup n x (mem_ball_zero_iff.2 (lt_add_one ‖x‖)))
  obtain ⟨g, -, φ, hφ, hconv⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt_cpt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hloc : TendstoLocallyUniformly (fun k ↦ u (φ k)) g atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hconv
  have hpt : ∀ y : E, Tendsto (fun k ↦ u (φ k) y) atTop (𝓝 (g y)) :=
    fun y ↦ hloc.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)
  have hu_sub : ∀ k, ConvexOn ℝ univ (u (φ k)) := fun k ↦ hu (φ k)
  have hg_conv : ConvexOn ℝ univ (⇑g) :=
    TauCeti.convexOn_of_tendsto (Eventually.of_forall hu_sub) fun y _ ↦ hpt y
  refine ⟨φ, g, hφ, hg_conv, g.continuous, hloc,
    tendstoLocallyUniformly_iff_forall_isCompact.1 hloc,
    fun x hdg hdk ↦ tendsto_gradient_of_tendstoLocallyUniformly hu_sub hloc hdk hdg,
    ae_tendsto_gradient_of_tendsto hu_sub hpt,
    fun ρ hρ ↦ ae_tendsto_gradient_of_absolutelyContinuous hρ hu_sub hpt⟩

end SequentialCompactness

/-! ### 5. Non-vacuity witness and sharpness counterexamples -/

section Witnesses

/-- For every `c ≥ 0` on a real normed space `E`, the smoothed norm `x ↦ √(‖x‖ ^ 2 + c)` is convex
on `univ`. -/
theorem convexOn_sqrt_norm_sq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ univ (fun x : E ↦ √(‖x‖ ^ 2 + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcs : a * b * (‖x‖ * ‖y‖ + c) ≤ a * b * (√(‖x‖ ^ 2 + c) * √(‖y‖ ^ 2 + c)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq : (‖x‖ * ‖y‖ + c) ^ 2 ≤ (√(‖x‖ ^ 2 + c) * √(‖y‖ ^ 2 + c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ * √c - ‖y‖ * √c)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq_le : ‖a • x + b • y‖ ^ 2 + c ≤ (a * √(‖x‖ ^ 2 + c) + b * √(‖y‖ ^ 2 + c)) ^ 2 := by
    have hnorm_sq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hcab : c = (a + b) ^ 2 * c := by rw [hab, one_pow, one_mul]
    calc ‖a • x + b • y‖ ^ 2 + c
        ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 + (a + b) ^ 2 * c := by linarith
      _ = a ^ 2 * (‖x‖ ^ 2 + c) + b ^ 2 * (‖y‖ ^ 2 + c) + 2 * (a * b * (‖x‖ * ‖y‖ + c)) := by
          ring
      _ ≤ a ^ 2 * (‖x‖ ^ 2 + c) + b ^ 2 * (‖y‖ ^ 2 + c) +
            2 * (a * b * (√(‖x‖ ^ 2 + c) * √(‖y‖ ^ 2 + c))) := by linarith
      _ = (a * √(‖x‖ ^ 2 + c) + b * √(‖y‖ ^ 2 + c)) ^ 2 := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsq_le⟩

/-- The smoothed norms `u n x = √(‖x‖ ^ 2 + (n + 1 : ℝ)⁻¹)` converge uniformly (hence locally
uniformly) to `‖·‖` on any normed additive commutative group `E`. -/
theorem tendstoLocallyUniformly_sqrt_norm_sq_add_inv {E : Type*} [NormedAddCommGroup E] :
    TendstoLocallyUniformly (fun (n : ℕ) (x : E) ↦ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))
      (fun x : E ↦ ‖x‖) atTop := by
  refine TendstoUniformly.tendstoLocallyUniformly ?_
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ √(((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    rw [← Real.sqrt_zero]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
  have hge : ‖x‖ ≤ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := by
    have hsq : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ :=
      le_add_of_nonneg_right (by positivity)
    simpa [Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq
  have hle : √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ≤ ‖x‖ + √(((n : ℝ) + 1)⁻¹) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (by positivity)]
    have hmul : 0 ≤ 2 * ‖x‖ * √(((n : ℝ) + 1)⁻¹) := by positivity
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hge)]
  linarith

/-- On any real Hilbert space `E`, for every `x ≠ 0` the gradients of the smooth convex functions
`y ↦ √(‖y‖ ^ 2 + (n + 1 : ℝ)⁻¹)` at `x` converge to `‖x‖⁻¹ • x`. -/
theorem tendsto_gradient_sqrt_norm_sq_add_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ gradient (fun y : E ↦ √(‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) x) atTop
      (𝓝 (‖x‖⁻¹ • x)) := by
  have hgrad : ∀ n : ℕ, gradient (fun y : E ↦ √(‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) x =
      (√(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))⁻¹ • x := fun n ↦ by
    have hpos : 0 < ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ := by positivity
    have hsq : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ((2 : ℝ) • x) x := by
      have h0 := TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
      simp only [sub_zero] at h0
      rw [hasGradientAt_iff_hasFDerivAt] at h0 ⊢
      simpa using h0.add_const (((n : ℝ) + 1)⁻¹)
    have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp_hasGradientAt (g := fun y : E ↦
      ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) hsq
    have hsc : 1 / (2 * √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) * 2 =
        (√(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))⁻¹ := by
      have hs : √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp [hs]
    simpa only [Function.comp_def, smul_smul, hsc] using hcomp.gradient
  simp_rw [hgrad]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hinv : Tendsto (fun n : ℕ ↦ (√(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))⁻¹) atTop (𝓝 ‖x‖⁻¹) := by
    refine Tendsto.inv₀ ?_ hx_pos.ne'
    have h0 : Tendsto (fun n : ℕ ↦ ‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (‖x‖ ^ 2 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h0
    have h1 : Tendsto (fun n : ℕ ↦ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 √(‖x‖ ^ 2)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
    rwa [Real.sqrt_sq hx_pos.le] at h1
  exact hinv.smul_const x

/-- Active `[Nontrivial]` witness for quantitative convex compactness: on any nontrivial
finite-dimensional real inner product space `E`, the smooth convex sequence
`u n x = √(‖x‖ ^ 2 + (n + 1 : ℝ)⁻¹)` satisfies all hypotheses of
`ConvexOn.exists_subseq_tendstoLocallyUniformly`, converges locally uniformly to `‖·‖`, and at some
nonzero point `x ≠ 0` its gradients converge to the unit vector `‖x‖⁻¹ • x`. -/
theorem exists_nonzero_tendsto_gradient_sqrt_norm_sq_add_inv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] :
    (∀ n : ℕ, ConvexOn ℝ univ (fun x : E ↦ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))) ∧
    (∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ n : ℕ,
      ∫ x in ball (0 : E) R, |√(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)| ∂volume ≤ A) ∧
    TendstoLocallyUniformly (fun (n : ℕ) (x : E) ↦ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹))
      (fun x : E ↦ ‖x‖) atTop ∧
    ∃ x : E, x ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ gradient (fun y : E ↦ √(‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) x) atTop
        (𝓝 (‖x‖⁻¹ • x)) := by
  refine ⟨fun n ↦ convexOn_sqrt_norm_sq_add (by positivity), fun R hR ↦ ?_,
    tendstoLocallyUniformly_sqrt_norm_sq_add_inv, ?_⟩
  · refine ⟨volume.real (ball (0 : E) R) * (R + 1), fun n ↦ ?_⟩
    have hconv : ConvexOn ℝ univ (fun x : E ↦ √(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) :=
      convexOn_sqrt_norm_sq_add (by positivity)
    have hpt : ∀ x ∈ ball (0 : E) R, |√(‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)| ≤ R + 1 := fun x hx ↦ by
      rw [mem_ball_zero_iff] at hx
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [norm_nonneg x]
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on (hconv.integrableOn_abs_ball 0 R)
        (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball hpt
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨x, hx, tendsto_gradient_sqrt_norm_sq_add_inv hx⟩

/-- **Sharpness of local `L¹` boundedness.** The constant convex functions `u n x = (n : ℝ)` on any
type `E` with a real module structure admit no subsequence converging at any point `x₀ : E`. -/
theorem not_exists_subseq_tendsto_natCast {E : Type*} [AddCommMonoid E] [Module ℝ E] (x₀ : E) :
    (∀ n : ℕ, ConvexOn ℝ (univ : Set E) (fun _ ↦ (n : ℝ))) ∧
    ¬ ∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧
      Tendsto (fun k ↦ (fun _ : E ↦ ((φ k : ℕ) : ℝ)) x₀) atTop (𝓝 L) := by
  refine ⟨fun n ↦ convexOn_const (n : ℝ) convex_univ, ?_⟩
  rintro ⟨φ, L, hφ, hlim⟩
  have htop : Tendsto (fun k ↦ ((φ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  exact not_tendsto_nhds_of_tendsto_atTop htop L hlim

/-- **Sharpness of limit differentiability.** The smooth convex functions
`u n x = √((x + (n + 1 : ℝ)⁻¹) ^ 2 + ((n + 1 : ℝ)⁻¹) ^ 4)` on `ℝ` converge uniformly to the convex
function `abs`, and every `u n` is differentiable everywhere, yet `abs` is not differentiable at
`0` and `deriv (u n) 0 → 1 ≠ 0 = deriv abs 0`. -/
theorem exists_smooth_tendstoUniformly_abs_deriv_zero_tendsto_one :
    let u : ℕ → ℝ → ℝ := fun n x ↦ √((x + ((n : ℝ) + 1)⁻¹) ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 4)
    (∀ n, ConvexOn ℝ univ (u n)) ∧
    (∀ n, Differentiable ℝ (u n)) ∧
    ConvexOn ℝ univ (abs : ℝ → ℝ) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧
    TendstoUniformly u abs atTop ∧
    Tendsto (fun n ↦ deriv (u n) 0) atTop (𝓝 1) ∧
    deriv (abs : ℝ → ℝ) 0 = 0 := by
  intro u
  have hu_conv : ∀ n, ConvexOn ℝ univ (u n) := fun n ↦ by
    let T : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (((n : ℝ) + 1)⁻¹)
    have hc : ConvexOn ℝ univ (fun y : ℝ ↦ √(‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 4)) :=
      convexOn_sqrt_norm_sq_add (by positivity)
    have hcomp := hc.comp_affineMap T
    refine hcomp.congr fun x _ ↦ ?_
    simp [u, T, Real.norm_eq_abs, sq_abs]
  have hu_diff : ∀ n, Differentiable ℝ (u n) := fun n x ↦ by
    have hpos : 0 < (x + ((n : ℝ) + 1)⁻¹) ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 4 := by positivity
    have hpoly : DifferentiableAt ℝ (fun y : ℝ ↦ (y + ((n : ℝ) + 1)⁻¹) ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 4)
        x := by fun_prop
    exact hpoly.sqrt hpos.ne'
  have hunif : TendstoUniformly u abs atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsum0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using hinv0.add (hinv0.pow 2)
    filter_upwards [hsum0.eventually (gt_mem_nhds hε)] with n hn x
    set δ : ℝ := ((n : ℝ) + 1)⁻¹
    have hδ : 0 < δ := by positivity
    have hge : |x + δ| ≤ u n x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [pow_nonneg hδ.le 4])
    have hle : u n x ≤ |x + δ| + δ ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hexp : (|x + δ| + δ ^ 2) ^ 2 = (x + δ) ^ 2 + 2 * |x + δ| * δ ^ 2 + δ ^ 4 := by
        rw [add_sq, sq_abs]
        ring
      have hmul : 0 ≤ 2 * |x + δ| * δ ^ 2 := by positivity
      linarith
    have htri1 : |x + δ| - |x| ≤ δ := by
      have := abs_add_le x δ
      rw [abs_of_pos hδ] at this
      linarith
    have htri2 : |x| - |x + δ| ≤ δ := by
      have := abs_add_le (x + δ) (-δ)
      rw [add_neg_cancel_right, abs_neg, abs_of_pos hδ] at this
      linarith
    have habs : |u n x - abs x| ≤ δ + δ ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact habs.trans_lt hn
  have hderiv : Tendsto (fun n ↦ deriv (u n) 0) atTop (𝓝 1) := by
    have hd_eq : ∀ n, deriv (u n) 0 = (√(1 + ((n : ℝ) + 1)⁻¹ ^ 2))⁻¹ := fun n ↦ by
      set δ : ℝ := ((n : ℝ) + 1)⁻¹
      have hδ : 0 < δ := by positivity
      have hpos : 0 < (0 + δ) ^ 2 + δ ^ 4 := by positivity
      have hinner : HasDerivAt (fun y : ℝ ↦ (y + δ) ^ 2 + δ ^ 4) (2 * δ) 0 := by
        have h1 := (((hasDerivAt_id (0 : ℝ)).add_const δ).pow 2).add_const (δ ^ 4)
        simpa [mul_one, zero_add] using h1
      have hsqd := hinner.sqrt hpos.ne'
      rw [hsqd.deriv]
      have hsqrt_eq : √((0 + δ) ^ 2 + δ ^ 4) = δ * √(1 + δ ^ 2) := by
        rw [show (0 + δ) ^ 2 + δ ^ 4 = δ ^ 2 * (1 + δ ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
      rw [hsqrt_eq]
      have hs : √(1 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      field_simp [hδ.ne', hs]
    simp_rw [hd_eq]
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv0.pow 2)
    have hsq1 : Tendsto (fun n : ℕ ↦ √(1 + ((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 1) := by
      have hc : Tendsto (fun n : ℕ ↦ √(1 + ((n : ℝ) + 1)⁻¹ ^ 2)) atTop (𝓝 √1) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h1
      rwa [Real.sqrt_one] at hc
    simpa using hsq1.inv₀ one_ne_zero
  exact ⟨hu_conv, hu_diff, convexOn_univ_norm, not_differentiableAt_abs_zero, hunif, hderiv,
    deriv_abs_zero⟩

end Witnesses

end ConvexOn
