/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# One-Dimensional Laplace–Gaussian Dirac Localization on Polytopes and Rays

Reusable one-dimensional Laplace–Gaussian approximate-identity and Dirac-localization theorems as
the inverse-Planck / imaginary-time parameter `s → +∞`, designed to handle both smooth interior
amplitudes and integrable endpoint power singularities as well as unbounded rays `[a, ∞)`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Scaled 1D Gaussian Kernel and Full-Line Integrals**: the scaled Gaussian kernel
   `scaledGaussianKernel1D α s m x = √s * exp (-α * s * (x - m)²)` is nonnegative (strictly
   positive for `s > 0`) and integrates over `ℝ` to `√(π / α)` for all `s > 0`, `α ∈ ℝ`, and
   centers `m ∈ ℝ`, with integrability whenever `α > 0` and `s > 0`.
2. **Master Localization Theorem with Uniform Interior Core and Integrable Tail**: for any
   measurable set `S ⊆ ℝ` containing `Metric.ball m δ` (`δ > 0`), if `K s x` factors on
   `Metric.ball m δ` as `√s * exp (-α * s * (x - m)²) * F_fam s x` with `F_fam → F` uniformly on
   `Metric.ball m δ`, `F` continuous at `m` and integrable (or bounded) on `Metric.ball m δ`, while
   on `S \ Metric.ball m δ` one has `|K s x| ≤ (1 + √s) * exp (-c * s) * G x` for some `c > 0` and
   `G` integrable on `S \ Metric.ball m δ`, then `K s` is eventually integrable on `S` and
   `∫_{x ∈ S} K s x → √(π / α) * F m` as `s → +∞`.
3. **Neighborhood, Compact-Interval, Half-Line, and `α = 1/2, 1` Corollaries**: clean
   specializations to pure Gaussian kernels against integrable or Gaussian-weighted amplitudes `ψ`
   on general neighborhoods `S ∈ 𝓝 m`, compact intervals `[a, b]` (`a < m < b`), and half-lines
   `[a, ∞)` (`a < m`), including explicit `√(2π)` (`α = 1 / 2`) and `√π` (`α = 1`) formulas.
4. **Exterior Vanishing and Explicit Benchmarks**: when `S` is separated from `m` (in particular
   when `m ∉ [a, b]` or `m < a`), the scaled Gaussian integral decays to `0`, paired with explicit
   interior nonvanishing and exterior vanishing benchmarks on `ℝ`.

## Main definitions

* `MeasureTheory.scaledGaussianKernel1D`: the scaled 1D Gaussian kernel
  `√s * exp (-α * s * (x - m)²)`.

## Main results

* `MeasureTheory.integrable_exp_neg_mul_sub_sq`, `MeasureTheory.integral_exp_neg_mul_sub_sq`,
  `MeasureTheory.integrable_scaledGaussianKernel1D`,
  `MeasureTheory.integral_scaledGaussianKernel1D`,
  `MeasureTheory.integral_sqrt_mul_exp_neg_mul_sub_sq`: integrability and full-line integral
  identities for shifted and scaled 1D Gaussians.
* `MeasureTheory.eventually_integrableOn_gaussian_localization_of_bounded`,
  `MeasureTheory.tendsto_setIntegral_gaussian_localization_of_bounded`,
  `MeasureTheory.eventually_integrableOn_gaussian_localization`,
  `MeasureTheory.tendsto_setIntegral_gaussian_localization`: master localization theorems with
  uniform interior core and integrable tail.
* `MeasureTheory.tendsto_setIntegral_gaussian_mul_of_exp_sq_integrable`,
  `MeasureTheory.tendsto_setIntegral_gaussian_mul`,
  `MeasureTheory.tendsto_integral_Icc_gaussian_mul`,
  `MeasureTheory.tendsto_intervalIntegral_gaussian_mul`,
  `MeasureTheory.tendsto_intervalIntegral_gaussian_mul_of_continuousOn`,
  `MeasureTheory.tendsto_integral_Ici_gaussian_mul_of_exp_sq_integrable`,
  `MeasureTheory.tendsto_integral_Ici_gaussian_mul`,
  `MeasureTheory.tendsto_intervalIntegral_gaussian_half_mul`,
  `MeasureTheory.tendsto_intervalIntegral_gaussian_one_mul`: corollaries on neighborhoods, compact
  intervals, and half-lines.
* `MeasureTheory.tendsto_setIntegral_gaussian_mul_eq_zero_of_disjoint_ball`,
  `MeasureTheory.tendsto_intervalIntegral_gaussian_mul_eq_zero_of_notMem`,
  `MeasureTheory.tendsto_integral_Ici_gaussian_mul_eq_zero_of_lt`,
  `MeasureTheory.gaussian_localization_interior_ne_zero`: exterior exponential vanishing and
  interior nonvanishing.

## References

* R. Wong, *Asymptotic Approximations of Integrals*, Society for Industrial and Applied Mathematics,
  Philadelphia, PA, 2001, `doi:10.1137/1.9780898719260`, `ISBN 978-0-89871-497-5`.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, John Wiley & Sons,
  New York, 1984.
* Gabriel Matos, Bruno Mera, José M. Mourão, Paulo D. Mourão, João P. Nunes, *Laughlin States
  Change Under Large Geometry Deformations and Imaginary Time Hamiltonian Dynamics*,
  arXiv:2107.11360 (2021) (source licensed under CC BY 4.0).

## Tags

Gaussian kernel, Laplace method, Dirac localization, dominated convergence, set integral
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace MeasureTheory

/-! ### Section 1: Scaled 1D Gaussian Kernel and Full-Line Integral Identities -/

section CoreGaussian

/-- The scaled 1D Gaussian localization kernel `√s * exp (-α * s * (x - m)²)` centered at `m`. -/
@[expose]
def scaledGaussianKernel1D (α s m x : ℝ) : ℝ :=
  Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2)

/-- Unfolding identity for `scaledGaussianKernel1D`. -/
theorem scaledGaussianKernel1D_def (α s m x : ℝ) :
    scaledGaussianKernel1D α s m x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) := rfl

/-- Vanishing of `scaledGaussianKernel1D` at zero scale `s = 0`. -/
@[simp, grind =]
theorem scaledGaussianKernel1D_zero_scale (α m x : ℝ) :
    scaledGaussianKernel1D α 0 m x = 0 := by
  simp [scaledGaussianKernel1D_def]

/-- Evaluation of `scaledGaussianKernel1D` at its center `x = m`. -/
@[simp, grind =]
theorem scaledGaussianKernel1D_at_center (α s m : ℝ) :
    scaledGaussianKernel1D α s m m = Real.sqrt s := by
  simp [scaledGaussianKernel1D_def]

/-- Nonnegativity of `scaledGaussianKernel1D` for all real parameters. -/
theorem scaledGaussianKernel1D_nonneg (α s m x : ℝ) :
    0 ≤ scaledGaussianKernel1D α s m x :=
  mul_nonneg (Real.sqrt_nonneg s) (Real.exp_nonneg _)

/-- Strict positivity of `scaledGaussianKernel1D` whenever `0 < s`. -/
theorem scaledGaussianKernel1D_pos {s : ℝ} (hs : 0 < s) (α m x : ℝ) :
    0 < scaledGaussianKernel1D α s m x :=
  mul_pos (Real.sqrt_pos.mpr hs) (Real.exp_pos _)

/-- Integrability of the shifted Gaussian `x ↦ exp (-α * (x - m)²)` on `ℝ` for `0 < α`. -/
theorem integrable_exp_neg_mul_sub_sq {α : ℝ} (hα : 0 < α) (m : ℝ) :
    Integrable fun x : ℝ ↦ Real.exp (-α * (x - m) ^ 2) :=
  (integrable_exp_neg_mul_sq hα).comp_sub_right m

/-- Full-line integral of a shifted Gaussian: `∫ x : ℝ, exp (-α * (x - m)²) = √(π / α)`. -/
theorem integral_exp_neg_mul_sub_sq (α m : ℝ) :
    (∫ x : ℝ, Real.exp (-α * (x - m) ^ 2)) = Real.sqrt (Real.pi / α) := by
  rw [integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-α * y ^ 2)) m, integral_gaussian α]

/-- Integrability of `scaledGaussianKernel1D α s m` on `ℝ` for `0 < α` and `0 < s`. -/
theorem integrable_scaledGaussianKernel1D {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (m : ℝ) :
    Integrable (scaledGaussianKernel1D α s m) := by
  have heq : scaledGaussianKernel1D α s m =
      fun x : ℝ ↦ Real.sqrt s * Real.exp (-(α * s) * (x - m) ^ 2) := by
    funext x; rw [scaledGaussianKernel1D_def, neg_mul, neg_mul, mul_assoc]
  rw [heq]
  exact (integrable_exp_neg_mul_sub_sq (mul_pos hα hs) m).const_mul (Real.sqrt s)

/-- Full-line integral of the scaled Gaussian kernel: for `0 < s` and any `α, m ∈ ℝ`,
`∫ x : ℝ, √s * exp (-α * s * (x - m)²) = √(π / α)`. -/
theorem integral_sqrt_mul_exp_neg_mul_sub_sq {s : ℝ} (hs : 0 < s) (α m : ℝ) :
    (∫ x : ℝ, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2)) = Real.sqrt (Real.pi / α) := by
  have heq : (fun x : ℝ ↦ Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2)) =
      fun x : ℝ ↦ Real.sqrt s * Real.exp (-(α * s) * (x - m) ^ 2) := by
    funext x; rw [neg_mul, neg_mul, mul_assoc]
  rw [heq, integral_const_mul, integral_exp_neg_mul_sub_sq (α * s) m,
    ← Real.sqrt_mul hs.le]
  congr 1
  field_simp [hs.ne']

/-- Full-line integral of `scaledGaussianKernel1D α s m` for `0 < s`. -/
theorem integral_scaledGaussianKernel1D {s : ℝ} (hs : 0 < s) (α m : ℝ) :
    (∫ x : ℝ, scaledGaussianKernel1D α s m x) = Real.sqrt (Real.pi / α) :=
  integral_sqrt_mul_exp_neg_mul_sub_sq hs α m

end CoreGaussian

/-! ### Section 2: Master Gaussian Localization Theorem -/

section MasterLocalization

private theorem tendsto_sqrt_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ Real.sqrt s * Real.exp (-c * s)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s _
  rw [Real.sqrt_eq_rpow]

private theorem tendsto_one_add_sqrt_mul_exp_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ ↦ (1 + Real.sqrt s) * Real.exp (-c * s)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun s : ℝ ↦ Real.exp (-c * s)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc
  simpa [add_mul, one_mul] using h₀.add (tendsto_sqrt_mul_exp_neg_atTop hc)

private theorem mem_ball_add_div_iff {m δ r u : ℝ} (hr : 0 < r) :
    m + u / r ∈ ball m δ ↔ u ∈ Ioo (-δ * r) (δ * r) := by
  rw [Real.ball_eq_Ioo, mem_Ioo, mem_Ioo, sub_eq_add_neg, add_lt_add_iff_left,
    add_lt_add_iff_left, lt_div_iff₀ hr, div_lt_iff₀ hr]

private theorem sq_le_sub_sq_of_notMem_ball {m δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ∉ ball m δ) :
    δ ^ 2 ≤ (x - m) ^ 2 := by
  have hle : δ ≤ |x - m| := by
    simpa only [Real.dist_eq] using not_lt.mp (mt mem_ball.mpr hx)
  calc
    δ ^ 2 ≤ |x - m| ^ 2 := pow_le_pow_left₀ hδ hle 2
    _ = (x - m) ^ 2 := sq_abs (x - m)

private theorem abs_le_add_one_of_dist_lt_one {a b M : ℝ}
    (hdist : dist b a < 1) (hb : |b| ≤ M) : |a| ≤ M + 1 := by
  have hab : |a - b| < 1 := by
    rw [abs_sub_comm]
    simpa only [Real.dist_eq] using hdist
  linarith [abs_sub_abs_le_abs_sub a b]

private theorem indicator_rescaled_eq {α s m δ : ℝ} (hs : 0 < s) {K F_s : ℝ → ℝ}
    (hK : ∀ x ∈ ball m δ, K x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_s x)
    (u : ℝ) :
    (Ioo (-δ * Real.sqrt s) (δ * Real.sqrt s)).indicator
        (fun v ↦ Real.exp (-α * v ^ 2) * F_s (m + v / Real.sqrt s)) u =
      (Real.sqrt s)⁻¹ * (ball m δ).indicator K (m + u / Real.sqrt s) := by
  have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  by_cases hu : u ∈ Ioo (-δ * Real.sqrt s) (δ * Real.sqrt s)
  · have hmem : m + u / Real.sqrt s ∈ ball m δ := (mem_ball_add_div_iff hrs).mpr hu
    rw [indicator_of_mem hu, indicator_of_mem hmem, hK _ hmem]
    have hsq : -α * s * (m + u / Real.sqrt s - m) ^ 2 = -α * u ^ 2 := by
      have hsub : m + u / Real.sqrt s - m = u / Real.sqrt s := by ring
      rw [hsub, div_pow, Real.sq_sqrt hs.le]
      field_simp [hs.ne']
    rw [hsq]
    field_simp [hrs.ne']
  · have hnot : m + u / Real.sqrt s ∉ ball m δ := fun hm ↦ hu ((mem_ball_add_div_iff hrs).mp hm)
    rw [indicator_of_notMem hu, indicator_of_notMem hnot, mul_zero]

/-- Eventual integrability on `S` under the bounded-interior + integrable-tail Gaussian
localization hypotheses. -/
theorem eventually_integrableOn_gaussian_localization_of_bounded
    {α m δ c : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hball : ball m δ ⊆ S)
    {K F_fam : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hK_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (K s) (volume.restrict S))
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_bdd : ∃ M, ∀ x ∈ ball m δ, |F x| ≤ M)
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    ∀ᶠ s in atTop, IntegrableOn (K s) S := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hunif₁ : ∀ᶠ s in atTop, ∀ x ∈ ball m δ, dist (F x) (F_fam s x) < 1 :=
    (Metric.tendstoUniformlyOn_iff.mp hF_unif) 1 one_pos
  filter_upwards [eventually_gt_atTop (0 : ℝ), hK_meas, hK_ball, hunif₁, hK_tail] with
    s hs hmeas hk_b hdist hk_t
  rw [← union_sdiff_cancel hball, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hC : IntegrableOn (fun _ : ℝ ↦ Real.sqrt s * (max M 0 + 1) * Real.exp (|α| * s * δ ^ 2))
        (ball m δ) := integrableOn_const measure_ball_lt_top.ne
    refine hC.mono' (hmeas.mono_set hball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, hk_b x hx, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg (Real.exp_nonneg _)]
    have hFx : |F_fam s x| ≤ max M 0 + 1 :=
      abs_le_add_one_of_dist_lt_one (hdist x hx) ((hM x hx).trans (le_max_left M 0))
    have hexp : Real.exp (-α * s * (x - m) ^ 2) ≤ Real.exp (|α| * s * δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hxδ : |x - m| < δ := by simpa only [Real.dist_eq] using mem_ball.mp hx
      have hsq : (x - m) ^ 2 ≤ δ ^ 2 := by
        calc
          (x - m) ^ 2 = |x - m| ^ 2 := (sq_abs (x - m)).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxδ.le 2
      calc
        -α * s * (x - m) ^ 2 ≤ |α| * s * (x - m) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (neg_le_abs α) hs.le) (sq_nonneg (x - m))
        _ ≤ |α| * s * δ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (abs_nonneg α) hs.le)
    calc
      Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * |F_fam s x|
        ≤ Real.sqrt s * Real.exp (|α| * s * δ ^ 2) * (max M 0 + 1) := by gcongr
      _ = Real.sqrt s * (max M 0 + 1) * Real.exp (|α| * s * δ ^ 2) := by ring
  · refine (hG_int.const_mul ((1 + Real.sqrt s) * Real.exp (-c * s))).mono'
      (hmeas.mono_set sdiff_subset) ?_
    filter_upwards [ae_restrict_mem (hS.diff measurableSet_ball)] with x hx
    rw [Real.norm_eq_abs]
    exact hk_t x hx

private theorem tendsto_ball_integral_gaussian_localization_of_bounded
    {α m δ M : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {S : Set ℝ} (hball : ball m δ ⊆ S)
    {K F_fam : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hK_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (K s) (volume.restrict S))
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_cont : ContinuousAt F m)
    (hM : ∀ x ∈ ball m δ, |F x| ≤ M) :
    Tendsto (fun s ↦ ∫ x in ball m δ, K s x) atTop (𝓝 (Real.sqrt (Real.pi / α) * F m)) := by
  -- Step 1: Define the rescaled integrand `Φ s u` on `Ioo (-δ * √s) (δ * √s)`.
  let Φ : ℝ → ℝ → ℝ := fun s u ↦
    (Ioo (-δ * Real.sqrt s) (δ * Real.sqrt s)).indicator
      (fun v ↦ Real.exp (-α * v ^ 2) * F_fam s (m + v / Real.sqrt s)) u
  have hΦ_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (Φ s) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hK_meas, hK_ball] with s hs hmeas hk_b
    have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hind : AEStronglyMeasurable ((ball m δ).indicator (K s)) volume :=
      (aestronglyMeasurable_indicator_iff measurableSet_ball).mpr (hmeas.mono_set hball)
    have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ m + (Real.sqrt s)⁻¹ • u) volume volume :=
      (quasiMeasurePreserving_add_left volume m).comp
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hrs.ne'))
    have hcomp : AEStronglyMeasurable
        (fun u : ℝ ↦ (Real.sqrt s)⁻¹ * (ball m δ).indicator (K s) (m + u / Real.sqrt s))
        volume := by
      simpa [div_eq_inv_mul] using (hind.comp_quasiMeasurePreserving hqmp).const_mul (Real.sqrt s)⁻¹
    exact hcomp.congr (Eventually.of_forall fun u ↦ (indicator_rescaled_eq hs hk_b u).symm)
  -- Step 2: Establish the `s`-independent integrable Gaussian dominating bound for `Φ s`.
  have hΦ_bound : ∀ᶠ s in atTop, ∀ᵐ u ∂volume,
      ‖Φ s u‖ ≤ (max M 0 + 1) * Real.exp (-α * u ^ 2) := by
    have hunif₁ := (Metric.tendstoUniformlyOn_iff.mp hF_unif) 1 one_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ), hunif₁] with s hs hdist
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u ∈ Ioo (-δ * Real.sqrt s) (δ * Real.sqrt s)
    · have hmem : m + u / Real.sqrt s ∈ ball m δ :=
        (mem_ball_add_div_iff (Real.sqrt_pos.mpr hs)).mpr hu
      simp only [Φ, indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _)]
      have hFs : |F_fam s (m + u / Real.sqrt s)| ≤ max M 0 + 1 :=
        abs_le_add_one_of_dist_lt_one (hdist _ hmem) ((hM _ hmem).trans (le_max_left M 0))
      linarith [mul_le_mul_of_nonneg_left hFs (Real.exp_nonneg (-α * u ^ 2))]
    · simp only [Φ, indicator_of_notMem hu, norm_zero]
      positivity
  -- Step 3: Prove pointwise convergence `Φ s u → exp (-α * u ^ 2) * F m` and apply DCT.
  have hΦ_ptwise : ∀ᵐ u ∂volume,
      Tendsto (fun s ↦ Φ s u) atTop (𝓝 (Real.exp (-α * u ^ 2) * F m)) := by
    refine Eventually.of_forall fun u ↦ ?_
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun s ↦ (Real.sqrt_eq_rpow s).symm
    have hu_in : ∀ᶠ s in atTop, u ∈ Ioo (-δ * Real.sqrt s) (δ * Real.sqrt s) := by
      refine (hsqrt_top.eventually_gt_atTop (|u| / δ)).mono fun s hs ↦ ?_
      have hmul : |u| < Real.sqrt s * δ := (div_lt_iff₀ hδ).mp hs
      exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    have hshift : Tendsto (fun s : ℝ ↦ m + u / Real.sqrt s) atTop (𝓝 m) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
    have hFs_lim : Tendsto (fun s ↦ F_fam s (m + u / Real.sqrt s)) atTop (𝓝 (F m)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif_ε := (Metric.tendstoUniformlyOn_iff.mp hF_unif) (ε / 2) (half_pos hε)
      have hcont_ε := (Metric.tendsto_nhds.mp (hF_cont.tendsto.comp hshift)) (ε / 2) (half_pos hε)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hu_in, hunif_ε, hcont_ε] with s hs hu_s h₁ h₂
      have hmem : m + u / Real.sqrt s ∈ ball m δ :=
        (mem_ball_add_div_iff (Real.sqrt_pos.mpr hs)).mpr hu_s
      calc
        dist (F_fam s (m + u / Real.sqrt s)) (F m)
          ≤ dist (F_fam s (m + u / Real.sqrt s)) (F (m + u / Real.sqrt s)) +
              dist (F (m + u / Real.sqrt s)) (F m) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact h₁ _ hmem) h₂
        _ = ε := add_halves ε
    refine (hFs_lim.const_mul (Real.exp (-α * u ^ 2))).congr' ?_
    filter_upwards [hu_in] with s hu_s
    exact (indicator_of_mem hu_s
      (f := fun v ↦ Real.exp (-α * v ^ 2) * F_fam s (m + v / Real.sqrt s))).symm
  have hdom := tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ (max M 0 + 1) * Real.exp (-α * u ^ 2)) hΦ_meas hΦ_bound
    ((integrable_exp_neg_mul_sq hα).const_mul (max M 0 + 1)) hΦ_ptwise
  have hval : (∫ u : ℝ, Real.exp (-α * u ^ 2) * F m) = Real.sqrt (Real.pi / α) * F m := by
    rw [integral_mul_const, integral_gaussian α]
  rw [hval] at hdom
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hK_ball] with s hs hk_b
  have hrs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hcongr : (∫ u : ℝ, Φ s u) =
      (Real.sqrt s)⁻¹ * ∫ u : ℝ, (ball m δ).indicator (K s) (m + u / Real.sqrt s) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ indicator_rescaled_eq hs hk_b u)
  rw [hcongr,
    Measure.integral_comp_div (fun y ↦ (ball m δ).indicator (K s) (m + y)) (Real.sqrt s),
    abs_of_pos hrs, smul_eq_mul, inv_mul_cancel_left₀ hrs.ne',
    integral_add_left_eq_self ((ball m δ).indicator (K s)) m,
    integral_indicator measurableSet_ball]

private theorem tendsto_sdiff_ball_integral_zero
    {m δ c : ℝ} (hc : 0 < c) {S : Set ℝ} (hS : MeasurableSet S)
    {K : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hK_int : ∀ᶠ s in atTop, IntegrableOn (K s) S)
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    Tendsto (fun s ↦ ∫ x in S \ ball m δ, K s x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Tendsto
      (fun s : ℝ ↦ ((1 + Real.sqrt s) * Real.exp (-c * s)) * ∫ x in S \ ball m δ, G x)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_add_sqrt_mul_exp_neg_atTop hc).mul_const (∫ x in S \ ball m δ, G x)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [hK_int, hK_tail] with s hint hk_t
  calc
    ‖∫ x in S \ ball m δ, K s x‖
      ≤ ∫ x in S \ ball m δ, ‖K s x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in S \ ball m δ, ((1 + Real.sqrt s) * Real.exp (-c * s)) * G x := by
        refine setIntegral_mono_on (hint.mono_set sdiff_subset).norm
          (hG_int.const_mul _) (hS.diff measurableSet_ball) fun x hx ↦ ?_
        simpa only [Real.norm_eq_abs] using hk_t x hx
    _ = ((1 + Real.sqrt s) * Real.exp (-c * s)) * ∫ x in S \ ball m δ, G x :=
        integral_const_mul _ _

/-- **Master Gaussian Localization Theorem (bounded interior core)**: if `K s` behaves on
`Metric.ball m δ ⊆ S` (`δ > 0`, `0 < α`) as `√s * exp (-α * s * (x - m)²) * F_fam s x` with
`F_fam → F` uniformly on `Metric.ball m δ`, `ContinuousAt F m`, and `F` bounded on
`Metric.ball m δ`, while `|K s x| ≤ (1 + √s) * exp (-c * s) * G x` on `S \ Metric.ball m δ` for
`0 < c` and `IntegrableOn G (S \ Metric.ball m δ)`, then
`∫_{x ∈ S} K s x → √(π / α) * F m` as `s → +∞`. -/
theorem tendsto_setIntegral_gaussian_localization_of_bounded
    {α m δ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c)
    {S : Set ℝ} (hS : MeasurableSet S) (hball : ball m δ ⊆ S)
    {K F_fam : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hK_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (K s) (volume.restrict S))
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_cont : ContinuousAt F m)
    (hF_bdd : ∃ M, ∀ x ∈ ball m δ, |F x| ≤ M)
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    Tendsto (fun s ↦ ∫ x in S, K s x) atTop (𝓝 (Real.sqrt (Real.pi / α) * F m)) := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hK_int := eventually_integrableOn_gaussian_localization_of_bounded hS hball
    hK_meas hK_ball hF_unif ⟨M, hM⟩ hG_int hK_tail
  have hball_lim := tendsto_ball_integral_gaussian_localization_of_bounded hα hδ hball
    hK_meas hK_ball hF_unif hF_cont hM
  have htail_lim := tendsto_sdiff_ball_integral_zero hc hS hK_int hG_int hK_tail
  have hsum := hball_lim.add htail_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hK_int] with s hint
  rw [← setIntegral_union disjoint_sdiff_right (hS.diff measurableSet_ball)
    (hint.mono_set hball) (hint.mono_set sdiff_subset), union_sdiff_cancel hball]

private theorem exists_shrunk_bounded_core
    {α m δ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) {S : Set ℝ} (hS : MeasurableSet S)
    {K F_fam : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_cont : ContinuousAt F m)
    (hF_int : IntegrableOn F (ball m δ))
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    ∃ (δ₁ : ℝ) (G₁ : ℝ → ℝ),
      0 < δ₁ ∧ δ₁ ≤ δ ∧ (∃ M, ∀ x ∈ ball m δ₁, |F x| ≤ M) ∧
      IntegrableOn G₁ (S \ ball m δ₁) ∧
      (∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ₁,
        |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-min (α * δ₁ ^ 2) c * s) * G₁ x) := by
  -- Step 1: Choose `δ₁ ≤ δ` where `|F x| ≤ |F m| + 1` by continuity at `m`.
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hF_cont 1 one_pos
  set δ₁ : ℝ := min δ δ₀
  have hδ₁ : 0 < δ₁ := lt_min hδ hδ₀_pos
  set c₁ : ℝ := min (α * δ₁ ^ 2) c
  let G₁ : ℝ → ℝ :=
    (ball m δ \ ball m δ₁).indicator (fun x ↦ |F x| + 1) +
      (S \ ball m δ).indicator (fun x ↦ max (G x) 0)
  refine ⟨δ₁, G₁, hδ₁, min_le_left δ δ₀, ⟨|F m| + 1, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · exact abs_le_add_one_of_dist_lt_one
      (by rw [dist_comm]; exact hδ₀ (lt_of_lt_of_le (mem_ball.mp hx) (min_le_right δ δ₀))) le_rfl
  -- Step 2: Verify integrability of the combined dominating function `G₁` on `S \ ball m δ₁`.
  · have hF1 : IntegrableOn (fun x ↦ ‖F x‖ + 1) (ball m δ) :=
      IntegrableOn.add hF_int.norm (integrableOn_const measure_ball_lt_top.ne)
    have h₁ : Integrable ((ball m δ \ ball m δ₁).indicator fun x ↦ |F x| + 1) :=
      (integrable_indicator_iff (measurableSet_ball.diff measurableSet_ball)).mpr
        (by simpa only [Real.norm_eq_abs] using hF1.mono_set sdiff_subset)
    have h₂ : Integrable ((S \ ball m δ).indicator fun x ↦ max (G x) 0) :=
      (integrable_indicator_iff (hS.diff measurableSet_ball)).mpr hG_int.pos_part
    exact (h₁.add h₂).integrableOn
  -- Step 3: Bound `|K s x|` on the annulus `ball m δ \ ball m δ₁` and outer region `S \ ball m δ`.
  · have hunif₁ := (Metric.tendstoUniformlyOn_iff.mp hF_unif) 1 one_pos
    filter_upwards [eventually_gt_atTop (0 : ℝ), hK_ball, hunif₁, hK_tail] with
      s hs hk_b hdist hk_t x hx
    by_cases hxb : x ∈ ball m δ
    · have hring : x ∈ ball m δ \ ball m δ₁ := ⟨hxb, hx.2⟩
      have hnot : x ∉ S \ ball m δ := fun h ↦ h.2 hxb
      have hG₁_eq : G₁ x = |F x| + 1 := by
        simp [G₁, indicator_of_mem hring, indicator_of_notMem hnot]
      rw [hG₁_eq, hk_b x hxb, abs_mul, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg (Real.exp_nonneg _)]
      have hFs : |F_fam s x| ≤ |F x| + 1 :=
        abs_le_add_one_of_dist_lt_one (hdist x hxb) le_rfl
      have hsq : δ₁ ^ 2 ≤ (x - m) ^ 2 := sq_le_sub_sq_of_notMem_ball hδ₁.le hx.2
      have hexp : Real.exp (-α * s * (x - m) ^ 2) ≤ Real.exp (-c₁ * s) := by
        apply Real.exp_le_exp.mpr
        have h1 : c₁ * s ≤ (α * δ₁ ^ 2) * s :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
        have h2 : (α * δ₁ ^ 2) * s ≤ α * s * (x - m) ^ 2 := by
          calc
            (α * δ₁ ^ 2) * s = (α * s) * δ₁ ^ 2 := by ring
            _ ≤ (α * s) * (x - m) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (mul_nonneg hα.le hs.le)
        linarith
      have hsqrt_le : Real.sqrt s ≤ 1 + Real.sqrt s := by linarith
      gcongr
    · have hout : x ∈ S \ ball m δ := ⟨hx.1, hxb⟩
      have hnot : x ∉ ball m δ \ ball m δ₁ := fun h ↦ hxb h.1
      have hG₁_eq : G₁ x = max (G x) 0 := by
        simp [G₁, indicator_of_notMem hnot, indicator_of_mem hout]
      have hGx_nn : 0 ≤ G x := by
        have hpos_f : 0 < (1 + Real.sqrt s) * Real.exp (-c * s) := by positivity
        exact nonneg_of_mul_nonneg_right ((abs_nonneg (K s x)).trans (hk_t x hout)) hpos_f
      rw [hG₁_eq, max_eq_left hGx_nn]
      refine (hk_t x hout).trans ?_
      have hexp : Real.exp (-c * s) ≤ Real.exp (-c₁ * s) := by
        apply Real.exp_le_exp.mpr
        have hc₁_s : c₁ * s ≤ c * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by positivity)) hGx_nn

/-- Eventual integrability on `S` under the `L¹`-interior + integrable-tail Gaussian localization
hypotheses (allowing integrable singularities in `F` away from `m`). -/
theorem eventually_integrableOn_gaussian_localization
    {α m δ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) {S : Set ℝ} (hS : MeasurableSet S)
    (hball : ball m δ ⊆ S) {K F_fam : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hK_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (K s) (volume.restrict S))
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_cont : ContinuousAt F m)
    (hF_int : IntegrableOn F (ball m δ))
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    ∀ᶠ s in atTop, IntegrableOn (K s) S := by
  obtain ⟨δ₁, G₁, _, hle, hF_bdd₁, hG₁_int, htail₁⟩ :=
    exists_shrunk_bounded_core hα hδ hS hK_ball hF_unif hF_cont hF_int hG_int hK_tail
  have hsub₁ : ball m δ₁ ⊆ ball m δ := ball_subset_ball hle
  exact eventually_integrableOn_gaussian_localization_of_bounded hS (hsub₁.trans hball)
    hK_meas (hK_ball.mono fun s hs x hx ↦ hs x (hsub₁ hx)) (hF_unif.mono hsub₁)
    hF_bdd₁ hG₁_int htail₁

/-- **Master Gaussian Localization Theorem (`L¹` interior + integrable tail)**: for any measurable
set `S ⊆ ℝ` containing `Metric.ball m δ` (`δ > 0`, `0 < α`, `0 < c`), if `K s` decomposes on
`Metric.ball m δ` as `√s * exp (-α * s * (x - m)²) * F_fam s x` with `F_fam → F` uniformly on
`Metric.ball m δ`, `ContinuousAt F m`, and `IntegrableOn F (Metric.ball m δ)`, and satisfies
`|K s x| ≤ (1 + √s) * exp (-c * s) * G x` on `S \ Metric.ball m δ` for `IntegrableOn G
(S \ Metric.ball m δ)`, then `∫_{x ∈ S} K s x → √(π / α) * F m` as `s → +∞`. -/
theorem tendsto_setIntegral_gaussian_localization
    {α m δ c : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hc : 0 < c)
    {S : Set ℝ} (hS : MeasurableSet S) (hball : ball m δ ⊆ S)
    {K F_fam : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hK_meas : ∀ᶠ s in atTop, AEStronglyMeasurable (K s) (volume.restrict S))
    (hK_ball : ∀ᶠ s in atTop, ∀ x ∈ ball m δ,
      K s x = Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * F_fam s x)
    (hF_unif : TendstoUniformlyOn F_fam F atTop (ball m δ))
    (hF_cont : ContinuousAt F m)
    (hF_int : IntegrableOn F (ball m δ))
    (hG_int : IntegrableOn G (S \ ball m δ))
    (hK_tail : ∀ᶠ s in atTop, ∀ x ∈ S \ ball m δ,
      |K s x| ≤ (1 + Real.sqrt s) * Real.exp (-c * s) * G x) :
    Tendsto (fun s ↦ ∫ x in S, K s x) atTop (𝓝 (Real.sqrt (Real.pi / α) * F m)) := by
  obtain ⟨δ₁, G₁, hδ₁, hle, hF_bdd₁, hG₁_int, htail₁⟩ :=
    exists_shrunk_bounded_core hα hδ hS hK_ball hF_unif hF_cont hF_int hG_int hK_tail
  have hsub₁ : ball m δ₁ ⊆ ball m δ := ball_subset_ball hle
  exact tendsto_setIntegral_gaussian_localization_of_bounded hα hδ₁
    (lt_min (by positivity) hc) hS (hsub₁.trans hball)
    hK_meas (hK_ball.mono fun s hs x hx ↦ hs x (hsub₁ hx)) (hF_unif.mono hsub₁)
    hF_cont hF_bdd₁ hG₁_int htail₁

end MasterLocalization

/-! ### Section 3: Corollaries on Neighborhoods, Compact Intervals, and Half-Lines -/

section IntervalAndRayCorollaries

/-- Pure Gaussian localization on any measurable neighborhood `S ∈ 𝓝 m` against a function `ψ`
continuous at `m` such that `x ↦ exp (-β * (x - m)²) * ψ x` is integrable on `S` (allowing
polynomial or sub-Gaussian growth on unbounded domains). -/
theorem tendsto_setIntegral_gaussian_mul_of_exp_sq_integrable
    {α β m : ℝ} (hα : 0 < α) {S : Set ℝ} (hS : MeasurableSet S) (hm : S ∈ 𝓝 m)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ m)
    (hψ_int : IntegrableOn (fun x ↦ Real.exp (-β * (x - m) ^ 2) * ψ x) S) :
    Tendsto (fun s ↦ ∫ x in S, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) := by
  -- Step 1: Extract `ball m δ ⊆ S` and establish measurability and `L¹` integrability on it.
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hm
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict S) := by
    have hcont_pos : Continuous (fun x : ℝ ↦ Real.exp (β * (x - m) ^ 2)) := by fun_prop
    have hprod := hcont_pos.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable
    refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
    change Real.exp (β * (x - m) ^ 2) * (Real.exp (-β * (x - m) ^ 2) * ψ x) = ψ x
    rw [← mul_assoc, ← Real.exp_add]
    simp
  have hψ_ball_int : IntegrableOn ψ (ball m δ) := by
    have hcont_pos : ContinuousOn (fun x : ℝ ↦ Real.exp (β * (x - m) ^ 2)) (closedBall m δ) := by
      fun_prop
    obtain ⟨B, hB⟩ := isCompact_closedBall m δ |>.exists_bound_of_continuousOn hcont_pos
    refine ((hψ_int.mono_set hball).norm.const_mul B).mono' (hψ_meas.mono_set hball) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hxc : x ∈ closedBall m δ := ball_subset_closedBall hx
    have hid : ψ x = Real.exp (β * (x - m) ^ 2) * (Real.exp (-β * (x - m) ^ 2) * ψ x) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    calc
      ‖ψ x‖ = ‖Real.exp (β * (x - m) ^ 2)‖ * ‖Real.exp (-β * (x - m) ^ 2) * ψ x‖ := by
        rw [← norm_mul, ← hid]
      _ ≤ B * ‖Real.exp (-β * (x - m) ^ 2) * ψ x‖ :=
        mul_le_mul_of_nonneg_right (hB x hxc) (norm_nonneg _)
  -- Step 2: Apply the master localization theorem with `G x = exp (-β * (x - m)^2) * |ψ x|`.
  refine tendsto_setIntegral_gaussian_localization hα hδ
    (by positivity : 0 < α * δ ^ 2 / 2) hS hball
    (Eventually.of_forall fun s ↦ ?_) (Eventually.of_forall fun _ _ _ ↦ rfl)
    (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by
      simpa using hε)
    hψ_cont hψ_ball_int ((hψ_int.mono_set sdiff_subset).norm) ?_
  · have hg_cont : Continuous (fun x : ℝ ↦ Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2)) := by
      fun_prop
    exact hg_cont.aestronglyMeasurable.mul hψ_meas
  · filter_upwards [eventually_ge_atTop (max 0 (2 * |β| / α))] with s hs x hx
    have hsq : δ ^ 2 ≤ (x - m) ^ 2 := sq_le_sub_sq_of_notMem_ball hδ.le hx.2
    have hs₀ : 0 ≤ s := le_trans (le_max_left _ _) hs
    have hsβ : 2 * |β| ≤ s * α := (div_le_iff₀ hα).mp (le_trans (le_max_right _ _) hs)
    have hexp_ineq : -α * s * (x - m) ^ 2 ≤
        -(α * δ ^ 2 / 2) * s + (-β * (x - m) ^ 2) := by
      have h₁ : 0 ≤ (α * s / 2 - β) * (x - m) ^ 2 :=
        mul_nonneg (by linarith [le_abs_self β, hsβ]) (sq_nonneg _)
      have h₂ : (α * s / 2) * δ ^ 2 ≤ (α * s / 2) * (x - m) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg s),
      abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hsqrt_le : Real.sqrt s ≤ 1 + Real.sqrt s := by linarith
    have hexp_le : Real.exp (-α * s * (x - m) ^ 2) ≤
        Real.exp (-(α * δ ^ 2 / 2) * s + (-β * (x - m) ^ 2)) :=
      Real.exp_le_exp.mpr hexp_ineq
    calc
      Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * |ψ x|
        ≤ (1 + Real.sqrt s) *
            Real.exp (-(α * δ ^ 2 / 2) * s + (-β * (x - m) ^ 2)) * |ψ x| := by
          gcongr
      _ = (1 + Real.sqrt s) * Real.exp (-(α * δ ^ 2 / 2) * s) *
            (Real.exp (-β * (x - m) ^ 2) * |ψ x|) := by
          rw [Real.exp_add]; ring

/-- Pure Gaussian localization on any measurable neighborhood `S ∈ 𝓝 m` for `IntegrableOn ψ S` and
`ContinuousAt ψ m`. -/
theorem tendsto_setIntegral_gaussian_mul
    {α m : ℝ} (hα : 0 < α) {S : Set ℝ} (hS : MeasurableSet S) (hm : S ∈ 𝓝 m)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ S) :
    Tendsto (fun s ↦ ∫ x in S, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) := by
  refine tendsto_setIntegral_gaussian_mul_of_exp_sq_integrable (β := 0) hα hS hm hψ_cont ?_
  simpa using hψ_int

/-- Gaussian localization over a compact interval `Set.Icc a b` when `a < m < b`. -/
theorem tendsto_integral_Icc_gaussian_mul
    {a b α m : ℝ} (ham : a < m) (hmb : m < b) (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in Icc a b, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) :=
  tendsto_setIntegral_gaussian_mul hα measurableSet_Icc (Icc_mem_nhds ham hmb) hψ_cont hψ_int

/-- Gaussian localization for `intervalIntegral` `∫ x in a..b` when `a < m < b`, `0 < α`,
`ContinuousAt ψ m`, and `IntegrableOn ψ (Icc a b)`. -/
theorem tendsto_intervalIntegral_gaussian_mul
    {a b α m : ℝ} (ham : a < m) (hmb : m < b) (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in a..b, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) := by
  have hab : a ≤ b := (ham.trans hmb).le
  refine (tendsto_integral_Icc_gaussian_mul ham hmb hα hψ_cont hψ_int).congr fun s ↦ ?_
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Gaussian localization for `intervalIntegral` `∫ x in a..b` when `a < m < b`, `0 < α`, and
`ContinuousOn ψ (Icc a b)`. -/
theorem tendsto_intervalIntegral_gaussian_mul_of_continuousOn
    {a b α m : ℝ} (ham : a < m) (hmb : m < b) (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in a..b, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) :=
  tendsto_intervalIntegral_gaussian_mul ham hmb hα
    (hψ.continuousAt (Icc_mem_nhds ham hmb)) (hψ.integrableOn_Icc)

/-- Gaussian localization on the half-line `Set.Ici a` when `a < m`, `0 < α`, and
`x ↦ exp (-β * (x - m)²) * ψ x` is integrable on `Set.Ici a`. -/
theorem tendsto_integral_Ici_gaussian_mul_of_exp_sq_integrable
    {a α β m : ℝ} (ham : a < m) (hα : 0 < α) {ψ : ℝ → ℝ} (hψ_cont : ContinuousAt ψ m)
    (hψ_int : IntegrableOn (fun x ↦ Real.exp (-β * (x - m) ^ 2) * ψ x) (Ici a)) :
    Tendsto (fun s ↦ ∫ x in Ici a, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) :=
  tendsto_setIntegral_gaussian_mul_of_exp_sq_integrable hα measurableSet_Ici (Ici_mem_nhds ham)
    hψ_cont hψ_int

/-- Gaussian localization on the half-line `Set.Ici a` when `a < m`, `0 < α`, `ContinuousAt ψ m`,
and `IntegrableOn ψ (Set.Ici a)`. -/
theorem tendsto_integral_Ici_gaussian_mul
    {a α m : ℝ} (ham : a < m) (hα : 0 < α) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ (Ici a)) :
    Tendsto (fun s ↦ ∫ x in Ici a, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (Real.pi / α) * ψ m)) :=
  tendsto_setIntegral_gaussian_mul hα measurableSet_Ici (Ici_mem_nhds ham) hψ_cont hψ_int

/-- Half-form specialization (`α = 1 / 2`) on `[a, b]` (`a < m < b`):
`∫_a^b √s * exp (-(s / 2) * (x - m)²) * ψ x dx → √(2π) * ψ m`. -/
theorem tendsto_intervalIntegral_gaussian_half_mul
    {a b m : ℝ} (ham : a < m) (hmb : m < b) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in a..b, Real.sqrt s * Real.exp (-(s / 2) * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt (2 * Real.pi) * ψ m)) := by
  have h := tendsto_intervalIntegral_gaussian_mul ham hmb (by norm_num : (0 : ℝ) < 1 / 2)
    hψ_cont hψ_int
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi] at h
  refine h.congr fun s ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  have hexp : -(1 / 2 : ℝ) * s * (x - m) ^ 2 = -(s / 2) * (x - m) ^ 2 := by ring
  rw [hexp]

/-- Squared-density specialization (`α = 1`) on `[a, b]` (`a < m < b`):
`∫_a^b √s * exp (-s * (x - m)²) * ψ x dx → √π * ψ m`. -/
theorem tendsto_intervalIntegral_gaussian_one_mul
    {a b m : ℝ} (ham : a < m) (hmb : m < b) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousAt ψ m) (hψ_int : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in a..b, Real.sqrt s * Real.exp (-s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 (Real.sqrt Real.pi * ψ m)) := by
  have h := tendsto_intervalIntegral_gaussian_mul ham hmb one_pos hψ_cont hψ_int
  rw [div_one] at h
  refine h.congr fun s ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
  simp

end IntervalAndRayCorollaries

/-! ### Section 4: Exterior Exponential Vanishing and Benchmarks -/

section ExteriorAndWitnesses

/-- Exponential vanishing on exterior domains: if `S` is disjoint from `Metric.ball m δ` (`δ > 0`),
`0 < α`, and `IntegrableOn ψ S`, then `∫_{x ∈ S} √s * exp (-α * s * (x - m)²) * ψ x → 0`. -/
theorem tendsto_setIntegral_gaussian_mul_eq_zero_of_disjoint_ball
    {α m δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {S : Set ℝ} (hS : MeasurableSet S)
    (hdisj : Disjoint S (ball m δ)) {ψ : ℝ → ℝ} (hψ_int : IntegrableOn ψ S) :
    Tendsto (fun s ↦ ∫ x in S, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hzero : Tendsto
      (fun s : ℝ ↦ (Real.sqrt s * Real.exp (-(α * δ ^ 2) * s)) * ∫ x in S, ‖ψ x‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_sqrt_mul_exp_neg_atTop (by positivity : 0 < α * δ ^ 2)).mul_const (∫ x in S, ‖ψ x‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hg_cont : Continuous (fun x : ℝ ↦ Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2)) := by
    fun_prop
  have hint_s : IntegrableOn (fun x ↦ Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x) S := by
    refine (hψ_int.norm.const_mul (Real.sqrt s)).mono'
      (hg_cont.aestronglyMeasurable.mul hψ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hS] with x _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg s),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-α * s * (x - m) ^ 2) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hnn : 0 ≤ α * s * (x - m) ^ 2 := by positivity
      linarith
    calc
      Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ‖ψ x‖
        ≤ Real.sqrt s * 1 * ‖ψ x‖ := by gcongr
      _ = Real.sqrt s * ‖ψ x‖ := by ring
  calc
    ‖∫ x in S, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x‖
      ≤ ∫ x in S, ‖Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, (Real.sqrt s * Real.exp (-(α * δ ^ 2) * s)) * ‖ψ x‖ := by
        refine setIntegral_mono_on hint_s.norm (hψ_int.norm.const_mul _) hS fun x hx ↦ ?_
        have hsq : δ ^ 2 ≤ (x - m) ^ 2 :=
          sq_le_sub_sq_of_notMem_ball hδ.le (disjoint_left.mp hdisj hx)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg s),
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hexp : Real.exp (-α * s * (x - m) ^ 2) ≤ Real.exp (-(α * δ ^ 2) * s) := by
          apply Real.exp_le_exp.mpr
          have hmul : (α * s) * δ ^ 2 ≤ (α * s) * (x - m) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        gcongr
    _ = (Real.sqrt s * Real.exp (-(α * δ ^ 2) * s)) * ∫ x in S, ‖ψ x‖ :=
        integral_const_mul _ _

/-- Exterior vanishing on `[a, b]` (`a ≤ b`): when `m ∉ Icc a b`,
`∫_a^b √s * exp (-α * s * (x - m)²) * ψ x dx → 0` for any `0 < α` and `IntegrableOn ψ (Icc a b)`. -/
theorem tendsto_intervalIntegral_gaussian_mul_eq_zero_of_notMem
    {a b α m : ℝ} (hab : a ≤ b) (hm : m ∉ Icc a b) (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ_int : IntegrableOn ψ (Icc a b)) :
    Tendsto (fun s ↦ ∫ x in a..b, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 0) := by
  have hcases : m < a ∨ b < m := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hm
    exact hm
  obtain ⟨δ, hδ, hdisj⟩ : ∃ δ > 0, Disjoint (Icc a b) (ball m δ) := by
    rcases hcases with hma | hbm
    · refine ⟨(a - m) / 2, by linarith, disjoint_left.mpr fun x hx hxb ↦ ?_⟩
      rw [Real.ball_eq_Ioo, mem_Ioo] at hxb
      linarith [hx.1]
    · refine ⟨(m - b) / 2, by linarith, disjoint_left.mpr fun x hx hxb ↦ ?_⟩
      rw [Real.ball_eq_Ioo, mem_Ioo] at hxb
      linarith [hx.2]
  refine (tendsto_setIntegral_gaussian_mul_eq_zero_of_disjoint_ball hα hδ measurableSet_Icc
    hdisj hψ_int).congr fun s ↦ ?_
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- Exterior vanishing on the half-line `[a, ∞)`: when `m < a`,
`∫_{x ∈ [a, ∞)} √s * exp (-α * s * (x - m)²) * ψ x dx → 0` for any `0 < α` and
`IntegrableOn ψ (Ici a)`. -/
theorem tendsto_integral_Ici_gaussian_mul_eq_zero_of_lt
    {a α m : ℝ} (hm : m < a) (hα : 0 < α) {ψ : ℝ → ℝ} (hψ_int : IntegrableOn ψ (Ici a)) :
    Tendsto (fun s ↦ ∫ x in Ici a, Real.sqrt s * Real.exp (-α * s * (x - m) ^ 2) * ψ x)
      atTop (𝓝 0) := by
  refine tendsto_setIntegral_gaussian_mul_eq_zero_of_disjoint_ball hα
    (by linarith : 0 < (a - m) / 2) measurableSet_Ici
    (disjoint_left.mpr fun x hx hxb ↦ ?_) hψ_int
  rw [Real.ball_eq_Ioo, mem_Ioo] at hxb
  linarith [mem_Ici.mp hx]

/-- Nonvanishing criterion for interior Gaussian localization: when `0 < α` and `ψ m ≠ 0`, the
limiting Dirac pairing `√(π / α) * ψ m` is strictly nonzero. -/
theorem gaussian_localization_interior_ne_zero {α : ℝ} (hα : 0 < α) {ψ : ℝ → ℝ} {m : ℝ}
    (hψm : ψ m ≠ 0) :
    Real.sqrt (Real.pi / α) * ψ m ≠ 0 :=
  mul_ne_zero (Real.sqrt_ne_zero'.mpr (div_pos Real.pi_pos hα)) hψm

/-- Positive interior benchmark on `[-1 / 2, 3 / 2]` (`m = 0 ∈ (-1 / 2, 3 / 2)`): the scaled
Gaussian integral converges to `√π ≠ 0`. -/
theorem gaussian_localization_unit_interval_witness :
    Tendsto (fun s ↦ ∫ x in (-1 / 2 : ℝ)..(3 / 2), Real.sqrt s * Real.exp (-s * x ^ 2))
      atTop (𝓝 (Real.sqrt Real.pi)) ∧ Real.sqrt Real.pi ≠ 0 := by
  have h := tendsto_intervalIntegral_gaussian_one_mul
    (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 3 / 2)
    (ψ := fun _ ↦ (1 : ℝ)) continuousAt_const (integrableOn_const (by simp))
  refine ⟨?_, Real.sqrt_ne_zero'.mpr Real.pi_pos⟩
  simpa using h

/-- Negative exterior benchmark on `[-1 / 2, 1 / 2]` (`m = 2 ∉ [-1 / 2, 1 / 2]`): the scaled
Gaussian integral centered at `m = 2` converges to `0` despite constant unit amplitude. -/
theorem gaussian_localization_exterior_interval_witness :
    Tendsto (fun s ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2), Real.sqrt s * Real.exp (-s * (x - 2) ^ 2))
      atTop (𝓝 0) := by
  have h := tendsto_intervalIntegral_gaussian_mul_eq_zero_of_notMem
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (by rw [mem_Icc]; norm_num : (2 : ℝ) ∉ Icc (-1 / 2) (1 / 2)) one_pos
    (ψ := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
  simpa using h

end ExteriorAndWitnesses

end MeasureTheory
