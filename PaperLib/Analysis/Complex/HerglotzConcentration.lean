/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.PositiveRealPart
public import TauCeti.Analysis.Complex.Herglotz.Basic
public import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Order.Interval.Set.Union
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Order.Interval.Set.RealGrid
import TauCeti.Topology.Circle.Metric

/-!
# Herglotz Measure Boundary Vanishing and Uniform $C^1$ Stability on Unimodular Boundary Arcs

This module extends `TauCeti.Analysis.Complex.Herglotz` and
`PaperLib.Analysis.Complex.PositiveRealPart` with boundary concentration estimates for Herglotz
transforms on `Circle` and quantitative $C^1$ stability for holomorphic self-maps of the unit
disc fixing the origin with unimodular boundary values on an open arc `U ⊆ Circle`:

1. **Disc Poisson lower bound & open-arc Herglotz vanishing**:
   `Complex.measureReal_ball_le_of_eq_herglotzTransform_add` bounds `μ.real (closedBall ζ₀ (1 - r))`
   by `4 * (1 - r) * (F (r * ζ₀)).re`, lifting to open-arc vanishing
   (`Complex.measure_eq_zero_of_isOpen_of_eq_herglotzTransform_add`,
   `Complex.measure_eq_zero_of_isOpen_of_continuousOn_eq_herglotzTransform_add`).
2. **Off-support Herglotz bounds & differentiation**:
   When `μ U = 0` and `∀ z ∉ U, δ ≤ ‖(z : ℂ) - w‖`, `μ.herglotzTransform` is analytic on
   `ℂ \ ((↑) '' Uᶜ)` with derivative `∫ z, 2 * z / (z - w) ^ 2 ∂μ` and bounds
   `((1 + ‖w‖) / δ) * μ.real univ`, `(3 / δ) * μ.real univ` (`‖w‖ ≤ 2`),
   `(2 / δ) * μ.real univ` (`‖w‖ ≤ 1`), and `(2 / δ ^ 2) * μ.real univ` for `deriv`.
3. **Uniform $C^1$ stability on unimodular boundary arcs**:
   If `g : ball 0 1 → ball 0 1` is holomorphic with `g 0 = 0`, `0 < (deriv g 0).re`,
   `(deriv g 0).im = 0`, `∀ w ∈ ball 0 1, w ≠ 0 → g w ≠ 0` (e.g. `InjOn g (ball 0 1)`), and
   continuous modulus-`1` boundary values on open `U ⊆ Circle`, then `g w = w * exp (-F w)` for
   `F = μ.herglotzTransform` with `μ U = 0`, `μ.real univ = κ := -Real.log (deriv g 0).re`, explicit
   `1 / δ` and `1 / δ ^ 2` bounds, and uniform $C^1$ convergence as `deriv g 0 → 1`.
4. **Non-vacuity and sharpness witnesses**:
   `id` (`κ = 0`), the atomic singular inner map `Complex.exponentialSingularSelfMap` (exact `1 / δ`
   and `1 / δ ^ 2` sharpness), and the univalent slit map `Complex.slitSelfMap`.

## References

* G. Herglotz, *Über Potenzreihen mit positivem, reellem Teil im Einheitskreis*, Ber. Verh.
  Sächs. Akad. Wiss. Leipzig **63** (1911), 501–511.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill, 1987, Chapter 11.
* C. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992, Chapters 1–3.
* Paata Ivanisvili, *The Hayman--Wu constant is $π^2$*, arXiv:2608.12844 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

/-! ### Section 1: Disc Poisson lower bound and open-arc Herglotz measure vanishing -/

section BoundaryVanishing

private lemma dist_circleExp_le (θ₁ θ₂ : ℝ) :
    dist (Circle.exp θ₁) (Circle.exp θ₂) ≤ |θ₁ - θ₂| := by
  rw [TauCeti.dist_circleExp_eq_two_mul_abs_sin]
  calc
    2 * |Real.sin ((θ₁ - θ₂) / 2)| ≤ 2 * |(θ₁ - θ₂) / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
    _ = |θ₁ - θ₂| := by rw [abs_div, abs_two]; ring

private lemma mul_circle_mem_ball {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (ζ : Circle) :
    (r : ℂ) * (ζ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀,
    Circle.norm_coe, mul_one]
  exact hr₁

/-- **Disc Poisson lower bound for Herglotz transforms.** If `μ` is a finite Borel measure on
`Circle` and `F w = μ.herglotzTransform w + c * I` on `Metric.ball 0 1`, then for every
`ζ₀ : Circle` and `r ∈ (0, 1)`,
`μ.real (Metric.closedBall ζ₀ (1 - r)) ≤ 4 * (1 - r) * (F (r * ζ₀)).re`. -/
theorem measureReal_ball_le_of_eq_herglotzTransform_add
    {μ : Measure Circle} [IsFiniteMeasure μ] {F : ℂ → ℂ} {c : ℝ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (c : ℂ) * I)
    (ζ₀ : Circle) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    μ.real (Metric.closedBall ζ₀ (1 - r)) ≤ 4 * (1 - r) * (F ((r : ℂ) * (ζ₀ : ℂ))).re := by
  set w : ℂ := (r : ℂ) * (ζ₀ : ℂ)
  have hw_ball : w ∈ ball (0 : ℂ) 1 := mul_circle_mem_ball hr₀.le hr₁ ζ₀
  have hw_norm : ‖w‖ = r := by simp [w, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
  have hFre : (F w).re = ∫ z : Circle, (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 ∂μ := by
    rw [hrep w hw_ball, add_re, Measure.re_herglotzTransform_eq_integral_poisson μ hw_ball]; simp
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁
  have hcont : Continuous fun z : Circle ↦ (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 := by
    refine Continuous.div continuous_const
      ((continuous_subtypeVal.sub continuous_const).norm.pow 2)
      fun z ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun hzw ↦ ?_))
    have hnorm := congrArg norm hzw; rw [Circle.norm_coe, hw_norm] at hnorm; exact hr₁.ne' hnorm
  have hint : Integrable (fun z : Circle ↦ (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hker_low : ∀ z ∈ Metric.closedBall ζ₀ (1 - r),
      (4 * (1 - r))⁻¹ ≤ (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 := fun z hz ↦ by
    have hdz : ‖(z : ℂ) - (ζ₀ : ℂ)‖ ≤ 1 - r := by
      rw [← Complex.dist_eq]; change dist z ζ₀ ≤ 1 - r; exact Metric.mem_closedBall.mp hz
    have hdw : ‖(ζ₀ : ℂ) - w‖ = 1 - r := by
      have hfac : (ζ₀ : ℂ) - w = ((1 - r : ℝ) : ℂ) * (ζ₀ : ℂ) := by dsimp [w]; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r.le, Circle.norm_coe, mul_one]
    have hle : ‖(z : ℂ) - w‖ ≤ 2 * (1 - r) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
    have hpos : 0 < ‖(z : ℂ) - w‖ := by
      have htri := norm_sub_norm_le (z : ℂ) w; rw [Circle.norm_coe, hw_norm] at htri; linarith
    have hsq : ‖(z : ℂ) - w‖ ^ 2 ≤ 4 * (1 - r) ^ 2 := by
      have hpow := pow_le_pow_left₀ hpos.le hle 2; linarith
    rw [hw_norm, inv_eq_one_div, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hpos)]
    have hnum : (1 - r) ^ 2 ≤ (1 - r ^ 2) * (1 - r) := by nlinarith
    nlinarith [sq_pos_of_pos h1r]
  have hset := setIntegral_ge_of_const_le_real isClosed_closedBall.measurableSet
    (measure_ne_top _ _) hker_low hint.integrableOn
  have hmono : ∫ z in Metric.closedBall ζ₀ (1 - r), (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 ∂μ ≤
      ∫ z : Circle, (1 - ‖w‖ ^ 2) / ‖(z : ℂ) - w‖ ^ 2 ∂μ :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦
      div_nonneg (by rw [hw_norm]; nlinarith) (sq_nonneg _))
  calc μ.real (Metric.closedBall ζ₀ (1 - r))
      = 4 * (1 - r) * ((4 * (1 - r))⁻¹ * μ.real (Metric.closedBall ζ₀ (1 - r))) := by field_simp
    _ ≤ 4 * (1 - r) * (F w).re := by
        rw [hFre]; exact mul_le_mul_of_nonneg_left (hset.trans hmono) (by positivity)

/-- **Closed-arc Herglotz vanishing from uniform radial smallness.** If `F w = μ.herglotzTransform w
+ c * I` on `Metric.ball 0 1` and `(F (r * Circle.exp θ)).re` tends uniformly to `≤ 0` as `r ↑ 1`
on `θ ∈ [α, β]` (`α < β`), then `μ (Circle.exp '' Icc α β) = 0`. -/
theorem measure_exp_image_Icc_eq_zero_of_forall_lt
    {μ : Measure Circle} [IsFiniteMeasure μ] {F : ℂ → ℂ} {c : ℝ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (c : ℂ) * I)
    {α β : ℝ} (hαβ : α < β)
    (hunif : ∀ ε > 0, ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ico r₀ 1, ∀ θ ∈ Icc α β,
      (F ((r : ℂ) * (Circle.exp θ : ℂ))).re < ε) :
    μ (Circle.exp '' Icc α β) = 0 := by
  have hsmall : ∀ ε > 0, μ.real (Circle.exp '' Icc α β) ≤ 2 * (β - α) * ε := fun ε hε ↦ by
    obtain ⟨r₀, hr₀, hr₀_bd⟩ := hunif ε hε
    obtain ⟨N, w, hNpos, hwpos, hwlt, hbeq⟩ :=
      Real.exists_nat_step_lt_of_lt hαβ (show 0 < 2 * (1 - r₀) by linarith [hr₀.2])
    obtain ⟨δ, rfl⟩ : ∃ δ, w = 2 * δ := ⟨w / 2, by ring⟩
    have hδpos : 0 < δ := by linarith
    have hδlt : δ < 1 - r₀ := by linarith
    set r : ℝ := 1 - δ
    have hr_mem : r ∈ Ico r₀ 1 := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀.1 hr_mem.1
    have h1r : 1 - r = δ := by dsimp [r]; ring
    have hcover : Circle.exp '' Icc α β ⊆ ⋃ k ∈ Finset.range N,
        Metric.closedBall (Circle.exp (α + (2 * (k : ℝ) + 1) * δ)) (1 - r) := by
      rintro _ ⟨θ, hθ, rfl⟩
      have hIcc : θ ∈ ⋃ k ∈ Finset.range N,
          Icc (α + 2 * (k : ℝ) * δ) (α + 2 * ((k : ℝ) + 1) * δ) := by
        rcases hθ.1.eq_or_lt with hθα | hθα
        · subst hθα; exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hNpos, by simp; linarith⟩
        · have h := Ioc_subset_biUnion_Ioc N (fun k : ℕ ↦ α + 2 * k * δ)
            ⟨by simpa using hθα, by linarith [hθ.2]⟩
          simp only [Set.mem_iUnion, Finset.mem_range] at h ⊢
          obtain ⟨k, hk, hxk⟩ := h; push_cast at hxk; exact ⟨k, hk, Ioc_subset_Icc_self hxk⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hIcc ⊢
      obtain ⟨k, hk, hθk⟩ := hIcc
      refine ⟨k, hk, ?_⟩
      rw [Metric.mem_closedBall, h1r]
      refine (dist_circleExp_le θ (α + (2 * (k : ℝ) + 1) * δ)).trans ?_
      rw [abs_le]; constructor <;> linarith [hθk.1, hθk.2]
    have hstep : ∀ k ∈ Finset.range N, μ.real (Metric.closedBall
        (Circle.exp (α + (2 * (k : ℝ) + 1) * δ)) (1 - r)) ≤ 4 * δ * ε := fun k hk ↦ by
      have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      set θk : ℝ := α + (2 * (k : ℝ) + 1) * δ
      have hθk_mem : θk ∈ Icc α β :=
        ⟨by dsimp [θk]; nlinarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [θk]; nlinarith⟩
      have hball := measureReal_ball_le_of_eq_herglotzTransform_add hrep (Circle.exp θk) hr_pos
        hr_mem.2
      have hle : 4 * (1 - r) * (F ((r : ℂ) * (Circle.exp θk : ℂ))).re ≤ 4 * δ * ε := by
        rw [h1r]; exact mul_le_mul_of_nonneg_left (hr₀_bd r hr_mem θk hθk_mem).le (by positivity)
      exact hball.trans hle
    have hNδ : (N : ℝ) * (2 * δ) = β - α := by linarith
    calc μ.real (Circle.exp '' Icc α β)
        ≤ μ.real (⋃ k ∈ Finset.range N,
            Metric.closedBall (Circle.exp (α + (2 * (k : ℝ) + 1) * δ)) (1 - r)) :=
          measureReal_mono hcover (measure_ne_top _ _)
      _ ≤ ∑ k ∈ Finset.range N,
            μ.real (Metric.closedBall (Circle.exp (α + (2 * (k : ℝ) + 1) * δ)) (1 - r)) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, 4 * δ * ε := Finset.sum_le_sum hstep
      _ = 2 * (β - α) * ε := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show (N : ℝ) * (4 * δ * ε) = 2 * ((N : ℝ) * (2 * δ)) * ε by ring, hNδ]
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  by_contra hne
  have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hle := hsmall (μ.real (Circle.exp '' Icc α β) / (4 * (β - α))) (div_pos hpos (by linarith))
  have heq : 2 * (β - α) * (μ.real (Circle.exp '' Icc α β) / (4 * (β - α))) =
      μ.real (Circle.exp '' Icc α β) / 2 := by field_simp; ring
  rw [heq] at hle; linarith

/-- **Closed-arc Herglotz vanishing from polar-sector continuity.** If `u : ℂ → ℝ` is continuous
on the closed polar sector `(r, θ) ↦ r * Circle.exp θ` over `[r₀, 1] × [α, β]`, agrees with
`(F ·).re` on `[r₀, 1) × [α, β]`, and vanishes on `Circle.exp '' [α, β]`, then
`μ (Circle.exp '' Icc α β) = 0`. -/
theorem measure_exp_image_Icc_eq_zero_of_continuousOn
    {μ : Measure Circle} [IsFiniteMeasure μ] {F : ℂ → ℂ} {c : ℝ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (c : ℂ) * I)
    {α β r₀ : ℝ} (hαβ : α < β) (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) {u : ℂ → ℝ}
    (hu_cont : ContinuousOn u
      ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Circle.exp p.2 : ℂ)) '' (Icc r₀ 1 ×ˢ Icc α β)))
    (hu_eq : ∀ r ∈ Ico r₀ 1, ∀ θ ∈ Icc α β,
      u ((r : ℂ) * (Circle.exp θ : ℂ)) = (F ((r : ℂ) * (Circle.exp θ : ℂ))).re)
    (hu_zero : ∀ θ ∈ Icc α β, u (Circle.exp θ : ℂ) = 0) :
    μ (Circle.exp '' Icc α β) = 0 := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (Circle.exp p.2 : ℂ)
  have hφ_cont : Continuous φ := (Complex.continuous_ofReal.comp continuous_fst).mul
    (continuous_subtypeVal.comp (Circle.exp.continuous.comp continuous_snd))
  have huc := ((isCompact_Icc.prod isCompact_Icc).image hφ_cont).uniformContinuousOn_of_continuous
    hu_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  refine measure_exp_image_Icc_eq_zero_of_forall_lt hrep hαβ fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_unif⟩ := huc ε hε
  refine ⟨max r₀ (1 - δ / 2), ⟨lt_max_of_lt_left hr₀.1, max_lt hr₀.2 (by linarith)⟩,
    fun r hr θ hθ ↦ ?_⟩
  have hr_r₀ : r ∈ Ico r₀ 1 := ⟨(le_max_left _ _).trans hr.1, hr.2⟩
  have hdist : dist (φ (r, θ)) (φ (1, θ)) < δ := by
    have hsub : φ (r, θ) - φ (1, θ) = ((r - 1 : ℝ) : ℂ) * (Circle.exp θ : ℂ) := by
      dsimp [φ]; push_cast; ring
    rw [Complex.dist_eq, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe,
      mul_one, abs_of_nonpos (by linarith [hr.2])]
    linarith [le_max_right r₀ (1 - δ / 2), hr.1]
  have hlt := hδ_unif _ (mem_image_of_mem φ ⟨Ico_subset_Icc_self hr_r₀, hθ⟩)
    _ (mem_image_of_mem φ ⟨⟨hr₀.2.le, le_rfl⟩, hθ⟩) hdist
  have hφ1 : φ (1, θ) = (Circle.exp θ : ℂ) := by simp [φ]
  rw [Real.dist_eq, hφ1, hu_zero θ hθ, sub_zero, hu_eq r hr_r₀ θ hθ] at hlt
  exact (le_abs_self _).trans_lt hlt

/-- **Open-arc Herglotz vanishing theorem.** If `μ` is a finite Borel measure on `Circle`,
`F w = μ.herglotzTransform w + c * I` on `Metric.ball 0 1`, `U ⊆ Circle` is open, and `(F w).re`
tends to `0` at every `ζ ∈ U` from within `Metric.ball 0 1`, then `μ U = 0`. -/
theorem measure_eq_zero_of_isOpen_of_eq_herglotzTransform_add
    {μ : Measure Circle} [IsFiniteMeasure μ] {F : ℂ → ℂ} {c : ℝ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (c : ℂ) * I)
    {U : Set Circle} (hU : IsOpen U)
    (hlim : ∀ ζ ∈ U, Tendsto (fun w : ℂ ↦ (F w).re) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 0)) :
    μ U = 0 := by
  classical
  let u : ℂ → ℝ := fun w ↦ if w ∈ ball (0 : ℂ) 1 then (F w).re else 0
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    ((μ.differentiableOn_herglotzTransform).add_const ((c : ℂ) * I)).congr hrep
  have hu_cont : ContinuousOn u (ball (0 : ℂ) 1 ∪ ((↑) '' U)) := fun w hw ↦ by
    rcases hw with hw_ball | ⟨ζ, hζ, rfl⟩
    · have hev : u =ᶠ[𝓝 w] fun z ↦ (F z).re := Filter.eventually_of_mem
        (isOpen_ball.mem_nhds hw_ball) fun z hz ↦ by simp only [u, hz, ↓reduceIte]
      have hFc : ContinuousAt (fun z ↦ (F z).re) w := Complex.continuous_re.continuousAt.comp
        (hF_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball))
      exact (hFc.congr hev.symm).continuousWithinAt
    · have hnot : (ζ : ℂ) ∉ ball (0 : ℂ) 1 := by simp
      have huζ : u (ζ : ℂ) = 0 := by simp only [u, hnot, ↓reduceIte]
      rw [ContinuousWithinAt, huζ, nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · refine (hlim ζ hζ).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [u, hz, ↓reduceIte]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        rcases hz with ⟨ξ, -, rfl⟩
        have hnotξ : (ξ : ℂ) ∉ ball (0 : ℂ) 1 := by simp
        simp only [u, hnotξ, ↓reduceIte]
  let S : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) < pq.2 ∧ Circle.exp '' Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ U}
  have hcov : U ⊆ ⋃ pq ∈ S, Circle.exp '' Icc (pq.1 : ℝ) (pq.2 : ℝ) := fun ζ hζ ↦ by
    have hpre_open : IsOpen (Circle.exp ⁻¹' U) := hU.preimage Circle.exp.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open (ζ : ℂ).arg (by simp [hζ])
    obtain ⟨p, hap, hpθ⟩ := exists_rat_btwn (sub_lt_self (ζ : ℂ).arg hε)
    obtain ⟨q, hθq, hqb⟩ := exists_rat_btwn (lt_add_of_pos_right (ζ : ℂ).arg hε)
    have hsub : Circle.exp '' Icc (p : ℝ) (q : ℝ) ⊆ U := by
      rintro _ ⟨t, ht, rfl⟩
      refine hball ?_; rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact mem_iUnion₂.mpr ⟨(p, q), ⟨hpθ.trans hθq, hsub⟩, (ζ : ℂ).arg, ⟨hpθ.le, hθq.le⟩,
      Circle.exp_arg ζ⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff S.to_countable).2 fun pq hpq ↦ ?_)
  refine measure_exp_image_Icc_eq_zero_of_continuousOn hrep hpq.1 (r₀ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (u := u) ?_ ?_ ?_
  · refine hu_cont.mono ?_
    rintro _ ⟨⟨r, θ⟩, ⟨⟨_, hr2⟩, hθ⟩, rfl⟩
    rcases hr2.eq_or_lt with rfl | hrlt
    · exact Or.inr ⟨Circle.exp θ, hpq.2 (mem_image_of_mem Circle.exp hθ), by simp⟩
    · exact Or.inl (mul_circle_mem_ball (by linarith) hrlt (Circle.exp θ))
  · intro r hr θ _
    simp only [u, mul_circle_mem_ball (by linarith [hr.1]) hr.2, ↓reduceIte]
  · intro θ _
    have hnot : (Circle.exp θ : ℂ) ∉ ball (0 : ℂ) 1 := by simp
    simp only [u, hnot, ↓reduceIte]

/-- **Open-arc Herglotz vanishing from a global continuous real-part extension.** Convenience
corollary of `Complex.measure_eq_zero_of_isOpen_of_eq_herglotzTransform_add` when `u : ℂ → ℝ` is
continuous on `Metric.ball 0 1 ∪ ((↑) '' U)`, equals `(F ·).re` on `Metric.ball 0 1`, and vanishes
on `(↑) '' U`. -/
theorem measure_eq_zero_of_isOpen_of_continuousOn_eq_herglotzTransform_add
    {μ : Measure Circle} [IsFiniteMeasure μ] {F : ℂ → ℂ} {c : ℝ}
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (c : ℂ) * I)
    {U : Set Circle} (hU : IsOpen U) {u : ℂ → ℝ}
    (hu_cont : ContinuousOn u (ball (0 : ℂ) 1 ∪ ((↑) '' U)))
    (hu_eq : EqOn u (fun w ↦ (F w).re) (ball (0 : ℂ) 1))
    (hu_zero : ∀ ζ ∈ U, u (ζ : ℂ) = 0) :
    μ U = 0 := by
  refine measure_eq_zero_of_isOpen_of_eq_herglotzTransform_add hrep hU fun ζ hζ ↦ ?_
  have hcwa := hu_cont (ζ : ℂ) (Or.inr (mem_image_of_mem _ hζ))
  rw [ContinuousWithinAt, hu_zero ζ hζ] at hcwa
  exact (hcwa.mono_left (nhdsWithin_mono _ subset_union_left)).congr'
    (eventually_nhdsWithin_of_forall fun _ hw ↦ hu_eq hw)

end BoundaryVanishing

/-! ### Section 2: Off-support Herglotz bounds, integrability, and differentiation -/

section OffSupport

/-- Integrability of the Herglotz kernel `z ↦ (z + w) / (z - w)` against a finite measure `μ`
vanishing on `U` whenever `w` stays at positive distance `δ` from `Uᶜ`. -/
theorem integrable_herglotzKernel_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w‖) :
    Integrable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ := by
  have hmeas : AEStronglyMeasurable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ :=
    ((Circle.measurable_coe.add measurable_const).div
      (Circle.measurable_coe.sub measurable_const)).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((1 + ‖w‖) / δ) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with z hz
  rw [norm_div]
  refine div_le_div₀ (by positivity) ?_ hδ (hdist z hz)
  simpa [Circle.norm_coe] using norm_add_le (z : ℂ) w

/-- General off-support modulus bound: `‖μ.herglotzTransform w‖ ≤ ((1 + ‖w‖) / δ) * μ.real univ`
when `μ U = 0` and `∀ z ∉ U, δ ≤ ‖(z : ℂ) - w‖`. -/
theorem norm_herglotzTransform_le_of_dist_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w‖) :
    ‖μ.herglotzTransform w‖ ≤ ((1 + ‖w‖) / δ) * μ.real Set.univ := by
  rw [Measure.herglotzTransform_def]
  have hle : ‖∫ z : Circle, ((z : ℂ) + w) / ((z : ℂ) - w) ∂μ‖ ≤
      ∫ _ : Circle, ((1 + ‖w‖) / δ) ∂μ := by
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with z hz
    rw [norm_div]
    refine div_le_div₀ (by positivity) ?_ hδ (hdist z hz)
    simpa [Circle.norm_coe] using norm_add_le (z : ℂ) w
  simpa [integral_const, smul_eq_mul, mul_comm] using hle

/-- Off-support modulus bound for `‖w‖ ≤ 2`: `‖μ.herglotzTransform w‖ ≤ (3 / δ) * μ.real univ`. -/
theorem norm_herglotzTransform_le_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : ‖w‖ ≤ 2)
    (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w‖) :
    ‖μ.herglotzTransform w‖ ≤ (3 / δ) * μ.real Set.univ :=
  (norm_herglotzTransform_le_of_dist_measure_eq_zero hμ hδ hdist).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hδ.le)
      measureReal_nonneg)

/-- Off-support modulus bound on the closed unit disc (`‖w‖ ≤ 1`):
`‖μ.herglotzTransform w‖ ≤ (2 / δ) * μ.real univ`. -/
theorem norm_herglotzTransform_le_two_div_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : ‖w‖ ≤ 1)
    (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w‖) :
    ‖μ.herglotzTransform w‖ ≤ (2 / δ) * μ.real Set.univ :=
  (norm_herglotzTransform_le_of_dist_measure_eq_zero hμ hδ hdist).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hδ.le)
      measureReal_nonneg)

private lemma hasDerivAt_herglotzTransform_aux
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w₀‖) :
    Integrable (fun z : Circle ↦ 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2) μ ∧
      HasDerivAt μ.herglotzTransform
        (∫ z : Circle, 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2 ∂μ) w₀ := by
  rw [funext μ.herglotzTransform_def]
  have hnot : ∀ᵐ z : Circle ∂μ, z ∉ U := measure_eq_zero_iff_ae_notMem.mp hμ
  have hmeas_F : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ :=
    Eventually.of_forall fun w ↦ ((Circle.measurable_coe.add measurable_const).div
      (Circle.measurable_coe.sub measurable_const)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (fun z : Circle ↦ 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2) μ :=
    ((measurable_const.mul Circle.measurable_coe).div
      ((Circle.measurable_coe.sub measurable_const).pow_const 2)).aestronglyMeasurable
  have hhalf : ∀ z : Circle, z ∉ U → ∀ w ∈ ball w₀ (δ / 2), δ / 2 ≤ ‖(z : ℂ) - w‖ := by
    intro z hz w hw
    have h1 : ‖w - w₀‖ < δ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
    have h2 : ‖(z : ℂ) - w₀‖ - ‖w - w₀‖ ≤ ‖(z : ℂ) - w‖ := by
      have htri := norm_sub_norm_le ((z : ℂ) - w₀) (w - w₀)
      rwa [show ((z : ℂ) - w₀) - (w - w₀) = (z : ℂ) - w by ring] at htri
    linarith [hdist z hz]
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (z : Circle) ↦ ((z : ℂ) + w) / ((z : ℂ) - w))
    (F' := fun w (z : Circle) ↦ 2 * (z : ℂ) / ((z : ℂ) - w) ^ 2)
    (bound := fun _ ↦ 2 / (δ / 2) ^ 2) (ball_mem_nhds w₀ (half_pos hδ)) hmeas_F
    (integrable_herglotzKernel_of_measure_eq_zero hμ hδ hdist) hmeas_F' ?_ (integrable_const _) ?_
  · filter_upwards [hnot] with z hz w hw
    rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
    exact div_le_div₀ zero_le_two le_rfl (sq_pos_of_pos (half_pos hδ))
      (pow_le_pow_left₀ (half_pos hδ).le (hhalf z hz w hw) 2)
  · filter_upwards [hnot] with z hz w hw
    have hne : (z : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hhalf z hz w hw))
    exact (((hasDerivAt_id' w).const_add (z : ℂ)).div
      ((hasDerivAt_id' w).const_sub (z : ℂ)) hne).congr_deriv (by ring)

/-- Off-support integrability of the differentiated Herglotz kernel
`z ↦ 2 * z / (z - w₀) ^ 2`. -/
theorem integrable_deriv_herglotzKernel_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w₀‖) :
    Integrable (fun z : Circle ↦ 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2) μ :=
  (hasDerivAt_herglotzTransform_aux hμ hδ hdist).1

/-- **Off-support differentiation of the Herglotz transform.** If `μ U = 0` and
`∀ z ∉ U, δ ≤ ‖(z : ℂ) - w₀‖` (`0 < δ`), then `μ.herglotzTransform` is complex differentiable at
`w₀` with derivative `∫ z : Circle, 2 * z / (z - w₀) ^ 2 ∂μ`. -/
theorem hasDerivAt_herglotzTransform_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w₀‖) :
    HasDerivAt μ.herglotzTransform
      (∫ z : Circle, 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2 ∂μ) w₀ :=
  (hasDerivAt_herglotzTransform_aux hμ hδ hdist).2

/-- **Off-support derivative bound for the Herglotz transform.** If `μ U = 0` and
`∀ z ∉ U, δ ≤ ‖(z : ℂ) - w₀‖` (`0 < δ`), then
`‖deriv μ.herglotzTransform w₀‖ ≤ (2 / δ ^ 2) * μ.real univ`. -/
theorem norm_deriv_herglotzTransform_le_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hμ : μ U = 0)
    {w₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w₀‖) :
    ‖deriv μ.herglotzTransform w₀‖ ≤ (2 / δ ^ 2) * μ.real Set.univ := by
  rw [(hasDerivAt_herglotzTransform_of_measure_eq_zero hμ hδ hdist).deriv]
  have hle : ‖∫ z : Circle, 2 * (z : ℂ) / ((z : ℂ) - w₀) ^ 2 ∂μ‖ ≤
      ∫ _ : Circle, (2 / δ ^ 2) ∂μ := by
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with z hz
    rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
    exact div_le_div₀ zero_le_two le_rfl (sq_pos_of_pos hδ)
      (pow_le_pow_left₀ hδ.le (hdist z hz) 2)
  simpa [integral_const, smul_eq_mul, mul_comm] using hle

private lemma isOpen_compl_coe_image_compl {U : Set Circle} (hU : IsOpen U) :
    IsOpen (((↑) : Circle → ℂ) '' Uᶜ)ᶜ :=
  ((isClosed_compl_iff.mpr hU).isCompact.image continuous_subtypeVal).isClosed.isOpen_compl

/-- **Off-support holomorphicity of the Herglotz transform.** If `U ⊆ Circle` is open and
`μ U = 0`, then `μ.herglotzTransform` is complex differentiable on `ℂ \ ((↑) '' Uᶜ)`. -/
theorem differentiableOn_herglotzTransform_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hU : IsOpen U) (hμ : μ U = 0) :
    DifferentiableOn ℂ μ.herglotzTransform (((↑) : Circle → ℂ) '' Uᶜ)ᶜ := by
  intro w₀ hw₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_compl_coe_image_compl hU) w₀ hw₀
  have hdist : ∀ z : Circle, z ∉ U → δ ≤ ‖(z : ℂ) - w₀‖ := fun z hz ↦ by
    by_contra hlt; rw [not_le] at hlt
    exact hball (by simpa [Metric.mem_ball, Complex.dist_eq] using hlt) ⟨z, hz, rfl⟩
  exact (hasDerivAt_herglotzTransform_of_measure_eq_zero hμ hδ hdist).differentiableAt
    |>.differentiableWithinAt

/-- Analyticity of `μ.herglotzTransform` on the open set `ℂ \ ((↑) '' Uᶜ)` when `U ⊆ Circle` is
open and `μ U = 0`. -/
theorem analyticOnNhd_herglotzTransform_of_measure_eq_zero
    {μ : Measure Circle} [IsFiniteMeasure μ] {U : Set Circle} (hU : IsOpen U) (hμ : μ U = 0) :
    AnalyticOnNhd ℂ μ.herglotzTransform (((↑) : Circle → ℂ) '' Uᶜ)ᶜ :=
  (differentiableOn_herglotzTransform_of_measure_eq_zero hU hμ).analyticOnNhd
    (isOpen_compl_coe_image_compl hU)

end OffSupport

/-! ### Section 3: Uniform $C^1$ stability for disc self-maps unimodular on an open boundary arc -/

section Stability

/-- For a holomorphic self-map `g : ball 0 1 → ball 0 1` with `g 0 = 0`, `0 < (deriv g 0).re`, and
`(deriv g 0).im = 0`, Schwarz's lemma gives `(deriv g 0).re ≤ 1` and hence
`0 ≤ -Real.log (deriv g 0).re`. -/
theorem nonneg_neg_log_re_deriv_zero_of_mapsTo_ball
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hg_zero : g 0 = 0)
    (hg_deriv_re : 0 < (deriv g 0).re) (hg_deriv_im : (deriv g 0).im = 0) :
    0 ≤ -Real.log (deriv g 0).re := by
  have hmaps_cl : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by
    rw [hg_zero]; exact hg_maps.mono_right ball_subset_closedBall
  have hnorm : ‖deriv g 0‖ ≤ 1 := norm_deriv_le_one_of_mapsTo_ball hg_diff hmaps_cl zero_lt_one
  have hre_le : (deriv g 0).re ≤ 1 := by
    have heq : deriv g 0 = ((deriv g 0).re : ℂ) := Complex.ext rfl hg_deriv_im
    rw [heq, Complex.norm_real, Real.norm_of_nonneg hg_deriv_re.le] at hnorm; exact hnorm
  exact neg_nonneg.mpr (Real.log_nonpos hg_deriv_re.le hre_le)

private lemma norm_exp_sub_one_le_exp_norm_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1

private lemma ball_union_coe_image_subset_compl_coe_image_compl (U : Set Circle) :
    ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ (((↑) : Circle → ℂ) '' Uᶜ)ᶜ := by
  rintro w (hw | ⟨ζ, hζ, rfl⟩) ⟨ξ, hξ, heq⟩
  · have hnorm : ‖(ξ : ℂ)‖ = ‖w‖ := congrArg norm heq
    rw [show ‖(ξ : ℂ)‖ = 1 from mem_sphere_zero_iff_norm.1 ξ.property] at hnorm
    exact (mem_ball_zero_iff.mp hw).ne hnorm.symm
  · exact hξ (Circle.coe_injective heq ▸ hζ)

private lemma mem_ball_union_coe_image_of_norm_le_one {U : Set Circle} {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hw : ‖w‖ ≤ 1) (hdist : ∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) :
    w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) := by
  rcases hw.eq_or_lt with h1 | hlt
  · right
    let ζ : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr h1⟩
    have hζU : ζ ∈ U := by
      by_contra hnot; have := hdist ζ hnot; simp [ζ] at this; linarith
    exact ⟨ζ, hζU, rfl⟩
  · exact Or.inl (mem_ball_zero_iff.mpr hlt)

private lemma norm_deriv_mul_exp_neg_sub_one_le {g F : ℂ → ℂ} {M D : ℝ} {z : ℂ}
    (hev : g =ᶠ[𝓝 z] fun ζ ↦ ζ * Complex.exp (-F ζ)) (hFd : DifferentiableAt ℂ F z)
    (hFM : ‖F z‖ ≤ M) (hFD : ‖deriv F z‖ ≤ D) :
    ‖deriv g z - 1‖ ≤ (Real.exp M - 1) + ‖z‖ * Real.exp M * D := by
  have hGd : HasDerivAt (fun ζ ↦ ζ * Complex.exp (-F ζ))
      (1 * Complex.exp (-F z) + z * (Complex.exp (-F z) * -deriv F z)) z :=
    (hasDerivAt_id' z).mul hFd.hasDerivAt.neg.cexp
  rw [hev.deriv_eq, hGd.deriv]
  calc ‖1 * Complex.exp (-F z) + z * (Complex.exp (-F z) * -deriv F z) - 1‖
      = ‖(Complex.exp (-F z) - 1) - z * Complex.exp (-F z) * deriv F z‖ := by congr 1; ring
    _ ≤ ‖Complex.exp (-F z) - 1‖ + ‖z * Complex.exp (-F z) * deriv F z‖ := norm_sub_le _ _
    _ ≤ (Real.exp M - 1) + ‖z‖ * Real.exp M * D := by
        have h1 : ‖Complex.exp (-F z) - 1‖ ≤ Real.exp M - 1 := by
          refine (norm_exp_sub_one_le_exp_norm_sub_one _).trans ?_
          rw [norm_neg]; exact sub_le_sub_right (Real.exp_le_exp.mpr hFM) 1
        have h2 : ‖Complex.exp (-F z)‖ ≤ Real.exp M := by
          rw [Complex.norm_exp]
          have hre : (-F z).re ≤ ‖-F z‖ := Complex.re_le_norm _
          rw [norm_neg] at hre; exact Real.exp_le_exp.mpr (hre.trans hFM)
        rw [norm_mul, norm_mul]
        exact add_le_add h1 (mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg z)) hFD
          (norm_nonneg _) (by positivity))

/-- **Herglotz measure representation for disc self-maps unimodular on an open arc.** If `g` is
holomorphic on `ball 0 1`, maps `ball 0 1` to `ball 0 1`, vanishes only at `0`, satisfies
`0 < (deriv g 0).re` and `(deriv g 0).im = 0`, and extends continuously to `ball 0 1 ∪ ((↑) '' U)`
with `‖g ζ‖ = 1` on open `U ⊆ Circle`, then there exists a finite Borel measure `μ` on `Circle`
with `μ U = 0`, `μ.real univ = -Real.log (deriv g 0).re`, and
`g w = w * Complex.exp (-μ.herglotzTransform w)` throughout `ball 0 1 ∪ ((↑) '' U)`. -/
theorem exists_herglotzMeasure_of_unimodular_arc
    {g : ℂ → ℂ} {U : Set Circle}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_nz : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g w ≠ 0)
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0)
    (hg_deriv_re : 0 < (deriv g 0).re)
    (hg_deriv_im : (deriv g 0).im = 0)
    (hU : IsOpen U)
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)))
    (hg_unimod : ∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) :
    ∃ μ : Measure Circle, IsFiniteMeasure μ ∧ μ U = 0 ∧
      μ.real Set.univ = -Real.log (deriv g 0).re ∧
      ∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U),
        g w = w * Complex.exp (-μ.herglotzTransform w) := by
  let h : ℂ → ℂ := dslope g 0
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hg_diff
  have hh_eq : ∀ w ∈ ball (0 : ℂ) 1, w * h w = g w := fun w _ ↦ by
    dsimp [h]; rcases eq_or_ne w 0 with rfl | hne
    · simp [hg_zero]
    · simp [dslope_of_ne _ hne, slope_def_field, hg_zero, mul_div_cancel₀ _ hne]
  have hh_nz : (0 : ℂ) ∉ h '' ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, hhw⟩; rcases eq_or_ne w 0 with rfl | hne
    · simp only [h, dslope_same] at hhw; rw [hhw, zero_re] at hg_deriv_re
      exact lt_irrefl 0 hg_deriv_re
    · exact hg_nz w hw hne (by rw [← hh_eq w hw, hhw, mul_zero])
  have hh_norm_le : ∀ w ∈ ball (0 : ℂ) 1, ‖h w‖ ≤ 1 := fun w hw ↦ by
    have hmaps_cl : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) 1) := by
      rw [hg_zero]; exact hg_maps.mono_right ball_subset_closedBall
    simpa [h] using norm_dslope_le_div_of_mapsTo_ball hg_diff hmaps_cl hw
  have hh_cont : ContinuousOn h (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)) := fun w hw ↦ by
    rcases hw with hw_ball | ⟨ζ, hζ, rfl⟩
    · exact (hh_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball)).continuousWithinAt
    · have hζ_ne : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
      have hev : (fun z ↦ g z / z) =ᶠ[𝓝[ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)] (ζ : ℂ)] h := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζ_ne)] with z hz
        simp [h, dslope_of_ne _ hz, slope_def_field, hg_zero]
      exact ((hg_cont (ζ : ℂ) (Or.inr (mem_image_of_mem _ hζ))).div continuousWithinAt_id
        hζ_ne).congr_of_eventuallyEq hev.symm
        (by simp [h, dslope_of_ne _ hζ_ne, slope_def_field, hg_zero])
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      Convex.contractibleSpace (convex_ball 0 1) ⟨0, mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hL_eq⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hh_diff hh_nz
  let H : ℂ → ℂ := fun w ↦ -L w + ((L 0).im : ℂ) * I
  have hL0_exp : Complex.exp (L 0) = ((deriv g 0).re : ℂ) := by
    have h0 := hL_eq (mem_ball_self zero_lt_one)
    simp only [Function.comp_apply, h, dslope_same] at h0
    rw [h0]; exact Complex.ext rfl hg_deriv_im
  have hL0_re : (L 0).re = Real.log (deriv g 0).re := by
    have hnorm := congrArg norm hL0_exp
    rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hg_deriv_re.le] at hnorm
    exact Real.exp_injective (hnorm.trans (Real.exp_log hg_deriv_re).symm)
  have hL0_im_exp : Complex.exp (((L 0).im : ℂ) * I) = 1 := by
    have hsplit : Complex.exp (L 0) =
        ((Real.exp (L 0).re : ℝ) : ℂ) * Complex.exp (((L 0).im : ℂ) * I) := by
      conv_lhs => rw [← re_add_im (L 0), Complex.exp_add]
      rw [Complex.ofReal_exp]
    rw [hL0_exp, hL0_re, Real.exp_log hg_deriv_re] at hsplit
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hg_deriv_re.ne')
      (by simpa [mul_one] using hsplit.symm)
  have hH_exp : ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (-H w) = h w := fun w hw ↦ by
    have hneg : -H w = L w + -(((L 0).im : ℂ) * I) := by dsimp [H]; ring
    rw [hneg, Complex.exp_add, Complex.exp_neg, hL0_im_exp, inv_one, mul_one]; exact hL_eq hw
  have hH_re_nn : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (H w).re := fun w hw ↦ by
    have hnorm : Real.exp (-(H w).re) ≤ 1 := by
      rw [← Complex.neg_re, ← Complex.norm_exp, hH_exp w hw]; exact hh_norm_le w hw
    linarith [Real.exp_le_one_iff.mp hnorm]
  obtain ⟨μ, hμ_fin, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add
    (hL_diff.neg.add (differentiableOn_const _)) hH_re_nn
  have hrep' : ∀ w ∈ ball (0 : ℂ) 1, H w = μ.herglotzTransform w + ((0 : ℝ) : ℂ) * I :=
    fun w hw ↦ by simpa [H] using hrep w hw
  have hμU : μ U = 0 := by
    refine measure_eq_zero_of_isOpen_of_eq_herglotzTransform_add hrep' hU fun ζ hζ ↦ ?_
    have hlim_h : Tendsto h (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 (h (ζ : ℂ))) :=
      (hh_cont (ζ : ℂ) (Or.inr (mem_image_of_mem _ hζ))).mono_left
        (nhdsWithin_mono _ subset_union_left)
    have hnorm_h : ‖h (ζ : ℂ)‖ = 1 := by
      have hζ_ne : (ζ : ℂ) ≠ 0 := Circle.coe_ne_zero ζ
      rw [show h (ζ : ℂ) = g (ζ : ℂ) / (ζ : ℂ) by
        simp [h, dslope_of_ne _ hζ_ne, slope_def_field, hg_zero],
        norm_div, hg_unimod ζ hζ, Circle.norm_coe, div_one]
    have hlim_log : Tendsto (fun w : ℂ ↦ -Real.log ‖h w‖) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 0) := by
      have ht := ((Real.continuousAt_log (by rw [hnorm_h]; exact one_ne_zero)).neg.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp hlim_h))
      change Tendsto (fun w : ℂ ↦ -Real.log ‖h w‖) (𝓝[ball (0 : ℂ) 1] (ζ : ℂ))
        (𝓝 (-Real.log ‖h (ζ : ℂ)‖)) at ht
      simpa [hnorm_h] using ht
    refine hlim_log.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hnw : ‖h w‖ = Real.exp (-(H w).re) := by
      rw [← hH_exp w hw, Complex.norm_exp, Complex.neg_re]
    rw [hnw, Real.log_exp, neg_neg]
  have hμ_mass : μ.real Set.univ = -Real.log (deriv g 0).re := by
    have h0 := congrArg re (hrep' 0 (mem_ball_self zero_lt_one))
    simpa [Measure.herglotzTransform_zero, H, hL0_re] using h0.symm
  refine ⟨μ, hμ_fin, hμU, hμ_mass, fun w hw ↦ ?_⟩
  have hball_eq : ∀ z ∈ ball (0 : ℂ) 1, g z = z * Complex.exp (-μ.herglotzTransform z) :=
    fun z hz ↦ by
      have hHz : H z = μ.herglotzTransform z := by simpa using hrep' z hz
      rw [← hHz, hH_exp z hz, hh_eq z hz]
  rcases hw with hw_ball | ⟨ζ, hζ, rfl⟩
  · exact hball_eq w hw_ball
  · have hμ_diff := differentiableOn_herglotzTransform_of_measure_eq_zero hU hμU
    have hζ_mem := ball_union_coe_image_subset_compl_coe_image_compl U
      (Or.inr (mem_image_of_mem _ hζ))
    have hrhs_cont : ContinuousAt (fun z : ℂ ↦ z * Complex.exp (-μ.herglotzTransform z)) (ζ : ℂ) :=
      continuousAt_id.mul ((hμ_diff.continuousOn.continuousAt
        ((isOpen_compl_coe_image_compl hU).mem_nhds hζ_mem)).neg.cexp)
    have hlhs_cont : Tendsto g (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)) (𝓝 (g (ζ : ℂ))) :=
      (hg_cont (ζ : ℂ) (Or.inr (mem_image_of_mem _ hζ))).mono_left
        (nhdsWithin_mono _ subset_union_left)
    have hnebot : (𝓝[ball (0 : ℂ) 1] (ζ : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero,
        mem_closedBall_zero_iff]
      exact (mem_sphere_zero_iff_norm.1 ζ.property).le
    exact tendsto_nhds_unique' hnebot hlhs_cont ((hrhs_cont.tendsto.mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (hball_eq z hz).symm))

/-- **Quantitative $C^1$ stability for disc self-maps unimodular on an open arc.** Let `g` be
holomorphic on `ball 0 1` with `MapsTo g (ball 0 1) (ball 0 1)`, `g 0 = 0`, `0 < (deriv g 0).re`,
`(deriv g 0).im = 0`, and `∀ w ∈ ball 0 1, w ≠ 0 → g w ≠ 0`. If `g` extends continuously to
`ball 0 1 ∪ ((↑) '' U)` (`U ⊆ Circle` open) with `‖g ζ‖ = 1` on `U`, and
`κ := -Real.log (deriv g 0).re`, then `g w = w * exp (-F w)` on `ball 0 1 ∪ ((↑) '' U)` for a
Carathéodory function `F` holomorphic on `ℂ \ ((↑) '' Uᶜ)` satisfying `F 0 = κ` and explicit
`1 / δ` and `1 / δ ^ 2` estimates for `F`, `deriv F`, `g - id`, and interior `deriv g - 1`. -/
theorem herglotz_c1_stability_of_unimodular_arc
    {g : ℂ → ℂ} {U : Set Circle}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_nz : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g w ≠ 0)
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0)
    (hg_deriv_re : 0 < (deriv g 0).re)
    (hg_deriv_im : (deriv g 0).im = 0)
    (hU : IsOpen U)
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)))
    (hg_unimod : ∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) :
    let κ := -Real.log (deriv g 0).re
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (((↑) : Circle → ℂ) '' Uᶜ)ᶜ ∧ IsCaratheodoryOnDisc F ∧
      F 0 = (κ : ℂ) ∧
      (∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U), g w = w * Complex.exp (-F w)) ∧
      (∀ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖F w‖ ≤ (2 / δ) * κ ∧
        ‖deriv F w‖ ≤ (2 / δ ^ 2) * κ ∧
        ‖g w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1)) ∧
      (∀ δ > 0, ∀ w ∈ ball (0 : ℂ) 1, (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖deriv g w - 1‖ ≤ (Real.exp ((2 / δ) * κ) - 1) +
          ‖w‖ * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)) := by
  intro κ
  obtain ⟨μ, _, hμU, hμ_mass, hrep⟩ := exists_herglotzMeasure_of_unimodular_arc
    hg_diff hg_nz hg_maps hg_zero hg_deriv_re hg_deriv_im hU hg_cont hg_unimod
  refine ⟨μ.herglotzTransform, differentiableOn_herglotzTransform_of_measure_eq_zero hU hμU,
    isCaratheodoryOnDisc_iff.mpr
      ⟨μ.differentiableOn_herglotzTransform, fun w hw ↦ μ.re_herglotzTransform_nonneg hw⟩,
    by simp [Measure.herglotzTransform_zero, hμ_mass, κ], hrep, ?_, ?_⟩
  · intro δ hδ w hw hdist
    have hF_bd : ‖μ.herglotzTransform w‖ ≤ (2 / δ) * κ := by
      simpa [hμ_mass, κ] using norm_herglotzTransform_le_two_div_of_measure_eq_zero hμU hδ hw hdist
    have hF'_bd : ‖deriv μ.herglotzTransform w‖ ≤ (2 / δ ^ 2) * κ := by
      simpa [hμ_mass, κ] using norm_deriv_herglotzTransform_le_of_measure_eq_zero hμU hδ hdist
    have hg_sub : ‖g w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1) := by
      rw [hrep w (mem_ball_union_coe_image_of_norm_le_one hδ hw hdist), show w * Complex.exp
        (-μ.herglotzTransform w) - w = w * (Complex.exp (-μ.herglotzTransform w) - 1) by ring,
        norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_exp_sub_one_le_exp_norm_sub_one _).trans ?_)
        (norm_nonneg w)
      rw [norm_neg]; exact sub_le_sub_right (Real.exp_le_exp.mpr hF_bd) 1
    exact ⟨hF_bd, hF'_bd, hg_sub⟩
  · intro δ hδ w hw hdist
    have hF_bd : ‖μ.herglotzTransform w‖ ≤ (2 / δ) * κ := by
      simpa [hμ_mass, κ] using norm_herglotzTransform_le_two_div_of_measure_eq_zero hμU hδ
        (mem_ball_zero_iff.mp hw).le hdist
    have hF'_bd : ‖deriv μ.herglotzTransform w‖ ≤ (2 / δ ^ 2) * κ := by
      simpa [hμ_mass, κ] using norm_deriv_herglotzTransform_le_of_measure_eq_zero hμU hδ hdist
    have hev : g =ᶠ[𝓝 w] fun z ↦ z * Complex.exp (-μ.herglotzTransform z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz ↦ hrep z (Or.inl hz)
    exact norm_deriv_mul_exp_neg_sub_one_le hev
      (μ.differentiableOn_herglotzTransform.differentiableAt (isOpen_ball.mem_nhds hw))
      hF_bd hF'_bd

/-- Univalent specialization (`InjOn g (ball 0 1)`) of
`Complex.herglotz_c1_stability_of_unimodular_arc`. -/
theorem herglotz_c1_stability_of_unimodular_arc_of_injOn
    {g : ℂ → ℂ} {U : Set Circle}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg_inj : InjOn g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hg_zero : g 0 = 0)
    (hg_deriv_re : 0 < (deriv g 0).re) (hg_deriv_im : (deriv g 0).im = 0) (hU : IsOpen U)
    (hg_cont : ContinuousOn g (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)))
    (hg_unimod : ∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) :
    let κ := -Real.log (deriv g 0).re
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (((↑) : Circle → ℂ) '' Uᶜ)ᶜ ∧ IsCaratheodoryOnDisc F ∧
      F 0 = (κ : ℂ) ∧
      (∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U), g w = w * Complex.exp (-F w)) ∧
      (∀ δ > 0, ∀ w : ℂ, ‖w‖ ≤ 1 → (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖F w‖ ≤ (2 / δ) * κ ∧ ‖deriv F w‖ ≤ (2 / δ ^ 2) * κ ∧
        ‖g w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1)) ∧
      (∀ δ > 0, ∀ w ∈ ball (0 : ℂ) 1, (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖deriv g w - 1‖ ≤ (Real.exp ((2 / δ) * κ) - 1) +
          ‖w‖ * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)) :=
  herglotz_c1_stability_of_unimodular_arc hg_diff
    (fun _ hw hne h0 ↦ hne (hg_inj hw (mem_ball_self zero_lt_one) (h0.trans hg_zero.symm)))
    hg_maps hg_zero hg_deriv_re hg_deriv_im hU hg_cont hg_unimod

/-- **Boundary-holomorphic $C^1$ stability for disc self-maps unimodular on an open arc.** When `g`
is holomorphic on an open set `W ⊇ ball 0 1 ∪ ((↑) '' U)`, the `C^1` bound on `‖deriv g w - 1‖`
extends up to the boundary arc `U` at every `w ∈ W` with `‖w‖ ≤ 1` and
`∀ ζ ∉ U, δ ≤ ‖(ζ : ℂ) - w‖`. -/
theorem herglotz_c1_stability_of_unimodular_arc_holomorphic
    {g : ℂ → ℂ} {U : Set Circle} {W : Set ℂ}
    (hU : IsOpen U) (hW : IsOpen W)
    (hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W)
    (hg_diff : DifferentiableOn ℂ g W)
    (hg_nz : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g w ≠ 0)
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0)
    (hg_deriv_re : 0 < (deriv g 0).re)
    (hg_deriv_im : (deriv g 0).im = 0)
    (hg_unimod : ∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) :
    let κ := -Real.log (deriv g 0).re
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (((↑) : Circle → ℂ) '' Uᶜ)ᶜ ∧ IsCaratheodoryOnDisc F ∧
      F 0 = (κ : ℂ) ∧
      (∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U), g w = w * Complex.exp (-F w)) ∧
      (∀ δ > 0, ∀ w ∈ W, ‖w‖ ≤ 1 → (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖F w‖ ≤ (2 / δ) * κ ∧
        ‖deriv F w‖ ≤ (2 / δ ^ 2) * κ ∧
        ‖g w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1) ∧
        ‖deriv g w - 1‖ ≤ (Real.exp ((2 / δ) * κ) - 1) +
          ‖w‖ * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)) := by
  intro κ
  obtain ⟨F, hF_diff, hF_car, hF0, hF_eq, hF_bd, _⟩ :=
    herglotz_c1_stability_of_unimodular_arc (hg_diff.mono (subset_union_left.trans hUW))
      hg_nz hg_maps hg_zero hg_deriv_re hg_deriv_im hU (hg_diff.continuousOn.mono hUW) hg_unimod
  refine ⟨F, hF_diff, hF_car, hF0, hF_eq, fun δ hδ w hwW hw1 hdist ↦ ?_⟩
  obtain ⟨hFb, hF'b, hgb⟩ := hF_bd δ hδ w hw1 hdist
  change ‖F w‖ ≤ (2 / δ) * κ at hFb
  change ‖deriv F w‖ ≤ (2 / δ ^ 2) * κ at hF'b
  refine ⟨hFb, hF'b, hgb, ?_⟩
  have hw_open : w ∈ W ∩ (((↑) : Circle → ℂ) '' Uᶜ)ᶜ :=
    ⟨hwW, ball_union_coe_image_subset_compl_coe_image_compl U
      (mem_ball_union_coe_image_of_norm_le_one hδ hw1 hdist)⟩
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.isOpen_iff.mp (hW.inter (isOpen_compl_coe_image_compl hU)) w hw_open
  let G : ℂ → ℂ := fun z ↦ z * Complex.exp (-F z)
  have hg_an : AnalyticOnNhd ℂ g (ball w r) :=
    (hg_diff.mono (hr_sub.trans inter_subset_left)).analyticOnNhd isOpen_ball
  have hG_an : AnalyticOnNhd ℂ G (ball w r) :=
    (differentiableOn_id.mul
      (hF_diff.mono (hr_sub.trans inter_subset_right)).neg.cexp).analyticOnNhd isOpen_ball
  have hw_cl : w ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.mpr hw1
  obtain ⟨z₀, hz₀_disc, hz₀_dist⟩ := Metric.mem_closure_iff.mp hw_cl r hr
  have hz₀_ball : z₀ ∈ ball w r := by rwa [Metric.mem_ball, dist_comm]
  have hev_w : g =ᶠ[𝓝 w] G := Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr))
    (hg_an.eqOn_of_preconnected_of_eventuallyEq hG_an (convex_ball w r).isPreconnected hz₀_ball
      (Filter.eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz₀_ball, hz₀_disc⟩)
        fun z hz ↦ hF_eq z (Or.inl hz.2)))
  exact norm_deriv_mul_exp_neg_sub_one_le hev_w
    (hF_diff.differentiableAt ((isOpen_compl_coe_image_compl hU).mem_nhds hw_open.2)) hFb hF'b

/-- Univalent specialization (`InjOn g (ball 0 1)`) of
`Complex.herglotz_c1_stability_of_unimodular_arc_holomorphic`. -/
theorem herglotz_c1_stability_of_unimodular_arc_holomorphic_of_injOn
    {g : ℂ → ℂ} {U : Set Circle} {W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W) (hg_diff : DifferentiableOn ℂ g W)
    (hg_inj : InjOn g (ball (0 : ℂ) 1)) (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : g 0 = 0) (hg_deriv_re : 0 < (deriv g 0).re) (hg_deriv_im : (deriv g 0).im = 0)
    (hg_unimod : ∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) :
    let κ := -Real.log (deriv g 0).re
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (((↑) : Circle → ℂ) '' Uᶜ)ᶜ ∧ IsCaratheodoryOnDisc F ∧
      F 0 = (κ : ℂ) ∧
      (∀ w ∈ ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U), g w = w * Complex.exp (-F w)) ∧
      (∀ δ > 0, ∀ w ∈ W, ‖w‖ ≤ 1 → (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
        ‖F w‖ ≤ (2 / δ) * κ ∧ ‖deriv F w‖ ≤ (2 / δ ^ 2) * κ ∧
        ‖g w - w‖ ≤ ‖w‖ * (Real.exp ((2 / δ) * κ) - 1) ∧
        ‖deriv g w - 1‖ ≤ (Real.exp ((2 / δ) * κ) - 1) +
          ‖w‖ * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)) :=
  herglotz_c1_stability_of_unimodular_arc_holomorphic hU hW hUW hg_diff
    (fun _ hw hne h0 ↦ hne (hg_inj hw (mem_ball_self zero_lt_one) (h0.trans hg_zero.symm)))
    hg_maps hg_zero hg_deriv_re hg_deriv_im hg_unimod

private lemma exists_eta_psi_lt {δ ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, 1 - η < s → s ≤ 1 →
      (Real.exp ((2 / δ) * (-Real.log s)) - 1) +
        Real.exp ((2 / δ) * (-Real.log s)) * ((2 / δ ^ 2) * (-Real.log s)) < ε := by
  let ψ : ℝ → ℝ := fun κ ↦
    (Real.exp ((2 / δ) * κ) - 1) + Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)
  obtain ⟨κ₀, hκ₀, hκ₀_bd⟩ := Metric.continuousAt_iff.mp (by fun_prop : Continuous ψ).continuousAt ε
    hε
  let m : ℝ := min (κ₀ / 2) 1
  have hm_pos : 0 < m := lt_min (half_pos hκ₀) zero_lt_one
  refine ⟨1 - Real.exp (-m),
    ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hm_pos)),
      sub_lt_self 1 (Real.exp_pos (-m))⟩, fun s hs1 hs2 ↦ ?_⟩
  have hexp_lt : Real.exp (-m) < s := by linarith
  have hs_pos : 0 < s := (Real.exp_pos (-m)).trans hexp_lt
  have hκ_nn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs_pos.le hs2)
  have hκ_lt : -Real.log s < κ₀ := by
    have hlog := Real.log_lt_log (Real.exp_pos (-m)) hexp_lt
    rw [Real.log_exp] at hlog
    exact (show -Real.log s < m by linarith).trans_le
      ((min_le_left _ _).trans (half_lt_self hκ₀).le)
  have h := hκ₀_bd (show dist (-Real.log s) 0 < κ₀ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hκ_nn]; exact hκ_lt)
  rw [Real.dist_eq, show ψ 0 = 0 by simp [ψ], sub_zero] at h
  exact (le_abs_self _).trans_lt h

private lemma psi_bounds_of_stability {δ κ w_norm : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ)
    (hw1 : w_norm ≤ 1) {a b : ℝ}
    (ha : a ≤ w_norm * (Real.exp ((2 / δ) * κ) - 1))
    (hb : b ≤ (Real.exp ((2 / δ) * κ) - 1) +
      w_norm * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ)) :
    a ≤ (Real.exp ((2 / δ) * κ) - 1) + Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) ∧
      b ≤ (Real.exp ((2 / δ) * κ) - 1) + Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) := by
  have hterm : 0 ≤ Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) := by positivity
  refine ⟨ha.trans (le_trans (mul_le_mul_of_nonneg_right hw1
    (sub_nonneg.mpr (Real.one_le_exp (by positivity)))) (by linarith)), hb.trans ?_⟩
  have hmul : w_norm * Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) ≤
      Real.exp ((2 / δ) * κ) * ((2 / δ ^ 2) * κ) := by
    rw [mul_assoc]; simpa using mul_le_mul_of_nonneg_right hw1 hterm
  linarith

/-- **Quantitative `ε`-`η` uniform $C^1$ stability on a fixed open arc.** For fixed open
`U ⊆ Circle`, margin `δ > 0`, and tolerance `ε > 0`, there exists `η ∈ (0, 1)` depending only on
`δ` and `ε` such that every admissible self-map with `(deriv g 0).re > 1 - η` satisfies
`‖g w - w‖ < ε` and `‖deriv g w - 1‖ < ε` uniformly on
`{w ∈ W | ‖w‖ ≤ 1 ∧ ∀ ζ ∉ U, δ ≤ ‖(ζ : ℂ) - w‖}`. -/
theorem exists_norm_sub_lt_of_unimodular_arc
    {U : Set Circle} (hU : IsOpen U) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ (g : ℂ → ℂ) (W : Set ℂ),
      IsOpen W → ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W →
      DifferentiableOn ℂ g W → (∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g w ≠ 0) →
      MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) → g 0 = 0 →
      0 < (deriv g 0).re → (deriv g 0).im = 0 → (∀ ζ ∈ U, ‖g (ζ : ℂ)‖ = 1) →
      1 - η < (deriv g 0).re →
      ∀ w ∈ W, ‖w‖ ≤ 1 → (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) →
      ‖g w - w‖ < ε ∧ ‖deriv g w - 1‖ < ε := by
  obtain ⟨η, hη, hpsi⟩ := exists_eta_psi_lt (δ := δ) hε
  refine ⟨η, hη, fun g W hW hUW hg_diff hg_nz hg_maps hg_zero hg_re hg_im hg_unimod hnear
      w hwW hw1 hdist ↦ ?_⟩
  have hκ_nn := nonneg_neg_log_re_deriv_zero_of_mapsTo_ball
    (hg_diff.mono (subset_union_left.trans hUW)) hg_maps hg_zero hg_re hg_im
  have hs_le : (deriv g 0).re ≤ 1 := by
    by_contra hlt; have := Real.log_pos (not_le.mp hlt); linarith
  have hψκ := hpsi (deriv g 0).re hnear hs_le
  obtain ⟨_, _, _, _, _, hstab⟩ := herglotz_c1_stability_of_unimodular_arc_holomorphic
    hU hW hUW hg_diff hg_nz hg_maps hg_zero hg_re hg_im hg_unimod
  obtain ⟨_, _, hgw, hdg⟩ := hstab δ hδ w hwW hw1 hdist
  have hbds := psi_bounds_of_stability hδ hκ_nn hw1 hgw hdg
  exact ⟨hbds.1.trans_lt hψκ, hbds.2.trans_lt hψκ⟩

/-- **Uniform $C^1$ convergence on compact off-singularity sets.** Let `U ⊆ Circle` be open and
`δ > 0`, and let `K := {w : ℂ | ‖w‖ ≤ 1 ∧ ∀ ζ ∉ U, δ ≤ ‖(ζ : ℂ) - w‖}`. Along any filter `l` of
admissible self-maps `g i` extending holomorphically to open sets `W i ⊇ ball 0 1 ∪ ((↑) '' U)`
with `(deriv (g i) 0).re → 1`, both `g i → id` and `deriv (g i) → 1` uniformly on `K`. -/
theorem tendstoUniformlyOn_of_unimodular_arc
    {ι : Type*} {l : Filter ι} {g : ι → ℂ → ℂ} {W : ι → Set ℂ} {U : Set Circle}
    (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ) (hW : ∀ i, IsOpen (W i))
    (hUW : ∀ i, ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W i)
    (hg_diff : ∀ i, DifferentiableOn ℂ (g i) (W i))
    (hg_nz : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g i w ≠ 0)
    (hg_maps : ∀ i, MapsTo (g i) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : ∀ i, g i 0 = 0) (hg_re : ∀ i, 0 < (deriv (g i) 0).re)
    (hg_im : ∀ i, (deriv (g i) 0).im = 0) (hg_unimod : ∀ i, ∀ ζ ∈ U, ‖g i (ζ : ℂ)‖ = 1)
    (htend : Tendsto (fun i ↦ (deriv (g i) 0).re) l (𝓝 1)) :
    let K : Set ℂ := {w : ℂ | ‖w‖ ≤ 1 ∧ ∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖}
    TendstoUniformlyOn g id l K ∧
      TendstoUniformlyOn (fun i w ↦ deriv (g i) w) (fun _ ↦ (1 : ℂ)) l K := by
  intro K; rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩ <;>
  · obtain ⟨η, hη, hstab⟩ := exists_norm_sub_lt_of_unimodular_arc hU hδ hε
    filter_upwards [htend.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith [hη.1]))]
      with i hi w hw
    have hwW : w ∈ W i := hUW i (mem_ball_union_coe_image_of_norm_le_one hδ hw.1 hw.2)
    rw [dist_comm, Complex.dist_eq]
    have h := hstab (g i) (W i) (hW i) (hUW i) (hg_diff i) (hg_nz i) (hg_maps i) (hg_zero i)
      (hg_re i) (hg_im i) (hg_unimod i) hi w hwW hw.1 hw.2
    first | exact h.1 | exact h.2

/-- **Uniform $C^0$ and interior $C^1$ convergence without boundary holomorphy.** When `g i` only
extends continuously to `ball 0 1 ∪ ((↑) '' U)`, `g i → id` uniformly on
`K := {w | ‖w‖ ≤ 1 ∧ ∀ ζ ∉ U, δ ≤ ‖(ζ : ℂ) - w‖}` and `deriv (g i) → 1` uniformly on
`K ∩ ball 0 1`. -/
theorem tendstoUniformlyOn_ball_of_unimodular_arc
    {ι : Type*} {l : Filter ι} {g : ι → ℂ → ℂ} {U : Set Circle}
    (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (hg_diff : ∀ i, DifferentiableOn ℂ (g i) (ball (0 : ℂ) 1))
    (hg_nz : ∀ i, ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → g i w ≠ 0)
    (hg_maps : ∀ i, MapsTo (g i) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg_zero : ∀ i, g i 0 = 0) (hg_re : ∀ i, 0 < (deriv (g i) 0).re)
    (hg_im : ∀ i, (deriv (g i) 0).im = 0)
    (hg_cont : ∀ i, ContinuousOn (g i) (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U)))
    (hg_unimod : ∀ i, ∀ ζ ∈ U, ‖g i (ζ : ℂ)‖ = 1)
    (htend : Tendsto (fun i ↦ (deriv (g i) 0).re) l (𝓝 1)) :
    let K : Set ℂ := {w : ℂ | ‖w‖ ≤ 1 ∧ ∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖}
    TendstoUniformlyOn g id l K ∧
      TendstoUniformlyOn (fun i w ↦ deriv (g i) w) (fun _ ↦ (1 : ℂ)) l (K ∩ ball (0 : ℂ) 1) := by
  intro K; rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  have hs_le : ∀ i, (deriv (g i) 0).re ≤ 1 := fun i ↦ by
    have := nonneg_neg_log_re_deriv_zero_of_mapsTo_ball (hg_diff i) (hg_maps i) (hg_zero i)
      (hg_re i) (hg_im i)
    by_contra hlt; have := Real.log_pos (not_le.mp hlt); linarith
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨η, hη, hpsi⟩ := exists_eta_psi_lt (δ := δ) hε
    filter_upwards [htend.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith [hη.1]))]
      with i hi w hw
    obtain ⟨_, _, _, _, _, hbd, _⟩ := herglotz_c1_stability_of_unimodular_arc
      (hg_diff i) (hg_nz i) (hg_maps i) (hg_zero i) (hg_re i) (hg_im i) hU
      (hg_cont i) (hg_unimod i)
    obtain ⟨_, _, hgw⟩ := hbd δ hδ w hw.1 hw.2
    have hκ_nn := nonneg_neg_log_re_deriv_zero_of_mapsTo_ball (hg_diff i) (hg_maps i) (hg_zero i)
      (hg_re i) (hg_im i)
    rw [dist_comm, Complex.dist_eq]
    exact (psi_bounds_of_stability hδ hκ_nn hw.1 hgw le_rfl).1.trans_lt (hpsi _ hi (hs_le i))
  · obtain ⟨η, hη, hpsi⟩ := exists_eta_psi_lt (δ := δ) hε
    filter_upwards [htend.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith [hη.1]))]
      with i hi w hw
    obtain ⟨_, _, _, _, _, _, hbd'⟩ := herglotz_c1_stability_of_unimodular_arc
      (hg_diff i) (hg_nz i) (hg_maps i) (hg_zero i) (hg_re i) (hg_im i) hU
      (hg_cont i) (hg_unimod i)
    have hκ_nn := nonneg_neg_log_re_deriv_zero_of_mapsTo_ball (hg_diff i) (hg_maps i) (hg_zero i)
      (hg_re i) (hg_im i)
    have h0 : (0 : ℝ) ≤ ‖w‖ * (Real.exp ((2 / δ) * (-Real.log (deriv (g i) 0).re)) - 1) :=
      mul_nonneg (norm_nonneg w) (sub_nonneg.mpr (Real.one_le_exp
        (mul_nonneg (div_nonneg zero_le_two hδ.le) hκ_nn)))
    rw [dist_comm, Complex.dist_eq]
    exact (psi_bounds_of_stability hδ hκ_nn hw.1.1 h0 (hbd' δ hδ w hw.2 hw.1.2)).2.trans_lt
      (hpsi _ hi (hs_le i))

end Stability

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Degenerate `κ = 0` non-vacuity witness: `id : ℂ → ℂ` satisfies all hypotheses of
`Complex.herglotz_c1_stability_of_unimodular_arc_holomorphic_of_injOn` on `U = univ`, `W = univ`,
with representing measure `μ = 0` and `F = 0`. -/
theorem herglotz_c1_stability_id_witness :
    IsOpen (univ : Set Circle) ∧ IsOpen (univ : Set ℂ) ∧
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' (univ : Set Circle)) ⊆ (univ : Set ℂ)) ∧
      DifferentiableOn ℂ (id : ℂ → ℂ) univ ∧ InjOn (id : ℂ → ℂ) (ball 0 1) ∧
      MapsTo (id : ℂ → ℂ) (ball 0 1) (ball 0 1) ∧ (id : ℂ → ℂ) 0 = 0 ∧
      0 < (deriv (id : ℂ → ℂ) 0).re ∧ (deriv (id : ℂ → ℂ) 0).im = 0 ∧
      (∀ ζ ∈ (univ : Set Circle), ‖(id : ℂ → ℂ) (ζ : ℂ)‖ = 1) ∧
      -Real.log (deriv (id : ℂ → ℂ) 0).re = 0 ∧ (0 : Measure Circle).herglotzTransform = 0 := by
  refine ⟨isOpen_univ, isOpen_univ, subset_univ _, differentiableOn_id, Set.injOn_id _,
    mapsTo_id _, rfl, by simp, by simp, fun ζ _ ↦ Circle.norm_coe ζ, by simp, funext fun w ↦ ?_⟩
  simp [Measure.herglotzTransform_def]

/-- The atomic singular inner self-map `g_c(w) = w * exp (-c * (1 + w) / (1 - w))` (`c : ℝ`). -/
noncomputable def exponentialSingularSelfMap (c : ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp (-(c : ℂ) * ((1 + w) / (1 - w)))

/-- Definitional formula for `Complex.exponentialSingularSelfMap`. -/
theorem exponentialSingularSelfMap_def (c : ℝ) :
    exponentialSingularSelfMap c = fun w ↦ w * Complex.exp (-(c : ℂ) * ((1 + w) / (1 - w))) := rfl

/-- Pointwise evaluation formula for `Complex.exponentialSingularSelfMap`. -/
@[simp, grind =]
theorem exponentialSingularSelfMap_apply (c : ℝ) (w : ℂ) :
    exponentialSingularSelfMap c w = w * Complex.exp (-(c : ℂ) * ((1 + w) / (1 - w))) := rfl

/-- `Complex.exponentialSingularSelfMap c` fixes the origin. -/
theorem exponentialSingularSelfMap_zero (c : ℝ) : exponentialSingularSelfMap c 0 = 0 := by simp

/-- Derivative at the origin: `deriv (exponentialSingularSelfMap c) 0 = Real.exp (-c)`. -/
theorem hasDerivAt_exponentialSingularSelfMap_zero (c : ℝ) :
    HasDerivAt (exponentialSingularSelfMap c) ((Real.exp (-c) : ℝ) : ℂ) 0 := by
  have hquo : DifferentiableAt ℂ (fun w : ℂ ↦ (1 + w) / (1 - w)) 0 :=
    (differentiableAt_const 1 |>.add differentiableAt_id).div
      (differentiableAt_const 1 |>.sub differentiableAt_id) (by norm_num)
  have hexp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-(c : ℂ) * ((1 + w) / (1 - w)))) 0 :=
    ((differentiableAt_const _).mul hquo).cexp
  rw [exponentialSingularSelfMap_def]; convert (hasDerivAt_id' (0 : ℂ)).mul hexp.hasDerivAt using 1
  simp

/-- Holomorphicity of `Complex.exponentialSingularSelfMap c` on `ℂ \ {1}`. -/
theorem differentiableOn_exponentialSingularSelfMap (c : ℝ) :
    DifferentiableOn ℂ (exponentialSingularSelfMap c) {(1 : ℂ)}ᶜ := fun w hw ↦ by
  have hquo : DifferentiableAt ℂ (fun z : ℂ ↦ (1 + z) / (1 - z)) w :=
    (differentiableAt_const 1 |>.add differentiableAt_id).div
      (differentiableAt_const 1 |>.sub differentiableAt_id)
      (sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hw)))
  exact (differentiableAt_id.mul ((differentiableAt_const _).mul hquo).cexp).differentiableWithinAt

private lemma re_cayley_pos_of_mem_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re := by
  have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := w)) 1
  simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
    norm_one, one_pow] at hp
  rw [← hp]
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hne : 1 - w ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
    rw [← h1, norm_one] at hw1; exact lt_irrefl 1 hw1
  exact div_pos (by nlinarith [norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- For `0 < c`, `Complex.exponentialSingularSelfMap c` maps `Metric.ball 0 1` into
`Metric.ball 0 1`, vanishes only at `0`, and is unimodular on `Circle \ {1}`. -/
theorem exponentialSingularSelfMap_mapping_properties {c : ℝ} (hc : 0 < c) :
    MapsTo (exponentialSingularSelfMap c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → exponentialSingularSelfMap c w ≠ 0) ∧
      (∀ ζ ∈ ({(1 : Circle)}ᶜ : Set Circle), ‖exponentialSingularSelfMap c (ζ : ℂ)‖ = 1) := by
  refine ⟨fun w hw ↦ ?_, fun w _ hne ↦ ?_, fun ζ _ ↦ ?_⟩
  · have hre := re_cayley_pos_of_mem_ball hw
    have hre_neg : (-(c : ℂ) * ((1 + w) / (1 - w))).re < 0 := by
      have : (-(c : ℂ) * ((1 + w) / (1 - w))).re = -c * ((1 + w) / (1 - w)).re := by simp
      rw [this]; nlinarith
    rw [mem_ball_zero_iff, exponentialSingularSelfMap_apply, norm_mul, Complex.norm_exp]
    have h1 := Real.exp_lt_one_iff.mpr hre_neg; have h2 := mem_ball_zero_iff.mp hw
    nlinarith [norm_nonneg w, Real.exp_pos (-(c : ℂ) * ((1 + w) / (1 - w))).re]
  · simp [hne, Complex.exp_ne_zero]
  · have hre0 : ((1 + (ζ : ℂ)) / (1 - (ζ : ℂ))).re = 0 := by
      have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := (ζ : ℂ))) 1
      simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
        norm_one, one_pow, Circle.norm_coe, sub_self, zero_div] at hp
      exact hp.symm
    have hre_exp : (-(c : ℂ) * ((1 + (ζ : ℂ)) / (1 - (ζ : ℂ)))).re = 0 := by simp [hre0]
    rw [exponentialSingularSelfMap_apply, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp,
      hre_exp, Real.exp_zero]

/-- Explicit Herglotz transform of the weighted Dirac mass `c • Measure.dirac (1 : Circle)`. -/
theorem herglotzTransform_smul_dirac_one {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    ((ENNReal.ofReal c) • Measure.dirac (1 : Circle)).herglotzTransform w =
      (c : ℂ) * ((1 + w) / (1 - w)) := by
  rw [Measure.herglotzTransform_def, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hc, Complex.real_smul, Circle.coe_one]

/-- **Sharpness witness for the `1 / δ` and `1 / δ ^ 2` concentration bounds.** For `0 < c`,
`g = Complex.exponentialSingularSelfMap c`, `U = {1}ᶜ`, `W = {1}ᶜ`, and
`μ = (ENNReal.ofReal c) • Measure.dirac 1` satisfy all hypotheses of
`Complex.herglotz_c1_stability_of_unimodular_arc_holomorphic` with `κ = c`, and at
`w = ((1 - δ : ℝ) : ℂ)` (`δ ∈ (0, 1)`) attain `‖F w‖ = c * (2 - δ) / δ ≥ (1 / δ) * c` and
`‖deriv F w‖ = (2 / δ ^ 2) * c`. -/
theorem exponentialSingularSelfMap_sharpness_witness {c : ℝ} (hc : 0 < c) :
    let U : Set Circle := {(1 : Circle)}ᶜ
    let W : Set ℂ := {(1 : ℂ)}ᶜ
    let μ : Measure Circle := (ENNReal.ofReal c) • Measure.dirac (1 : Circle)
    IsOpen U ∧ IsOpen W ∧ (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W) ∧
      DifferentiableOn ℂ (exponentialSingularSelfMap c) W ∧
      (∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → exponentialSingularSelfMap c w ≠ 0) ∧
      MapsTo (exponentialSingularSelfMap c) (ball 0 1) (ball 0 1) ∧
      exponentialSingularSelfMap c 0 = 0 ∧ 0 < (deriv (exponentialSingularSelfMap c) 0).re ∧
      (deriv (exponentialSingularSelfMap c) 0).im = 0 ∧
      (∀ ζ ∈ U, ‖exponentialSingularSelfMap c (ζ : ℂ)‖ = 1) ∧
      -Real.log (deriv (exponentialSingularSelfMap c) 0).re = c ∧
      (∀ w ∈ W, μ.herglotzTransform w = (c : ℂ) * ((1 + w) / (1 - w))) ∧
      (∀ δ ∈ Ioo (0 : ℝ) 1, let w : ℂ := ((1 - δ : ℝ) : ℂ)
        w ∈ ball (0 : ℂ) 1 ∧ (∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖) ∧
        ‖μ.herglotzTransform w‖ = c * (2 - δ) / δ ∧
        (1 / δ) * c ≤ ‖μ.herglotzTransform w‖ ∧
        ‖deriv μ.herglotzTransform w‖ = (2 / δ ^ 2) * c) := by
  intro U W μ
  obtain ⟨hmaps, hnz, hunimod⟩ := exponentialSingularSelfMap_mapping_properties hc
  have hd0 : deriv (exponentialSingularSelfMap c) 0 = ((Real.exp (-c) : ℝ) : ℂ) :=
    (hasDerivAt_exponentialSingularSelfMap_zero c).deriv
  have hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W := by
    rintro w (hw | ⟨ζ, hζ, rfl⟩) h1
    · rw [h1, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl 1 hw
    · exact hζ (Circle.coe_injective (by simpa using h1))
  refine ⟨isOpen_compl_singleton, isOpen_compl_singleton, hUW,
    differentiableOn_exponentialSingularSelfMap c, hnz, hmaps,
    exponentialSingularSelfMap_zero c, by simp only [hd0, Complex.ofReal_re, Real.exp_pos],
    by simp only [hd0, Complex.ofReal_im], hunimod,
    by simp only [hd0, Complex.ofReal_re, Real.log_exp, neg_neg],
    fun w _ ↦ herglotzTransform_smul_dirac_one hc.le w, fun δ hδ ↦ ?_⟩
  dsimp only
  let w : ℂ := ((1 - δ : ℝ) : ℂ)
  have hball : w ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ.2])]
    linarith [hδ.1]
  have hdist : ∀ ζ : Circle, ζ ∉ U → δ ≤ ‖(ζ : ℂ) - w‖ := fun ζ hζ ↦ by
    obtain rfl : ζ = 1 := not_not.mp hζ
    rw [Circle.coe_one, show (1 : ℂ) - w = (δ : ℂ) by dsimp [w]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
  have hFw : μ.herglotzTransform w = (((c * (2 - δ) / δ : ℝ) : ℂ)) := by
    rw [herglotzTransform_smul_dirac_one hc.le w,
      show (1 : ℂ) - w = (δ : ℂ) by dsimp [w]; push_cast; ring,
      show (1 : ℂ) + w = ((2 - δ : ℝ) : ℂ) by dsimp [w]; push_cast; ring]; push_cast; ring
  have hF_norm : ‖μ.herglotzTransform w‖ = c * (2 - δ) / δ := by
    rw [hFw, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (mul_nonneg hc.le
      (by linarith [hδ.2])) hδ.1.le)]
  have hF_low : (1 / δ) * c ≤ ‖μ.herglotzTransform w‖ := by
    rw [hF_norm, show (1 / δ) * c = c * 1 / δ by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hδ.2]) hc.le) hδ.1.le
  have hd_eq : HasDerivAt μ.herglotzTransform (2 * (c : ℂ) / (1 - w) ^ 2) w := by
    rw [funext (herglotzTransform_smul_dirac_one hc.le)]
    have hne : (1 : ℂ) - w ≠ 0 := by
      rw [show (1 : ℂ) - w = (δ : ℂ) by dsimp [w]; push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr hδ.1.ne'
    have hd1 : HasDerivAt (fun z : ℂ ↦ (1 + z) / (1 - z)) (2 / (1 - w) ^ 2) w := by
      convert ((hasDerivAt_id' w).const_add 1).div ((hasDerivAt_id' w).const_sub 1) hne using 1
      field_simp [hne]; ring
    exact (hd1.const_mul (c : ℂ)).congr_deriv (by ring)
  have hF'_norm : ‖deriv μ.herglotzTransform w‖ = (2 / δ ^ 2) * c := by
    rw [hd_eq.deriv, show (1 : ℂ) - w = (δ : ℂ) by dsimp [w]; push_cast; ring,
      show 2 * (c : ℂ) / (δ : ℂ) ^ 2 = (((2 / δ ^ 2 * c : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact ⟨hball, hdist, hF_norm, hF_low, hF'_norm⟩

/-- Explicit univalent slit self-map `g_a` (`a : ℝ`) mapping `ball 0 1` conformally onto the slit
disc `ball 0 1 \ [r_a, 1)` with `g_a 0 = 0`, `g_a'(0) = 1 / (1 + a ^ 2) ∈ (0, 1)` (for `a > 0`),
and `|g_a| = 1` on an open arc around `-1`. -/
noncomputable def slitSelfMap (a : ℝ) (w : ℂ) : ℂ :=
  let u := (1 + w) / (1 - w)
  let xi := (Real.sqrt (1 + a ^ 2) : ℂ) * u / (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)
  (xi - 1) / (xi + 1)

/-- Definitional formula for `Complex.slitSelfMap`. -/
theorem slitSelfMap_def (a : ℝ) :
    slitSelfMap a = fun w ↦
      let u := (1 + w) / (1 - w)
      let xi := (Real.sqrt (1 + a ^ 2) : ℂ) * u / (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)
      (xi - 1) / (xi + 1) := rfl

/-- Pointwise evaluation formula for `Complex.slitSelfMap`. -/
@[simp, grind =]
theorem slitSelfMap_apply (a : ℝ) (w : ℂ) :
    slitSelfMap a w =
      let u := (1 + w) / (1 - w)
      let xi := (Real.sqrt (1 + a ^ 2) : ℂ) * u / (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)
      (xi - 1) / (xi + 1) := rfl

private lemma re_cpow_two_inv_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((2 : ℂ)⁻¹)).re := by
  have hz0 := Complex.slitPlane_ne_zero hz
  rw [show ((2 : ℂ)⁻¹) = (((2⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero hz0, Complex.exp_re,
    show (Complex.log z * ((2⁻¹ : ℝ) : ℂ)).im = z.arg * 2⁻¹ by simp [Complex.log_im]]
  have harg_lt : |z.arg| < Real.pi := abs_lt.mpr ⟨Complex.neg_pi_lt_arg z,
    lt_of_le_of_ne (Complex.arg_le_pi z) fun hpi ↦ by
      rw [Complex.arg_eq_pi_iff] at hpi; rw [Complex.mem_slitPlane_iff] at hz
      rcases hz with hre | him
      · linarith [hpi.1]
      · exact him hpi.2⟩
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp harg_lt).1], by linarith [(abs_lt.mp harg_lt).2]⟩)

private lemma one_add_sq_mul_sq_mem_slitPlane {a : ℝ} {u : ℂ} (hu : 0 < u.re) :
    1 + (a : ℂ) ^ 2 * u ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases ha : a = 0
  · left; simp [ha]
  · by_cases huim : u.im = 0
    · left
      have hre : (1 + (a : ℂ) ^ 2 * u ^ 2).re = 1 + a ^ 2 * u.re ^ 2 := by
        have hu' : u = (u.re : ℂ) := Complex.ext rfl huim; rw [hu']; norm_cast
      rw [hre]; positivity
    · right
      have him : (1 + (a : ℂ) ^ 2 * u ^ 2).im = 2 * a ^ 2 * u.re * u.im := by
        simp [sq, mul_im, add_im]; ring
      rw [him]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha)) hu.ne')
        huim

private lemma re_slitXi_pos {a : ℝ} {u : ℂ} (hu : 0 < u.re) :
    0 < ((Real.sqrt (1 + a ^ 2) : ℂ) * u /
      (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)).re := by
  set s : ℂ := (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)
  have hs_re := re_cpow_two_inv_pos_of_mem_slitPlane (one_add_sq_mul_sq_mem_slitPlane (a := a) hu)
  have hs_ne : s ≠ 0 := fun h0 ↦ by
    have hre0 : ((1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)).re = 0 := by
      change s.re = 0; rw [h0, zero_re]
    linarith
  have hs_sq : s ^ 2 = 1 + (a : ℂ) ^ 2 * u ^ 2 := by dsimp [s]; simp
  have him_eq : s.re * s.im = a ^ 2 * u.re * u.im := by
    have him := congrArg im hs_sq
    simp only [sq, mul_im, add_im, one_im, zero_add, Complex.ofReal_re, Complex.ofReal_im,
      mul_re, mul_zero, sub_zero, zero_mul, add_zero] at him; linarith
  have hnum_pos : 0 < u.re * s.re + u.im * s.im := by
    have hprod : s.re * (u.re * s.re + u.im * s.im) = u.re * (s.re ^ 2 + a ^ 2 * u.im ^ 2) :=
      calc s.re * (u.re * s.re + u.im * s.im) = u.re * s.re ^ 2 + u.im * (s.re * s.im) := by ring
        _ = u.re * (s.re ^ 2 + a ^ 2 * u.im ^ 2) := by rw [him_eq]; ring
    exact pos_of_mul_pos_right (hprod ▸ mul_pos hu (by positivity)) hs_re.le
  rw [div_re, normSq_eq_norm_sq, show ((Real.sqrt (1 + a ^ 2) : ℂ) * u).re =
      Real.sqrt (1 + a ^ 2) * u.re by simp,
    show ((Real.sqrt (1 + a ^ 2) : ℂ) * u).im = Real.sqrt (1 + a ^ 2) * u.im by simp,
    ← add_div, show Real.sqrt (1 + a ^ 2) * u.re * s.re + Real.sqrt (1 + a ^ 2) * u.im * s.im =
      Real.sqrt (1 + a ^ 2) * (u.re * s.re + u.im * s.im) by ring]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hnum_pos)
    (sq_pos_of_pos (norm_pos_iff.mpr hs_ne))

private lemma slitXi_injOn (a : ℝ) :
    InjOn (fun u : ℂ ↦ (Real.sqrt (1 + a ^ 2) : ℂ) * u /
      (1 + (a : ℂ) ^ 2 * u ^ 2) ^ ((2 : ℂ)⁻¹)) {u : ℂ | 0 < u.re} := by
  intro u₁ hu₁ u₂ hu₂ heq
  have hsq_eq := congrArg (· ^ 2) heq
  rw [div_pow, div_pow, mul_pow, mul_pow, Complex.cpow_ofNat_inv_pow,
    Complex.cpow_ofNat_inv_pow, show ((Real.sqrt (1 + a ^ 2) : ℂ)) ^ 2 =
      ((1 + a ^ 2 : ℝ) : ℂ) by rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]] at hsq_eq
  have hden1 := Complex.slitPlane_ne_zero (one_add_sq_mul_sq_mem_slitPlane (a := a) hu₁)
  have hden2 := Complex.slitPlane_ne_zero (one_add_sq_mul_sq_mem_slitPlane (a := a) hu₂)
  have hcross := (div_eq_div_iff hden1 hden2).mp hsq_eq
  have hsq_u : u₁ ^ 2 = u₂ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp (show ((1 + a ^ 2 : ℝ) : ℂ) *
    (u₁ ^ 2 - u₂ ^ 2) = 0 by linear_combination hcross)).resolve_left
    (Complex.ofReal_ne_zero.mpr (by positivity)))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with rfl | hneg
  · rfl
  · exfalso
    have hre : u₁.re = -u₂.re := by simp [hneg]
    linarith [hu₁.out, hu₂.out]

/-- **Univalent non-vacuity witness (`slitSelfMap`).** For every `a > 0`, `Complex.slitSelfMap a`
is holomorphic on an open set `W ⊇ ball 0 1 ∪ ((↑) '' U)` around an open arc `U ⊆ Circle`
containing `-1` (and omitting `1`), is injective on `ball 0 1`, maps `ball 0 1` into `ball 0 1`,
fixes `0`, satisfies `deriv (slitSelfMap a) 0 = (1 + a ^ 2)⁻¹ ∈ (0, 1)`, and has boundary modulus
`1` on `U`. -/
theorem slitSelfMap_univalent_witness {a : ℝ} (ha : 0 < a) :
    ∃ (U : Set Circle) (W : Set ℂ), IsOpen U ∧ IsOpen W ∧ (-1 : Circle) ∈ U ∧ (1 : Circle) ∉ U ∧
      (ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W) ∧
      DifferentiableOn ℂ (slitSelfMap a) W ∧ InjOn (slitSelfMap a) (ball (0 : ℂ) 1) ∧
      MapsTo (slitSelfMap a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧ slitSelfMap a 0 = 0 ∧
      deriv (slitSelfMap a) 0 = ((1 / (1 + a ^ 2) : ℝ) : ℂ) ∧
      0 < (deriv (slitSelfMap a) 0).re ∧ (deriv (slitSelfMap a) 0).im = 0 ∧
      (∀ ζ ∈ U, ‖slitSelfMap a (ζ : ℂ)‖ = 1) := by
  let u : ℂ → ℂ := fun w ↦ (1 + w) / (1 - w)
  let s : ℂ → ℂ := fun w ↦ (1 + (a : ℂ) ^ 2 * u w ^ 2) ^ ((2 : ℂ)⁻¹)
  let xi : ℂ → ℂ := fun w ↦ (Real.sqrt (1 + a ^ 2) : ℂ) * u w / s w
  let S₁ : Set ℂ := {w : ℂ | w ≠ 1 ∧ 1 + (a : ℂ) ^ 2 * u w ^ 2 ∈ Complex.slitPlane}
  let W : Set ℂ := {w : ℂ | w ∈ S₁ ∧ xi w + 1 ≠ 0}
  let U : Set Circle := {ζ : Circle | (ζ : ℂ) ∈ W}
  have hu_cont : ContinuousOn u {(1 : ℂ)}ᶜ :=
    (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
      fun w hw ↦ sub_ne_zero.mpr (Ne.symm hw)
  have hq_cont : ContinuousOn (fun z ↦ 1 + (a : ℂ) ^ 2 * u z ^ 2) {(1 : ℂ)}ᶜ :=
    continuousOn_const.add (continuousOn_const.mul (hu_cont.pow 2))
  have hS₁_open : IsOpen S₁ := by
    rw [isOpen_iff_mem_nhds]; rintro w ⟨hw1, hw_slit⟩
    exact Filter.inter_mem (isOpen_compl_singleton.mem_nhds hw1)
      ((hq_cont.continuousAt (isOpen_compl_singleton.mem_nhds hw1)).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hw_slit))
  have hxi_cont : ContinuousOn xi S₁ := by
    have hs_cont : ContinuousOn s S₁ := fun w hw ↦
      ((hq_cont.continuousAt (isOpen_compl_singleton.mem_nhds hw.1)).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mp hw.2)).continuousWithinAt
    have hnum_cont : ContinuousOn (fun z ↦ (Real.sqrt (1 + a ^ 2) : ℂ) * u z) S₁ :=
      continuousOn_const.mul (hu_cont.mono fun _ hz ↦ hz.1)
    exact (hnum_cont.div hs_cont) fun w hw h0 ↦ by
      have hre := re_cpow_two_inv_pos_of_mem_slitPlane hw.2
      have hre0 : ((1 + (a : ℂ) ^ 2 * u w ^ 2) ^ ((2 : ℂ)⁻¹)).re = 0 := by
        change (s w).re = 0; rw [h0, zero_re]
      linarith
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; rintro w ⟨hwS, hw_ne⟩
    exact Filter.inter_mem (hS₁_open.mem_nhds hwS)
      (((hxi_cont.continuousAt (hS₁_open.mem_nhds hwS)).add continuousAt_const).preimage_mem_nhds
        (isOpen_ne.mem_nhds hw_ne))
  have hball_W : ball (0 : ℂ) 1 ⊆ W := fun w hw ↦ by
    have hne1 : w ≠ 1 := fun h1 ↦ by
      rw [h1, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl 1 hw
    have hu_re := re_cayley_pos_of_mem_ball hw
    have hxi_re : 0 < (xi w).re := re_slitXi_pos (a := a) hu_re
    have hxi1 : xi w + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg re h0; simp only [add_re, one_re, zero_re] at this; linarith
    exact ⟨⟨hne1, one_add_sq_mul_sq_mem_slitPlane hu_re⟩, hxi1⟩
  have hUW : ball (0 : ℂ) 1 ∪ (((↑) : Circle → ℂ) '' U) ⊆ W := by
    rintro w (hw | ⟨ζ, hζ, rfl⟩); exacts [hball_W hw, hζ]
  have hm1_U : (-1 : Circle) ∈ U := by
    change (-1 : ℂ) ∈ W
    have hu0 : u (-1) = 0 := by simp [u]
    have hxi0 : xi (-1) = 0 := by simp [xi, hu0]
    exact ⟨⟨by norm_num, by simp [hu0, Complex.one_mem_slitPlane]⟩, by simp [hxi0]⟩
  have hg_diff : DifferentiableOn ℂ (slitSelfMap a) W := fun w hw ↦ by
    have hu_d : DifferentiableAt ℂ u w := (differentiableAt_const 1 |>.add differentiableAt_id).div
      (differentiableAt_const 1 |>.sub differentiableAt_id) (sub_ne_zero.mpr hw.1.1.symm)
    have hs_d : DifferentiableAt ℂ s w :=
      ((differentiableAt_const 1).add ((differentiableAt_const _).mul (hu_d.pow 2))).cpow_const
        hw.1.2
    have hs_ne : s w ≠ 0 := by
      have hre := re_cpow_two_inv_pos_of_mem_slitPlane hw.1.2
      intro h0
      have hre0 : ((1 + (a : ℂ) ^ 2 * u w ^ 2) ^ ((2 : ℂ)⁻¹)).re = 0 := by
        change (s w).re = 0; rw [h0, zero_re]
      linarith
    have hxi_d : DifferentiableAt ℂ xi w := ((differentiableAt_const _).mul hu_d).div hs_d hs_ne
    exact ((hxi_d.sub_const 1).div (hxi_d.add_const 1) hw.2).differentiableWithinAt
  have hg_inj : InjOn (slitSelfMap a) (ball (0 : ℂ) 1) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have hxi1_re : 0 < (xi w₁).re := re_slitXi_pos (a := a) (re_cayley_pos_of_mem_ball hw₁)
    have hxi2_re : 0 < (xi w₂).re := re_slitXi_pos (a := a) (re_cayley_pos_of_mem_ball hw₂)
    have hne1 : xi w₁ + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have hne2 : xi w₂ + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg re h0; simp only [add_re, one_re, zero_re] at this; linarith
    have hxi_eq : xi w₁ = xi w₂ := by
      change (xi w₁ - 1) / (xi w₁ + 1) = (xi w₂ - 1) / (xi w₂ + 1) at heq
      field_simp [hne1, hne2] at heq; linear_combination (1 / 2 : ℂ) * heq
    have hu_eq := slitXi_injOn a (re_cayley_pos_of_mem_ball hw₁) (re_cayley_pos_of_mem_ball hw₂)
      hxi_eq
    have hw1_ne : 1 - w₁ ≠ 0 := sub_ne_zero.mpr (hball_W hw₁).1.1.symm
    have hw2_ne : 1 - w₂ ≠ 0 := sub_ne_zero.mpr (hball_W hw₂).1.1.symm
    field_simp [hw1_ne, hw2_ne] at hu_eq
    linear_combination (1 / 2 : ℂ) * hu_eq
  have hg_maps : MapsTo (slitSelfMap a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    have hxi_re : 0 < (xi w).re := re_slitXi_pos (a := a) (re_cayley_pos_of_mem_ball hw)
    have hxi1 : xi w + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg re h0; simp only [add_re, one_re, zero_re] at this; linarith
    rw [mem_ball_zero_iff, slitSelfMap_apply, norm_div, div_lt_one (norm_pos_iff.mpr hxi1)]
    change ‖xi w - 1‖ < ‖xi w + 1‖
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im, add_zero]
    nlinarith
  have h1a_pos : (0 : ℝ) < 1 + a ^ 2 := by positivity
  have hu0 : u 0 = 1 := by simp [u]
  have hs0 : s 0 = (Real.sqrt (1 + a ^ 2) : ℂ) := by
    dsimp [s]
    rw [hu0, one_pow, mul_one, show 1 + (a : ℂ) ^ 2 = ((1 + a ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((2 : ℂ)⁻¹) = (((2⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow h1a_pos.le, ← one_div, ← Real.sqrt_eq_rpow]
  have hxi0 : xi 0 = 1 := by
    dsimp [xi]; rw [hu0, mul_one, hs0,
      div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a_pos).ne')]
  have hg0 : slitSelfMap a 0 = 0 := by change (xi 0 - 1) / (xi 0 + 1) = 0; rw [hxi0]; simp
  have hd0 : deriv (slitSelfMap a) 0 = ((1 / (1 + a ^ 2) : ℝ) : ℂ) := by
    have h1a_slit : 1 + (a : ℂ) ^ 2 * u 0 ^ 2 ∈ Complex.slitPlane := by
      rw [hu0]; exact one_add_sq_mul_sq_mem_slitPlane (by simp)
    have hu_d : HasDerivAt u 2 0 := by
      convert ((hasDerivAt_id' (0 : ℂ)).const_add 1).div
        ((hasDerivAt_id' (0 : ℂ)).const_sub 1) (by norm_num) using 1; norm_num
    have hs_in_d : HasDerivAt (fun w ↦ 1 + (a : ℂ) ^ 2 * u w ^ 2) (4 * (a : ℂ) ^ 2) 0 := by
      convert (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add ((hu_d.pow 2).const_mul ((a : ℂ) ^ 2))
        using 1; simp; ring
    have hs_d : HasDerivAt s
        (((2 : ℂ)⁻¹) * ((1 + (a : ℂ) ^ 2) ^ ((2 : ℂ)⁻¹ - 1)) * (4 * (a : ℂ) ^ 2)) 0 := by
      simpa [s, hu0] using hs_in_d.cpow_const (c := (2 : ℂ)⁻¹) h1a_slit
    have hs0_ne : s 0 ≠ 0 := by
      rw [hs0]; exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a_pos).ne'
    have hxi_d := (hu_d.const_mul (Real.sqrt (1 + a ^ 2) : ℂ)).div hs_d hs0_ne
    have hcpow_neg : (1 + (a : ℂ) ^ 2) ^ ((2 : ℂ)⁻¹ - 1) = (Real.sqrt (1 + a ^ 2) : ℂ)⁻¹ := by
      rw [show (2 : ℂ)⁻¹ - 1 = -((2 : ℂ)⁻¹) by ring, Complex.cpow_neg,
        show (1 + (a : ℂ) ^ 2) ^ ((2 : ℂ)⁻¹) = s 0 by dsimp [s]; simp [hu0], hs0]
    have hxi_val :
        ((((Real.sqrt (1 + a ^ 2) : ℂ) * 2) * s 0 -
            ((Real.sqrt (1 + a ^ 2) : ℂ) * u 0) *
              (((2 : ℂ)⁻¹) * ((1 + (a : ℂ) ^ 2) ^ ((2 : ℂ)⁻¹ - 1)) * (4 * (a : ℂ) ^ 2))) /
          s 0 ^ 2) = 2 / ((1 + a ^ 2 : ℝ) : ℂ) := by
      rw [hcpow_neg, hs0, hu0]
      have hsq : (Real.sqrt (1 + a ^ 2) : ℂ) ^ 2 = ((1 + a ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt h1a_pos.le]
      have hne : (Real.sqrt (1 + a ^ 2) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a_pos).ne'
      have hne2 : ((1 + a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
      field_simp [hne, hne2]; rw [hsq]; push_cast; ring
    have hxi_d' : HasDerivAt xi (2 / ((1 + a ^ 2 : ℝ) : ℂ)) 0 := hxi_val ▸ hxi_d
    have hxi1_ne : (fun x ↦ xi x + 1) 0 ≠ 0 := by change xi 0 + 1 ≠ 0; rw [hxi0]; norm_num
    have hg_d : HasDerivAt (slitSelfMap a)
        (((2 / ((1 + a ^ 2 : ℝ) : ℂ)) * (xi 0 + 1) - (xi 0 - 1) * (2 / ((1 + a ^ 2 : ℝ) : ℂ))) /
          (xi 0 + 1) ^ 2) 0 := (hxi_d'.sub_const 1).div (hxi_d'.add_const 1) hxi1_ne
    rw [hg_d.deriv, hxi0]; push_cast; ring
  have hunimod : ∀ ζ ∈ U, ‖slitSelfMap a (ζ : ℂ)‖ = 1 := fun ζ hζ ↦ by
    have hu_re : (u (ζ : ℂ)).re = 0 := by
      have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := (ζ : ℂ))) 1
      simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
        norm_one, one_pow, Circle.norm_coe, sub_self, zero_div] at hp
      exact hp.symm
    have hu_sq : u (ζ : ℂ) ^ 2 = -((u (ζ : ℂ)).im ^ 2 : ℂ) := by
      have hEq : u (ζ : ℂ) = ((u (ζ : ℂ)).im : ℂ) * I :=
        Complex.ext (by simp [hu_re]) (by simp)
      rw [hEq]; simp [mul_pow, I_sq]
    have hreal_arg : 1 + (a : ℂ) ^ 2 * u (ζ : ℂ) ^ 2 =
        ((1 - a ^ 2 * (u (ζ : ℂ)).im ^ 2 : ℝ) : ℂ) := by rw [hu_sq]; push_cast; ring
    have hslit_pos : 0 < 1 - a ^ 2 * (u (ζ : ℂ)).im ^ 2 := by
      have hs_mem := hζ.1.2; rw [hreal_arg, Complex.mem_slitPlane_iff] at hs_mem
      rcases hs_mem with hre | him
      · simp only [Complex.ofReal_re] at hre; exact hre
      · exfalso; simp only [Complex.ofReal_im, ne_eq, not_true_eq_false] at him
    have hs_real : s (ζ : ℂ) = ((Real.sqrt (1 - a ^ 2 * (u (ζ : ℂ)).im ^ 2) : ℝ) : ℂ) := by
      dsimp [s]
      rw [hreal_arg, show ((2 : ℂ)⁻¹) = (((2⁻¹ : ℝ) : ℂ)) by push_cast; rfl,
        ← Complex.ofReal_cpow hslit_pos.le, ← one_div, ← Real.sqrt_eq_rpow]
    have hxi_re : (xi (ζ : ℂ)).re = 0 := by
      dsimp [xi]; rw [hs_real, div_ofReal_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, hu_re]
      simp
    have hnorm_eq : ‖xi (ζ : ℂ) - 1‖ = ‖xi (ζ : ℂ) + 1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp [hxi_re]
    rw [slitSelfMap_apply]; change ‖(xi (ζ : ℂ) - 1) / (xi (ζ : ℂ) + 1)‖ = 1
    rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hζ.2)]
  refine ⟨U, W, hW_open.preimage continuous_subtypeVal, hW_open, hm1_U, fun h1 ↦ h1.1.1 (by simp),
    hUW, hg_diff, hg_inj, hg_maps, hg0, hd0, by rw [hd0, Complex.ofReal_re]; positivity,
    by rw [hd0, Complex.ofReal_im], hunimod⟩

end Witnesses

end Complex

end
