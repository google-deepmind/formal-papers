/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons
import PaperLib.NumericalAnalysis.Approximation.StripTrapezoidal

/-!
# Banach-Space Infinite Trapezoidal Rule and Numerator Sharpness

This module extends the exponential strip trapezoidal quadrature theorem
(`Approximation.tsum_sub_integral_le_of_strip`) from scalar-valued integrands to functions taking
values in an arbitrary complex Banach space `X` without any separability assumption, and proves
that the numerator constant `2` in the geometric error bound is sharp on every nontrivial complex
Banach space.

The proofs combine:
1. Cauchy's circle-average formula in `X` (`DiffContOnCl.circleAverage`) and polar-coordinate area
   integration on discs of radius `d / 2` to establish unconditional lattice norm summability
   `Summable (fun k : ℤ ↦ ‖f (k * τ)‖)` directly without separability;
2. Continuous linear functionals in `StrongDual ℂ X` of norm at most `1` (reducing to the scalar
   strip trapezoidal bound via `ContinuousLinearMap.integral_comp_comm` and
   `ContinuousLinearMap.map_tsum`) together with Hahn–Banach (`exists_dual_vector''`);
3. Entire modulated Gaussian witnesses `z ↦ (exp (-α * z ^ 2) * cos (2π z / h)) • u₀` along a
   unit vector `u₀ ∈ X`, combining lattice resonance `cos (2π k) = 1`, monotone integral comparison
   on `[0, ∞)`, and one-step integration by parts on `ℝ` as `α → 0⁺`.

## Main results

* `Approximation.banach_summable_norm_int_of_strip` and
  `Approximation.banach_summable_norm_int_mul_of_strip`: unconditional norm summability of
  `k ↦ ‖f (k * τ)‖` and `k ↦ ‖f (τ * k)‖` on `ℤ` for functions holomorphic and uniformly
  $L^1$-bounded on `{z : ℂ | |z.im| < d}`.
* `Approximation.banach_summable_int_of_strip` and
  `Approximation.banach_summable_int_mul_of_strip`: unconditional summability in `X` of the
  lattice sample series `k ↦ f (k * τ)` and `k ↦ f (τ * k)`.
* `Approximation.banach_tsum_sub_integral_le_of_strip` and
  `Approximation.banach_integral_sub_tsum_le_of_strip`: geometric Bochner quadrature error bound
  `‖(∫ s : ℝ, f s) - (h : ℂ) • ∑' k : ℤ, f (h * k)‖ ≤ 2 * C_f / (exp (2 * π * a / h) - 1)`
  under uniform horizontal decay on closed substrips.
* `Approximation.banach_integral_sub_tsum_le_of_tendsto_strip`: specialization assuming uniform
  cobounded decay `Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.im| < a}) (𝓝 0)`.
* `Approximation.banach_strip_trapezoidal_numerator_sharp`: sharpness of the numerator constant
  `2` on any nontrivial complex Banach space `X` for every `a > 0` and `κ < 2`.

## References

* Frank Stenger, *Numerical Methods Based on Sinc and Analytic Functions*, Springer Series in
  Computational Mathematics, Vol. 20, Springer, 1993.
* Lloyd N. Trefethen and J. A. C. Weideman, *The exponentially convergent trapezoidal rule*,
  SIAM Review **56** (2014), 385–458, Theorem 5.1.
* Walter Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991.
* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013.
* Andrew Horning, Adam R. Gerlach, *A family of high-order accurate contour integral methods for
  strongly continuous semigroups*, arXiv:2408.07691 (2024) (source licensed under CC BY 4.0).

## Tags

trapezoidal rule, analytic strip, Banach space, Hahn-Banach, quadrature
-/

public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Approximation

/-! ### 1. Banach-Space Area Mean-Value Bound and Lattice Summability -/

section LatticeSummability

private lemma intervalIntegrable_intervalIntegral_of_continuousOn {F : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun x : ℝ ↦ ∫ y in c..d, F x y) volume a b := by
  have hInt : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hleft : IntegrableOn (fun x : ℝ ↦ ∫ y in Set.Icc c d, F x y) (Set.Icc a b) :=
    hInt.integral_prod_left
  have hleft_eq : IntegrableOn (fun x : ℝ ↦ ∫ y in c..d, F x y) (Set.Icc a b) := by
    refine hleft.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hleft_eq.mono_set Ioc_subset_Icc_self)

private lemma intervalIntegral_add_nat_eq_sum {φ : ℝ → ℝ} (hφ : Continuous φ) (a : ℝ) (m : ℕ) :
    ∫ u in a..(a + m), φ u =
      ∑ k ∈ Finset.range m, ∫ u in (a + k)..(a + k + 1), φ u := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha1 : a + ((m + 1 : ℕ) : ℝ) = a + m + 1 := by push_cast; ring
    have h1 : IntervalIntegrable φ volume a (a + m) := hφ.intervalIntegrable _ _
    have h2 : IntervalIntegrable φ volume (a + m) (a + m + 1) := hφ.intervalIntegrable _ _
    rw [Finset.sum_range_succ, ← ih, ha1]
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma sum_unit_intervalIntegrals_le {φ : ℝ → ℝ} (hφ_nn : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable φ) (s : Finset ℤ) :
    ∑ m ∈ s, ∫ u in (m : ℝ)..((m : ℝ) + 1), φ u ≤ ∫ u : ℝ, φ u := by
  have heq : ∑ m ∈ s, ∫ u in (m : ℝ)..((m : ℝ) + 1), φ u =
      ∫ u in (⋃ m ∈ s, Set.Ioc (m : ℝ) ((m : ℝ) + 1)), φ u := by
    rw [integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith)]
    · intro m _; exact measurableSet_Ioc
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro u hu
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [hu.1.2, hu.2.1]
      · have hle : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith [hu.1.1, hu.2.2]
    · intro m _; exact hφ_int.integrableOn
  rw [heq]
  exact setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)

section Banach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma banach_two_pi_mul_norm_le_integral_circle {f : ℂ → X} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hr₀_lt : r₀ < d) (x₀ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 r₀) :
    2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤
      ∫ θ in (-Real.pi)..Real.pi,
        r * ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
  have hdiff_ball : DiffContOnCl ℂ f (Metric.ball (x₀ : ℂ) |r|) := by
    have him : ∀ z : ℂ, |z.im| ≤ ‖z - (x₀ : ℂ)‖ := fun z ↦ by
      simpa [sub_im, ofReal_im] using Complex.abs_im_le_norm (z - (x₀ : ℂ))
    rw [abs_of_pos hr.1]
    refine ⟨hf_diff.mono fun z hz ↦ ?_, hf_diff.continuousOn.mono fun z hz ↦ ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq] at hz
      exact ((him z).trans (hz.le.trans hr.2)).trans_lt hr₀_lt
    · rw [closure_ball (x₀ : ℂ) hr.1.ne', Metric.mem_closedBall, Complex.dist_eq] at hz
      exact (((him z).trans hz).trans hr.2).trans_lt hr₀_lt
  have havg : Real.circleAverage f (x₀ : ℂ) r = f (x₀ : ℂ) := hdiff_ball.circleAverage
  have hnorm_avg : ‖f (x₀ : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
    rw [← havg, Real.circleAverage_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
    simpa [circleMap] using intervalIntegral.norm_integral_le_integral_norm
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have hper : Function.Periodic
      (fun θ : ℝ ↦ ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) (2 * Real.pi) :=
    fun θ ↦ by
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
        rw [ofReal_add, add_mul, Complex.exp_add]; simp [ofReal_mul, ofReal_ofNat]
      simp only [hexp]
  have hshift_per : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ =
      ∫ θ in (-Real.pi)..Real.pi,
        ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
    simpa [neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  rw [hshift_per] at hnorm_avg
  have h1 : 2 * Real.pi * ‖f (x₀ : ℂ)‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
    (le_inv_mul_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hnorm_avg
  calc 2 * Real.pi * r * ‖f (x₀ : ℂ)‖
      = r * (2 * Real.pi * ‖f (x₀ : ℂ)‖) := by ring
    _ ≤ r * ∫ θ in (-Real.pi)..Real.pi,
          ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
        mul_le_mul_of_nonneg_left h1 hr.1.le
    _ = ∫ θ in (-Real.pi)..Real.pi,
          r * ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
        rw [← intervalIntegral.integral_const_mul]

private lemma banach_norm_le_inv_pi_mul_sq_integral_rect {f : ℂ → X} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < d) (x₀ : ℝ) :
    Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  -- Step 1: Dominate the open-disc integral by the enclosing rectangle.
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2}
  have hB_meas : MeasurableSet B :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hB_sub_box : B ⊆ Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀ := fun p hp ↦ by
    have h1 : |p.1| ^ 2 < |r₀| ^ 2 := by
      rw [sq_abs, sq_abs]; linarith [sq_nonneg p.2, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    have h2 : |p.2| ^ 2 < |r₀| ^ 2 := by
      rw [sq_abs, sq_abs]; linarith [sq_nonneg p.1, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    rw [abs_of_pos hr₀_pos] at h1 h2
    exact ⟨abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h1).le,
      abs_le.mp ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h2).le⟩
  let φ : ℝ × ℝ → ℝ := B.indicator fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖
  have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) := by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt hr₀_lt
  have hInt_box : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) :=
    hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hφ_int : Integrable φ :=
    (integrable_indicator_iff hB_meas).mpr (hInt_box.mono_set hB_sub_box)
  have hInt_upper : ∫ p : ℝ × ℝ, φ p ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have hle1 : ∫ p : ℝ × ℝ, φ p ≤
        ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ := by
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      refine integral_mono hφ_int
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hInt_box)
        fun p ↦ ?_
      by_cases hp : p ∈ B
      · dsimp only [φ]; rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hB_sub_box hp)]
      · dsimp only [φ]; rw [Set.indicator_of_notMem hp]
        exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have hInt_box_prod :
        IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
          (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hInt_box
    refine hle1.trans_eq ?_
    rw [Measure.volume_eq_prod,
      ← setIntegral_prod_swap (Set.Icc (-r₀) r₀) (Set.Icc (-r₀) r₀)
        (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)]
    change ∫ (z : ℝ × ℝ) in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
        ((fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) ∘ Prod.swap) z
        ∂(volume.prod volume) = _
    rw [setIntegral_prod _ hInt_box_prod.swap,
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_add_right_eq_self
        (fun u : ℝ ↦ (Set.Icc (x₀ - r₀) (x₀ + r₀)).indicator
          (fun y : ℝ ↦ ‖f ((y : ℂ) + (v : ℂ) * I)‖) u) x₀]
    congr 1 with u
    by_cases hu : u ∈ Set.Icc (-r₀) r₀
    · have hu' : u + x₀ ∈ Set.Icc (x₀ - r₀) (x₀ + r₀) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
      dsimp only [Function.comp_apply, Prod.swap]; rw [add_comm x₀ u]
    · have hu' : u + x₀ ∉ Set.Icc (x₀ - r₀) (x₀ + r₀) :=
        fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
  -- Step 2: Express the open-disc integral in polar coordinates.
  let g_cyl : ℝ × ℝ → ℝ :=
    fun p : ℝ × ℝ ↦ p.1 * ‖f ((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I))‖
  have hcont_cyl : ContinuousOn g_cyl (Set.Icc 0 r₀ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    refine (continuous_fst.continuousOn).mul (ContinuousOn.norm ?_)
    refine hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_
    have hre : ((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)).im = p.1 * Real.sin p.2 := by
      simp [mul_im, Complex.exp_ofReal_mul_I_im]
    change |((x₀ : ℂ) + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)).im| < d
    rw [hre, abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_right hp.1.1 (Real.abs_sin_le_one p.2)).trans_lt
      (hp.1.2.trans_lt hr₀_lt)
  have hpolar_eq : ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) =
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have h_eqOn : Set.EqOn (fun p ↦ p.1 • φ (polarCoord.symm p))
        ((Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator g_cyl) polarCoord.target := by
      intro p hp
      have hsq_polar : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm p ∈ B ↔ p.1 < r₀ := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < r₀ ^ 2 ↔ p.1 < r₀
        rw [hsq_polar]; exact sq_lt_sq₀ hp.1.le hr₀_pos.le
      by_cases hpr : p.1 < r₀
      · have hp_mem : p ∈ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hpr⟩, hp.2⟩
        dsimp only
        rw [Set.indicator_of_mem hp_mem, smul_eq_mul]
        dsimp only [φ, g_cyl]; rw [Set.indicator_of_mem (hmem_iff.mpr hpr)]
        congr 3; simp only [polarCoord_symm_apply, Complex.exp_ofReal_mul_I]; push_cast; ring
      · have hp_not : p ∉ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpr h.1.2
        dsimp only
        rw [Set.indicator_of_notMem hp_not, smul_eq_mul]
        dsimp only [φ]; rw [Set.indicator_of_notMem (mt hmem_iff.mp hpr), mul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_eqOn]
    have hsub_target : Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hInt_cyl_prod : IntegrableOn g_cyl
        (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using
        (hcont_cyl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_comm, Set.inter_eq_left.mpr hsub_target, Measure.volume_eq_prod,
      setIntegral_prod _ hInt_cyl_prod, intervalIntegral.integral_of_le hr₀_pos.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  -- Step 3: Integrate the circle-average lower bound over radii in [0, r₀].
  have hmono_int : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) :=
    intervalIntegral.integral_mono_on hr₀_pos.le
      (((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 r₀)
      (intervalIntegrable_intervalIntegral_of_continuousOn hr₀_pos.le (by linarith [Real.pi_pos])
        hcont_cyl)
      fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · simp [g_cyl]
        · exact banach_two_pi_mul_norm_le_integral_circle hf_diff hr₀_lt x₀ ⟨hr0, hr.2⟩
  have hcalc : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ =
      Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ := by
    rw [show (fun r : ℝ ↦ 2 * Real.pi * r * ‖f (x₀ : ℂ)‖) =
      fun r : ℝ ↦ (2 * Real.pi * ‖f (x₀ : ℂ)‖) * r by ext r; ring,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  calc Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖
      ≤ ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) :=
        hcalc.symm.trans_le hmono_int
    _ = ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) := hpolar_eq.symm
    _ = ∫ p : ℝ × ℝ, φ p := integral_comp_polarCoord_symm φ
    _ ≤ ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := hInt_upper

private lemma banach_summable_norm_int_unit_of_strip {f : ℂ → X} {d M : ℝ} (hd : 0 < d)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun n : ℤ ↦ ‖f (n : ℂ)‖ := by
  -- Step 1: Bound each lattice point norm by a horizontal integral over [n - N, n + N].
  let r₀ : ℝ := d / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < d := by dsimp only [r₀]; linarith
  let N : ℕ := Nat.ceil r₀
  have hN_ge : r₀ ≤ (N : ℝ) := Nat.le_ceil _
  have hcont_rect : ∀ a b : ℝ,
      ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc a b) := fun a b ↦ by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.1).trans_lt hr₀_lt
  have hbound_n : ∀ n : ℤ,
      ‖f (n : ℂ)‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ *
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    intro n
    have hrect := banach_norm_le_inv_pi_mul_sq_integral_rect hf_diff hr₀_pos hr₀_lt (n : ℝ)
    have hmono_v : ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - r₀)..((n : ℝ) + r₀),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith)
          (hcont_rect _ _))
        (intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith)
          (hcont_rect _ _))
        fun v hv ↦ ?_
      have hcont_uv : ContinuousOn (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
          (Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) :=
        (hcont_rect _ _).comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦ ⟨hv, hu⟩
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (ae_of_all _ fun u ↦ norm_nonneg _) (hcont_uv.intervalIntegrable_of_Icc (by linarith))
    simpa only [Complex.ofReal_intCast] using
      (le_inv_mul_iff₀ (by positivity : 0 < Real.pi * r₀ ^ 2)).mpr (hrect.trans hmono_v)
  -- Step 2: Sum over any finite subset s ⊆ ℤ and swap with the vertical integral.
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := (Real.pi * r₀ ^ 2)⁻¹ * (2 * r₀ * ((2 * N : ℕ) * M))) fun s ↦ ?_
  have h1 : ∑ n ∈ s, ‖f (n : ℂ)‖ ≤
      (Real.pi * r₀ ^ 2)⁻¹ * ∑ n ∈ s,
        ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n _ ↦ hbound_n n
  have hint_v : ∀ n : ℤ, IntervalIntegrable
      (fun v : ℝ ↦ ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖)
      volume (-r₀) r₀ := fun n ↦
    intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith) (hcont_rect _ _)
  -- Step 3: Decompose each [n - N, n + N] into 2N unit intervals to obtain a uniform bound.
  have h2 : ∑ n ∈ s,
        ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
      ∫ _v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M := by
    have hint_sum : IntervalIntegrable
        (fun v : ℝ ↦ ∑ n ∈ s, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖)
        volume (-r₀) r₀ := by
      have heq : (∑ n ∈ s, fun v : ℝ ↦
            ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖) =
          fun v : ℝ ↦ ∑ n ∈ s,
            ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
        ext v; simp
      exact heq ▸ IntervalIntegrable.sum s fun n _ ↦ hint_v n
    rw [← intervalIntegral.integral_finsetSum fun n _ ↦ hint_v n]
    refine intervalIntegral.integral_mono_on (by linarith)
      hint_sum intervalIntegrable_const fun v hv ↦ ?_
    have hv_Ioo : v ∈ Set.Ioo (-d) d := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hφ_cont : Continuous (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
      Continuous.norm (hf_diff.continuousOn.comp_continuous (by fun_prop) fun u ↦ by
        simpa [add_im, ofReal_im, mul_im, I_im, I_re] using abs_lt.mpr hv_Ioo)
    have hsplit_n : ∀ n : ℤ,
        ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
          ∑ k ∈ Finset.range (2 * N),
            ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
              ‖f ((u : ℂ) + (v : ℂ) * I)‖ := fun n ↦ by
      rw [show (n : ℝ) + N = ((n : ℝ) - N) + ((2 * N : ℕ) : ℝ) by push_cast; ring,
        intervalIntegral_add_nat_eq_sum hφ_cont ((n : ℝ) - N) (2 * N)]
      exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    simp_rw [hsplit_n]; rw [Finset.sum_comm]
    have hM_bound : ∑ k ∈ Finset.range (2 * N),
        ∑ n ∈ s, ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∑ _k ∈ Finset.range (2 * N), M := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      let shift : ℤ ↪ ℤ :=
        ⟨fun n ↦ n - (N : ℤ) + (k : ℤ), fun a b hab ↦ by dsimp only at hab; omega⟩
      rw [show (∑ n ∈ s,
            ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
              ‖f ((u : ℂ) + (v : ℂ) * I)‖) =
          ∑ m ∈ s.map shift, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖f ((u : ℂ) + (v : ℂ) * I)‖ by
        rw [Finset.sum_map]; rfl]
      exact (sum_unit_intervalIntegrals_le (fun _ ↦ norm_nonneg _) (hf_int v hv_Ioo).norm _).trans
        (hf_L1 v hv_Ioo)
    simpa [Finset.sum_const, nsmul_eq_mul] using hM_bound
  have hconst_int : ∫ _v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M = 2 * r₀ * ((2 * N : ℕ) * M) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hconst_int)
    (inv_nonneg.mpr (by positivity)))

/-- For a complex Banach space `X` and `f : ℂ → X` holomorphic on `{z : ℂ | |z.im| < d}` with
Bochner-integrable horizontal slices satisfying `∫ t : ℝ, ‖f (t + b * I)‖ ≤ M` for all
`b ∈ (-d, d)`, the lattice norm sequence `k ↦ ‖f (k * τ)‖` is summable over `ℤ` for every step size
`τ > 0` (requiring no separability hypothesis on `X`). -/
theorem banach_summable_norm_int_of_strip {f : ℂ → X} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun k : ℤ ↦ ‖f (((k : ℝ) * τ : ℝ) : ℂ)‖ := by
  let g : ℂ → X := fun z ↦ f ((τ : ℂ) * z)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | |z.im| < d / τ} := by
    refine hf_diff.comp (differentiable_id.const_mul (τ : ℂ)).differentiableOn fun z hz ↦ ?_
    simpa [mul_im, ofReal_re, ofReal_im, abs_mul, abs_of_pos hτ, lt_div_iff₀' hτ] using hz
  have htb : ∀ {b : ℝ}, b ∈ Set.Ioo (-(d / τ)) (d / τ) → τ * b ∈ Set.Ioo (-d) d := fun hb ↦
    ⟨by nlinarith [(lt_div_iff₀ hτ).mp (neg_lt.mpr hb.1)],
      by nlinarith [(lt_div_iff₀ hτ).mp hb.2]⟩
  have hg_int : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      Integrable (fun t : ℝ ↦ g ((t : ℂ) + (b : ℂ) * I)) := fun b hb ↦
    ((hf_int (τ * b) (htb hb)).comp_mul_left' hτ.ne').congr
      (ae_of_all _ fun t ↦ by dsimp [g]; congr 1; push_cast; ring)
  have hg_L1 : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      ∫ t : ℝ, ‖g ((t : ℂ) + (b : ℂ) * I)‖ ≤ M / τ := by
    intro b hb
    have heq : (fun t : ℝ ↦ ‖g ((t : ℂ) + (b : ℂ) * I)‖) =
        fun t : ℝ ↦ ‖f (((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖ := by
      ext t; dsimp [g]; congr 2; push_cast; ring
    rw [heq, Measure.integral_comp_mul_left (fun t : ℝ ↦ ‖f ((t : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖) τ,
      abs_of_pos (inv_pos.mpr hτ), smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hf_L1 (τ * b) (htb hb)) hτ.le
  exact (banach_summable_norm_int_unit_of_strip (div_pos hd hτ) hg_diff hg_int hg_L1).congr
    fun k ↦ by dsimp [g]; congr 2; push_cast; ring

/-- Symmetric spelling of `Approximation.banach_summable_norm_int_of_strip` with `τ * k`. -/
theorem banach_summable_norm_int_mul_of_strip {f : ℂ → X} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun k : ℤ ↦ ‖f ((τ * (k : ℝ) : ℝ) : ℂ)‖ := by
  simpa only [mul_comm τ] using banach_summable_norm_int_of_strip hd hτ hf_diff hf_int hf_L1

/-- For a complex Banach space `X` and `f : ℂ → X` holomorphic on `{z : ℂ | |z.im| < d}` with
Bochner-integrable horizontal slices satisfying `∫ t : ℝ, ‖f (t + b * I)‖ ≤ M` for all
`b ∈ (-d, d)`, the lattice sample series `k ↦ f (k * τ)` converges unconditionally in `X` for every
step size `τ > 0`. -/
theorem banach_summable_int_of_strip {f : ℂ → X} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun k : ℤ ↦ f (((k : ℝ) * τ : ℝ) : ℂ) :=
  (banach_summable_norm_int_of_strip hd hτ hf_diff hf_int hf_L1).of_norm

/-- Symmetric spelling of `Approximation.banach_summable_int_of_strip` with `τ * k`. -/
theorem banach_summable_int_mul_of_strip {f : ℂ → X} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun k : ℤ ↦ f ((τ * (k : ℝ) : ℝ) : ℂ) :=
  (banach_summable_norm_int_mul_of_strip hd hτ hf_diff hf_int hf_L1).of_norm

end Banach

end LatticeSummability

/-! ### 2. Banach-Space Geometric Strip Trapezoidal Error Bound -/

section QuadratureBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Banach-space infinite strip trapezoidal rule**: if `f : ℂ → X` is holomorphic on the strip
`{z : ℂ | |z.im| < d}`, has Bochner-integrable horizontal slices satisfying
`∫ t : ℝ, ‖f (t + b * I)‖ ≤ M` for all `b ∈ (-d, d)`, and decays uniformly as `|t| → ∞` on every
closed substrip `|b| ≤ b₀ < d`, then
`‖(τ : ℂ) • ∑' k : ℤ, f (k * τ) - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * Real.pi * d / τ) - 1)`. -/
theorem banach_tsum_sub_integral_le_of_strip {f : ℂ → X} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε) :
    ‖(τ : ℂ) • (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, f (t : ℂ)‖ ≤
      2 * M / (Real.exp (2 * Real.pi * d / τ) - 1) := by
  let E : X := (τ : ℂ) • (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, f (t : ℂ)
  obtain ⟨φ, hφ_norm, hφE⟩ := exists_dual_vector'' ℂ E
  have hsum_X : Summable fun k : ℤ ↦ f (((k : ℝ) * τ : ℝ) : ℂ) :=
    banach_summable_int_of_strip hd hτ hf_diff hf_int hf_L1
  have hint0 : Integrable fun t : ℝ ↦ f (t : ℂ) := by
    simpa using hf_int 0 ⟨by linarith, hd⟩
  let g : ℂ → ℂ := fun z ↦ φ (f z)
  have hg_norm : ∀ z : ℂ, ‖g z‖ ≤ ‖f z‖ := fun z ↦
    (φ.le_opNorm (f z)).trans (mul_le_of_le_one_left (norm_nonneg _) hφ_norm)
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | |z.im| < d} :=
    φ.differentiable.comp_differentiableOn hf_diff
  have hg_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ g ((t : ℂ) + (b : ℂ) * I)) :=
    fun b hb ↦ φ.integrable_comp (hf_int b hb)
  have hg_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖g ((t : ℂ) + (b : ℂ) * I)‖ ≤ M := by
    intro b hb
    exact (integral_mono (hg_int b hb).norm (hf_int b hb).norm
      fun t ↦ hg_norm _).trans (hf_L1 b hb)
  have hg_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖g ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    obtain ⟨R, hR⟩ := hf_decay b₀ hb₀ ε hε
    exact ⟨R, fun t ht b hb ↦ (hg_norm _).trans (hR t ht b hb)⟩
  have hscalar := tsum_sub_integral_le_of_strip hd hτ hg_diff hg_int hg_L1 hg_decay
  have hφ_tsum : φ (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) =
      ∑' k : ℤ, g (((k : ℝ) * τ : ℝ) : ℂ) := φ.map_tsum hsum_X
  have hφ_int : φ (∫ t : ℝ, f (t : ℂ)) = ∫ t : ℝ, g (t : ℂ) :=
    (φ.integral_comp_comm hint0).symm
  have hφ_eval : φ E =
      (τ : ℂ) * (∑' k : ℤ, g (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, g (t : ℂ) := by
    change φ ((τ : ℂ) • (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, f (t : ℂ)) = _
    rw [map_sub, φ.map_smul, smul_eq_mul, hφ_tsum, hφ_int]
  have hnorm_eq : ‖E‖ = ‖φ E‖ := by simp [hφE]
  rw [show ‖(τ : ℂ) • (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, f (t : ℂ)‖ = ‖E‖ from rfl,
    hnorm_eq, hφ_eval]
  exact hscalar

/-- Commuted-difference form of `Approximation.banach_tsum_sub_integral_le_of_strip`: for
`f : ℂ → X` holomorphic and uniformly $L^1$-bounded by `C_f` on `{z : ℂ | |z.im| < a}` with uniform
horizontal substrip decay, the Bochner integral and `h`-step lattice series satisfy error bound
`2 * C_f / (Real.exp (2 * Real.pi * a / h) - 1)`. -/
theorem banach_integral_sub_tsum_le_of_strip {f : ℂ → X} {a C_f h : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (hf_int : ∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦ f ((s : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-a) a, ∫ s : ℝ, ‖f ((s : ℂ) + (b : ℂ) * I)‖ ≤ C_f)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 a, ∀ ε > 0, ∃ R : ℝ,
      ∀ s : ℝ, R ≤ |s| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((s : ℂ) + (b : ℂ) * I)‖ ≤ ε) :
    ‖(∫ s : ℝ, f (s : ℂ)) - (h : ℂ) • ∑' k : ℤ, f ((h * (k : ℝ) : ℝ) : ℂ)‖ ≤
      2 * C_f / (Real.exp (2 * Real.pi * a / h) - 1) := by
  rw [norm_sub_rev]
  simpa only [mul_comm h] using
    banach_tsum_sub_integral_le_of_strip ha hh hf_diff hf_int hf_L1 hf_decay

/-- Specialization of `Approximation.banach_integral_sub_tsum_le_of_strip` under uniform decay
`f(z) → 0` as `|z| → ∞` within the open strip `{z : ℂ | |z.im| < a}`. -/
theorem banach_integral_sub_tsum_le_of_tendsto_strip {f : ℂ → X} {a C_f h : ℝ}
    (ha : 0 < a) (hh : 0 < h)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < a})
    (hf_tendsto : Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.im| < a}) (𝓝 0))
    (hf_int : ∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦ f ((s : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-a) a, ∫ s : ℝ, ‖f ((s : ℂ) + (b : ℂ) * I)‖ ≤ C_f) :
    ‖(∫ s : ℝ, f (s : ℂ)) - (h : ℂ) • ∑' k : ℤ, f ((h * (k : ℝ) : ℝ) : ℂ)‖ ≤
      2 * C_f / (Real.exp (2 * Real.pi * a / h) - 1) := by
  refine banach_integral_sub_tsum_le_of_strip ha hh hf_diff hf_int hf_L1 ?_
  intro b₀ hb₀ ε hε
  have hev : ∀ᶠ z : ℂ in Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.im| < a}, ‖f z‖ < ε := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hf_tendsto.eventually (Metric.ball_mem_nhds (0 : X) hε)
  rw [Filter.eventually_inf_principal] at hev
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hev
  refine ⟨R, fun s hs b hb ↦ ?_⟩
  have hnorm_ge : R ≤ ‖(s : ℂ) + (b : ℂ) * I‖ := by
    refine hs.trans ?_
    simpa [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im] using
      Complex.abs_re_le_norm ((s : ℂ) + (b : ℂ) * I)
  have him_lt : |((s : ℂ) + (b : ℂ) * I).im| < a := by
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hb).trans_lt hb₀.2
  exact (hR hnorm_ge him_lt).le

end QuadratureBound

/-! ### 3. Sharpness of the Numerator Constant `2` on Nontrivial Banach Spaces -/

section Sharpness

private lemma norm_cos_add_mul_I_le_cosh (x y : ℝ) :
    ‖Complex.cos ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.cosh y := by
  rw [Complex.cos]
  have h1 : (((x : ℂ) + (y : ℂ) * I) * I).re = -y := by simp [add_mul, mul_assoc]
  have h2 : (-((x : ℂ) + (y : ℂ) * I) * I).re = y := by simp [add_mul, mul_assoc]
  calc ‖(Complex.exp (((x : ℂ) + (y : ℂ) * I) * I) +
          Complex.exp (-((x : ℂ) + (y : ℂ) * I) * I)) / 2‖
      = ‖Complex.exp (((x : ℂ) + (y : ℂ) * I) * I) +
          Complex.exp (-((x : ℂ) + (y : ℂ) * I) * I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (((x : ℂ) + (y : ℂ) * I) * I)‖ +
          ‖Complex.exp (-((x : ℂ) + (y : ℂ) * I) * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ = (Real.exp (-y) + Real.exp y) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, h1, h2]
    _ = Real.cosh y := by rw [Real.cosh_eq, add_comm]

private lemma exists_step_exp_sub_one_div_cosh_gt {a κ : ℝ} (ha : 0 < a) (hκ : κ < 2) :
    ∃ h : ℝ, 0 < h ∧
      max κ 1 < (Real.exp (2 * Real.pi * a / h) - 1) / Real.cosh (2 * Real.pi * a / h) := by
  let M : ℝ := max κ 1
  have hM2 : M < 2 := max_lt hκ one_lt_two
  have hlim : Tendsto (fun y : ℝ ↦ (Real.exp y - 1) / Real.cosh y) atTop (𝓝 2) := by
    have heq : ∀ᶠ y : ℝ in atTop,
        (Real.exp y - 1) / Real.cosh y =
          2 * (1 - Real.exp (-y)) / (1 + Real.exp (-(2 * y))) := by
      filter_upwards with y
      rw [Real.cosh_eq]
      have hsum_ne : Real.exp y + Real.exp (-y) ≠ 0 :=
        (add_pos (Real.exp_pos y) (Real.exp_pos (-y))).ne'
      have hsum2_ne : 1 + Real.exp (-(2 * y)) ≠ 0 := by positivity
      have h2y : Real.exp (-(2 * y)) = Real.exp (-y) * Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      have h1 : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hhalf_ne : (Real.exp y + Real.exp (-y)) / 2 ≠ 0 := div_ne_zero hsum_ne two_ne_zero
      rw [div_eq_div_iff hhalf_ne hsum2_ne, h2y]
      linear_combination (1 + Real.exp (-y)) * h1
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    have hexp1 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hexp2 : Tendsto (fun y : ℝ ↦ Real.exp (-(2 * y))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
    have hnum : Tendsto (fun y : ℝ ↦ 2 * (1 - Real.exp (-y))) atTop (𝓝 (2 * (1 - 0))) :=
      (tendsto_const_nhds.sub hexp1).const_mul 2
    have hden : Tendsto (fun y : ℝ ↦ 1 + Real.exp (-(2 * y))) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp2
    simpa [Pi.div_def] using Tendsto.div hnum hden (by norm_num)
  obtain ⟨Y, hY⟩ := (hlim.eventually (eventually_gt_nhds hM2)).exists_forall_of_atTop
  let y₀ : ℝ := max Y 1
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le zero_lt_one (le_max_right Y 1)
  let h : ℝ := 2 * Real.pi * a / y₀
  refine ⟨h, div_pos (by positivity) hy₀_pos, ?_⟩
  have hy_eq : 2 * Real.pi * a / h = y₀ := by
    dsimp [h]; field_simp [hy₀_pos.ne', Real.pi_ne_zero, ha.ne']
  rw [hy_eq]
  exact hY y₀ (le_max_left Y 1)

private lemma integrable_abs_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun s : ℝ ↦ |s| * Real.exp (-α * s ^ 2)) :=
  (integrable_mul_exp_neg_mul_sq hα).norm.congr
    (ae_of_all _ fun _ ↦ by simp [abs_of_pos (Real.exp_pos _)])

private lemma integral_abs_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    (∫ s : ℝ, |s| * Real.exp (-α * s ^ 2)) = α⁻¹ := by
  have hint_full : Integrable (fun s : ℝ ↦ |s| * Real.exp (-α * s ^ 2)) :=
    integrable_abs_mul_exp_neg_mul_sq hα
  have hIoi : (∫ s : ℝ in Set.Ioi 0, |s| * Real.exp (-α * s ^ 2)) = (2 * α)⁻¹ := by
    have h_anti : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -(2 * α)⁻¹ * Real.exp (-α * x ^ 2))
          (|s| * Real.exp (-α * s ^ 2)) s := fun s hs ↦ by
      rw [abs_of_pos hs]
      have hd : HasDerivAt (fun x : ℝ ↦ -α * x ^ 2) (-α * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).const_mul (-α)
      convert (hd.exp.const_mul (-(2 * α)⁻¹)) using 1; field_simp [hα.ne']
    have h_top : Tendsto (fun x : ℝ ↦ -(2 * α)⁻¹ * Real.exp (-α * x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ α * x ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hα
      have hsq : Tendsto (fun x : ℝ ↦ -α * x ^ 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp h1).congr fun _ ↦ by simp [neg_mul]
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(2 * α)⁻¹)
    have h_cont : ContinuousWithinAt
        (fun x : ℝ ↦ -(2 * α)⁻¹ * Real.exp (-α * x ^ 2)) (Set.Ici 0) 0 :=
      ((Real.continuous_exp.comp (by fun_prop)).const_mul _).continuousWithinAt
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto h_cont h_anti hint_full.integrableOn h_top
  rw [← integral_add_compl measurableSet_Ioi hint_full, compl_Ioi]
  · have hIic : (∫ s : ℝ in Set.Iic 0, |s| * Real.exp (-α * s ^ 2)) =
        ∫ s : ℝ in Set.Ioi 0, |s| * Real.exp (-α * s ^ 2) := by
      have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ |s| * Real.exp (-α * s ^ 2))
      simp only [neg_zero, abs_neg, neg_sq] at hneg
      exact hneg.symm
    rw [hIic, ← two_mul, hIoi]; field_simp [hα.ne']

private lemma abs_integral_exp_neg_mul_sq_mul_cos_le {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    |∫ s : ℝ, Real.exp (-α * s ^ 2) * Real.cos (2 * Real.pi * s / h)| ≤ h / Real.pi := by
  -- Step 1: Differentiate u and v and verify integrability of u * v', u * v, and u' * v.
  let ω : ℝ := 2 * Real.pi / h
  have hω_pos : 0 < ω := div_pos (by positivity) hh
  let u : ℝ → ℝ := fun s ↦ Real.exp (-α * s ^ 2)
  let u' : ℝ → ℝ := fun s ↦ -2 * α * s * Real.exp (-α * s ^ 2)
  let v : ℝ → ℝ := fun s ↦ Real.sin (ω * s) / ω
  let v' : ℝ → ℝ := fun s ↦ Real.cos (ω * s)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ -α * x ^ 2) (-α * (2 * s)) s := by
      simpa using (hasDerivAt_pow 2 s).const_mul (-α)
    convert hd.exp using 1; dsimp only [u']; ring
  have hv_deriv : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s ↦ by
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sin (ω * x)) (Real.cos (ω * s) * ω) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul ω).sin
    convert hd.div_const ω using 1; dsimp only [v']; field_simp [hω_pos.ne']
  have hint_gauss : Integrable u := integrable_exp_neg_mul_sq hα
  have huv'_int : Integrable (u * v') := by
    refine hint_gauss.mono'
      (((Real.continuous_exp.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    simp only [Pi.mul_apply, u, v', Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have huv_int : Integrable (u * v) := by
    refine (hint_gauss.const_mul ω⁻¹).mono'
      (((Real.continuous_exp.comp (by fun_prop)).mul
        ((Real.continuous_sin.comp (by fun_prop)).div_const ω)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    simp only [Pi.mul_apply, u, v, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos hω_pos]
    rw [mul_comm ω⁻¹, ← div_eq_mul_inv, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω_pos.le
  have hdom_abs : Integrable (fun s : ℝ ↦ (2 * α / ω) * (|s| * Real.exp (-α * s ^ 2))) :=
    (integrable_abs_mul_exp_neg_mul_sq hα).const_mul (2 * α / ω)
  have hu'v_bound : ∀ s : ℝ,
      |u' s * v s| ≤ (2 * α / ω) * (|s| * Real.exp (-α * s ^ 2)) := fun s ↦ by
    dsimp only [u', v]
    have hrew : -2 * α * s * Real.exp (-α * s ^ 2) * (Real.sin (ω * s) / ω) =
        -(2 * α / ω) * (s * Real.exp (-α * s ^ 2) * Real.sin (ω * s)) := by ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * α / ω)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg s) (Real.exp_pos _).le)
      (Real.abs_sin_le_one _)
  have hu'v_int : Integrable (u' * v) :=
    hdom_abs.mono'
      ((((by fun_prop : Continuous fun x : ℝ ↦ -2 * α * x).mul
        (Real.continuous_exp.comp (by fun_prop))).mul
        ((Real.continuous_sin.comp (by fun_prop)).div_const ω)).aestronglyMeasurable)
      (ae_of_all _ fun s ↦ by simpa [Real.norm_eq_abs] using hu'v_bound s)
  -- Step 2: Integrate by parts and bound |∫ u' * v| via ∫ |s| exp(-α s^2).
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s _ ↦ hu_deriv s) (fun s _ ↦ hv_deriv s) huv'_int hu'v_int huv_int
  have hgoal_eq : (∫ s : ℝ, Real.exp (-α * s ^ 2) * Real.cos (2 * Real.pi * s / h)) =
      ∫ s : ℝ, u s * v' s :=
    integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only [u, v', ω]; ring_nf)
  rw [hgoal_eq, hibp, abs_neg]
  refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono hu'v_int.norm hdom_abs fun s ↦ by
      simpa [Real.norm_eq_abs] using hu'v_bound s)).trans_eq ?_
  rw [integral_const_mul, integral_abs_mul_exp_neg_mul_sq hα]
  dsimp only [ω]
  field_simp [hα.ne', hh.ne', Real.pi_ne_zero]

private lemma sqrt_pi_div_sub_le_mul_tsum_gaussian {α h : ℝ} (hα : 0 < α) (hh : 0 < h) :
    Real.sqrt (Real.pi / α) - h ≤
      h * ∑' k : ℤ, Real.exp (-α * ((k : ℝ) * h) ^ 2) := by
  let b : ℝ := α * h ^ 2
  have hb : 0 < b := by positivity
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2)
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := fun x hx y _ hxy ↦
    Real.exp_le_exp.mpr (by nlinarith [pow_le_pow_left₀ hx hxy 2])
  have hφ_sum_nat : Summable fun n : ℕ ↦ φ n :=
    hφ_anti.summable_of_integrableOn_Ioi_zero (integrable_exp_neg_mul_sq hb).integrableOn
      fun _ _ ↦ (Real.exp_pos _).le
  have hcomp := hφ_anti.integral_le_tsum hφ_sum_nat fun _ _ ↦ (Real.exp_pos _).le
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), φ x = Real.sqrt (Real.pi / b) / 2 :=
    integral_gaussian_Ioi b
  have hsqrt_b : Real.sqrt (Real.pi / b) = Real.sqrt (Real.pi / α) / h := by
    rw [show Real.pi / b = (Real.pi / α) / h ^ 2 by dsimp [b]; ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]
  let g : ℤ → ℝ := fun k ↦ Real.exp (-α * ((k : ℝ) * h) ^ 2)
  have hg_eq : ∀ k : ℤ, g k = φ k := fun k ↦ by dsimp [g, φ, b]; ring_nf
  have hg_even : g.Even := fun k ↦ by dsimp [g]; push_cast; ring_nf
  have hg_sum : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hφ_sum_nat.congr fun n ↦ by simpa using (hg_eq n).symm,
      hφ_sum_nat.congr fun n ↦ by rw [hg_even n]; simpa using (hg_eq n).symm⟩
  have hpnat_eq : (∑' n : ℕ, φ n) = φ 0 + ∑' n : ℕ+, g (n : ℤ) := by
    rw [hφ_sum_nat.tsum_eq_zero_add, ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ φ n), Nat.cast_zero]
    exact congrArg (φ 0 + ·) (tsum_congr fun n : ℕ+ ↦ by simpa using (hg_eq (n : ℤ)).symm)
  have htsum_g : 2 * (∑' n : ℕ, φ n) - 1 = ∑' k : ℤ, g k := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_sum, hpnat_eq,
      show φ 0 = 1 by simp [φ], show g 0 = 1 by simp [g], nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hlower_g : Real.sqrt (Real.pi / b) - 1 ≤ ∑' k : ℤ, g k := by
    rw [← htsum_g]; linarith [hcomp, hIoi]
  calc Real.sqrt (Real.pi / α) - h
      = h * (Real.sqrt (Real.pi / b) - 1) := by rw [hsqrt_b]; field_simp [hh.ne']
    _ ≤ h * ∑' k : ℤ, g k := mul_le_mul_of_nonneg_left hlower_g hh.le

private lemma modulatedGaussian_slice_bound {a α h : ℝ} (ha : 0 < a) (hα : 0 < α) (hh : 0 < h)
    {s b : ℝ} (hb : |b| < a) :
    ‖Complex.exp (-(α : ℂ) * ((s : ℂ) + (b : ℂ) * I) ^ 2) *
        Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * ((s : ℂ) + (b : ℂ) * I))‖ ≤
      Real.exp (α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) * Real.exp (-α * s ^ 2) := by
  rw [norm_mul, Complex.norm_exp]
  have hre : (-(α : ℂ) * ((s : ℂ) + (b : ℂ) * I) ^ 2).re = α * b ^ 2 - α * s ^ 2 := by
    simp [add_sq, mul_pow, I_sq, ← Complex.ofReal_pow]; ring
  have hb_sq : b ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs b, ← sq_abs a, abs_of_pos ha]
    exact pow_le_pow_left₀ (abs_nonneg b) hb.le 2
  have hexp_le : Real.exp ((-(α : ℂ) * ((s : ℂ) + (b : ℂ) * I) ^ 2).re) ≤
      Real.exp (α * a ^ 2) * Real.exp (-α * s ^ 2) := by
    rw [hre, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have harg_cos : ((2 * Real.pi / h : ℝ) : ℂ) * ((s : ℂ) + (b : ℂ) * I) =
      ((2 * Real.pi * s / h : ℝ) : ℂ) + ((2 * Real.pi * b / h : ℝ) : ℂ) * I := by
    push_cast; ring
  have hcos_le : ‖Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * ((s : ℂ) + (b : ℂ) * I))‖ ≤
      Real.cosh (2 * Real.pi * a / h) := by
    rw [harg_cos]
    refine (norm_cos_add_mul_I_le_cosh _ _).trans ?_
    rw [Real.cosh_le_cosh, abs_div, abs_mul, abs_mul, abs_of_pos two_pos,
      abs_of_pos Real.pi_pos, abs_of_pos hh,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * a / h)]
    gcongr
  calc Real.exp ((-(α : ℂ) * ((s : ℂ) + (b : ℂ) * I) ^ 2).re) *
          ‖Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * ((s : ℂ) + (b : ℂ) * I))‖
      ≤ (Real.exp (α * a ^ 2) * Real.exp (-α * s ^ 2)) * Real.cosh (2 * Real.pi * a / h) :=
        mul_le_mul hexp_le hcos_le (norm_nonneg _) (by positivity)
    _ = Real.exp (α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) * Real.exp (-α * s ^ 2) := by ring

private lemma tendsto_modulatedGaussian_strip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a α h : ℝ} (ha : 0 < a) (hα : 0 < α) (hh : 0 < h) (u₀ : X) (hu₀ : ‖u₀‖ = 1) :
    Tendsto
      (fun z : ℂ ↦ (Complex.exp (-(α : ℂ) * z ^ 2) *
        Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * z)) • u₀)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.im| < a}) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound_strip : ∀ z : ℂ, |z.im| < a →
      ‖(Complex.exp (-(α : ℂ) * z ^ 2) *
          Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * z)) • u₀‖ ≤
        Real.exp (2 * α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) *
          Real.exp (-α * ‖z‖ ^ 2) := by
    intro z hz
    rw [norm_smul, hu₀, mul_one, ← Complex.re_add_im z]
    refine (modulatedGaussian_slice_bound ha hα hh hz).trans ?_
    rw [Complex.re_add_im z]
    have hnorm_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_sq : z.im ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs z.im, ← sq_abs a, abs_of_pos ha]
      exact pow_le_pow_left₀ (abs_nonneg _) hz.le 2
    have hexp_re : Real.exp (α * a ^ 2) * Real.exp (-α * z.re ^ 2) ≤
        Real.exp (2 * α * a ^ 2) * Real.exp (-α * ‖z‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) * Real.exp (-α * z.re ^ 2)
        = Real.cosh (2 * Real.pi * a / h) * (Real.exp (α * a ^ 2) * Real.exp (-α * z.re ^ 2)) :=
          by ring
      _ ≤ Real.cosh (2 * Real.pi * a / h) *
            (Real.exp (2 * α * a ^ 2) * Real.exp (-α * ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_re (Real.cosh_pos _).le
      _ = Real.exp (2 * α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) *
            Real.exp (-α * ‖z‖ ^ 2) := by ring
  have h1 : Tendsto (fun z : ℂ ↦ α * ‖z‖ ^ 2) (Bornology.cobounded ℂ) atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_norm_cobounded_atTop).const_mul_atTop hα
  have hsq_bot : Tendsto (fun z : ℂ ↦ -α * ‖z‖ ^ 2) (Bornology.cobounded ℂ) atBot :=
    (tendsto_neg_atTop_atBot.comp h1).congr fun z ↦ by simp [neg_mul]
  have hexp_zero : Tendsto
      (fun z : ℂ ↦ Real.exp (2 * α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) *
        Real.exp (-α * ‖z‖ ^ 2))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsq_bot).const_mul
      (Real.exp (2 * α * a ^ 2) * Real.cosh (2 * Real.pi * a / h))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hexp_zero.mono_left inf_le_left)
  rw [Filter.eventually_inf_principal]
  exact Eventually.of_forall hbound_strip

/-- **Sharpness of the numerator constant `2` in the Banach-space strip trapezoidal rule**: on any
nontrivial complex Banach space `X`, for every strip half-width `a > 0` and every `κ < 2`, there
exist a step size `h > 0`, an $L^1$ bound `C_f > 0`, and a holomorphic function `f : ℂ → X`
satisfying uniform cobounded decay on `{z : ℂ | |z.im| < a}`, horizontal Bochner integrability with
uniform $L^1$ bound `C_f`, and lattice norm summability, whose trapezoidal error strictly exceeds
`κ * C_f / (Real.exp (2 * Real.pi * a / h) - 1)`. -/
theorem banach_strip_trapezoidal_numerator_sharp
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    {a κ : ℝ} (ha : 0 < a) (hκ : κ < 2) :
    ∃ (h C_f : ℝ) (f : ℂ → X),
      0 < h ∧ 0 < C_f ∧
      DifferentiableOn ℂ f {z : ℂ | |z.im| < a} ∧
      Tendsto f (Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | |z.im| < a}) (𝓝 0) ∧
      (∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦ f ((s : ℂ) + (b : ℂ) * I))) ∧
      (∀ b ∈ Set.Ioo (-a) a, ∫ s : ℝ, ‖f ((s : ℂ) + (b : ℂ) * I)‖ ≤ C_f) ∧
      Summable (fun k : ℤ ↦ ‖f ((h * (k : ℝ) : ℝ) : ℂ)‖) ∧
      κ * C_f / (Real.exp (2 * Real.pi * a / h) - 1) <
        ‖(∫ s : ℝ, f (s : ℂ)) - (h : ℂ) • ∑' k : ℤ, f ((h * (k : ℝ) : ℝ) : ℂ)‖ := by
  -- Step 1: Normalize a nonzero vector u₀ and choose step size h and Gaussian parameter α.
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  have hv₀_norm : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let u₀ : X := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀_norm),
      inv_mul_cancel₀ hv₀_norm.ne']
  obtain ⟨h, hh, hM_lt_R₀⟩ := exists_step_exp_sub_one_div_cosh_gt ha hκ
  let R₀ : ℝ := (Real.exp (2 * Real.pi * a / h) - 1) / Real.cosh (2 * Real.pi * a / h)
  have hexp_sub_pos : 0 < Real.exp (2 * Real.pi * a / h) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let K : ℝ := h * (1 + Real.pi⁻¹)
  have hlim_α : Tendsto
      (fun α : ℝ ↦ R₀ * Real.exp (-α * a ^ 2) * (1 - K * Real.sqrt (α / Real.pi)))
      (𝓝[>] 0) (𝓝 R₀) := by
    have hcont : Continuous
        (fun α : ℝ ↦ R₀ * Real.exp (-α * a ^ 2) * (1 - K * Real.sqrt (α / Real.pi))) := by
      fun_prop
    have ht : Tendsto
        (fun α : ℝ ↦ R₀ * Real.exp (-α * a ^ 2) * (1 - K * Real.sqrt (α / Real.pi)))
        (𝓝[>] 0)
        (𝓝 (R₀ * Real.exp (-(0 : ℝ) * a ^ 2) * (1 - K * Real.sqrt ((0 : ℝ) / Real.pi)))) :=
      (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  obtain ⟨α, hα_gt, hα_pos⟩ :=
    ((hlim_α.eventually (eventually_gt_nhds hM_lt_R₀)).and self_mem_nhdsWithin).exists
  change 0 < α at hα_pos
  -- Step 2: Verify strip holomorphicity, L^1 bound, cobounded decay, and lattice summability.
  let C_f : ℝ := Real.exp (α * a ^ 2) * Real.cosh (2 * Real.pi * a / h) * Real.sqrt (Real.pi / α)
  let ψ : ℂ → ℂ := fun z ↦ Complex.exp (-(α : ℂ) * z ^ 2) *
    Complex.cos (((2 * Real.pi / h : ℝ) : ℂ) * z)
  let f : ℂ → X := fun z ↦ ψ z • u₀
  have hψ_diff : Differentiable ℂ ψ :=
    (Complex.differentiable_exp.comp ((differentiable_id.pow 2).const_mul _)).mul
      (Complex.differentiable_cos.comp (differentiable_id.const_mul _))
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < a} :=
    (hψ_diff.smul_const u₀).differentiableOn
  have hf_norm_eq : ∀ z : ℂ, ‖f z‖ = ‖ψ z‖ := fun z ↦ by simp [f, norm_smul, hu₀_norm]
  have hψ_int : ∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦ ψ ((s : ℂ) + (b : ℂ) * I)) := by
    intro b hb
    refine ((integrable_exp_neg_mul_sq hα_pos).const_mul _).mono'
      (hψ_diff.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ modulatedGaussian_slice_bound ha hα_pos hh (abs_lt.mpr hb))
  have hf_int : ∀ b ∈ Set.Ioo (-a) a, Integrable (fun s : ℝ ↦ f ((s : ℂ) + (b : ℂ) * I)) :=
    fun b hb ↦ (hψ_int b hb).smul_const u₀
  have hf_L1 : ∀ b ∈ Set.Ioo (-a) a, ∫ s : ℝ, ‖f ((s : ℂ) + (b : ℂ) * I)‖ ≤ C_f := by
    intro b hb
    let A : ℝ := Real.exp (α * a ^ 2) * Real.cosh (2 * Real.pi * a / h)
    refine (integral_mono (hf_int b hb).norm ((integrable_exp_neg_mul_sq hα_pos).const_mul A)
      fun s ↦ ?_).trans_eq ?_
    · rw [hf_norm_eq]; exact modulatedGaussian_slice_bound ha hα_pos hh (abs_lt.mpr hb)
    · rw [integral_const_mul, integral_gaussian α]
  have hf_sum_norm : Summable (fun k : ℤ ↦ ‖f ((h * (k : ℝ) : ℝ) : ℂ)‖) :=
    banach_summable_norm_int_mul_of_strip ha hh hf_diff hf_int hf_L1
  refine ⟨h, C_f, f, hh, by positivity, hf_diff,
    tendsto_modulatedGaussian_strip ha hα_pos hh u₀ hu₀_norm, hf_int, hf_L1, hf_sum_norm, ?_⟩
  -- Step 3: Combine lattice resonance and integration by parts to lower-bound the error.
  let g_real : ℝ → ℝ := fun s ↦ Real.exp (-α * s ^ 2) * Real.cos (2 * Real.pi * s / h)
  have hψ_real : ∀ s : ℝ, ψ (s : ℂ) = (g_real s : ℂ) := fun s ↦ by
    dsimp only [ψ, g_real]
    rw [show -(α : ℂ) * (s : ℂ) ^ 2 = ((-α * s ^ 2 : ℝ) : ℂ) by push_cast; ring,
      show ((2 * Real.pi / h : ℝ) : ℂ) * (s : ℂ) = ((2 * Real.pi * s / h : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
  let seq_real : ℤ → ℝ := fun k ↦ Real.exp (-α * ((k : ℝ) * h) ^ 2)
  have hψ_node : ∀ k : ℤ, ψ (((h * (k : ℝ) : ℝ) : ℂ)) = (seq_real k : ℂ) := fun k ↦ by
    rw [hψ_real]; dsimp only [g_real, seq_real]
    have harg : 2 * Real.pi * (h * (k : ℝ)) / h = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hh.ne']
    rw [harg, Real.cos_int_mul_two_pi, mul_one]
    congr 2; ring
  have hsum_ψ : Summable (fun k : ℤ ↦ ψ (((h * (k : ℝ) : ℝ) : ℂ))) :=
    Summable.of_norm (by simpa only [hf_norm_eq] using hf_sum_norm)
  have herr_norm :
      ‖(∫ s : ℝ, f (s : ℂ)) - (h : ℂ) • ∑' k : ℤ, f (((h * (k : ℝ) : ℝ) : ℂ))‖ =
        |(∫ s : ℝ, g_real s) - h * ∑' k : ℤ, seq_real k| := by
    have hint_eq : (∫ s : ℝ, f (s : ℂ)) = ((∫ s : ℝ, g_real s : ℝ) : ℂ) • u₀ := by
      change (∫ s : ℝ, ψ (s : ℂ) • u₀) = _
      rw [integral_smul_const]
      exact congrArg (· • u₀) (by simp_rw [hψ_real]; exact integral_complex_ofReal)
    have htsum_eq : (∑' k : ℤ, f (((h * (k : ℝ) : ℝ) : ℂ))) =
        ((∑' k : ℤ, seq_real k : ℝ) : ℂ) • u₀ := by
      change (∑' k : ℤ, ψ (((h * (k : ℝ) : ℝ) : ℂ)) • u₀) = _
      rw [hsum_ψ.tsum_smul_const]
      exact congrArg (· • u₀) (by simp_rw [hψ_node, ← Complex.ofReal_tsum])
    have hdiff_eq : (∫ s : ℝ, f (s : ℂ)) - (h : ℂ) • ∑' k : ℤ, f (((h * (k : ℝ) : ℝ) : ℂ)) =
        (((∫ s : ℝ, g_real s) - h * ∑' k : ℤ, seq_real k : ℝ) : ℂ) • u₀ := by
      rw [hint_eq, htsum_eq, smul_smul (h : ℂ) _ u₀, ← Complex.ofReal_mul, ← sub_smul,
        Complex.ofReal_sub]
    rw [hdiff_eq, norm_smul, hu₀_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have herr_lower : Real.sqrt (Real.pi / α) - K ≤
      |(∫ s : ℝ, g_real s) - h * ∑' k : ℤ, seq_real k| := by
    have h1 := (abs_le.mp (abs_integral_exp_neg_mul_sq_mul_cos_le hα_pos hh)).2
    have hsum_lower := sqrt_pi_div_sub_le_mul_tsum_gaussian hα_pos hh
    have hK_eq : h + h / Real.pi = K := by dsimp only [K]; rw [div_eq_mul_inv]; ring
    rw [abs_sub_comm]
    exact (by linarith : Real.sqrt (Real.pi / α) - K ≤
      h * (∑' k : ℤ, seq_real k) - ∫ s : ℝ, g_real s).trans (le_abs_self _)
  have hprod_sqrt : Real.sqrt (Real.pi / α) * Real.sqrt (α / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show Real.pi / α * (α / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hα_pos.ne'],
      Real.sqrt_one]
  have halg : R₀ * Real.exp (-α * a ^ 2) * (1 - K * Real.sqrt (α / Real.pi)) *
        (C_f / (Real.exp (2 * Real.pi * a / h) - 1)) =
      Real.sqrt (Real.pi / α) - K := by
    have hfactor : Real.sqrt (Real.pi / α) * (1 - K * Real.sqrt (α / Real.pi)) =
        Real.sqrt (Real.pi / α) - K := by
      linear_combination -K * hprod_sqrt
    have hexp_prod : Real.exp (-α * a ^ 2) * Real.exp (α * a ^ 2) = 1 := by
      rw [← Real.exp_add, show -α * a ^ 2 + α * a ^ 2 = 0 by ring, Real.exp_zero]
    calc R₀ * Real.exp (-α * a ^ 2) * (1 - K * Real.sqrt (α / Real.pi)) *
            (C_f / (Real.exp (2 * Real.pi * a / h) - 1))
        = (Real.exp (-α * a ^ 2) * Real.exp (α * a ^ 2)) *
            (Real.sqrt (Real.pi / α) * (1 - K * Real.sqrt (α / Real.pi))) := by
          dsimp only [R₀, C_f]
          field_simp [(Real.cosh_pos (2 * Real.pi * a / h)).ne', hexp_sub_pos.ne']
      _ = Real.sqrt (Real.pi / α) - K := by rw [hexp_prod, one_mul, hfactor]
  have hstrict := mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_left κ 1) hα_gt)
    (div_pos (by positivity : 0 < C_f) hexp_sub_pos)
  rw [halg, mul_div_assoc'] at hstrict
  rw [herr_norm]
  exact hstrict.trans_le herr_lower

end Sharpness

end Approximation
