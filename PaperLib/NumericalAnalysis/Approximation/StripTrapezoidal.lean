module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.PoissonSummation

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exponential Convergence of the Infinite Trapezoidal Rule in a Strip

This module proves Trefethen–Weideman Theorem 5.1 on the geometric convergence of the infinite
trapezoidal rule $\tau \sum_{k \in \mathbb{Z}} f(k\tau)$ to $\int_{\mathbb{R}} f(t)\,dt$ for
functions holomorphic in a horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im} z| < d\}$
satisfying a uniform $L^1$ bound along horizontal lines and uniform horizontal decay.

The proof combines:
1. A Cauchy area mean-value estimate (via `DiffContOnCl.circleAverage` and polar coordinates)
   yielding local uniform summability on compact sets for Poisson summation;
2. Horizontal contour shifts $\mathrm{Im} z = \pm b$ (`b < d`) of Fourier transforms via
   Cauchy's theorem on rectangles (`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`)
   followed by the limit $b \uparrow d$;
3. Application of `Real.tsum_eq_tsum_fourier` and rescaling to arbitrary step sizes $\tau > 0$.

## Main declarations

* `Approximation.summable_int_of_strip`: summability of `k ↦ f (k * τ)` on `ℤ` for functions
  holomorphic and uniformly $L^1$-bounded on `{z : ℂ | |z.im| < d}`.
* `Approximation.tsum_sub_integral_le_of_strip_unit`: unit-step (`τ = 1`) strip trapezoidal error
  bound `‖∑' k : ℤ, f k - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * Real.pi * d) - 1)`.
* `Approximation.tsum_sub_integral_le_of_strip`: general step (`τ > 0`) strip trapezoidal error
  bound `‖τ * ∑' k : ℤ, f (k * τ) - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * Real.pi * d / τ) - 1)`.
* `Approximation.abs_tsum_sub_integral_le_of_strip`: real-valued specialization.
* `Approximation.gaussian_tsum_sub_sqrt_pi_le`: nontrivial concrete Gaussian witness.

## References

* Cheng Cheng, Baixiang Wu, Jun Xian, *Stable phase retrieval from short-time linear canonical
  transforms of signals in Gaussian shift-invariant spaces*, arXiv:2605.07842 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Complex MeasureTheory Filter Set TopologicalSpace
open scoped FourierTransform Topology Interval

namespace Approximation

/-! ### 1. Area Mean-Value Bound and Local Uniform Summability -/

section LocalSummability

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

private lemma norm_le_inv_pi_mul_sq_integral_rect {f : ℂ → ℂ} {d r₀ : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < d) (x₀ : ℝ) :
    Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2}
  have hB_open : IsOpen B :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hB_sub_box : B ⊆ Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀ := by
    intro p hp
    have h1 : p.1 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.2, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    have h2 : p.2 ^ 2 < r₀ ^ 2 := by
      linarith [sq_nonneg p.1, show p.1 ^ 2 + p.2 ^ 2 < r₀ ^ 2 from hp]
    rw [← sq_abs p.1, ← sq_abs r₀, abs_of_pos hr₀_pos] at h1
    rw [← sq_abs p.2, ← sq_abs r₀, abs_of_pos hr₀_pos] at h2
    have ha1 : |p.1| ≤ r₀ := ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h1).le
    have ha2 : |p.2| ≤ r₀ := ((sq_lt_sq₀ (abs_nonneg _) hr₀_pos.le).mp h2).le
    exact ⟨abs_le.mp ha1, abs_le.mp ha2⟩
  let φ : ℝ × ℝ → ℝ := B.indicator fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖
  have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) := by
    refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
    simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt hr₀_lt
  have hInt_box : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) :=
    hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hInt_B : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) B :=
    hInt_box.mono_set hB_sub_box
  have hφ_int : Integrable φ := (integrable_indicator_iff hB_meas).mpr hInt_B
  have hpolar := integral_comp_polarCoord_symm φ
  have hφ_le_box : ∀ p : ℝ × ℝ, φ p ≤
      (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀).indicator
        (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) p := by
    intro p
    by_cases hp : p ∈ B
    · dsimp [φ]
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hB_sub_box hp)]
    · dsimp [φ]
      rw [Set.indicator_of_notMem hp]
      exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
  have hInt_upper : ∫ p : ℝ × ℝ, φ p ≤
      ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    have hle1 : ∫ p : ℝ × ℝ, φ p ≤
        ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ := by
      rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      exact integral_mono hφ_int
        ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hInt_box)
        hφ_le_box
    have hprod : ∫ p in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖ =
        ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      have hInt_box_prod :
          IntegrableOn (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)
            (Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀) (volume.prod volume) := by
        simpa only [← Measure.volume_eq_prod] using hInt_box
      rw [Measure.volume_eq_prod,
        ← setIntegral_prod_swap (Set.Icc (-r₀) r₀) (Set.Icc (-r₀) r₀)
          (fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖)]
      change ∫ (z : ℝ × ℝ) in Set.Icc (-r₀) r₀ ×ˢ Set.Icc (-r₀) r₀,
          ((fun p : ℝ × ℝ ↦ ‖f (((x₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I)‖) ∘ Prod.swap) z
          ∂(volume.prod volume) = _
      rw [setIntegral_prod _ hInt_box_prod.swap]
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
      rw [← integral_add_right_eq_self
        (fun u : ℝ ↦ (Set.Icc (x₀ - r₀) (x₀ + r₀)).indicator
          (fun y : ℝ ↦ ‖f ((y : ℂ) + (v : ℂ) * I)‖) u) x₀]
      congr 1 with u
      by_cases hu : u ∈ Set.Icc (-r₀) r₀
      · have hu' : u + x₀ ∈ Set.Icc (x₀ - r₀) (x₀ + r₀) :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
        dsimp only [Function.comp_apply, Prod.swap]
        rw [add_comm x₀ u]
      · have hu' : u + x₀ ∉ Set.Icc (x₀ - r₀) (x₀ + r₀) := by
          intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
    exact hle1.trans_eq hprod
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
  have hInt_cyl : IntegrableOn g_cyl (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (hcont_cyl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpolar_eq : ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) =
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have h_eqOn : Set.EqOn (fun p ↦ p.1 • φ (polarCoord.symm p))
        ((Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator g_cyl) polarCoord.target := by
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      have hsq_polar : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
        simp only [polarCoord_symm_apply]
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hmem_iff : polarCoord.symm p ∈ B ↔ p.1 < r₀ := by
        change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < r₀ ^ 2 ↔ p.1 < r₀
        rw [hsq_polar]
        exact sq_lt_sq₀ hp1.le hr₀_pos.le
      by_cases hpr : p.1 < r₀
      · have hp_mem : p ∈ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hpr⟩, hp2⟩
        dsimp only
        rw [Set.indicator_of_mem hp_mem, smul_eq_mul]
        dsimp [φ, g_cyl]
        rw [Set.indicator_of_mem (hmem_iff.mpr hpr)]
        congr 3
        simp only [polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
        push_cast
        ring
      · have hp_not : p ∉ Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hpr h.1.2
        dsimp only
        rw [Set.indicator_of_notMem hp_not, smul_eq_mul]
        dsimp [φ]
        rw [Set.indicator_of_notMem (mt hmem_iff.mp hpr), mul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet h_eqOn]
    have hsub_target : Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      fun p hp ↦ ⟨hp.1.1, hp.2⟩
    have hInt_cyl_prod : IntegrableOn g_cyl
        (Set.Ioo 0 r₀ ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod] using hInt_cyl
    rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Set.inter_comm, Set.inter_eq_left.mpr hsub_target, Measure.volume_eq_prod,
      setIntegral_prod _ hInt_cyl_prod]
    rw [intervalIntegral.integral_of_le hr₀_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  have hlower : Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ ≤
      ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
    have hcirc : ∀ r ∈ Set.Ioc 0 r₀,
        2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤ ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
      intro r hr
      have hdiff_ball : DiffContOnCl ℂ f (Metric.ball (x₀ : ℂ) |r|) := by
        rw [abs_of_pos hr.1]
        refine ⟨hf_diff.mono fun z hz ↦ ?_, hf_diff.continuousOn.mono fun z hz ↦ ?_⟩
        · rw [Metric.mem_ball, Complex.dist_eq] at hz
          have him : |z.im| ≤ ‖z - (x₀ : ℂ)‖ := by
            simpa [sub_im, ofReal_im] using Complex.abs_im_le_norm (z - (x₀ : ℂ))
          exact (him.trans (hz.le.trans hr.2)).trans_lt hr₀_lt
        · rw [closure_ball (x₀ : ℂ) hr.1.ne', Metric.mem_closedBall, Complex.dist_eq] at hz
          have him : |z.im| ≤ ‖z - (x₀ : ℂ)‖ := by
            simpa [sub_im, ofReal_im] using Complex.abs_im_le_norm (z - (x₀ : ℂ))
          exact ((him.trans hz).trans hr.2).trans_lt hr₀_lt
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
          (fun θ : ℝ ↦ ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖) (2 * Real.pi) := by
        intro θ
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
            Complex.exp ((θ : ℂ) * I) := by
          rw [ofReal_add, add_mul, Complex.exp_add]
          simp [ofReal_mul, ofReal_ofNat]
        simp only [hexp]
      have hshift_per : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ =
          ∫ θ in (-Real.pi)..Real.pi,
            ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
        simpa [neg_add_eq_sub, show 2 * Real.pi - Real.pi = Real.pi by ring] using
          (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
      rw [hshift_per] at hnorm_avg
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h1 : 2 * Real.pi * ‖f (x₀ : ℂ)‖ ≤
          ∫ θ in (-Real.pi)..Real.pi, ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ :=
        (le_inv_mul_iff₀ h2pi_pos).mp hnorm_avg
      have h2 := mul_le_mul_of_nonneg_left h1 hr.1.le
      calc 2 * Real.pi * r * ‖f (x₀ : ℂ)‖
          = r * (2 * Real.pi * ‖f (x₀ : ℂ)‖) := by ring
        _ ≤ r * ∫ θ in (-Real.pi)..Real.pi,
              ‖f ((x₀ : ℂ) + (r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := h2
        _ = ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := by
              rw [← intervalIntegral.integral_const_mul]
    have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ 2 * Real.pi * r * ‖f (x₀ : ℂ)‖) volume 0 r₀ :=
      ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 r₀
    have hint_rhs : IntervalIntegrable
        (fun r : ℝ ↦ ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ)) volume 0 r₀ :=
      intervalIntegrable_intervalIntegral_of_continuousOn hr₀_pos.le (by linarith [Real.pi_pos])
        hcont_cyl
    have hmono_int : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ ≤
        ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) :=
      intervalIntegral.integral_mono_on hr₀_pos.le hint_lhs hint_rhs fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · simp [g_cyl]
        · exact hcirc r ⟨hr0, hr.2⟩
    have hcalc : ∫ r in (0 : ℝ)..r₀, 2 * Real.pi * r * ‖f (x₀ : ℂ)‖ =
        Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖ := by
      have heq : (fun r : ℝ ↦ 2 * Real.pi * r * ‖f (x₀ : ℂ)‖) =
          fun r : ℝ ↦ (2 * Real.pi * ‖f (x₀ : ℂ)‖) * r := by ext r; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_id]
      ring
    exact hcalc.symm.trans_le hmono_int
  calc Real.pi * r₀ ^ 2 * ‖f (x₀ : ℂ)‖
      ≤ ∫ r in (0 : ℝ)..r₀, ∫ θ in (-Real.pi)..Real.pi, g_cyl (r, θ) := hlower
    _ = ∫ p in polarCoord.target, p.1 • φ (polarCoord.symm p) := hpolar_eq.symm
    _ = ∫ p : ℝ × ℝ, φ p := hpolar
    _ ≤ ∫ v in (-r₀)..r₀, ∫ u in (x₀ - r₀)..(x₀ + r₀), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := hInt_upper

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

private lemma local_summable_of_strip {f : ℂ → ℂ} {d M : ℝ} (hd : 0 < d)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (K : Compacts ℝ) :
    Summable fun n : ℤ ↦
      ‖((⟨fun t : ℝ ↦ f (t : ℂ), hf_diff.continuousOn.comp_continuous (by fun_prop)
          fun t ↦ by simpa using hd⟩ : C(ℝ, ℂ)).comp
        (ContinuousMap.addRight n)).restrict K‖ := by
  let g : C(ℝ, ℂ) := ⟨fun t : ℝ ↦ f (t : ℂ),
    hf_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hd⟩
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hf_L1 0 ⟨by linarith, hd⟩)
  obtain ⟨R, hKR⟩ := K.isCompact.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0
  have hKR' : ∀ t ∈ (K : Set ℝ), |t| ≤ R' := by
    intro t ht
    have := hKR ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans (le_max_left R 0)
  let r₀ : ℝ := d / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < d := by dsimp [r₀]; linarith
  let N : ℕ := Nat.ceil (R' + r₀)
  have hN_ge : R' + r₀ ≤ (N : ℝ) := Nat.le_ceil _
  have hbound_n : ∀ n : ℤ,
      ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ *
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
    intro n
    rw [ContinuousMap.norm_le _ (by
      refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
      refine intervalIntegral.integral_nonneg (by linarith) fun v _ ↦ ?_
      exact intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ norm_nonneg _)]
    rintro ⟨t, ht⟩
    simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_addRight, g, ContinuousMap.coe_mk]
    have hrect := norm_le_inv_pi_mul_sq_integral_rect hf_diff hr₀_pos hr₀_lt (t + n)
    have ht_abs : |t| ≤ R' := hKR' t ht
    have hsub_u : (n : ℝ) - N ≤ (t + n) - r₀ ∧ (t + n) + r₀ ≤ (n : ℝ) + N := by
      have := abs_le.mp ht_abs
      constructor <;> linarith
    have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)
        (Set.Icc ((n : ℝ) - N) ((n : ℝ) + N) ×ˢ Set.Icc (-r₀) r₀) := by
      refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.2).trans_lt hr₀_lt
    have hcont_box_u : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((t + n) - r₀) ((t + n) + r₀)) := by
      refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.1).trans_lt hr₀_lt
    have hcont_box_v : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
        (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) := by
      refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
      simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.1).trans_lt hr₀_lt
    have hmono_v : ∫ v in (-r₀)..r₀, ∫ u in ((t + n) - r₀)..((t + n) + r₀),
          ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun v hv ↦ ?_
      · exact intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith)
          hcont_box_u
      · exact intervalIntegrable_intervalIntegral_of_continuousOn (by linarith) (by linarith)
          hcont_box_v
      · have hcont_uv : ContinuousOn (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖)
            (Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) :=
          hcont_box.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, hv⟩
        exact intervalIntegral.integral_mono_interval hsub_u.1 (by linarith) hsub_u.2
          (ae_of_all _ fun u ↦ norm_nonneg _)
          (hcont_uv.intervalIntegrable_of_Icc (by linarith))
    have hpi_pos : 0 < Real.pi * r₀ ^ 2 := by positivity
    exact (le_inv_mul_iff₀ hpi_pos).mpr (hrect.trans hmono_v)
  have hsum_le : ∀ s : Finset ℤ,
      ∑ n ∈ s, ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ * (2 * r₀ * ((2 * N : ℕ) * M)) := by
    intro s
    have h1 : ∑ n ∈ s, ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ ≤
        (Real.pi * r₀ ^ 2)⁻¹ * ∑ n ∈ s,
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ ↦ hbound_n n
    have hint_v : ∀ n : ℤ, IntervalIntegrable
        (fun v : ℝ ↦ ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖)
        volume (-r₀) r₀ := by
      intro n
      have hcont_box : ContinuousOn (fun p : ℝ × ℝ ↦ ‖f ((p.2 : ℂ) + (p.1 : ℂ) * I)‖)
          (Set.Icc (-r₀) r₀ ×ˢ Set.Icc ((n : ℝ) - N) ((n : ℝ) + N)) := by
        refine ContinuousOn.norm (hf_diff.continuousOn.comp (by fun_prop) fun p hp ↦ ?_)
        simpa [add_im, ofReal_im, mul_im, I_im, I_re] using (abs_le.mpr hp.1).trans_lt hr₀_lt
      exact intervalIntegrable_intervalIntegral_of_continuousOn
        (by linarith) (by linarith) hcont_box
    have h2 : ∑ n ∈ s,
          ∫ v in (-r₀)..r₀, ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M := by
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
      have hφ_int : Integrable (fun u : ℝ ↦ ‖f ((u : ℂ) + (v : ℂ) * I)‖) :=
        (hf_int v hv_Ioo).norm
      have hsplit_n : ∀ n : ℤ,
          ∫ u in ((n : ℝ) - N)..((n : ℝ) + N), ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
            ∑ k ∈ Finset.range (2 * N),
              ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
                ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
        intro n
        have ha : (n : ℝ) + N = ((n : ℝ) - N) + ((2 * N : ℕ) : ℝ) := by push_cast; ring
        rw [ha, intervalIntegral_add_nat_eq_sum hφ_cont ((n : ℝ) - N) (2 * N)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; ring_nf
      simp_rw [hsplit_n]
      rw [Finset.sum_comm]
      have hM_bound : ∑ k ∈ Finset.range (2 * N),
          ∑ n ∈ s, ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
            ‖f ((u : ℂ) + (v : ℂ) * I)‖ ≤
          ∑ k ∈ Finset.range (2 * N), M := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        let shift : ℤ ↪ ℤ :=
          ⟨fun n ↦ n - (N : ℤ) + (k : ℤ), fun a b hab ↦ by dsimp at hab; omega⟩
        have himg : ∑ n ∈ s,
              ∫ u in ((((n - N : ℤ) + k : ℤ) : ℝ))..((((n - N : ℤ) + k : ℤ) : ℝ) + 1),
                ‖f ((u : ℂ) + (v : ℂ) * I)‖ =
            ∑ m ∈ s.map shift, ∫ u in (m : ℝ)..((m : ℝ) + 1), ‖f ((u : ℂ) + (v : ℂ) * I)‖ := by
          rw [Finset.sum_map]
          rfl
        rw [himg]
        exact (sum_unit_intervalIntegrals_le (fun _ ↦ norm_nonneg _) hφ_int _).trans
          (hf_L1 v hv_Ioo)
      simpa [Finset.sum_const, nsmul_eq_mul] using hM_bound
    have hconst_int : ∫ v in (-r₀)..r₀, ((2 * N : ℕ) : ℝ) * M = 2 * r₀ * ((2 * N : ℕ) * M) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq hconst_int)
      (inv_nonneg.mpr (by positivity)))
  exact summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum_le

end LocalSummability

/-! ### 2. Horizontal Contour Shift and Strip Trapezoidal Bound -/

section ContourShift

private lemma fourier_eq_shifted_of_strip {f : ℂ → ℂ} {d : ℝ}
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε)
    {m : ℤ} {y : ℝ} (hy : |y| < d) :
    𝓕 (fun t : ℝ ↦ f (t : ℂ)) m =
      ∫ t : ℝ, Complex.exp (-(2 * Real.pi * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)) *
        f ((t : ℂ) + (y : ℂ) * I) := by
  let H : ℂ → ℂ := fun z ↦ Complex.exp (-(2 * Real.pi * (m : ℂ) * z * I)) * f z
  have hH_diff : DifferentiableOn ℂ H {z : ℂ | |z.im| < d} :=
    ((Complex.differentiable_exp.comp (by fun_prop)).differentiableOn).mul hf_diff
  have hH_int0 : Integrable (fun t : ℝ ↦ H (t : ℂ)) := by
    have h0 := hf_int 0 ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩
    refine (h0.norm).mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ H (t : ℂ)) :=
        hH_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
          simpa using (abs_nonneg y).trans_lt hy
      exact hcont.aestronglyMeasurable
    · dsimp [H]
      rw [norm_mul]
      have hre : (-(2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * I)).re = 0 := by
        simp [mul_assoc]
      rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
      simp
  have hH_inty : Integrable (fun t : ℝ ↦ H ((t : ℂ) + (y : ℂ) * I)) := by
    have hy_Ioo : y ∈ Set.Ioo (-d) d := abs_lt.mp hy
    refine ((hf_int y hy_Ioo).norm.const_mul (Real.exp (2 * Real.pi * (m : ℝ) * y))).mono'
      ?_ (ae_of_all _ fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ H ((t : ℂ) + (y : ℂ) * I)) :=
        hH_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
          simpa [add_im, ofReal_im, mul_im, I_im, I_re] using hy
      exact hcont.aestronglyMeasurable
    · dsimp [H]
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)).re =
          2 * Real.pi * (m : ℝ) * y := by
        have : -(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I) =
            ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) +
              ((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * I := by
          push_cast
          linear_combination -(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) * I_sq
        rw [this]
        simp
      rw [hre]
  have hrect : ∀ T : ℝ, 0 < T →
      (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)) = 0 := by
    intro T _
    have hmem : Set.uIcc (-T : ℂ).re ((T : ℂ) + (y : ℂ) * I).re ×ℂ
        Set.uIcc (-T : ℂ).im ((T : ℂ) + (y : ℂ) * I).im ⊆ {z : ℂ | |z.im| < d} := by
      intro z hz
      have hzim : z.im ∈ Set.uIcc (0 : ℝ) y := by simpa using hz.2
      have hzim_abs : |z.im| ≤ |y| := by simpa using Set.abs_sub_left_of_mem_uIcc hzim
      exact hzim_abs.trans_lt hy
    simpa [Complex.re_add_im] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn H (-T : ℂ) ((T : ℂ) + (y : ℂ) * I)
        (hH_diff.mono hmem)
  have hvert_tendsto : ∀ sgn : ℝ, |sgn| = 1 →
      Filter.Tendsto (fun T : ℝ ↦ ∫ v in (0 : ℝ)..y, H ((sgn * T : ℂ) + (v : ℂ) * I))
        Filter.atTop (𝓝 0) := by
    intro sgn hsgn
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hb₀ : |y| ∈ Set.Ioo 0 d := ⟨abs_pos.mpr hy0, hy⟩
    let C_exp : ℝ := Real.exp (2 * Real.pi * |(m : ℝ)| * |y|)
    have hC_pos : 0 < C_exp := Real.exp_pos _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := hf_decay |y| hb₀ (ε / (|y| * C_exp + 1)) (by positivity)
    refine ⟨max R 0, fun T hT ↦ ?_⟩
    have hT_abs : R ≤ |sgn * T| := by
      rw [abs_mul, hsgn, one_mul, abs_of_nonneg (le_trans (le_max_right R 0) hT)]
      exact le_trans (le_max_left R 0) hT
    have hbound : ∀ v ∈ Set.uIcc (0 : ℝ) y,
        ‖H ((sgn * T : ℂ) + (v : ℂ) * I)‖ ≤ C_exp * (ε / (|y| * C_exp + 1)) := by
      intro v hv
      have hv_abs : |v| ≤ |y| := by simpa using Set.abs_sub_left_of_mem_uIcc hv
      have hv_Icc : v ∈ Set.Icc (-|y|) |y| := abs_le.mp hv_abs
      have hre : (-(2 * (Real.pi : ℂ) * (m : ℂ) * ((sgn * T : ℂ) + (v : ℂ) * I) * I)).re =
          2 * Real.pi * (m : ℝ) * v := by
        have : -(2 * (Real.pi : ℂ) * (m : ℂ) * ((sgn * T : ℂ) + (v : ℂ) * I) * I) =
            ((2 * Real.pi * (m : ℝ) * v : ℝ) : ℂ) +
              ((-(2 * Real.pi * (m : ℝ) * (sgn * T)) : ℝ) : ℂ) * I := by
          push_cast
          linear_combination -(2 * (Real.pi : ℂ) * (m : ℂ) * (v : ℂ)) * I_sq
        rw [this]
        simp
      have hexp_le : Real.exp (2 * Real.pi * (m : ℝ) * v) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        calc 2 * Real.pi * (m : ℝ) * v ≤ |2 * Real.pi * (m : ℝ) * v| := le_abs_self _
          _ = 2 * Real.pi * |(m : ℝ)| * |v| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
          _ ≤ 2 * Real.pi * |(m : ℝ)| * |y| := by gcongr
      dsimp [H]
      rw [norm_mul, Complex.norm_exp, hre]
      refine mul_le_mul hexp_le ?_ (norm_nonneg _) hC_pos.le
      simpa [ofReal_mul] using hR (sgn * T) hT_abs v hv_Icc
    rw [dist_zero_right]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
      fun v hv ↦ hbound v (Set.uIoc_subset_uIcc hv)
    calc ‖∫ v in (0 : ℝ)..y, H ((sgn * T : ℂ) + (v : ℂ) * I)‖
        ≤ C_exp * (ε / (|y| * C_exp + 1)) * |y - 0| := hnorm_le
      _ = (|y| * C_exp) / (|y| * C_exp + 1) * ε := by rw [sub_zero]; ring
      _ < 1 * ε := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = ε := one_mul ε
  have hlim_lhs : Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)))
      Filter.atTop (𝓝 ((∫ t : ℝ, H (t : ℂ)) - ∫ t : ℝ, H ((t : ℂ) + (y : ℂ) * I))) := by
    have h1 := intervalIntegral_tendsto_integral hH_int0 tendsto_neg_atTop_atBot tendsto_id
    have h2 := intervalIntegral_tendsto_integral hH_inty tendsto_neg_atTop_atBot tendsto_id
    have h3 : Filter.Tendsto (fun T : ℝ ↦ I • ∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I))
        Filter.atTop (𝓝 0) := by
      simpa only [smul_zero, ofReal_one, one_mul] using
        (tendsto_const_nhds (x := I)).smul (hvert_tendsto 1 (by simp))
    have h4 : Filter.Tendsto (fun T : ℝ ↦ I • ∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I))
        Filter.atTop (𝓝 0) := by
      simpa only [smul_zero, ofReal_neg, ofReal_one, neg_mul, one_mul] using
        (tendsto_const_nhds (x := I)).smul (hvert_tendsto (-1) (by simp))
    simpa using ((h1.sub h2).add h3).sub h4
  have hlim_zero : Filter.Tendsto
      (fun T : ℝ ↦ (∫ t in (-T)..T, H (t : ℂ)) - (∫ t in (-T)..T, H ((t : ℂ) + (y : ℂ) * I)) +
        I • (∫ v in (0 : ℝ)..y, H ((T : ℂ) + (v : ℂ) * I)) -
        I • (∫ v in (0 : ℝ)..y, H ((-T : ℂ) + (v : ℂ) * I)))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ (hrect T (by linarith)).symm⟩)
  have heq_zero : (∫ t : ℝ, H (t : ℂ)) - ∫ t : ℝ, H ((t : ℂ) + (y : ℂ) * I) = 0 :=
    tendsto_nhds_unique hlim_lhs hlim_zero
  rw [Real.fourier_eq', ← sub_eq_zero.mp heq_zero]
  congr 1 with t
  dsimp [H]
  simp only [starRingEnd_apply, star_trivial]
  congr 2
  push_cast
  ring

private lemma norm_fourier_le_of_strip {f : ℂ → ℂ} {d M : ℝ} (hd : 0 < d)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε)
    {m : ℤ} (hm : m ≠ 0) :
    ‖𝓕 (fun t : ℝ ↦ f (t : ℂ)) m‖ ≤ M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * d)) := by
  have hb_bound : ∀ b ∈ Set.Ioo 0 d,
      ‖𝓕 (fun t : ℝ ↦ f (t : ℂ)) m‖ ≤ M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * b)) := by
    intro b hb
    let y : ℝ := if 0 < m then -b else b
    have hy_abs : |y| = b := by
      by_cases hpos : 0 < m <;> simp [y, hpos, abs_of_pos hb.1]
    have hmy : (m : ℝ) * y = -(↑|m| * b) := by
      by_cases hpos : 0 < m
      · simp [y, hpos, abs_of_pos hpos]
      · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm
        simp [y, hpos, abs_of_neg hneg]
    rw [fourier_eq_shifted_of_strip hf_diff hf_int hf_decay (hy_abs.symm ▸ hb.2)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hnorm_eq :
        (fun t : ℝ ↦
          ‖Complex.exp (-(2 * Real.pi * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)) *
            f ((t : ℂ) + (y : ℂ) * I)‖) =
        fun t : ℝ ↦
          Real.exp (-(2 * Real.pi * |(m : ℝ)| * b)) * ‖f ((t : ℂ) + (y : ℂ) * I)‖ := by
      ext t
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I)).re =
          2 * Real.pi * (m : ℝ) * y := by
        have : -(2 * (Real.pi : ℂ) * (m : ℂ) * ((t : ℂ) + (y : ℂ) * I) * I) =
            ((2 * Real.pi * (m : ℝ) * y : ℝ) : ℂ) +
              ((-(2 * Real.pi * (m : ℝ) * t) : ℝ) : ℂ) * I := by
          push_cast
          linear_combination -(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ)) * I_sq
        rw [this]
        simp
      rw [hre, mul_assoc (2 * Real.pi) (m : ℝ) y, hmy]
      simp [mul_assoc]
    rw [hnorm_eq, integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf_L1 y (abs_lt.mp (hy_abs.symm ▸ hb.2)))
      (Real.exp_pos _).le
  have hlim : Filter.Tendsto (fun b : ℝ ↦ M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * b)))
      (𝓝[<] d) (𝓝 (M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * d)))) := by
    have hcont : Continuous (fun b : ℝ ↦ M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * b))) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b in 𝓝[<] d,
      ‖𝓕 (fun t : ℝ ↦ f (t : ℂ)) m‖ ≤ M * Real.exp (-(2 * Real.pi * |(m : ℝ)| * b)) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hd) hb_bound
  exact ge_of_tendsto hlim hev

private lemma summable_int_ite_zero_geom {M q : ℝ} (hM : 0 ≤ M) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else M * q ^ Int.natAbs m := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine ((summable_geometric_of_lt_one hq0 hq1).mul_left M).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
    split_ifs with hk
    · positivity
    · simp [Int.natAbs_natCast]
  · refine ((summable_geometric_of_lt_one hq0 hq1).mul_left M).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
    split_ifs with hk
    · positivity
    · simp

private lemma tsum_int_ite_zero_geom {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d) :
    (∑' m : ℤ, if m = 0 then (0 : ℝ) else M * Real.exp (-(2 * Real.pi * d)) ^ Int.natAbs m) =
      2 * M / (Real.exp (2 * Real.pi * d) - 1) := by
  let q : ℝ := Real.exp (-(2 * Real.pi * d))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let g : ℤ → ℝ := fun m ↦ if m = 0 then 0 else M * q ^ Int.natAbs m
  have hg_sum : Summable g := summable_int_ite_zero_geom hM hq_pos.le hq_lt
  have hg_even : g.Even := fun m ↦ by simp [g, Int.natAbs_neg]
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat hg_even hg_sum
  have hpnat : (∑' n : ℕ+, g n) = ∑' k : ℕ, M * q ^ (k + 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ g (n : ℤ))]
    refine tsum_congr fun k ↦ ?_
    have hk0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    dsimp [g]
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      ite_eq_right hk0, Int.natAbs_natCast]
  have hgeom : (∑' k : ℕ, M * q ^ (k + 1)) = M * (q / (1 - q)) := by
    have heq : (fun k : ℕ ↦ M * q ^ (k + 1)) = fun k : ℕ ↦ (M * q) * q ^ k := by
      ext k; rw [pow_succ]; ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
    ring
  have hg0 : g 0 = 0 := by simp [g]
  rw [hsplit, hg0, zero_add, hpnat, hgeom, nsmul_eq_mul, Nat.cast_ofNat]
  have hexp_gt : 1 < Real.exp (2 * Real.pi * d) := Real.one_lt_exp_iff.mpr (by positivity)
  have hq_inv : q = (Real.exp (2 * Real.pi * d))⁻¹ := by dsimp [q]; exact Real.exp_neg _
  rw [hq_inv]
  have hexp_ne : Real.exp (2 * Real.pi * d) ≠ 0 := (Real.exp_pos _).ne'
  have hsub_ne : Real.exp (2 * Real.pi * d) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
  have h1q_ne : 1 - (Real.exp (2 * Real.pi * d))⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hexp_gt).ne'
  field_simp

/-- For a function `f : ℂ → ℂ` holomorphic and uniformly $L^1$-bounded on the strip
`{z : ℂ | |z.im| < d}`, the lattice sample sequence `k ↦ f (k * τ)` is summable over `ℤ` for
every step size `τ > 0`. -/
theorem summable_int_of_strip {f : ℂ → ℂ} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M) :
    Summable fun k : ℤ ↦ f (((k : ℝ) * τ : ℝ) : ℂ) := by
  let h : ℂ → ℂ := fun z ↦ f ((τ : ℂ) * z)
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | |z.im| < d / τ} := by
    refine hf_diff.comp (differentiable_id.const_mul (τ : ℂ)).differentiableOn fun z hz ↦ ?_
    simpa [mul_im, ofReal_re, ofReal_im, abs_mul, abs_of_pos hτ, lt_div_iff₀' hτ] using hz
  have hh_int : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      Integrable (fun t : ℝ ↦ h ((t : ℂ) + (b : ℂ) * I)) := by
    intro b hb
    have htb : τ * b ∈ Set.Ioo (-d) d := by
      have h1 : -b < d / τ := neg_lt.mpr hb.1
      exact ⟨by nlinarith [(lt_div_iff₀ hτ).mp h1], by nlinarith [(lt_div_iff₀ hτ).mp hb.2]⟩
    have hcomp := (hf_int (τ * b) htb).comp_mul_left' hτ.ne'
    refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [h]
    congr 1
    push_cast
    ring
  have hh_L1 : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      ∫ t : ℝ, ‖h ((t : ℂ) + (b : ℂ) * I)‖ ≤ M / τ := by
    intro b hb
    have htb : τ * b ∈ Set.Ioo (-d) d := by
      have h1 : -b < d / τ := neg_lt.mpr hb.1
      exact ⟨by nlinarith [(lt_div_iff₀ hτ).mp h1], by nlinarith [(lt_div_iff₀ hτ).mp hb.2]⟩
    have heq : (fun t : ℝ ↦ ‖h ((t : ℂ) + (b : ℂ) * I)‖) =
        fun t : ℝ ↦ ‖f (((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖ := by
      ext t
      have harg : (τ : ℂ) * ((t : ℂ) + (b : ℂ) * I) =
          ((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I := by push_cast; ring
      dsimp [h]
      rw [harg]
    rw [heq, Measure.integral_comp_mul_left (fun t : ℝ ↦ ‖f ((t : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖) τ,
      abs_of_pos (inv_pos.mpr hτ), smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hf_L1 (τ * b) htb) hτ.le
  let K : Compacts ℝ := ⟨{0}, isCompact_singleton⟩
  have hloc := local_summable_of_strip (div_pos hd hτ) hh_diff hh_int hh_L1 K
  refine Summable.of_norm_bounded hloc fun n ↦ ?_
  have h0 : (0 : ℝ) ∈ (K : Set ℝ) := rfl
  have hle := ContinuousMap.norm_coe_le_norm
    (((⟨fun t : ℝ ↦ h (t : ℂ), hh_diff.continuousOn.comp_continuous (by fun_prop)
      fun t ↦ by simpa using div_pos hd hτ⟩ : C(ℝ, ℂ)).comp
      (ContinuousMap.addRight n)).restrict K) ⟨0, h0⟩
  simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_addRight, ContinuousMap.coe_mk, zero_add] at hle
  have harg : (τ : ℂ) * ((n : ℝ) : ℂ) = (((n : ℝ) * τ : ℝ) : ℂ) := by push_cast; ring
  simpa only [h, harg] using hle

/-- **Trefethen–Weideman Theorem 5.1 (unit step `τ = 1`)**: if `f : ℂ → ℂ` is holomorphic on the
strip `{z : ℂ | |z.im| < d}`, integrable with `∫ t, ‖f (t + b * I)‖ ≤ M` for all `b ∈ (-d, d)`,
and decays uniformly as `|t| → ∞` on every closed substrip `|b| ≤ b₀ < d`, then
`‖∑' k : ℤ, f k - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * Real.pi * d) - 1)`. -/
theorem tsum_sub_integral_le_of_strip_unit {f : ℂ → ℂ} {d M : ℝ} (hd : 0 < d)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε) :
    ‖(∑' k : ℤ, f (k : ℂ)) - ∫ t : ℝ, f (t : ℂ)‖ ≤
      2 * M / (Real.exp (2 * Real.pi * d) - 1) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hf_L1 0 ⟨by linarith, hd⟩)
  let g : C(ℝ, ℂ) := ⟨fun t : ℝ ↦ f (t : ℂ),
    hf_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simpa using hd⟩
  have h_norm : ∀ K : Compacts ℝ, Summable fun n : ℤ ↦
      ‖(g.comp (ContinuousMap.addRight n)).restrict K‖ :=
    local_summable_of_strip hd hf_diff hf_int hf_L1
  let q : ℝ := Real.exp (-(2 * Real.pi * d))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hq_sum_int : Summable fun m : ℤ ↦ if m = 0 then (0 : ℝ) else M * q ^ Int.natAbs m :=
    summable_int_ite_zero_geom hM0 hq_pos.le hq_lt
  have hF_bound : ∀ m : ℤ,
      ‖if m = 0 then (0 : ℂ) else 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m‖ ≤
        if m = 0 then (0 : ℝ) else M * q ^ Int.natAbs m := by
    intro m
    split_ifs with hm
    · simp
    · have h1 := norm_fourier_le_of_strip hd hf_diff hf_int hf_L1 hf_decay hm
      have hpow : Real.exp (-(2 * Real.pi * |(m : ℝ)| * d)) = q ^ Int.natAbs m := by
        dsimp [q]
        rw [← Real.exp_natCast_mul]
        congr 1
        have habs : |(m : ℝ)| = (Int.natAbs m : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs]
        ring
      rwa [hpow] at h1
  have h0_sum : Summable fun m : ℤ ↦ if m = 0 then (0 : ℂ) else 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m :=
    Summable.of_norm_bounded hq_sum_int hF_bound
  have h_pt_sum : Summable fun m : ℤ ↦ if m = 0 then 𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 else 0 :=
    (hasSum_ite_eq (0 : ℤ) (𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0)).summable
  have hF_sum : Summable fun m : ℤ ↦ 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m := by
    have hfin : (fun m : ℤ ↦ 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m) =
        fun m : ℤ ↦ (if m = 0 then (0 : ℂ) else 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m) +
          (if m = 0 then 𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 else 0) := by
      ext m; split_ifs with hm <;> simp [hm]
    rw [hfin]
    exact h0_sum.add h_pt_sum
  have hPoisson := Real.tsum_eq_tsum_fourier h_norm hF_sum 0
  have hPoisson0 : (∑' k : ℤ, f (k : ℂ)) = ∑' m : ℤ, 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m := by
    simpa [g, zero_add] using hPoisson
  have hF0 : 𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 = ∫ t : ℝ, f (t : ℂ) := by
    rw [Real.fourier_eq']
    simp
  have hdiff_tsum : (∑' k : ℤ, f (k : ℂ)) - ∫ t : ℝ, f (t : ℂ) =
      ∑' m : ℤ, (if m = 0 then (0 : ℂ) else 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m) := by
    rw [hPoisson0, ← hF0]
    have hsum_single : (∑' m : ℤ, if m = 0 then 𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 else 0) =
        𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 := tsum_ite_eq 0 _
    have hsum_split : (∑' m : ℤ, 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m) =
        (∑' m : ℤ, if m = 0 then (0 : ℂ) else 𝓕 (fun t : ℝ ↦ f (t : ℂ)) m) +
          ∑' m : ℤ, if m = 0 then 𝓕 (fun t : ℝ ↦ f (t : ℂ)) 0 else 0 := by
      rw [← Summable.tsum_add h0_sum h_pt_sum]
      congr 1 with m
      split_ifs with hm <;> simp [hm]
    rw [hsum_split, hsum_single, add_sub_cancel_right]
  have hnorm_tsum : ‖(∑' k : ℤ, f (k : ℂ)) - ∫ t : ℝ, f (t : ℂ)‖ ≤
      ∑' m : ℤ, (if m = 0 then (0 : ℝ) else M * q ^ Int.natAbs m) := by
    rw [hdiff_tsum]
    exact (norm_tsum_le_tsum_norm h0_sum.norm).trans
      (Summable.tsum_le_tsum hF_bound h0_sum.norm hq_sum_int)
  exact hnorm_tsum.trans_eq (tsum_int_ite_zero_geom hM0 hd)

/-- **Trefethen–Weideman Theorem 5.1 (general step `τ > 0`)**: if `f : ℂ → ℂ` is holomorphic on the
strip `{z : ℂ | |z.im| < d}`, integrable with `∫ t, ‖f (t + b * I)‖ ≤ M` for all `b ∈ (-d, d)`,
and decays uniformly as `|t| → ∞` on every closed substrip `|b| ≤ b₀ < d`, then
`‖τ * ∑' k : ℤ, f (k * τ) - ∫ t : ℝ, f t‖ ≤ 2 * M / (Real.exp (2 * Real.pi * d / τ) - 1)`. -/
theorem tsum_sub_integral_le_of_strip {f : ℂ → ℂ} {d M τ : ℝ} (hd : 0 < d) (hτ : 0 < τ)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε) :
    ‖(τ : ℂ) * (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) - ∫ t : ℝ, f (t : ℂ)‖ ≤
      2 * M / (Real.exp (2 * Real.pi * d / τ) - 1) := by
  let h : ℂ → ℂ := fun z ↦ (τ : ℂ) * f ((τ : ℂ) * z)
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | |z.im| < d / τ} := by
    refine (differentiableOn_const _).mul
      (hf_diff.comp (differentiable_id.const_mul (τ : ℂ)).differentiableOn fun z hz ↦ ?_)
    simpa [mul_im, ofReal_re, ofReal_im, abs_mul, abs_of_pos hτ, lt_div_iff₀' hτ] using hz
  have hh_int : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      Integrable (fun t : ℝ ↦ h ((t : ℂ) + (b : ℂ) * I)) := by
    intro b hb
    have htb : τ * b ∈ Set.Ioo (-d) d := by
      have h1 : -b < d / τ := neg_lt.mpr hb.1
      exact ⟨by nlinarith [(lt_div_iff₀ hτ).mp h1], by nlinarith [(lt_div_iff₀ hτ).mp hb.2]⟩
    have hcomp := ((hf_int (τ * b) htb).comp_mul_left' hτ.ne').const_mul (τ : ℂ)
    refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [h]
    congr 2
    push_cast
    ring
  have hh_L1 : ∀ b ∈ Set.Ioo (-(d / τ)) (d / τ),
      ∫ t : ℝ, ‖h ((t : ℂ) + (b : ℂ) * I)‖ ≤ M := by
    intro b hb
    have htb : τ * b ∈ Set.Ioo (-d) d := by
      have h1 : -b < d / τ := neg_lt.mpr hb.1
      exact ⟨by nlinarith [(lt_div_iff₀ hτ).mp h1], by nlinarith [(lt_div_iff₀ hτ).mp hb.2]⟩
    have heq : (fun t : ℝ ↦ ‖h ((t : ℂ) + (b : ℂ) * I)‖) =
        fun t : ℝ ↦ τ * ‖f (((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖ := by
      ext t
      have harg : (τ : ℂ) * ((t : ℂ) + (b : ℂ) * I) =
          ((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I := by push_cast; ring
      dsimp [h]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, harg]
    rw [heq, integral_const_mul,
      Measure.integral_comp_mul_left (fun t : ℝ ↦ ‖f ((t : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖) τ,
      abs_of_pos (inv_pos.mpr hτ), smul_eq_mul, mul_inv_cancel_left₀ hτ.ne']
    exact hf_L1 (τ * b) htb
  have hh_decay : ∀ b₀ ∈ Set.Ioo 0 (d / τ), ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖h ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    have hτb₀ : τ * b₀ ∈ Set.Ioo 0 d := ⟨mul_pos hτ hb₀.1, (lt_div_iff₀' hτ).mp hb₀.2⟩
    obtain ⟨R, hR⟩ := hf_decay (τ * b₀) hτb₀ (ε / τ) (div_pos hε hτ)
    refine ⟨R / τ, fun t ht b hb ↦ ?_⟩
    have hτt : R ≤ |τ * t| := by
      rw [abs_mul, abs_of_pos hτ]
      exact (div_le_iff₀' hτ).mp ht
    have hτb : τ * b ∈ Set.Icc (-(τ * b₀)) (τ * b₀) :=
      ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩
    have hnorm : ‖h ((t : ℂ) + (b : ℂ) * I)‖ =
        τ * ‖f (((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I)‖ := by
      have harg : (τ : ℂ) * ((t : ℂ) + (b : ℂ) * I) =
          ((τ * t : ℝ) : ℂ) + ((τ * b : ℝ) : ℂ) * I := by push_cast; ring
      dsimp [h]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ, harg]
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left (hR (τ * t) hτt (τ * b) hτb) hτ.le).trans_eq
      (mul_div_cancel₀ ε hτ.ne')
  have hunit := tsum_sub_integral_le_of_strip_unit (div_pos hd hτ) hh_diff hh_int hh_L1 hh_decay
  have hsum_eq : (∑' k : ℤ, h (k : ℂ)) = (τ : ℂ) * ∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ) := by
    dsimp [h]
    rw [tsum_mul_left]
    congr 1
    refine tsum_congr fun k ↦ ?_
    congr 1
    push_cast
    ring
  have hint_eq : (∫ t : ℝ, h (t : ℂ)) = ∫ t : ℝ, f (t : ℂ) := by
    have heq : (fun t : ℝ ↦ h (t : ℂ)) = fun t : ℝ ↦ (τ : ℂ) * f ((τ * t : ℝ) : ℂ) := by
      ext t; dsimp [h]; push_cast; ring
    rw [heq, integral_const_mul, Measure.integral_comp_mul_left (fun t : ℝ ↦ f (t : ℂ)) τ,
      abs_of_pos (inv_pos.mpr hτ), Complex.real_smul, Complex.ofReal_inv,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hτ.ne')]
  rw [hsum_eq, hint_eq] at hunit
  simpa [mul_div_assoc] using hunit

/-- Real-valued specialization of `Approximation.tsum_sub_integral_le_of_strip`: if `g : ℝ → ℝ`
agrees on `ℝ` with `f : ℂ → ℂ` holomorphic and uniformly $L^1$-bounded on `{z | |z.im| < d}`,
then `g (k * τ)` is summable and `|τ * ∑' k : ℤ, g (k * τ) - ∫ t : ℝ, g t|` satisfies the same
exponential error bound. -/
theorem abs_tsum_sub_integral_le_of_strip {g : ℝ → ℝ} {f : ℂ → ℂ} {d M τ : ℝ}
    (hd : 0 < d) (hτ : 0 < τ) (hfg : ∀ t : ℝ, f (t : ℂ) = (g t : ℂ))
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d})
    (hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)))
    (hf_L1 : ∀ b ∈ Set.Ioo (-d) d, ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ M)
    (hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε) :
    Summable (fun k : ℤ ↦ g ((k : ℝ) * τ)) ∧
      |τ * (∑' k : ℤ, g ((k : ℝ) * τ)) - ∫ t : ℝ, g t| ≤
        2 * M / (Real.exp (2 * Real.pi * d / τ) - 1) := by
  have hsum_c : Summable fun k : ℤ ↦ ((g ((k : ℝ) * τ) : ℝ) : ℂ) := by
    simpa only [hfg] using summable_int_of_strip hd hτ hf_diff hf_int hf_L1
  have hsum_r : Summable fun k : ℤ ↦ g ((k : ℝ) * τ) := Complex.summable_ofReal.mp hsum_c
  refine ⟨hsum_r, ?_⟩
  have hbound := tsum_sub_integral_le_of_strip hd hτ hf_diff hf_int hf_L1 hf_decay
  have htsum_eq : (∑' k : ℤ, f (((k : ℝ) * τ : ℝ) : ℂ)) =
      ((∑' k : ℤ, g ((k : ℝ) * τ) : ℝ) : ℂ) := by
    simp_rw [hfg, Complex.ofReal_tsum]
  have hint_eq : (∫ t : ℝ, f (t : ℂ)) = ((∫ t : ℝ, g t : ℝ) : ℂ) := by
    simp_rw [hfg]
    exact integral_complex_ofReal
  rw [htsum_eq, hint_eq] at hbound
  simpa [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    using hbound

end ContourShift

/-! ### 3. Concrete Gaussian Witness -/

section Witness

/-- Nontrivial witness for Trefethen–Weideman Theorem 5.1: for any strip half-width `d > 0`
and step `τ > 0`, the infinite trapezoidal approximation to the Gaussian integral
`∫ t : ℝ, Real.exp (-t ^ 2) = √Real.pi` satisfies
`τ * ∑' k : ℤ, Real.exp (-(k * τ) ^ 2)` within `2 * (exp (d ^ 2) * √π) / (exp (2πd/τ) - 1)`. -/
theorem gaussian_tsum_sub_sqrt_pi_le {d τ : ℝ} (hd : 0 < d) (hτ : 0 < τ) :
    |τ * (∑' k : ℤ, Real.exp (-((k : ℝ) * τ) ^ 2)) - Real.sqrt Real.pi| ≤
      2 * (Real.exp (d ^ 2) * Real.sqrt Real.pi) / (Real.exp (2 * Real.pi * d / τ) - 1) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2)
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | |z.im| < d} :=
    (Complex.differentiable_exp.comp (differentiable_id.pow 2).neg).differentiableOn
  have hnorm_formula : ∀ t b : ℝ,
      ‖f ((t : ℂ) + (b : ℂ) * I)‖ = Real.exp (b ^ 2) * Real.exp (-t ^ 2) := by
    intro t b
    dsimp [f]
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre : (-(((t : ℂ) + (b : ℂ) * I) ^ 2)).re = b ^ 2 - t ^ 2 := by
      simp [add_sq, mul_pow, I_sq, ← Complex.ofReal_pow]
      ring
    rw [hre]
    ring
  have hf_int : ∀ b ∈ Set.Ioo (-d) d, Integrable (fun t : ℝ ↦ f ((t : ℂ) + (b : ℂ) * I)) := by
    intro b hb
    have hint_g : Integrable (fun t : ℝ ↦ Real.exp (b ^ 2) * Real.exp (-t ^ 2)) := by
      simpa only [neg_one_mul] using
        (integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp (b ^ 2))
    refine hint_g.mono' ?_ (ae_of_all _ fun t ↦ ?_)
    · exact (hf_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
        simpa using abs_lt.mpr hb).aestronglyMeasurable
    · exact (hnorm_formula t b).le
  have hf_L1 : ∀ b ∈ Set.Ioo (-d) d,
      ∫ t : ℝ, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ Real.exp (d ^ 2) * Real.sqrt Real.pi := by
    intro b hb
    have hb2 : b ^ 2 ≤ d ^ 2 := by
      rw [← sq_abs b, ← sq_abs d, abs_of_pos hd]
      exact pow_le_pow_left₀ (abs_nonneg b) (abs_lt.mpr hb).le 2
    simp_rw [hnorm_formula]
    rw [integral_const_mul]
    have hint_eval : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
      simpa only [neg_one_mul, div_one] using integral_gaussian 1
    rw [hint_eval]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb2) (Real.sqrt_nonneg _)
  have hf_decay : ∀ b₀ ∈ Set.Ioo 0 d, ∀ ε > 0, ∃ R : ℝ,
      ∀ t : ℝ, R ≤ |t| → ∀ b ∈ Set.Icc (-b₀) b₀, ‖f ((t : ℂ) + (b : ℂ) * I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    let R : ℝ := Real.sqrt (max 0 (b₀ ^ 2 - Real.log ε))
    refine ⟨R, fun t ht b hb ↦ ?_⟩
    rw [hnorm_formula, ← Real.exp_add]
    have hb2 : b ^ 2 ≤ b₀ ^ 2 := by
      rw [← sq_abs b, ← sq_abs b₀, abs_of_pos hb₀.1]
      exact pow_le_pow_left₀ (abs_nonneg b) (abs_le.mpr hb) 2
    have ht2 : max 0 (b₀ ^ 2 - Real.log ε) ≤ t ^ 2 := by
      have hsq : R ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
      rw [Real.sq_sqrt (le_max_left _ _), sq_abs] at hsq
      exact hsq
    have hlog : b ^ 2 + -t ^ 2 ≤ Real.log ε := by
      linarith [le_max_right (0 : ℝ) (b₀ ^ 2 - Real.log ε), ht2, hb2]
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hε)
  have hres := abs_tsum_sub_integral_le_of_strip hd hτ
    (g := fun t : ℝ ↦ Real.exp (-t ^ 2)) (f := f)
    (fun t ↦ by dsimp [f]; rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_exp])
    hf_diff hf_int hf_L1 hf_decay
  have hint_eval : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian 1
  simpa [hint_eval] using hres.2

end Witness

end Approximation
