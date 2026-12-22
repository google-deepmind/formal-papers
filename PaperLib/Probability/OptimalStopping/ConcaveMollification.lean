module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Piecewise-`C²` Polynomial Mollification for Geometric Brownian Motion Operators

Explicit `C²` polynomial B-spline mollifier `polyMollifierKernel`, the geometric Brownian motion
infinitesimal generator `gbmOperator`, uniform approximation `abs_polyMollify_sub_le_of_compact`,
the concave-kink verification bound `gbmOperator_polyMollify_le`, and the convex-kink sharpness
witness `exists_not_gbmOperator_polyMollify_le_convex_kink`.

## Main declarations

* `ProbabilityTheory.polyMollifierKernel`, `ProbabilityTheory.contDiff_polyMollifierKernel`,
  `ProbabilityTheory.integral_polyMollifierKernel`: compactly supported `C²` polynomial kernel.
* `ProbabilityTheory.gbmOperator`: Black–Scholes / geometric Brownian motion differential operator.
* `ProbabilityTheory.polyMollify`, `ProbabilityTheory.contDiffOn_polyMollify`,
  `ProbabilityTheory.deriv_polyMollify`, `ProbabilityTheory.deriv_deriv_polyMollify`,
  `ProbabilityTheory.abs_polyMollify_sub_le_of_compact`,
  `ProbabilityTheory.gbmOperator_polyMollify_le`:
  smooth approximation of piecewise-`C²` functions with concave kinks.
* `ProbabilityTheory.exists_not_gbmOperator_polyMollify_le_convex_kink`: sharpness witness showing
  that omitting concave-kink ordering (`dR ≤ dL`) falsifies `gbmOperator_polyMollify_le`.

## Formalization notes

None.

## References

* Shuqing Jiang, Zongxia Liang, Weiming Wu, *Stock loan with Automatic termination clause, cap
  and margin*, arXiv:1005.1357 (2010) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Explicit `C²` Polynomial Mollifier and Concave-Kink Verification -/

section PolyMollifier

/-- Explicit compactly supported `C²` polynomial B-spline mollifier kernel
`K(t) = (35 / 32) * max (1 - t²) 0 ^ 3`, supported in `[-1, 1]` with unit integral. -/
def polyMollifierKernel (t : ℝ) : ℝ := (35 / 32 : ℝ) * max (1 - t ^ 2) 0 ^ 3

theorem polyMollifierKernel_def :
    polyMollifierKernel = fun t : ℝ ↦ (35 / 32 : ℝ) * max (1 - t ^ 2) 0 ^ 3 := by rfl

@[simp, grind =]
theorem polyMollifierKernel_apply (t : ℝ) :
    polyMollifierKernel t = (35 / 32 : ℝ) * max (1 - t ^ 2) 0 ^ 3 := by rfl

theorem polyMollifierKernel_nonneg (t : ℝ) : 0 ≤ polyMollifierKernel t := by
  rw [polyMollifierKernel_apply]; positivity

theorem polyMollifierKernel_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    polyMollifierKernel t = 0 := by
  have h1 : 1 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t]
  simp only [polyMollifierKernel_apply, max_eq_right h1, zero_pow (by norm_num : 3 ≠ 0), mul_zero]

private lemma hasDerivAt_posSq (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ 3 * max r 0 ^ 2) (6 * max u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine ((hasDerivAt_const u (0 : ℝ)).congr_deriv
      (by simp [max_eq_right hu.le])).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with r hr; rw [max_eq_right hr.le]; norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero, show (6 * max (0 : ℝ) 0 : ℝ) = 0 by simp]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun t : ℝ ↦ 3 * |t|)
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_)
    · simp only [zero_add, max_self, zero_pow two_ne_zero, mul_zero, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
        abs_of_nonneg (le_max_right t 0)]
      by_cases ht : t = 0
      · simp [ht]
      · have hm : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
        have hsq : max t 0 ^ 2 ≤ |t| * |t| := by nlinarith [hm, le_max_right t 0, abs_nonneg t]
        calc |t|⁻¹ * (3 * max t 0 ^ 2) ≤ |t|⁻¹ * (3 * (|t| * |t|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by norm_num))
                (inv_nonneg.mpr (abs_nonneg t))
          _ = 3 * |t| := by field_simp [abs_ne_zero.mpr ht]
    · have hlim : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul (3 : ℝ)
      exact hlim.mono_left nhdsWithin_le_nhds
  · refine (((hasDerivAt_pow 2 u).const_mul 3).congr_deriv
      (by simp [max_eq_left hu.le]; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with r hr; rw [max_eq_left hr.le]

private lemma hasDerivAt_posCube (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ max r 0 ^ 3) (3 * max u 0 ^ 2) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · refine ((hasDerivAt_const u (0 : ℝ)).congr_deriv
      (by simp [max_eq_right hu.le])).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with r hr; rw [max_eq_right hr.le]; norm_num
  · rw [hasDerivAt_iff_tendsto_slope_zero, show (3 * max (0 : ℝ) 0 ^ 2 : ℝ) = 0 by simp]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun t : ℝ ↦ |t| * |t|)
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_)
    · simp only [zero_add, max_self, zero_pow (by norm_num : 3 ≠ 0), sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_of_nonneg (le_max_right t 0)]
      by_cases ht : t = 0
      · simp [ht]
      · have hm : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
        have hcb : max t 0 ^ 3 ≤ |t| * |t| ^ 2 := by
          calc max t 0 ^ 3 = max t 0 * max t 0 ^ 2 := by ring
            _ ≤ |t| * |t| ^ 2 := mul_le_mul hm (pow_le_pow_left₀ (le_max_right t 0) hm 2)
                (sq_nonneg _) (abs_nonneg _)
        calc |t|⁻¹ * max t 0 ^ 3 ≤ |t|⁻¹ * (|t| * |t| ^ 2) :=
              mul_le_mul_of_nonneg_left hcb (inv_nonneg.mpr (abs_nonneg t))
          _ = |t| * |t| := by field_simp [abs_ne_zero.mpr ht]
    · have hlim : Tendsto (fun t : ℝ ↦ |t| * |t|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mul (continuous_abs.tendsto (0 : ℝ))
      exact hlim.mono_left nhdsWithin_le_nhds
  · refine ((hasDerivAt_pow 3 u).congr_deriv
      (by simp [max_eq_left hu.le])).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with r hr; rw [max_eq_left hr.le]

private lemma deriv_polyMollifierKernel (t : ℝ) :
    deriv polyMollifierKernel t =
      (35 / 32 : ℝ) * (3 * max (1 - t ^ 2) 0 ^ 2 * (-2 * t)) := by
  have hin : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hd := ((hasDerivAt_posCube (1 - t ^ 2)).comp t hin).const_mul (35 / 32 : ℝ)
  exact (hd.congr_of_eventuallyEq (.of_forall fun r ↦ by
    dsimp only [Function.comp_apply, polyMollifierKernel])).deriv

private lemma deriv_deriv_polyMollifierKernel (t : ℝ) :
    deriv (deriv polyMollifierKernel) t =
      (35 / 32 : ℝ) * (6 * max (1 - t ^ 2) 0 * (-2 * t) ^ 2 +
        3 * max (1 - t ^ 2) 0 ^ 2 * (-2)) := by
  have hin : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have h1 := (hasDerivAt_posSq (1 - t ^ 2)).comp t hin
  have h2 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  have hmul : HasDerivAt (deriv polyMollifierKernel)
      ((35 / 32 : ℝ) * (6 * max (1 - t ^ 2) 0 * (-2 * t) ^ 2 +
        3 * max (1 - t ^ 2) 0 ^ 2 * (-2))) t := by
    refine (((h1.mul h2).const_mul (35 / 32 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun r ↦ ?_)).congr_deriv (by dsimp only [Function.comp_apply]; ring)
    dsimp only [Function.comp_apply, Pi.mul_apply]; rw [deriv_polyMollifierKernel]
  exact hmul.deriv

theorem contDiff_polyMollifierKernel : ContDiff ℝ 2 polyMollifierKernel := by
  have h2 : ContDiff ℝ (0 : WithTop ℕ∞) (fun r : ℝ ↦ 6 * max r 0) :=
    contDiff_zero.mpr (continuous_const.mul (continuous_id.max continuous_const))
  have h1 : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (fun r : ℝ ↦ 3 * max r 0 ^ 2) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_posSq u).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv (fun r : ℝ ↦ 3 * max r 0 ^ 2) = fun r : ℝ ↦ 6 * max r 0 from
      funext fun u ↦ (hasDerivAt_posSq u).deriv]
    exact h2
  have h0 : ContDiff ℝ 2 (fun r : ℝ ↦ max r 0 ^ 3) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_posCube u).differentiableAt,
      fun h ↦ absurd h (by decide), ?_⟩
    rw [show deriv (fun r : ℝ ↦ max r 0 ^ 3) = fun r : ℝ ↦ 3 * max r 0 ^ 2 from
      funext fun u ↦ (hasDerivAt_posCube u).deriv]
    exact h1
  have hfn : polyMollifierKernel = fun t : ℝ ↦ (35 / 32 : ℝ) * max (1 - t ^ 2) 0 ^ 3 := by
    ext t; exact polyMollifierKernel_apply t
  rw [hfn]
  exact contDiff_const.mul (h0.comp (contDiff_const.sub (contDiff_id.pow 2)))

theorem integral_polyMollifierKernel : ∫ t in (-1 : ℝ)..1, polyMollifierKernel t = 1 := by
  have heq : EqOn polyMollifierKernel (fun t : ℝ ↦ (35 / 32 : ℝ) * (1 - t ^ 2) ^ 3)
      (uIcc (-1 : ℝ) 1) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    simp only [polyMollifierKernel_apply, max_eq_left (by nlinarith [ht.1, ht.2] : 0 ≤ 1 - t ^ 2)]
  rw [intervalIntegral.integral_congr heq]
  let F (t : ℝ) : ℝ :=
    (35 / 32 : ℝ) * (t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7)
  have hF : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((35 / 32 : ℝ) * (1 - t ^ 2) ^ 3) t :=
    fun t _ ↦ by
      have h1 := (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3)
      have h2 := h1.add (((hasDerivAt_id t).pow 5).const_mul (3 / 5 : ℝ))
      have h3 := (h2.sub (((hasDerivAt_id t).pow 7).const_mul (1 / 7 : ℝ))).const_mul (35 / 32 : ℝ)
      exact (h3.congr_of_eventuallyEq (.of_forall fun r ↦ by dsimp [F])).congr_deriv
        (by dsimp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 3)).intervalIntegrable
      _ _)]
  norm_num [F]

/-- Geometric Brownian motion infinitesimal generator
`L f x = (1 / 2) σ² x² f''(x) + (rTilde - δ) x f'(x) - rTilde f(x)`. -/
def gbmOperator (rTilde δ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv f) x + (rTilde - δ) * x * deriv f x -
    rTilde * f x

theorem gbmOperator_def (rTilde δ σ : ℝ) (f : ℝ → ℝ) :
    gbmOperator rTilde δ σ f = fun x ↦
      (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv f) x + (rTilde - δ) * x * deriv f x -
        rTilde * f x := by rfl

@[simp, grind =]
theorem gbmOperator_apply (rTilde δ σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gbmOperator rTilde δ σ f x =
      (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv f) x + (rTilde - δ) * x * deriv f x -
        rTilde * f x := by rfl

/-- Polynomial B-spline mollification `g_ε(x) = ∫_{-1}^1 g(x - ε y) K(y) dy`. -/
def polyMollify (g : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, g (x - ε * y) * polyMollifierKernel y

theorem polyMollify_def (g : ℝ → ℝ) (ε : ℝ) :
    polyMollify g ε = fun x ↦ ∫ y in (-1 : ℝ)..1, g (x - ε * y) * polyMollifierKernel y := by
  rfl

@[simp, grind =]
theorem polyMollify_apply (g : ℝ → ℝ) (ε x : ℝ) :
    polyMollify g ε x = ∫ y in (-1 : ℝ)..1, g (x - ε * y) * polyMollifierKernel y := by rfl

private lemma deriv_polyMollifierKernel_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    deriv polyMollifierKernel t = 0 := by
  have h1 : 1 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t]
  rw [deriv_polyMollifierKernel, max_eq_right h1]; ring

private lemma deriv_deriv_polyMollifierKernel_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) :
    deriv (deriv polyMollifierKernel) t = 0 := by
  have h1 : 1 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t]
  rw [deriv_deriv_polyMollifierKernel, max_eq_right h1]; ring

private lemma continuous_polyMollifierKernel_derivs :
    Continuous polyMollifierKernel ∧ Continuous (deriv polyMollifierKernel) ∧
      Continuous (deriv (deriv polyMollifierKernel)) := by
  refine ⟨contDiff_polyMollifierKernel.continuous, ?_, ?_⟩
  · have h1 : deriv polyMollifierKernel =
        fun t ↦ (35 / 32 : ℝ) * (3 * max (1 - t ^ 2) 0 ^ 2 * (-2 * t)) :=
      funext deriv_polyMollifierKernel
    rw [h1]; continuity
  · have h2 : deriv (deriv polyMollifierKernel) =
        fun t ↦ (35 / 32 : ℝ) * (6 * max (1 - t ^ 2) 0 * (-2 * t) ^ 2 +
          3 * max (1 - t ^ 2) 0 ^ 2 * (-2)) :=
      funext deriv_deriv_polyMollifierKernel
    rw [h2]; continuity

private lemma integral_comp_mollify_eq_Ioc {a l₀ M ε x : ℝ} (hε : 0 < ε)
    (hl₀ : a < l₀) (hx : x ∈ Ioo (l₀ + ε) M) (f K₀ : ℝ → ℝ)
    (hK_supp : ∀ t, 1 ≤ |t| → K₀ t = 0) (hK_cont : Continuous K₀)
    (hf : ContinuousOn f (Ioi a)) :
    ∫ y in (-1 : ℝ)..1, f (x - ε * y) * K₀ y =
      ∫ t in Ioc l₀ (M + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) := by
  have hsub : ∫ y in (-1 : ℝ)..1, f (x - ε * y) * K₀ y =
      ε⁻¹ * ∫ t in (x - ε)..(x + ε), f t * K₀ ((x - t) / ε) := by
    have hcomp := intervalIntegral.integral_comp_sub_mul (a := (-1 : ℝ)) (b := 1)
      (fun t ↦ f t * K₀ ((x - t) / ε)) hε.ne' x
    have heq : (fun y : ℝ ↦ f (x - ε * y) * K₀ ((x - (x - ε * y)) / ε)) =
        fun y ↦ f (x - ε * y) * K₀ y := by
      ext y; congr 2; rw [sub_sub_cancel]; field_simp [hε.ne']
    rw [heq] at hcomp
    simpa only [smul_eq_mul, mul_one, mul_neg, sub_neg_eq_add] using hcomp
  have hsub_Icc : Icc l₀ (M + ε) ⊆ Ioi a := fun _ ht ↦ hl₀.trans_le ht.1
  have hcont_prod : ContinuousOn (fun t ↦ f t * (ε⁻¹ * K₀ ((x - t) / ε))) (Icc l₀ (M + ε)) :=
    (hf.mono hsub_Icc).mul (continuous_const.mul (hK_cont.comp
      ((continuous_const.sub continuous_id).div_const ε))).continuousOn
  have hle1 : l₀ ≤ x - ε := by linarith [hx.1]
  have hle2 : x - ε ≤ x + ε := by linarith
  have hle3 : x + ε ≤ M + ε := by linarith [hx.2]
  have hi1 : ∫ t in l₀..(x - ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) = 0 := by
    have h0 : EqOn (fun t ↦ f t * (ε⁻¹ * K₀ ((x - t) / ε))) (fun _ ↦ 0) (uIcc l₀ (x - ε)) := by
      intro t ht; rw [uIcc_of_le hle1] at ht
      have h1 : 1 ≤ |(x - t) / ε| := by
        rw [abs_div, abs_of_pos hε, one_le_div hε]
        exact (show ε ≤ x - t by linarith [ht.2]).trans (le_abs_self _)
      simp [hK_supp _ h1]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hi3 : ∫ t in (x + ε)..(M + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) = 0 := by
    have h0 : EqOn (fun t ↦ f t * (ε⁻¹ * K₀ ((x - t) / ε))) (fun _ ↦ 0)
        (uIcc (x + ε) (M + ε)) := by
      intro t ht; rw [uIcc_of_le hle3] at ht
      have h1 : 1 ≤ |(x - t) / ε| := by
        rw [abs_div, abs_of_pos hε, one_le_div hε]
        exact (show ε ≤ -(x - t) by linarith [ht.1]).trans (neg_le_abs _)
      simp [hK_supp _ h1]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_prod.mono (Icc_subset_Icc le_rfl (hle2.trans hle3))).intervalIntegrable_of_Icc hle1)
    ((hcont_prod.mono (Icc_subset_Icc hle1 hle3)).intervalIntegrable_of_Icc hle2)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_prod.mono (Icc_subset_Icc le_rfl hle3)).intervalIntegrable_of_Icc
      (hle1.trans hle2))
    ((hcont_prod.mono (Icc_subset_Icc (hle1.trans hle2) le_rfl)).intervalIntegrable_of_Icc hle3)
  have hmul_eq : ε⁻¹ * ∫ t in (x - ε)..(x + ε), f t * K₀ ((x - t) / ε) =
      ∫ t in (x - ε)..(x + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hfull : ∫ t in l₀..(M + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) =
      ∫ t in (x - ε)..(x + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) := by
    rw [← hsplit2, ← hsplit1, hi1, zero_add, hi3, add_zero]
  exact (hsub.trans hmul_eq).trans (hfull.symm.trans
    (intervalIntegral.integral_of_le (hle1.trans (hle2.trans hle3))))

private lemma hasDerivAt_integral_Ioc_mul {l₀ r₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l₀ r₀)) {H H' : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH'_cont : Continuous (Function.uncurry H'))
    (hH_deriv : ∀ t x, HasDerivAt (fun y ↦ H y t) (H' x t) x) (x₀ : ℝ) :
    HasDerivAt (fun x ↦ ∫ t in Ioc l₀ r₀, g t * H x t)
      (∫ t in Ioc l₀ r₀, g t * H' x₀ t) x₀ := by
  let μ := volume.restrict (Ioc l₀ r₀)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨Bg, hBg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  obtain ⟨BH, hBH⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc.prod isCompact_Icc)
    (hH'_cont.continuousOn (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc l₀ r₀))
  have haesm : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) →
      ∀ x, AEStronglyMeasurable (fun t ↦ g t * F x t) μ := fun F hF x ↦
    ((hg.mul (hF.comp (continuous_const.prodMk continuous_id)).continuousOn).aestronglyMeasurable
      measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hint_x₀ : Integrable (fun t ↦ g t * H x₀ t) μ :=
    ((hg.mul (hH_cont.comp (continuous_const.prodMk
      continuous_id)).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x₀ one_pos)
    (.of_forall (haesm H hH_cont)) hint_x₀ (haesm H' hH'_cont x₀) ?_
    (integrable_const (max Bg 0 * max BH 0)) (.of_forall fun t x _ ↦
      (hH_deriv t x).const_mul (g t))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht x hx
  have hx' : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; exact ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hBg t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
    ((hBH (x, t) ⟨hx', Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _)) (abs_nonneg _)
    (le_max_right _ _)

private lemma continuousAt_integral_Ioc_mul {l₀ r₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc l₀ r₀)) {H : ℝ → ℝ → ℝ}
    (hH_cont : Continuous (Function.uncurry H)) (x₀ : ℝ) :
    ContinuousAt (fun x ↦ ∫ t in Ioc l₀ r₀, g t * H x t) x₀ := by
  let μ := volume.restrict (Ioc l₀ r₀)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨Bg, hBg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  obtain ⟨BH, hBH⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_Icc.prod isCompact_Icc)
    (hH_cont.continuousOn (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc l₀ r₀))
  have hsub : Continuous fun x : Metric.ball x₀ 1 ↦ ∫ t in Ioc l₀ r₀, g t * H x.val t := by
    refine continuous_of_dominated
      (fun x ↦ ((hg.mul (hH_cont.comp (continuous_const.prodMk
        continuous_id)).continuousOn).aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (fun x ↦ ?_) (integrable_const (max Bg 0 * max BH 0)) (.of_forall fun t ↦
        continuous_const.mul (hH_cont.comp (continuous_subtypeVal.prodMk continuous_const)))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hx' : x.val ∈ Icc (x₀ - 1) (x₀ + 1) := by
      have hx := x.property; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hBg t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
      ((hBH (x.val, t) ⟨hx', Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _)) (abs_nonneg _)
      (le_max_right _ _)
  exact (continuousOn_iff_continuous_domRestrict.mpr hsub).continuousAt
    (Metric.ball_mem_nhds x₀ one_pos)

private lemma hasDerivAt_polyMollify_aux {a M ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (a + ε) M)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi a)) :
    HasDerivAt (polyMollify g ε)
      (ε⁻¹ * ∫ y in (-1 : ℝ)..1, g (x - ε * y) * deriv polyMollifierKernel y) x := by
  set l₀ := (a + (x - ε)) / 2 with hl₀_def
  have hl₀ : a < l₀ := by linarith [hx.1, hl₀_def]
  have hxl : l₀ + ε < x := by linarith [hx.1, hl₀_def]
  obtain ⟨hK0, hK1, -⟩ := continuous_polyMollifierKernel_derivs
  have heq : EqOn (polyMollify g ε) (fun z ↦ ∫ t in Ioc l₀ (M + ε),
      g t * (ε⁻¹ * polyMollifierKernel ((z - t) / ε))) (Ioo (l₀ + ε) M) := fun z hz ↦
    integral_comp_mollify_eq_Ioc hε hl₀ hz g polyMollifierKernel
      (fun _ ht ↦ polyMollifierKernel_eq_zero_of_one_le ht) hK0 hg
  have hsub_Icc : Icc l₀ (M + ε) ⊆ Ioi a := fun _ ht ↦ hl₀.trans_le ht.1
  have hK_cd : ContDiff ℝ ((0 : ℕ∞) + 1) polyMollifierKernel :=
    contDiff_polyMollifierKernel.of_le (by decide)
  have hc1 : Continuous (Function.uncurry fun z t ↦ ε⁻¹ * polyMollifierKernel ((z - t) / ε)) :=
    continuous_const.mul (hK0.comp ((continuous_fst.sub continuous_snd).div_const ε))
  have hc2 : Continuous (Function.uncurry fun z t ↦
      ε⁻¹ * (ε⁻¹ * deriv polyMollifierKernel ((z - t) / ε))) :=
    continuous_const.mul (continuous_const.mul
      (hK1.comp ((continuous_fst.sub continuous_snd).div_const ε)))
  have hd := hasDerivAt_integral_Ioc_mul (hg.mono hsub_Icc) hc1 hc2 (fun t z ↦ by
    have hK_hd : HasDerivAt polyMollifierKernel
        (deriv polyMollifierKernel ((z - t) / ε)) ((z - t) / ε) :=
      ((contDiff_succ_iff_deriv.mp hK_cd).1 _).hasDerivAt
    have hin : HasDerivAt (fun y ↦ (y - t) / ε) ε⁻¹ z := by
      simpa [one_div] using ((hasDerivAt_id z).sub_const t).div_const ε
    refine ((hK_hd.comp z hin).const_mul ε⁻¹).congr_deriv ?_
    ring) x
  refine (hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem
    (isOpen_Ioo.mem_nhds ⟨hxl, hx.2⟩))).congr_deriv ?_
  rw [integral_comp_mollify_eq_Ioc hε hl₀ ⟨hxl, hx.2⟩ g (deriv polyMollifierKernel)
      (fun _ ht ↦ deriv_polyMollifierKernel_zero_of_one_le ht) hK1 hg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring

theorem deriv_polyMollify {a M ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (a + ε) M)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi a)) :
    deriv (polyMollify g ε) x =
      ε⁻¹ * ∫ y in (-1 : ℝ)..1, g (x - ε * y) * deriv polyMollifierKernel y :=
  (hasDerivAt_polyMollify_aux hε hx hg).deriv

private lemma hasDerivAt_deriv_polyMollify_aux {a M ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (a + ε) M)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi a)) :
    HasDerivAt (deriv (polyMollify g ε))
      ((ε ^ 2)⁻¹ * ∫ y in (-1 : ℝ)..1, g (x - ε * y) * deriv (deriv polyMollifierKernel) y) x := by
  set l₀ := (a + (x - ε)) / 2 with hl₀_def
  have hl₀ : a < l₀ := by linarith [hx.1, hl₀_def]
  have hxl : l₀ + ε < x := by linarith [hx.1, hl₀_def]
  obtain ⟨-, hK1, hK2⟩ := continuous_polyMollifierKernel_derivs
  have heq : EqOn (deriv (polyMollify g ε)) (fun z ↦ ∫ t in Ioc l₀ (M + ε),
      g t * ((ε ^ 2)⁻¹ * deriv polyMollifierKernel ((z - t) / ε))) (Ioo (l₀ + ε) M) := fun z hz ↦ by
    rw [deriv_polyMollify hε ⟨by linarith [hz.1, hl₀_def], hz.2⟩ hg,
      integral_comp_mollify_eq_Ioc hε hl₀ hz g (deriv polyMollifierKernel)
        (fun _ ht ↦ deriv_polyMollifierKernel_zero_of_one_le ht) hK1 hg,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hsub_Icc : Icc l₀ (M + ε) ⊆ Ioi a := fun _ ht ↦ hl₀.trans_le ht.1
  have hK1_cd : ContDiff ℝ ((0 : ℕ∞) + 1) (deriv polyMollifierKernel) := by
    have hK_cd : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) polyMollifierKernel :=
      contDiff_polyMollifierKernel
    exact (contDiff_succ_iff_deriv.mp hK_cd).2.2
  have hc1 : Continuous (Function.uncurry fun z t ↦
      (ε ^ 2)⁻¹ * deriv polyMollifierKernel ((z - t) / ε)) :=
    continuous_const.mul (hK1.comp ((continuous_fst.sub continuous_snd).div_const ε))
  have hc2 : Continuous (Function.uncurry fun z t ↦
      (ε ^ 2)⁻¹ * (ε⁻¹ * deriv (deriv polyMollifierKernel) ((z - t) / ε))) :=
    continuous_const.mul (continuous_const.mul
      (hK2.comp ((continuous_fst.sub continuous_snd).div_const ε)))
  have hd := hasDerivAt_integral_Ioc_mul (hg.mono hsub_Icc) hc1 hc2 (fun t z ↦ by
    have hK1_hd : HasDerivAt (deriv polyMollifierKernel)
        (deriv (deriv polyMollifierKernel) ((z - t) / ε)) ((z - t) / ε) :=
      ((contDiff_succ_iff_deriv.mp hK1_cd).1 _).hasDerivAt
    have hin : HasDerivAt (fun y ↦ (y - t) / ε) ε⁻¹ z := by
      simpa [one_div] using ((hasDerivAt_id z).sub_const t).div_const ε
    refine ((hK1_hd.comp z hin).const_mul (ε ^ 2)⁻¹).congr_deriv ?_
    ring) x
  refine (hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem
    (isOpen_Ioo.mem_nhds ⟨hxl, hx.2⟩))).congr_deriv ?_
  rw [integral_comp_mollify_eq_Ioc hε hl₀ ⟨hxl, hx.2⟩ g (deriv (deriv polyMollifierKernel))
      (fun _ ht ↦ deriv_deriv_polyMollifierKernel_zero_of_one_le ht) hK2 hg,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring

theorem deriv_deriv_polyMollify {a M ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Ioo (a + ε) M)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi a)) :
    deriv (deriv (polyMollify g ε)) x =
      (ε ^ 2)⁻¹ * ∫ y in (-1 : ℝ)..1, g (x - ε * y) * deriv (deriv polyMollifierKernel) y :=
  (hasDerivAt_deriv_polyMollify_aux hε hx hg).deriv

theorem contDiffOn_polyMollify {a M ε : ℝ} (hε : 0 < ε) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi a)) :
    ContDiffOn ℝ 2 (polyMollify g ε) (Ioo (a + ε) M) := by
  have h1 : ContDiffOn ℝ ((0 : ℕ∞) + 1) (deriv (polyMollify g ε)) (Ioo (a + ε) M) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦
        (hasDerivAt_deriv_polyMollify_aux hε hx hg).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), ?_⟩
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    intro x hx
    set l₀ := (a + (x - ε)) / 2 with hl₀_def
    have hl₀ : a < l₀ := by linarith [hx.1, hl₀_def]
    obtain ⟨-, -, hK2⟩ := continuous_polyMollifierKernel_derivs
    have heq : EqOn (deriv (deriv (polyMollify g ε))) (fun z ↦ ∫ t in Ioc l₀ (M + ε),
        g t * ((ε ^ 3)⁻¹ * deriv (deriv polyMollifierKernel) ((z - t) / ε)))
        (Ioo (l₀ + ε) M) := by
      intro z hz
      rw [deriv_deriv_polyMollify hε ⟨by linarith [hz.1, hl₀_def], hz.2⟩ hg,
        integral_comp_mollify_eq_Ioc hε hl₀ hz g (deriv (deriv polyMollifierKernel))
          (fun _ ht ↦ deriv_deriv_polyMollifierKernel_zero_of_one_le ht) hK2 hg,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    have hsub_Icc : Icc l₀ (M + ε) ⊆ Ioi a := fun _ ht ↦ hl₀.trans_le ht.1
    have hcH : Continuous (Function.uncurry fun z t ↦
        (ε ^ 3)⁻¹ * deriv (deriv polyMollifierKernel) ((z - t) / ε)) :=
      continuous_const.mul (hK2.comp ((continuous_fst.sub continuous_snd).div_const ε))
    have hc := continuousAt_integral_Ioc_mul (hg.mono hsub_Icc) hcH x
    exact (hc.congr (heq.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1, hl₀_def], hx.2⟩)).symm).continuousWithinAt
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun x hx ↦ (hasDerivAt_polyMollify_aux hε hx hg).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), h1⟩

private lemma uIcc_subset_of_le {u a b v : ℝ} (huv : u ≤ v) (hua : u ≤ a) (hab : a ≤ b)
    (hbv : b ≤ v) : uIcc a b ⊆ uIcc u v := by
  rw [uIcc_of_le hab, uIcc_of_le huv]; exact Icc_subset_Icc hua hbv

private lemma finset_filter_Ioo_card_lt_left {s : Finset ℝ} {u c v : ℝ}
    (hc : c ∈ s) (huc : u < c) (hcv : c < v) :
    (s.filter (· ∈ Ioo u c)).card < (s.filter (· ∈ Ioo u v)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro y hy; rw [Finset.mem_filter, mem_Ioo] at hy ⊢
    exact ⟨hy.1, hy.2.1, hy.2.2.trans hcv⟩
  · intro heq; have hm : c ∈ s.filter (· ∈ Ioo u v) := Finset.mem_filter.mpr ⟨hc, huc, hcv⟩
    rw [← heq, Finset.mem_filter, mem_Ioo] at hm; exact hm.2.2.false

private lemma finset_filter_Ioo_card_lt_right {s : Finset ℝ} {u c v : ℝ}
    (hc : c ∈ s) (huc : u < c) (hcv : c < v) :
    (s.filter (· ∈ Ioo c v)).card < (s.filter (· ∈ Ioo u v)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro y hy; rw [Finset.mem_filter, mem_Ioo] at hy ⊢
    exact ⟨hy.1, huc.trans hy.2.1, hy.2.2⟩
  · intro heq; have hm : c ∈ s.filter (· ∈ Ioo u v) := Finset.mem_filter.mpr ⟨hc, huc, hcv⟩
    rw [← heq, Finset.mem_filter, mem_Ioo] at hm; exact hm.2.1.false

private lemma intervalIntegrable_of_continuousOn_diff_finset {s : Finset ℝ} {u v B : ℝ}
    (huv : u ≤ v) {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc u v \ (s : Set ℝ)))
    (hf_bdd : ∀ t ∈ Icc u v \ (s : Set ℝ), |f t| ≤ B) :
    IntervalIntegrable f volume u v := by
  have hm_s : volume (s : Set ℝ) = 0 := s.finite_toSet.measure_zero volume
  have hdiff : MeasurableSet (Icc u v \ (s : Set ℝ)) :=
    measurableSet_Icc.diff s.finite_toSet.measurableSet
  have hae_s : ∀ᵐ t ∂volume, t ∉ (s : Set ℝ) :=
    ae_iff.mpr (by simp [hm_s] : volume {t | ¬t ∉ (s : Set ℝ)} = 0)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Icc u v)) := by
    have hcongr : volume.restrict (Icc u v \ (s : Set ℝ)) = volume.restrict (Icc u v) :=
      Measure.restrict_congr_set (Filter.eventuallyEqSet_iff.mpr
        (hae_s.mono fun t ht ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩))
    have haesm := hf_cont.aestronglyMeasurable (μ := volume) hdiff
    rwa [hcongr] at haesm
  have hint_on : IntegrableOn f (Icc u v) volume :=
    (integrableOn_const (C := max B 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas (by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_s] with t ht hmem
      rw [Real.norm_eq_abs]; exact (hf_bdd t ⟨hmem, ht⟩).trans (le_max_left _ _))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
    (hint_on.mono_set Ioc_subset_Icc_self)

private lemma integral_eq_sub_of_continuousOn_hasDerivAt_off_finset
    {s : Finset ℝ} {u v : ℝ} (huv : u ≤ v) {F F' : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc u v))
    (hF_deriv : ∀ t ∈ Ioo u v \ (s : Set ℝ), HasDerivAt F (F' t) t)
    (hF'_int : IntervalIntegrable F' volume u v) :
    ∫ t in u..v, F' t = F v - F u := by
  have h_ind : ∀ n : ℕ, ∀ ⦃a b : ℝ⦄, u ≤ a → a ≤ b → b ≤ v →
      (s.filter (· ∈ Ioo a b)).card = n → ∫ t in a..b, F' t = F b - F a := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b hua hab hbv hcard
      by_cases hne : (s.filter (· ∈ Ioo a b)).Nonempty
      · obtain ⟨c, hc⟩ := hne; rw [Finset.mem_filter, mem_Ioo] at hc
        have ih1 := ih _ (hcard ▸ finset_filter_Ioo_card_lt_left hc.1 hc.2.1 hc.2.2)
          hua hc.2.1.le (hc.2.2.le.trans hbv) rfl
        have ih2 := ih _ (hcard ▸ finset_filter_Ioo_card_lt_right hc.1 hc.2.1 hc.2.2)
          (hua.trans hc.2.1.le) hc.2.2.le hbv rfl
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hF'_int.mono_set (uIcc_subset_of_le huv hua hc.2.1.le (hc.2.2.le.trans hbv)))
          (hF'_int.mono_set (uIcc_subset_of_le huv (hua.trans hc.2.1.le) hc.2.2.le hbv)),
          ih1, ih2]; ring
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem] at hne
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (hF_cont.mono (Icc_subset_Icc hua hbv)) (fun t ht ↦ hF_deriv t ⟨⟨hua.trans_lt ht.1,
            ht.2.trans_le hbv⟩, fun hts ↦ hne t (Finset.mem_filter.mpr ⟨hts, ht⟩)⟩)
          (hF'_int.mono_set (uIcc_subset_of_le huv hua hab hbv))
  exact h_ind _ le_rfl huv le_rfl rfl

private lemma integral_ibp_concave_kinks {s : Finset ℝ} {l r B : ℝ} (hlr : l < r)
    {g dL dR φ φ' : ℝ → ℝ}
    (hg_c2 : ContDiffOn ℝ 2 g (Icc l r \ (s : Set ℝ)))
    (hg'_bdd : ∀ t ∈ Icc l r \ (s : Set ℝ), |deriv g t| ≤ B)
    (hdL : ∀ c ∈ s, c ∈ Ioo l r → Tendsto (deriv g) (𝓝[<] c) (𝓝 (dL c)))
    (hdR : ∀ c ∈ s, c ∈ Ioo l r → Tendsto (deriv g) (𝓝[>] c) (𝓝 (dR c)))
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφl : φ l = 0) (hφr : φ r = 0)
    (hg'_int : IntervalIntegrable (fun t ↦ deriv g t * φ' t) volume l r)
    (hg''_int : IntervalIntegrable (fun t ↦ deriv (deriv g) t * φ t) volume l r) :
    ∫ t in l..r, (deriv (deriv g) t * φ t + deriv g t * φ' t) =
      ∑ c ∈ s.filter (· ∈ Ioo l r), (dL c - dR c) * φ c := by
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt
  have h_open : IsOpen (Ioo l r \ (s : Set ℝ)) := isOpen_Ioo.sdiff s.finite_toSet.isClosed
  have h_cd : ContDiffOn ℝ 2 g (Ioo l r \ (s : Set ℝ)) :=
    hg_c2.mono (sdiff_subset_sdiff_left Ioo_subset_Icc_self)
  have h_deriv : ∀ t ∈ Ioo l r \ (s : Set ℝ),
      HasDerivAt (fun z ↦ deriv g z * φ z)
        (deriv (deriv g) t * φ t + deriv g t * φ' t) t := fun t ht ↦ by
    have hd1 : ContDiffAt ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (deriv g) t :=
      ((contDiffOn_succ_iff_deriv_of_isOpen h_open).mp h_cd).2.2.contDiffAt (h_open.mem_nhds ht)
    exact (hd1.differentiableAt one_ne_zero).hasDerivAt.mul (hφ t)
  have h_ind : ∀ n : ℕ, ∀ ⦃u v : ℝ⦄, l ≤ u → u < v → v ≤ r →
      (u = l ∨ u ∈ s) → (v = r ∨ v ∈ s) → (s.filter (· ∈ Ioo u v)).card = n →
      ∫ t in u..v, (deriv (deriv g) t * φ t + deriv g t * φ' t) =
        (if v = r then 0 else dL v * φ v) - (if u = l then 0 else dR u * φ u) +
          ∑ c ∈ s.filter (· ∈ Ioo u v), (dL c - dR c) * φ c := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hlu huv hvr hu_inv hv_inv hcard
      by_cases hne : (s.filter (· ∈ Ioo u v)).Nonempty
      · obtain ⟨c, hc⟩ := hne; rw [Finset.mem_filter, mem_Ioo] at hc
        have ih1 := ih _ (hcard ▸ finset_filter_Ioo_card_lt_left hc.1 hc.2.1 hc.2.2)
          hlu hc.2.1 (hc.2.2.le.trans hvr) hu_inv (Or.inr hc.1) rfl
        have ih2 := ih _ (hcard ▸ finset_filter_Ioo_card_lt_right hc.1 hc.2.1 hc.2.2)
          (hlu.trans hc.2.1.le) hc.2.2 hvr (Or.inr hc.1) hv_inv rfl
        have hint := hg''_int.add hg'_int
        have hsum := intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (uIcc_subset_of_le hlr.le hlu hc.2.1.le (hc.2.2.le.trans hvr)))
          (hint.mono_set (uIcc_subset_of_le hlr.le (hlu.trans hc.2.1.le) hc.2.2.le hvr))
        have hset : s.filter (· ∈ Ioo u v) =
            insert c (s.filter (· ∈ Ioo u c) ∪ s.filter (· ∈ Ioo c v)) := by
          ext y; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_Ioo]
          constructor
          · rintro ⟨hys, hyu, hyv⟩; rcases lt_trichotomy y c with hyc | rfl | hcy
            · exact Or.inr (Or.inl ⟨hys, hyu, hyc⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hys, hcy, hyv⟩)
          · rintro (rfl | ⟨hys, hyu, hyc⟩ | ⟨hys, hcy, hyv⟩)
            · exact ⟨hc.1, hc.2⟩
            · exact ⟨hys, hyu, hyc.trans hc.2.2⟩
            · exact ⟨hys, hc.2.1.trans hcy, hyv⟩
        have hdisj : Disjoint (s.filter (· ∈ Ioo u c)) (s.filter (· ∈ Ioo c v)) :=
          Finset.disjoint_left.mpr fun y h1 h2 ↦ by
            rw [Finset.mem_filter, mem_Ioo] at h1 h2; linarith [h1.2.2, h2.2.1]
        have hnot : c ∉ s.filter (· ∈ Ioo u c) ∪ s.filter (· ∈ Ioo c v) := by
          simp only [Finset.mem_union, Finset.mem_filter, mem_Ioo]
          rintro (h | h) <;> linarith [h.2]
        rw [← hsum, ih1, ih2, hset, Finset.sum_insert hnot, Finset.sum_union hdisj]
        simp only [show c ≠ r by linarith, show c ≠ l by linarith, ↓reduceIte]; ring
      · have heq0 : s.filter (· ∈ Ioo u v) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hno : ∀ t ∈ Ioo u v, t ∉ s := fun t ht hts ↦ by
          have : t ∈ s.filter (· ∈ Ioo u v) := Finset.mem_filter.mpr ⟨hts, ht⟩
          rw [heq0] at this; exact Finset.notMem_empty _ this
        have h_tu : Tendsto (fun t ↦ deriv g t * φ t) (𝓝[>] u)
            (𝓝 (if u = l then 0 else dR u * φ u)) := by
          by_cases hul : u = l
          · simp only [hul, ↓reduceIte]
            have hlt : l < v := hul ▸ huv
            have hcont_Bφ : Continuous (fun t ↦ B * |φ t|) := continuous_const.mul hφ_cont.abs
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero' (g := fun t ↦ B * |φ t|)
                (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
            · filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hg'_bdd t ⟨⟨hlu.trans (hul ▸ ht.1.le),
                ht.2.le.trans hvr⟩, hno t (hul ▸ ht)⟩) (abs_nonneg _)
            · simpa [hul, hφl] using (hcont_Bφ.continuousAt (x := l)).tendsto.mono_left
                nhdsWithin_le_nhds
          · simp only [hul, ↓reduceIte]
            exact (hdR u (hu_inv.resolve_left hul) ⟨hlu.lt_of_ne (Ne.symm hul),
              huv.trans_le hvr⟩).mul (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have h_tv : Tendsto (fun t ↦ deriv g t * φ t) (𝓝[<] v)
            (𝓝 (if v = r then 0 else dL v * φ v)) := by
          by_cases hvr' : v = r
          · simp only [hvr', ↓reduceIte]
            have hlt : u < r := hvr' ▸ huv
            have hcont_Bφ : Continuous (fun t ↦ B * |φ t|) := continuous_const.mul hφ_cont.abs
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero' (g := fun t ↦ B * |φ t|)
                (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
            · filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hg'_bdd t ⟨⟨hlu.trans ht.1.le,
                (hvr' ▸ ht.2.le).trans hvr⟩, hno t (hvr' ▸ ht)⟩) (abs_nonneg _)
            · simpa [hvr', hφr] using (hcont_Bφ.continuousAt (x := r)).tendsto.mono_left
                nhdsWithin_le_nhds
          · simp only [hvr', ↓reduceIte]
            exact (hdL v (hv_inv.resolve_left hvr') ⟨hlu.trans_lt huv,
              hvr.lt_of_ne hvr'⟩).mul (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hint_uv := (hg''_int.add hg'_int).mono_set (uIcc_subset_of_le hlr.le hlu huv.le hvr)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto huv
          (fun t ht ↦ h_deriv t ⟨⟨hlu.trans_lt ht.1, ht.2.trans_le hvr⟩, hno t ht⟩)
          hint_uv h_tu h_tv, heq0, Finset.sum_empty, add_zero]
  simpa using h_ind _ le_rfl hlr le_rfl (Or.inl rfl) (Or.inl rfl) rfl

private lemma polyMollify_sub_mul_eq {ε x : ℝ} (hε : 0 < ε) (f K₀ : ℝ → ℝ) :
    ∫ y in (-1 : ℝ)..1, f (x - ε * y) * K₀ y =
      ∫ t in (x - ε)..(x + ε), f t * (ε⁻¹ * K₀ ((x - t) / ε)) := by
  have hcomp := intervalIntegral.integral_comp_sub_mul (a := (-1 : ℝ)) (b := 1)
    (fun t ↦ f t * K₀ ((x - t) / ε)) hε.ne' x
  have heq : (fun y : ℝ ↦ f (x - ε * y) * K₀ ((x - (x - ε * y)) / ε)) =
      fun y ↦ f (x - ε * y) * K₀ y := by
    ext y; congr 2; rw [sub_sub_cancel]; field_simp [hε.ne']
  rw [heq] at hcomp
  rw [show x - ε * 1 = x - ε by ring, show x - ε * (-1) = x + ε by ring, smul_eq_mul] at hcomp
  rw [hcomp, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-- Uniform approximation of a continuous function on `(a, ∞)` by `polyMollify g ε` on `[l, M]`. -/
theorem abs_polyMollify_sub_le_of_compact {a l₀ l M : ℝ} (hl₀ : a < l₀) (hl : l₀ < l)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi a)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ → ∀ x ∈ Icc l M,
      |polyMollify g ε x - g x| ≤ η := by
  have hsub : Icc l₀ (M + 1) ⊆ Ioi a := fun _ ht ↦ hl₀.trans_le ht.1
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.mono hsub)) η hη
  refine ⟨min δ₀ (min (l - l₀) 1), lt_min hδ₀ (lt_min (sub_pos.mpr hl) one_pos),
    fun ε hε hεδ x hx ↦ ?_⟩
  have hε1 : ε < 1 := hεδ.trans_le (min_le_right _ _ |>.trans (min_le_right _ _))
  have hεl : ε < l - l₀ := hεδ.trans_le (min_le_right _ _ |>.trans (min_le_left _ _))
  have hεd : ε < δ₀ := hεδ.trans_le (min_le_left _ _)
  have hx1 : l ≤ x := hx.1
  have hx2 : x ≤ M := hx.2
  have hmem : ∀ y ∈ Icc (-1 : ℝ) 1, x - ε * y ∈ Ioi a := fun y hy ↦ by
    have h1 : ε * y ≤ ε := mul_le_of_le_one_right hε.le hy.2
    exact show a < x - ε * y by linarith
  have hdiff : polyMollify g ε x - g x =
      ∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * polyMollifierKernel y := by
    have hK_int : IntervalIntegrable polyMollifierKernel volume (-1) 1 :=
      contDiff_polyMollifierKernel.continuous.intervalIntegrable _ _
    have hc1 : ContinuousOn (fun y : ℝ ↦ g (x - ε * y) * polyMollifierKernel y)
        (uIcc (-1) 1) := by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (hg.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        hmem).mul contDiff_polyMollifierKernel.continuous.continuousOn
    have hgx : g x = ∫ y in (-1 : ℝ)..1, g x * polyMollifierKernel y := by
      rw [intervalIntegral.integral_const_mul, integral_polyMollifierKernel, mul_one]
    calc polyMollify g ε x - g x
        = (∫ y in (-1 : ℝ)..1, g (x - ε * y) * polyMollifierKernel y) -
            ∫ y in (-1 : ℝ)..1, g x * polyMollifierKernel y := by rw [polyMollify_apply, ← hgx]
      _ = ∫ y in (-1 : ℝ)..1, (g (x - ε * y) * polyMollifierKernel y -
            g x * polyMollifierKernel y) :=
          (intervalIntegral.integral_sub hc1.intervalIntegrable (hK_int.const_mul (g x))).symm
      _ = ∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * polyMollifierKernel y :=
          intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hdiff]
  have hcont_l : ContinuousOn (fun y ↦ (g (x - ε * y) - g x) * polyMollifierKernel y)
      (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ((hg.comp (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      hmem).sub continuousOn_const).mul contDiff_polyMollifierKernel.continuous.continuousOn
  have hcont_r : ContinuousOn (fun y ↦ η * polyMollifierKernel y) (uIcc (-1) 1) :=
    (continuous_const.mul contDiff_polyMollifierKernel.continuous).continuousOn
  have hbd : ∀ y ∈ Icc (-1 : ℝ) 1,
      |(g (x - ε * y) - g x) * polyMollifierKernel y| ≤ η * polyMollifierKernel y := fun y hy ↦ by
    rw [abs_mul, abs_of_nonneg (polyMollifierKernel_nonneg y)]
    have hxy : x - ε * y ∈ Icc l₀ (M + 1) := by
      have hy1 : -1 ≤ y := hy.1
      have hy2 : y ≤ 1 := hy.2
      have h1 : ε * y ≤ ε := mul_le_of_le_one_right hε.le hy2
      have h2 : -ε ≤ ε * y := by nlinarith [hε.le, hy1]
      exact ⟨by linarith, by linarith⟩
    have hx' : x ∈ Icc l₀ (M + 1) := ⟨hl.le.trans hx1, hx2.trans (by linarith)⟩
    have hdist : dist (x - ε * y) x < δ₀ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le (abs_le.mpr ⟨hy.1, hy.2⟩)).trans_lt hεd
    exact mul_le_mul_of_nonneg_right (huc (x - ε * y) hxy x hx' hdist).le
      (polyMollifierKernel_nonneg y)
  calc |∫ y in (-1 : ℝ)..1, (g (x - ε * y) - g x) * polyMollifierKernel y|
      ≤ ∫ y in (-1 : ℝ)..1, |(g (x - ε * y) - g x) * polyMollifierKernel y| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ y in (-1 : ℝ)..1, η * polyMollifierKernel y :=
        intervalIntegral.integral_mono_on (by norm_num) hcont_l.abs.intervalIntegrable
          hcont_r.intervalIntegrable hbd
    _ = η := by rw [intervalIntegral.integral_const_mul, integral_polyMollifierKernel, mul_one]

/-- For any piecewise-`C²` function `g` on `(a, ∞)` with only concave kinks (`dR ≤ dL`) across a
finite singular set `s` and bounded first/second derivatives on compact subintervals off `s`,
if `gbmOperator rTilde δ σ g t ≤ K` on `(a, ∞) \ s`, then for any `[l, M] ⊂ (a, ∞)` and any
`η > 0`, there exists `ε₀ > 0` such that for all `0 < ε < ε₀`, `a + ε < l` and
`gbmOperator rTilde δ σ (polyMollify g ε) x ≤ K + η` for every `x ∈ [l, M]`. -/
theorem gbmOperator_polyMollify_le {rTilde δ σ a K : ℝ} {s : Finset ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ioi a))
    (hg_c2 : ContDiffOn ℝ 2 g (Ioi a \ (s : Set ℝ)))
    (hg_kinks : ∀ c ∈ s, c ∈ Ioi a → ∃ dL dR : ℝ,
      Tendsto (deriv g) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv g) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL)
    (hg_bdd : ∀ ⦃l r : ℝ⦄, a < l → l ≤ r →
      ∃ B : ℝ, ∀ x ∈ Icc l r \ (s : Set ℝ), |deriv g x| ≤ B ∧ |deriv (deriv g) x| ≤ B)
    (hg_le : ∀ x ∈ Ioi a \ (s : Set ℝ), gbmOperator rTilde δ σ g x ≤ K)
    {l M η : ℝ} (hl : a < l) (hlM : l ≤ M) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      a + ε < l ∧ ∀ x ∈ Icc l M, gbmOperator rTilde δ σ (polyMollify g ε) x ≤ K + η := by
  let l₀ := (a + l) / 2
  have hl₀ : a < l₀ := by dsimp [l₀]; linarith
  have hl₀l : l₀ < l := by dsimp [l₀]; linarith
  let M₁ := M + 1
  obtain ⟨B, hB⟩ := hg_bdd (r := M₁) hl₀ (by linarith)
  let B₀ := max B 0
  have hB₀ : ∀ z ∈ Icc l₀ M₁ \ (s : Set ℝ), |deriv g z| ≤ B₀ ∧ |deriv (deriv g) z| ≤ B₀ :=
    fun z hz ↦ ⟨(hB z hz).1.trans (le_max_left _ _), (hB z hz).2.trans (le_max_left _ _)⟩
  let C := (1 / 2 : ℝ) * σ ^ 2 * (2 * max |l₀| |M₁|) * B₀ + |rTilde - δ| * B₀
  have hC_nn : 0 ≤ C := by dsimp [C, B₀]; positivity
  refine ⟨min ((l - l₀) / 2) (min 1 (η / (C + 1))),
    lt_min (by linarith) (lt_min one_pos (div_pos hη (by linarith))),
    fun ε hε hε0 ↦ ⟨by linarith [hε0.trans_le (min_le_left _ _)], fun x hx ↦ ?_⟩⟩
  have hxl₀ : l₀ < x - ε := by linarith [hx.1, hε0.trans_le (min_le_left _ _)]
  have hxM₁ : x + ε < M₁ := by
    linarith [hx.2, hε0.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hCε : C * ε < η := by
    have h1 : ε < η / (C + 1) := hε0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc C * ε ≤ (C + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ < (C + 1) * (η / (C + 1)) := mul_lt_mul_of_pos_left h1 (by linarith)
      _ = η := mul_div_cancel₀ η (by linarith)
  have hx_mem : x ∈ Ioo (a + ε) (M + 1) := ⟨by linarith, by linarith [hx.2]⟩
  obtain ⟨hK0, hK1, hK2⟩ := continuous_polyMollifierKernel_derivs
  let φ : ℝ → ℝ := fun t ↦ ε⁻¹ * polyMollifierKernel ((x - t) / ε)
  let φ' : ℝ → ℝ := fun t ↦ -(ε ^ 2)⁻¹ * deriv polyMollifierKernel ((x - t) / ε)
  let φ'' : ℝ → ℝ := fun t ↦ (ε ^ 3)⁻¹ * deriv (deriv polyMollifierKernel) ((x - t) / ε)
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t ↦
    mul_nonneg (inv_nonneg.mpr hε.le) (polyMollifierKernel_nonneg _)
  have hx1 : (x - (x - ε)) / ε = 1 := by field_simp; ring
  have hx2 : (x - (x + ε)) / ε = -1 := by field_simp; ring
  have hφ_end : φ (x - ε) = 0 ∧ φ (x + ε) = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp [φ]; rw [hx1, polyMollifierKernel_eq_zero_of_one_le (by norm_num), mul_zero]
    · dsimp [φ]; rw [hx2, polyMollifierKernel_eq_zero_of_one_le (by norm_num), mul_zero]
  have hφ'_end : φ' (x - ε) = 0 ∧ φ' (x + ε) = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp [φ']; rw [hx1, deriv_polyMollifierKernel_zero_of_one_le (by norm_num), mul_zero]
    · dsimp [φ']; rw [hx2, deriv_polyMollifierKernel_zero_of_one_le (by norm_num), mul_zero]
  have hK_cd : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) polyMollifierKernel :=
    contDiff_polyMollifierKernel
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 := ((contDiff_succ_iff_deriv.mp hK_cd).1 ((x - t) / ε)).hasDerivAt
    have hin : HasDerivAt (fun z ↦ (x - z) / ε) (-ε⁻¹) t :=
      (((hasDerivAt_id t).const_sub x).div_const ε).congr_deriv (by ring)
    refine ((h1.comp t hin).const_mul ε⁻¹).congr_deriv ?_; dsimp [φ']; ring
  have hφ'_d : ∀ t, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hK1_cd : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (deriv polyMollifierKernel) :=
      (contDiff_succ_iff_deriv.mp hK_cd).2.2
    have h1 := ((contDiff_succ_iff_deriv.mp hK1_cd).1 ((x - t) / ε)).hasDerivAt
    have hin : HasDerivAt (fun z ↦ (x - z) / ε) (-ε⁻¹) t :=
      (((hasDerivAt_id t).const_sub x).div_const ε).congr_deriv (by ring)
    refine ((h1.comp t hin).const_mul (-(ε ^ 2)⁻¹)).congr_deriv ?_; dsimp [φ'']; ring
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ_d t).continuousAt
  have hφ'_cont : Continuous φ' := continuous_iff_continuousAt.mpr fun t ↦ (hφ'_d t).continuousAt
  have hφ''_cont : Continuous φ'' := continuous_const.mul (hK2.comp
    ((continuous_const.sub continuous_id).div_const ε))
  have hsub_Icc : Icc (x - ε) (x + ε) ⊆ Icc l₀ M₁ := fun t ht ↦
    ⟨hxl₀.le.trans ht.1, ht.2.trans hxM₁.le⟩
  have hsub_Ioi : Icc (x - ε) (x + ε) ⊆ Ioi a := fun t ht ↦ hl₀.trans_le (hsub_Icc ht).1
  have hg_Icc : ContinuousOn g (Icc (x - ε) (x + ε)) := hg_cont.mono hsub_Ioi
  have h_open : IsOpen (Ioi a \ (s : Set ℝ)) := isOpen_Ioi.sdiff s.finite_toSet.isClosed
  have h_cd : ContDiffOn ℝ 2 g (Icc (x - ε) (x + ε) \ (s : Set ℝ)) :=
    hg_c2.mono (sdiff_subset_sdiff_left hsub_Ioi)
  have hcd_succ : ContDiffOn ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) g (Ioi a \ (s : Set ℝ)) := hg_c2
  have hc1_succ : ContDiffOn ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (deriv g) (Ioi a \ (s : Set ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen h_open).mp hcd_succ).2.2
  have h_g'c : ContinuousOn (deriv g) (Icc (x - ε) (x + ε) \ (s : Set ℝ)) :=
    hc1_succ.continuousOn.mono (sdiff_subset_sdiff_left hsub_Ioi)
  have h_g''c : ContinuousOn (deriv (deriv g)) (Icc (x - ε) (x + ε) \ (s : Set ℝ)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen h_open).mp hc1_succ).2.2.continuousOn.mono
      (sdiff_subset_sdiff_left hsub_Ioi)
  obtain ⟨Bφ, hBφ⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hφ_cont.continuousOn
  obtain ⟨Bφ', hBφ'⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hφ'_cont.continuousOn
  have hg'φ_int : IntervalIntegrable (fun t ↦ deriv g t * φ t) volume (x - ε) (x + ε) :=
    intervalIntegrable_of_continuousOn_diff_finset (by linarith)
      (h_g'c.mul hφ_cont.continuousOn) fun t ht ↦ by
      rw [abs_mul]; exact mul_le_mul (hB₀ t ⟨hsub_Icc ht.1, ht.2⟩).1 (hBφ t ht.1)
        (abs_nonneg _) (by dsimp [B₀]; positivity)
  have hg'φ'_int : IntervalIntegrable (fun t ↦ deriv g t * φ' t) volume (x - ε) (x + ε) :=
    intervalIntegrable_of_continuousOn_diff_finset (by linarith)
      (h_g'c.mul hφ'_cont.continuousOn) fun t ht ↦ by
      rw [abs_mul]; exact mul_le_mul (hB₀ t ⟨hsub_Icc ht.1, ht.2⟩).1 (hBφ' t ht.1)
        (abs_nonneg _) (by dsimp [B₀]; positivity)
  have hg''φ_int : IntervalIntegrable (fun t ↦ deriv (deriv g) t * φ t) volume (x - ε) (x + ε) :=
    intervalIntegrable_of_continuousOn_diff_finset (by linarith)
      (h_g''c.mul hφ_cont.continuousOn) fun t ht ↦ by
      rw [abs_mul]; exact mul_le_mul (hB₀ t ⟨hsub_Icc ht.1, ht.2⟩).2 (hBφ t ht.1)
        (abs_nonneg _) (by dsimp [B₀]; positivity)
  have hgφ_int : IntervalIntegrable (fun t ↦ g t * φ t) volume (x - ε) (x + ε) :=
    (hg_Icc.mul hφ_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
  have hgφ'_int : IntervalIntegrable (fun t ↦ g t * φ' t) volume (x - ε) (x + ε) :=
    (hg_Icc.mul hφ'_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
  have hgφ''_int : IntervalIntegrable (fun t ↦ g t * φ'' t) volume (x - ε) (x + ε) :=
    (hg_Icc.mul hφ''_cont.continuousOn).intervalIntegrable_of_Icc (by linarith)
  have hval_eq : polyMollify g ε x = ∫ t in (x - ε)..(x + ε), g t * φ t := by
    rw [polyMollify_apply, polyMollify_sub_mul_eq hε]
  have hd1_eq : deriv (polyMollify g ε) x = ∫ t in (x - ε)..(x + ε), deriv g t * φ t := by
    rw [deriv_polyMollify hε hx_mem hg_cont, polyMollify_sub_mul_eq hε,
      ← intervalIntegral.integral_const_mul]
    have hneg : ∫ t in (x - ε)..(x + ε),
          ε⁻¹ * (g t * (ε⁻¹ * deriv polyMollifierKernel ((x - t) / ε))) =
        -(∫ t in (x - ε)..(x + ε), g t * φ' t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ']; ring
    have hibp1 := integral_eq_sub_of_continuousOn_hasDerivAt_off_finset (s := s) (by linarith)
      (hg_Icc.mul hφ_cont.continuousOn) (fun t ht ↦ by
        have ht_cd := hg_c2.contDiffAt (h_open.mem_nhds ⟨hl₀.trans_le
          (hsub_Icc (Ioo_subset_Icc_self ht.1)).1, ht.2⟩)
        exact (ht_cd.differentiableAt (by decide)).hasDerivAt.mul (hφ_d t))
      (hg'φ_int.add hgφ'_int)
    simp only [Pi.mul_apply, hφ_end.1, hφ_end.2, mul_zero, sub_self,
      intervalIntegral.integral_add hg'φ_int hgφ'_int] at hibp1
    rw [hneg]; linarith
  choose dL dR hdL hdR hdLR using fun c (hc : c ∈ s) (hca : c ∈ Ioi a) ↦ hg_kinks c hc hca
  have hd2_le : deriv (deriv (polyMollify g ε)) x ≤
      ∫ t in (x - ε)..(x + ε), deriv (deriv g) t * φ t := by
    rw [deriv_deriv_polyMollify hε hx_mem hg_cont, polyMollify_sub_mul_eq hε,
      ← intervalIntegral.integral_const_mul]
    have heq2 : ∫ t in (x - ε)..(x + ε),
          (ε ^ 2)⁻¹ * (g t * (ε⁻¹ * deriv (deriv polyMollifierKernel) ((x - t) / ε))) =
        ∫ t in (x - ε)..(x + ε), g t * φ'' t :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [φ'']; ring
    have hibp2 := integral_eq_sub_of_continuousOn_hasDerivAt_off_finset (s := s) (by linarith)
      (hg_Icc.mul hφ'_cont.continuousOn) (fun t ht ↦ by
        have ht_cd := hg_c2.contDiffAt (h_open.mem_nhds ⟨hl₀.trans_le
          (hsub_Icc (Ioo_subset_Icc_self ht.1)).1, ht.2⟩)
        exact (ht_cd.differentiableAt (by decide)).hasDerivAt.mul (hφ'_d t))
      (hg'φ'_int.add hgφ''_int)
    simp only [Pi.mul_apply, hφ'_end.1, hφ'_end.2, mul_zero, sub_self,
      intervalIntegral.integral_add hg'φ'_int hgφ''_int] at hibp2
    let dL' : ℝ → ℝ := fun c ↦ if hc : c ∈ s then if hca : c ∈ Ioi a then dL c hc hca else 0 else 0
    let dR' : ℝ → ℝ := fun c ↦ if hc : c ∈ s then if hca : c ∈ Ioi a then dR c hc hca else 0 else 0
    have hibp3 := integral_ibp_concave_kinks (s := s) (B := B₀) (dL := dL') (dR := dR')
      (by linarith : x - ε < x + ε) h_cd (fun t ht ↦ (hB₀ t ⟨hsub_Icc ht.1, ht.2⟩).1)
      (fun c hc hc_mem ↦ by
        have hca : c ∈ Ioi a := hl₀.trans_le (hsub_Icc (Ioo_subset_Icc_self hc_mem)).1
        simpa only [dL', hc, hca, ↓reduceDIte] using hdL c hc hca)
      (fun c hc hc_mem ↦ by
        have hca : c ∈ Ioi a := hl₀.trans_le (hsub_Icc (Ioo_subset_Icc_self hc_mem)).1
        simpa only [dR', hc, hca, ↓reduceDIte] using hdR c hc hca)
      hφ_d hφ_end.1 hφ_end.2 hg'φ'_int hg''φ_int
    rw [intervalIntegral.integral_add hg''φ_int hg'φ'_int] at hibp3
    have hsum_nn : 0 ≤ ∑ c ∈ s.filter (· ∈ Ioo (x - ε) (x + ε)), (dL' c - dR' c) * φ c := by
      refine Finset.sum_nonneg fun c hc ↦ ?_
      rw [Finset.mem_filter, mem_Ioo] at hc
      have hca : c ∈ Ioi a := hl₀.trans_le (hsub_Icc (Ioo_subset_Icc_self hc.2)).1
      simp only [dL', dR', hc.1, hca, ↓reduceDIte]
      exact mul_nonneg (sub_nonneg.mpr (hdLR c hc.1 hca)) (hφ_nn c)
    rw [heq2]; linarith
  have h_one : ∫ t in (x - ε)..(x + ε), φ t = 1 := by
    have := polyMollify_sub_mul_eq hε (x := x) (fun _ ↦ (1 : ℝ)) polyMollifierKernel
    simpa only [one_mul, integral_polyMollifierKernel] using this.symm
  have h_op_le : gbmOperator rTilde δ σ (polyMollify g ε) x ≤
      ∫ t in (x - ε)..(x + ε), ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
        (rTilde - δ) * x * deriv g t - rTilde * g t) * φ t := by
    rw [gbmOperator_apply, hd1_eq, hval_eq]
    have h1 := mul_le_mul_of_nonneg_left hd2_le (by positivity : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * x ^ 2)
    have h2 : ∫ t in (x - ε)..(x + ε), ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
          (rTilde - δ) * x * deriv g t - rTilde * g t) * φ t =
        (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * (∫ t in (x - ε)..(x + ε), deriv (deriv g) t * φ t) +
          (rTilde - δ) * x * (∫ t in (x - ε)..(x + ε), deriv g t * φ t) -
          rTilde * (∫ t in (x - ε)..(x + ε), g t * φ t) := by
      have hcongr : ∫ t in (x - ε)..(x + ε), ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
            (rTilde - δ) * x * deriv g t - rTilde * g t) * φ t =
          ∫ t in (x - ε)..(x + ε), ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * (deriv (deriv g) t * φ t) +
            (rTilde - δ) * x * (deriv g t * φ t) - rTilde * (g t * φ t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub
          ((hg''φ_int.const_mul _).add (hg'φ_int.const_mul _)) (hgφ_int.const_mul _),
        intervalIntegral.integral_add (hg''φ_int.const_mul _) (hg'φ_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    linarith
  have h_pt : ∀ᵐ t ∂(volume.restrict (Ioc (x - ε) (x + ε))),
      ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
        (rTilde - δ) * x * deriv g t - rTilde * g t) * φ t ≤ (K + C * ε) * φ t := by
    have hm_s : volume (s : Set ℝ) = 0 := s.finite_toSet.measure_zero volume
    have hae_s : ∀ᵐ t ∂volume, t ∉ (s : Set ℝ) :=
      ae_iff.mpr (by simp [hm_s] : volume {t | ¬t ∉ (s : Set ℝ)} = 0)
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_s] with t hts ht_ioc
    have ht_icc : t ∈ Icc (x - ε) (x + ε) := ⟨ht_ioc.1.le, ht_ioc.2⟩
    have ht_diff : t ∈ Icc l₀ M₁ \ (s : Set ℝ) := ⟨hsub_Icc ht_icc, hts⟩
    have hx_icc : x ∈ Icc l₀ M₁ := ⟨hl₀l.le.trans hx.1, hx.2.trans (by dsimp [M₁]; linarith)⟩
    have hxt : |x - t| ≤ ε := abs_le.mpr ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩
    have hxpt : |x + t| ≤ 2 * max |l₀| |M₁| := by
      have hxb : |x| ≤ max |l₀| |M₁| := abs_le.mpr
        ⟨by linarith [hx_icc.1, neg_abs_le l₀, le_max_left |l₀| |M₁|],
         by linarith [hx_icc.2, le_abs_self M₁, le_max_right |l₀| |M₁|]⟩
      have htb : |t| ≤ max |l₀| |M₁| := abs_le.mpr
        ⟨by linarith [ht_diff.1.1, neg_abs_le l₀, le_max_left |l₀| |M₁|],
         by linarith [ht_diff.1.2, le_abs_self M₁, le_max_right |l₀| |M₁|]⟩
      exact (abs_add_le x t).trans (by linarith)
    have h1 : (1 / 2 : ℝ) * σ ^ 2 * (x ^ 2 - t ^ 2) * deriv (deriv g) t ≤
        (1 / 2 : ℝ) * σ ^ 2 * (2 * max |l₀| |M₁|) * B₀ * ε := by
      refine (le_abs_self _).trans ?_
      have hc0 : |(1 / 2 : ℝ) * σ ^ 2| = (1 / 2 : ℝ) * σ ^ 2 := abs_of_nonneg (by positivity)
      rw [abs_mul, abs_mul, hc0, show x ^ 2 - t ^ 2 = (x + t) * (x - t) by ring, abs_mul]
      calc (1 / 2 : ℝ) * σ ^ 2 * (|x + t| * |x - t|) * |deriv (deriv g) t|
          ≤ (1 / 2 : ℝ) * σ ^ 2 * (2 * max |l₀| |M₁| * ε) * B₀ := by
            gcongr; exact (hB₀ t ht_diff).2
        _ = (1 / 2 : ℝ) * σ ^ 2 * (2 * max |l₀| |M₁|) * B₀ * ε := by ring
    have h2 : (rTilde - δ) * (x - t) * deriv g t ≤ |rTilde - δ| * B₀ * ε := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      calc |rTilde - δ| * |x - t| * |deriv g t|
          ≤ |rTilde - δ| * ε * B₀ := by gcongr; exact (hB₀ t ht_diff).1
        _ = |rTilde - δ| * B₀ * ε := by ring
    have hg_bd := hg_le t ⟨hl₀.trans_le ht_diff.1.1, hts⟩
    rw [gbmOperator_apply] at hg_bd
    have h_alg : (1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
          (rTilde - δ) * x * deriv g t - rTilde * g t =
        ((1 / 2 : ℝ) * σ ^ 2 * t ^ 2 * deriv (deriv g) t +
          (rTilde - δ) * t * deriv g t - rTilde * g t) +
        (1 / 2 : ℝ) * σ ^ 2 * (x ^ 2 - t ^ 2) * deriv (deriv g) t +
        (rTilde - δ) * (x - t) * deriv g t := by ring
    refine mul_le_mul_of_nonneg_right ?_ (hφ_nn t)
    dsimp [C]; linarith
  have h_int_l : IntegrableOn (fun t ↦ ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2 * deriv (deriv g) t +
      (rTilde - δ) * x * deriv g t - rTilde * g t) * φ t) (Ioc (x - ε) (x + ε)) volume := by
    have hcomb := ((hg''φ_int.const_mul ((1 / 2 : ℝ) * σ ^ 2 * x ^ 2)).add
      (hg'φ_int.const_mul ((rTilde - δ) * x))).sub (hgφ_int.const_mul rTilde)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hcomb
    exact hcomb.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioc
  have h_int_r : IntegrableOn (fun t ↦ (K + C * ε) * φ t) (Ioc (x - ε) (x + ε)) volume :=
    (continuous_const.mul hφ_cont).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_int_le := setIntegral_mono_ae_restrict h_int_l h_int_r h_pt
  have h_rhs : ∫ t in Ioc (x - ε) (x + ε), (K + C * ε) * φ t = K + C * ε := by
    rw [← intervalIntegral.integral_of_le (by linarith : x - ε ≤ x + ε),
      intervalIntegral.integral_const_mul, h_one, mul_one]
  rw [intervalIntegral.integral_of_le (by linarith : x - ε ≤ x + ε)] at h_op_le
  linarith

end PolyMollifier
/-- **Convex-kink sharpness witness**: omitting the concave-kink hypothesis (`dR ≤ dL`) makes
`gbmOperator_polyMollify_le` false; for `g(y) = max (y - 2) 0`, `rTilde = δ = σ = a = 1`, `K = 0`,
and `[l, M] = [3/2, 5/2]`, `gbmOperator 1 1 1 (polyMollify g ε) 2 ≥ (35/16) ε⁻¹ - ε > 1`. -/
theorem exists_not_gbmOperator_polyMollify_le_convex_kink :
    ∃ (rTilde δ σ a K l M η : ℝ) (s : Finset ℝ) (g : ℝ → ℝ),
      ContinuousOn g (Ioi a) ∧ ContDiffOn ℝ 2 g (Ioi a \ (s : Set ℝ)) ∧
      (∀ y ∈ Ioi a \ (s : Set ℝ), gbmOperator rTilde δ σ g y ≤ K) ∧
      a < l ∧ l ≤ M ∧ 0 < η ∧
      ∀ ε₀ > 0, ∃ ε, 0 < ε ∧ ε < ε₀ ∧ a + ε < l ∧
        ∃ x ∈ Icc l M, K + η < gbmOperator rTilde δ σ (polyMollify g ε) x := by
  let g : ℝ → ℝ := fun y ↦ max (y - 2) 0
  have hg_cont : ContinuousOn g (Ioi 1) :=
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hg_c2 : ContDiffOn ℝ 2 g (Ioi 1 \ ({2} : Finset ℝ)) :=
    contDiffOn_of_locally_contDiffOn fun y hy ↦ by
      have hy2 : y ≠ 2 := by simpa using hy.2
      rcases lt_or_gt_of_ne hy2 with hlt | hgt
      · exact ⟨Iio 2, isOpen_Iio, hlt, (contDiffOn_const (c := (0 : ℝ))).congr fun z hz ↦
          max_eq_right (by linarith [hz.2.out])⟩
      · exact ⟨Ioi 2, isOpen_Ioi, hgt, (contDiffOn_id.sub contDiffOn_const).congr fun z hz ↦
          max_eq_left (by linarith [hz.2.out])⟩
  have hg_le : ∀ y ∈ Ioi (1 : ℝ) \ (({2} : Finset ℝ) : Set ℝ), gbmOperator 1 1 1 g y ≤ 0 := by
    intro y hy
    have hy2 : y ≠ 2 := by simpa using hy.2
    rw [gbmOperator_apply, sub_self, zero_mul, zero_mul, add_zero, one_mul]
    rcases lt_or_gt_of_ne hy2 with hlt | hgt
    · have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun z (hz : z < 2) ↦ max_eq_right (by linarith)
      have hev1 : deriv g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Iio_mem_nhds hlt) fun z (hz : z < 2) ↦ by
          have hz0 : g =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds hz) fun w (hw : w < 2) ↦ max_eq_right (by linarith)
          rw [hz0.deriv_eq, deriv_const]
      rw [hev1.deriv_eq, deriv_const, mul_zero, zero_sub, hev.eq_of_nhds, neg_zero]
    · have hev : g =ᶠ[𝓝 y] fun z ↦ z - 2 :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : 2 < z) ↦ max_eq_left (by linarith)
      have hev1 : deriv g =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds hgt) fun z (hz : 2 < z) ↦ by
          have hz1 : g =ᶠ[𝓝 z] fun w ↦ w - 2 :=
            eventually_of_mem (Ioi_mem_nhds hz) fun w (hw : 2 < w) ↦ max_eq_left (by linarith)
          rw [hz1.deriv_eq]; exact ((hasDerivAt_id z).sub_const 2).deriv
      rw [hev1.deriv_eq, deriv_const, mul_zero, zero_sub, neg_nonpos]
      exact le_max_right _ _
  refine ⟨1, 1, 1, 1, 0, 3 / 2, 5 / 2, 1, {2}, g, hg_cont, hg_c2, hg_le,
    by norm_num, by norm_num, zero_lt_one, fun ε₀ hε₀ ↦ ?_⟩
  let ε := min (ε₀ / 2) (1 / 4)
  have hε : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε0 : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_le : ε ≤ 1 / 4 := min_le_right _ _
  refine ⟨ε, hε, hε0, by linarith, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hK_cont : Continuous polyMollifierKernel := contDiff_polyMollifierKernel.continuous
  have hg_sub_cont : Continuous fun y : ℝ ↦ g (2 - ε * y) := by
    dsimp [g]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).max
      continuous_const
  have hval_le : polyMollify g ε 2 ≤ ε := by
    rw [polyMollify_apply]
    have h_le : ∀ y ∈ Icc (-1 : ℝ) 1, g (2 - ε * y) * polyMollifierKernel y ≤
        ε * polyMollifierKernel y := fun y hy ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (polyMollifierKernel_nonneg y)
      dsimp [g]
      have h1 : 2 - ε * y - 2 = -ε * y := by ring
      rw [h1]
      exact max_le (by nlinarith [hy.1, hε.le]) hε.le
    calc ∫ y in (-1 : ℝ)..1, g (2 - ε * y) * polyMollifierKernel y
        ≤ ∫ y in (-1 : ℝ)..1, ε * polyMollifierKernel y :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hg_sub_cont.mul hK_cont).intervalIntegrable _ _)
            ((continuous_const.mul hK_cont).intervalIntegrable _ _) h_le
      _ = ε := by rw [intervalIntegral.integral_const_mul, integral_polyMollifierKernel, mul_one]
  obtain ⟨-, hK1_cont, hK2_cont⟩ := continuous_polyMollifierKernel_derivs
  have h_d2_eq : deriv (deriv (polyMollify g ε)) 2 = (35 / 32 : ℝ) * ε⁻¹ := by
    have hx_mem : (2 : ℝ) ∈ Ioo (1 + ε) 3 := ⟨by linarith, by norm_num⟩
    rw [deriv_deriv_polyMollify hε hx_mem hg_cont]
    have hint_l : IntervalIntegrable
        (fun y ↦ g (2 - ε * y) * deriv (deriv polyMollifierKernel) y) volume (-1) 0 :=
      (hg_sub_cont.mul hK2_cont).intervalIntegrable _ _
    have hint_r : IntervalIntegrable
        (fun y ↦ g (2 - ε * y) * deriv (deriv polyMollifierKernel) y) volume 0 1 :=
      (hg_sub_cont.mul hK2_cont).intervalIntegrable _ _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_l hint_r
    have hright : ∫ y in (0 : ℝ)..1, g (2 - ε * y) * deriv (deriv polyMollifierKernel) y = 0 := by
      have heq : EqOn (fun y ↦ g (2 - ε * y) * deriv (deriv polyMollifierKernel) y)
          (fun _ ↦ 0) (uIcc 0 1) := fun y hy ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        dsimp [g]
        have hle : 2 - ε * y - 2 ≤ 0 := by nlinarith [hy.1, hε.le]
        rw [max_eq_right hle, zero_mul]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    have hleft_eq : ∫ y in (-1 : ℝ)..0, g (2 - ε * y) * deriv (deriv polyMollifierKernel) y =
        ε * ∫ y in (-1 : ℝ)..0, (-y) * deriv (deriv polyMollifierKernel) y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
      dsimp [g]
      have hge : 0 ≤ 2 - ε * y - 2 := by nlinarith [hy.2, hε.le]
      rw [max_eq_left hge]; ring
    let G : ℝ → ℝ := fun y ↦ (-y) * deriv polyMollifierKernel y + polyMollifierKernel y
    have hK_cd : ContDiff ℝ (((1 : ℕ∞) : WithTop ℕ∞) + 1) polyMollifierKernel :=
      contDiff_polyMollifierKernel
    have hK1_cd : ContDiff ℝ (((0 : ℕ∞) : WithTop ℕ∞) + 1) (deriv polyMollifierKernel) :=
      (contDiff_succ_iff_deriv.mp hK_cd).2.2
    have hG_deriv : ∀ y ∈ uIcc (-1 : ℝ) 0,
        HasDerivAt G ((-y) * deriv (deriv polyMollifierKernel) y) y := fun y _ ↦ by
      have hdK : HasDerivAt polyMollifierKernel (deriv polyMollifierKernel y) y :=
        ((contDiff_succ_iff_deriv.mp hK_cd).1 y).hasDerivAt
      have hdK1 : HasDerivAt (deriv polyMollifierKernel)
          (deriv (deriv polyMollifierKernel) y) y :=
        ((contDiff_succ_iff_deriv.mp hK1_cd).1 y).hasDerivAt
      have hny : HasDerivAt (fun z : ℝ ↦ -z) (-1) y := (hasDerivAt_id y).neg
      exact (((hny.mul hdK1).add hdK)).congr_deriv (by ring)
    have hG_int : IntervalIntegrable (fun y ↦ (-y) * deriv (deriv polyMollifierKernel) y)
        volume (-1) 0 :=
      (continuous_neg.mul hK2_cont).intervalIntegrable _ _
    have hftc : ∫ y in (-1 : ℝ)..0, (-y) * deriv (deriv polyMollifierKernel) y = G 0 - G (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int
    have hG0 : G 0 = (35 / 32 : ℝ) := by
      dsimp [G]
      rw [polyMollifierKernel_apply]
      norm_num
    have hGm1 : G (-1) = 0 := by
      dsimp [G]
      rw [deriv_polyMollifierKernel_zero_of_one_le (by norm_num),
        polyMollifierKernel_eq_zero_of_one_le (by norm_num)]
      ring
    have hint_val : ∫ y in (-1 : ℝ)..1,
        g (2 - ε * y) * deriv (deriv polyMollifierKernel) y = ε * (35 / 32) := by
      rw [← hsplit, hright, add_zero, hleft_eq, hftc, hG0, hGm1, sub_zero]
    rw [hint_val]
    have hε0' : ε ≠ 0 := hε.ne'
    field_simp
  rw [gbmOperator_apply, sub_self, zero_mul, zero_mul, zero_add, one_mul, h_d2_eq]
  have hε_inv : 4 ≤ ε⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hε]; linarith
  linarith

end ProbabilityTheory

end
end
