module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# One-Dimensional Log-Concave Weighted Wirtinger Inequality

On a bounded interval `(a, b)` with `a < b`, let `w : ℝ → ℝ≥0∞` be a log-concave weight in the
sense of `TauCeti.LogConcave` that is positive and finite on `(a, b)`. For every `C¹` function `g`
on `[a, b]` with weighted mean zero, `∫_a^b g(t) w(t) dt = 0`, this module proves the
Payne–Weinberger one-dimensional weighted Wirtinger inequality:
$$\int_a^b g(t)^2\,w(t)\,dt \le \left(\frac{b - a}{\pi}\right)^2 \int_a^b g'(t)^2\,w(t)\,dt.$$

1. For a smooth log-concave weight `w = exp ∘ ϕ` with `ϕ'' ≤ 0` on `[a, b]`, the substitution
   `ψ(t) = (∫_a^t g(s) w(s) ds) exp(-ϕ(t)/2)` vanishes at `a` and `b` and satisfies the exact
   differential identity `g² w = ψ'² + (1/4) ϕ'² ψ² + (1/2) (ϕ' ψ²)' - (1/2) ϕ'' ψ²`, so
   `∫_a^b ψ'² ≤ ∫_a^b g² w`; combining the unweighted Dirichlet Wirtinger inequality
   (`TauCeti.integral_sq_le_of_eq_zero_of_hasDerivAt`) with integration by parts and Cauchy–Schwarz
   yields the inequality.
2. For a general log-concave weight `w`, `ϕ = log ∘ w` is concave and continuous on `(a, b)` and
   bounded above on `(a, b)`; mollifying `ϕ` on compact subintervals `[a', b'] ⊂ (a, b)` gives
   smooth concave approximants, and dominated convergence transfers the estimate first as the
   mollifier radius tends to `0` and then as `a' ↓ a`, `b' ↑ b`.

## Main declarations

* `ConvexPoincare.smooth_logConcave_wirtinger`: the `C²` smooth log-concave Wirtinger inequality.
* `ConvexPoincare.logConcave_toReal_bddAbove_Ioo`: any positive finite log-concave weight on
  `(a, b)` is bounded above on `(a, b)`.
* `ConvexPoincare.logConcave_sub_weightedAverage_wirtinger`: weighted Wirtinger inequality for
  `g` minus its `w`-weighted average on `(a, b)`.
* `ConvexPoincare.logConcave_wirtinger_of_hasDerivAt`,
  `ConvexPoincare.logConcave_wirtinger_of_contDiffOn`: general log-concave weighted Wirtinger
  inequality for `HasDerivAt` and `ContDiffOn ℝ 1` functions.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*,
  Arch. Math. 80 (2003), 394–398.
* Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth, *Modeling the
  process of speciation using a multi-scale framework including error estimates*,
  arXiv:2102.04746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConvexPoincare

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Convolution ENNReal Interval Topology

/-! ### 1. Smooth `C²` Log-Concave Wirtinger Inequality -/

section SmoothCase

/-- **Smooth one-dimensional log-concave Wirtinger inequality.** If `w = exp ∘ ϕ` is a `C²`
log-concave weight on `[a, b]` (`a < b`) with `ϕ'' ≤ 0`, and `g` is `C¹` on `[a, b]` with
`∫ t in a..b, g t * exp (ϕ t) = 0`, then
`∫ t in a..b, g t ^ 2 * exp (ϕ t) ≤ ((b - a) / π) ^ 2 * ∫ t in a..b, g' t ^ 2 * exp (ϕ t)`. -/
theorem smooth_logConcave_wirtinger {a b : ℝ} (hab : a < b)
    {g g' ϕ ϕ' ϕ'' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b))
    (hϕ : ∀ t ∈ Icc a b, HasDerivAt ϕ (ϕ' t) t)
    (hϕ' : ∀ t ∈ Icc a b, HasDerivAt ϕ' (ϕ'' t) t)
    (hϕ''_cont : ContinuousOn ϕ'' (Icc a b))
    (hϕ''_nonpos : ∀ t ∈ Icc a b, ϕ'' t ≤ 0)
    (hint : ∫ t in a..b, g t * Real.exp (ϕ t) = 0) :
    ∫ t in a..b, g t ^ 2 * Real.exp (ϕ t) ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, g' t ^ 2 * Real.exp (ϕ t) := by
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hϕ_cont : ContinuousOn ϕ (Icc a b) :=
    fun t ht ↦ (hϕ t ht).continuousAt.continuousWithinAt
  have hϕ'_cont : ContinuousOn ϕ' (Icc a b) :=
    fun t ht ↦ (hϕ' t ht).continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun s ↦ g (projIcc a b hab.le s) * Real.exp (ϕ (projIcc a b hab.le s))
  have hF_cont : Continuous F :=
    (hg_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun s ↦ (projIcc a b hab.le s).property).mul
      (Real.continuous_exp.comp
        (hϕ_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
          fun s ↦ (projIcc a b hab.le s).property))
  let Y : ℝ → ℝ := fun t ↦ ∫ s in a..t, F s
  have hY_deriv : ∀ t ∈ Icc a b, HasDerivAt Y (g t * Real.exp (ϕ t)) t := by
    intro t ht
    have h := intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable a t)
      (hF_cont.stronglyMeasurableAtFilter volume _) hF_cont.continuousAt
    simpa only [F, projIcc_of_mem hab.le ht] using h
  have hYa : Y a = 0 := intervalIntegral.integral_same
  have hYb : Y b = 0 := by
    dsimp only [Y]
    rw [← hint]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hsI : s ∈ Icc a b := uIcc_of_le hab.le ▸ hs
    simp only [F, projIcc_of_mem hab.le hsI]
  let ψ : ℝ → ℝ := fun t ↦ Y t * Real.exp (-ϕ t / 2)
  let ψ' : ℝ → ℝ := fun t ↦ g t * Real.exp (ϕ t / 2) - (1 / 2) * ϕ' t * ψ t
  have hψ_deriv : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hE : HasDerivAt (fun s ↦ Real.exp (-ϕ s / 2))
        ((-ϕ' t / 2) * Real.exp (-ϕ t / 2)) t := by
      have hneg : HasDerivAt (fun s ↦ -ϕ s / 2) (-ϕ' t / 2) t :=
        ((hϕ t ht).neg).div_const 2
      simpa only [mul_comm (Real.exp _)] using hneg.exp
    have hmul := (hY_deriv t ht).mul hE
    convert hmul using 1
    have hexp : Real.exp (ϕ t) * Real.exp (-ϕ t / 2) = Real.exp (ϕ t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [ψ', ψ]
    rw [mul_assoc (g t) (Real.exp (ϕ t)) (Real.exp (-ϕ t / 2)), hexp]
    ring
  have hY_cont : Continuous Y := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    exact (intervalIntegral.integral_hasDerivAt_right (hF_cont.intervalIntegrable a t)
      (hF_cont.stronglyMeasurableAtFilter volume _) hF_cont.continuousAt).continuousAt
  have hψ_cont : ContinuousOn ψ (Icc a b) :=
    hY_cont.continuousOn.mul (Real.continuous_exp.comp_continuousOn (hϕ_cont.neg.div_const 2))
  have hψ'_cont : ContinuousOn ψ' (Icc a b) :=
    (hg_cont.mul (Real.continuous_exp.comp_continuousOn (hϕ_cont.div_const 2))).sub
      ((continuousOn_const.mul hϕ'_cont).mul hψ_cont)
  have hψa : ψ a = 0 := by simp [ψ, hYa]
  have hψb : ψ b = 0 := by simp [ψ, hYb]
  have hψ'_mem : MemLp ψ' 2 (volume.restrict (Ioc a b)) := by
    have hint2 : IntegrableOn (fun t ↦ ‖ψ' t‖ ^ 2) (Ioc a b) volume :=
      (((hψ'_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((hψ'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    · simpa only [Real.norm_eq_abs, sq_abs] using hint2.integrable
  have hwirt := TauCeti.integral_sq_le_of_eq_zero_of_hasDerivAt hab.le hψ_cont
    (fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht)) hψ'_mem hψa hψb
  let H : ℝ → ℝ := fun t ↦ (1 / 2) * ϕ' t * ψ t ^ 2
  let H' : ℝ → ℝ := fun t ↦ (1 / 2) * ϕ'' t * ψ t ^ 2 + ϕ' t * ψ t * ψ' t
  have hH_deriv : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s ↦ (1 / 2) * ϕ' s) ((1 / 2) * ϕ'' t) t :=
      (hϕ' t ht).const_mul (1 / 2)
    have h2 : HasDerivAt (fun s ↦ ψ s ^ 2) (2 * ψ t * ψ' t) t := by
      convert (hψ_deriv t ht).pow 2 using 1
      ring
    convert h1.mul h2 using 1
    dsimp only [H']
    ring
  have hH'_cont : ContinuousOn H' (Icc a b) :=
    ((continuousOn_const.mul hϕ''_cont).mul (hψ_cont.pow 2)).add
      ((hϕ'_cont.mul hψ_cont).mul hψ'_cont)
  have hH_int : ∫ t in a..b, H' t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hH_deriv t (uIcc_of_le hab.le ▸ ht))
      (hH'_cont.intervalIntegrable_of_Icc hab.le)]
    simp [H, hψa, hψb]
  have hpt : ∀ t ∈ Icc a b, ψ' t ^ 2 ≤ g t ^ 2 * Real.exp (ϕ t) - H' t := by
    intro t ht
    have hexp : Real.exp (ϕ t / 2) ^ 2 = Real.exp (ϕ t) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    have hid : g t ^ 2 * Real.exp (ϕ t) - H' t - ψ' t ^ 2 =
        (1 / 4) * ϕ' t ^ 2 * ψ t ^ 2 - (1 / 2) * ϕ'' t * ψ t ^ 2 := by
      dsimp only [H', ψ']
      rw [← hexp]
      ring
    have h1 : 0 ≤ (1 / 4) * ϕ' t ^ 2 * ψ t ^ 2 := by positivity
    have h2 : 0 ≤ -(1 / 2) * ϕ'' t * ψ t ^ 2 := by
      rw [show -(1 / 2) * ϕ'' t * ψ t ^ 2 = (1 / 2) * (-ϕ'' t) * ψ t ^ 2 by ring]
      exact mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.2 (hϕ''_nonpos t ht))) (sq_nonneg _)
    linarith
  have hgw_cont : ContinuousOn (fun t ↦ g t ^ 2 * Real.exp (ϕ t)) (Icc a b) :=
    (hg_cont.pow 2).mul (Real.continuous_exp.comp_continuousOn hϕ_cont)
  have hψ'2_le : ∫ t in a..b, ψ' t ^ 2 ≤ ∫ t in a..b, g t ^ 2 * Real.exp (ϕ t) := by
    have hle := intervalIntegral.integral_mono_on hab.le
      ((hψ'_cont.pow 2).intervalIntegrable_of_Icc (μ := volume) hab.le)
      ((hgw_cont.sub hH'_cont).intervalIntegrable_of_Icc (μ := volume) hab.le) hpt
    change ∫ t in a..b, ψ' t ^ 2 ≤ ∫ t in a..b, (g t ^ 2 * Real.exp (ϕ t) - H' t) at hle
    rw [intervalIntegral.integral_sub (hgw_cont.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (hH'_cont.intervalIntegrable_of_Icc (μ := volume) hab.le), hH_int, sub_zero] at hle
    exact hle
  have hIBP : ∫ t in a..b, g t ^ 2 * Real.exp (ϕ t) =
      ∫ t in a..b, (-g' t * Real.exp (ϕ t / 2)) * ψ t := by
    have hYg_deriv : ∀ t ∈ uIcc a b,
        HasDerivAt (fun s ↦ Y s * g s) (g t ^ 2 * Real.exp (ϕ t) + Y t * g' t) t := by
      intro t ht
      have htI : t ∈ Icc a b := uIcc_of_le hab.le ▸ ht
      convert (hY_deriv t htI).mul (hg t htI) using 1
      ring
    have hYg_cont : ContinuousOn (fun t ↦ g t ^ 2 * Real.exp (ϕ t) + Y t * g' t) (Icc a b) :=
      hgw_cont.add (hY_cont.continuousOn.mul hg')
    have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt hYg_deriv
      (hYg_cont.intervalIntegrable_of_Icc hab.le)
    simp only [hYa, hYb, zero_mul, sub_zero] at hzero
    have hY_cont_mul : ContinuousOn (fun t ↦ Y t * g' t) (Icc a b) :=
      hY_cont.continuousOn.mul hg'
    rw [intervalIntegral.integral_add (hgw_cont.intervalIntegrable_of_Icc hab.le)
      (hY_cont_mul.intervalIntegrable_of_Icc hab.le)] at hzero
    have hneg_eq : ∫ t in a..b, g t ^ 2 * Real.exp (ϕ t) = -∫ t in a..b, Y t * g' t := by
      linarith
    rw [hneg_eq, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Real.exp (-ϕ t / 2) * Real.exp (ϕ t / 2) = 1 := by
      rw [← Real.exp_add, show -ϕ t / 2 + ϕ t / 2 = 0 by ring, Real.exp_zero]
    dsimp only [ψ]
    rw [show (-g' t * Real.exp (ϕ t / 2)) * (Y t * Real.exp (-ϕ t / 2)) =
        -(Y t * g' t) * (Real.exp (-ϕ t / 2) * Real.exp (ϕ t / 2)) by ring, hexp, mul_one]
  set A := ∫ t in a..b, g t ^ 2 * Real.exp (ϕ t)
  set B := ∫ t in a..b, g' t ^ 2 * Real.exp (ϕ t)
  have hf1_cont : ContinuousOn (fun t ↦ -g' t * Real.exp (ϕ t / 2)) (Icc a b) :=
    (hg'.neg).mul (Real.continuous_exp.comp_continuousOn (hϕ_cont.div_const 2))
  have hf1_mem : MemLp (fun t ↦ -g' t * Real.exp (ϕ t / 2)) 2 (volume.restrict (Ioc a b)) := by
    have hint2 : IntegrableOn (fun t ↦ ‖-g' t * Real.exp (ϕ t / 2)‖ ^ 2) (Ioc a b) volume :=
      (((hf1_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((hf1_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    · simpa only [Real.norm_eq_abs, sq_abs] using hint2.integrable
  have hf2_mem : MemLp ψ 2 (volume.restrict (Ioc a b)) := by
    have hint2 : IntegrableOn (fun t ↦ ‖ψ t‖ ^ 2) (Ioc a b) volume :=
      (((hψ_cont.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    refine (memLp_two_iff_integrable_sq ?_).2 ?_
    · exact ((hψ_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    · simpa only [Real.norm_eq_abs, sq_abs] using hint2.integrable
  have hCS := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf1_mem hf2_mem
  rw [← intervalIntegral.integral_of_le hab.le, ← hIBP,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le] at hCS
  have hB_eq : ∫ t in a..b, (-g' t * Real.exp (ϕ t / 2)) ^ 2 = B := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hexp : Real.exp (ϕ t / 2) ^ 2 = Real.exp (ϕ t) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    calc (-g' t * Real.exp (ϕ t / 2)) ^ 2 = g' t ^ 2 * Real.exp (ϕ t / 2) ^ 2 := by ring
      _ = g' t ^ 2 * Real.exp (ϕ t) := by rw [hexp]
  rw [hB_eq] at hCS
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab.le fun t _ ↦ by positivity
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab.le fun t _ ↦ by positivity
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0]
    positivity
  · have hA2 : A ^ 2 ≤ ((b - a) / Real.pi) ^ 2 * B * A := calc
      A ^ 2 ≤ B * ∫ t in a..b, ψ t ^ 2 := hCS
      _ ≤ B * (((b - a) / Real.pi) ^ 2 * ∫ t in a..b, ψ' t ^ 2) :=
          mul_le_mul_of_nonneg_left hwirt hB_nn
      _ ≤ B * (((b - a) / Real.pi) ^ 2 * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ'2_le (by positivity)) hB_nn
      _ = ((b - a) / Real.pi) ^ 2 * B * A := by ring
    nlinarith

end SmoothCase

/-! ### 2. Concavity, Boundedness, and Mollification of General Log-Concave Weights -/

section ConcaveHelpers

private lemma log_toReal_concaveOn_Ioo {a b : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : TauCeti.LogConcave w) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hw_top : ∀ t ∈ Ioo a b, w t < ⊤) :
    ConcaveOn ℝ (Ioo a b) (fun t ↦ Real.log (w t).toReal) := by
  refine ⟨convex_Ioo a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  have hxy : α • x + β • y ∈ Ioo a b := (convex_Ioo a b) hx hy hα hβ hαβ
  have hx_pos : 0 < (w x).toReal := ENNReal.toReal_pos (hw_pos x hx).ne' (hw_top x hx).ne
  have hy_pos : 0 < (w y).toReal := ENNReal.toReal_pos (hw_pos y hy).ne' (hw_top y hy).ne
  have hxy_pos : 0 < (w (α • x + β • y)).toReal :=
    ENNReal.toReal_pos (hw_pos _ hxy).ne' (hw_top _ hxy).ne
  have hlc := hw.rpow_mul_rpow_le (x := x) (y := y) hα hβ hαβ
  have h_eq : ENNReal.ofReal ((w x).toReal ^ α * (w y).toReal ^ β) ≤
      ENNReal.ofReal (w (α • x + β • y)).toReal := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx_pos.le _),
      ← ENNReal.ofReal_rpow_of_nonneg hx_pos.le hα,
      ← ENNReal.ofReal_rpow_of_nonneg hy_pos.le hβ,
      ENNReal.ofReal_toReal (hw_top x hx).ne, ENNReal.ofReal_toReal (hw_top y hy).ne,
      ENNReal.ofReal_toReal (hw_top _ hxy).ne]
    exact hlc
  have hreal := (ENNReal.ofReal_le_ofReal_iff hxy_pos.le).1 h_eq
  have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hx_pos _)
    (Real.rpow_pos_of_pos hy_pos _)) hreal
  rw [Real.log_mul (Real.rpow_pos_of_pos hx_pos _).ne'
    (Real.rpow_pos_of_pos hy_pos _).ne', Real.log_rpow hx_pos, Real.log_rpow hy_pos] at hlog
  simpa only [smul_eq_mul] using hlog

private lemma concaveOn_bddAbove_Ioo {a b : ℝ} (hab : a < b) {ϕ : ℝ → ℝ}
    (hϕ : ConcaveOn ℝ (Ioo a b) ϕ) : ∃ C : ℝ, ∀ t ∈ Ioo a b, ϕ t ≤ C := by
  let m := (a + b) / 2
  let l := (a + m) / 2
  let r := (m + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hl : l ∈ Ioo a b := ⟨by dsimp [l, m]; linarith, by dsimp [l, m]; linarith⟩
  have hr : r ∈ Ioo a b := ⟨by dsimp [r, m]; linarith, by dsimp [r, m]; linarith⟩
  let C₁ := (|ϕ m| + |ϕ r|) * (r - a) / (r - m)
  let C₂ := (|ϕ m| + |ϕ l|) * (b - l) / (m - l)
  refine ⟨max C₁ C₂, fun t ht ↦ ?_⟩
  rcases lt_or_ge t m with htm | hmt
  · refine le_trans ?_ (le_max_left C₁ C₂)
    have hrt : 0 < r - t := by dsimp [r, m] at htm ⊢; linarith [htm]
    have hrm : 0 < r - m := by dsimp [r, m]; linarith
    let θ := (r - m) / (r - t)
    have hθ_pos : 0 < θ := div_pos hrm hrt
    have h1θ_pos : 0 < 1 - θ := by
      rw [sub_pos, div_lt_one hrt]
      dsimp [r, m] at htm ⊢
      linarith [htm]
    have hm_comb : θ • t + (1 - θ) • r = m := by
      change θ * t + (1 - θ) * r = m
      dsimp [θ]
      field_simp [hrt.ne']
      ring
    have hconc := hϕ.2 ht hr hθ_pos.le h1θ_pos.le (by ring)
    rw [hm_comb] at hconc
    have hθ_lb : (r - m) / (r - a) ≤ θ := by
      dsimp [θ]
      gcongr
      linarith [ht.1]
    have hprod : θ * ϕ t ≤ |ϕ m| + |ϕ r| := by
      have h1 : -|ϕ r| ≤ ϕ r := neg_abs_le _
      have h2 : -(1 - θ) * |ϕ r| ≤ (1 - θ) * ϕ r := by nlinarith [h1θ_pos]
      have h3 : -(1 * |ϕ r|) ≤ -(1 - θ) * |ϕ r| := by nlinarith [hθ_pos, abs_nonneg (ϕ r)]
      have hconc' : θ * ϕ t + (1 - θ) * ϕ r ≤ ϕ m := by simpa [smul_eq_mul] using hconc
      have hfm : ϕ m ≤ |ϕ m| := le_abs_self _
      linarith
    have hbound : ϕ t ≤ (|ϕ m| + |ϕ r|) / θ := (le_div_iff₀' hθ_pos).2 hprod
    have hlb_pos : 0 < (r - m) / (r - a) := div_pos hrm (by dsimp [r, m]; linarith)
    calc ϕ t ≤ (|ϕ m| + |ϕ r|) / θ := hbound
      _ ≤ (|ϕ m| + |ϕ r|) / ((r - m) / (r - a)) := div_le_div_of_nonneg_left (by positivity)
          hlb_pos hθ_lb
      _ = C₁ := by dsimp [C₁]; field_simp [hrm.ne']
  · refine le_trans ?_ (le_max_right C₁ C₂)
    have htl : 0 < t - l := by dsimp [l, m] at hmt ⊢; linarith [hmt]
    have hml : 0 < m - l := by dsimp [l, m]; linarith
    have hbl : 0 < b - l := by dsimp [l, m]; linarith
    let θ := (m - l) / (t - l)
    have hθ_pos : 0 < θ := div_pos hml htl
    have h1θ_nn : 0 ≤ 1 - θ := by
      rw [sub_nonneg, div_le_one htl]
      dsimp [l, m] at hmt ⊢
      linarith [hmt]
    have hm_comb : (1 - θ) • l + θ • t = m := by
      change (1 - θ) * l + θ * t = m
      dsimp [θ]
      field_simp [htl.ne']
      ring
    have hconc := hϕ.2 hl ht h1θ_nn hθ_pos.le (by ring)
    rw [hm_comb] at hconc
    have hθ_lb : (m - l) / (b - l) ≤ θ := by
      dsimp [θ]
      gcongr
      linarith [ht.2]
    have hprod : θ * ϕ t ≤ |ϕ m| + |ϕ l| := by
      have h1 : -|ϕ l| ≤ ϕ l := neg_abs_le _
      have h2 : -(1 - θ) * |ϕ l| ≤ (1 - θ) * ϕ l := by nlinarith [h1θ_nn]
      have h3 : -(1 * |ϕ l|) ≤ -(1 - θ) * |ϕ l| := by nlinarith [hθ_pos, abs_nonneg (ϕ l)]
      have hconc' : (1 - θ) * ϕ l + θ * ϕ t ≤ ϕ m := by simpa [smul_eq_mul] using hconc
      have hfm : ϕ m ≤ |ϕ m| := le_abs_self _
      linarith
    have hbound : ϕ t ≤ (|ϕ m| + |ϕ l|) / θ := (le_div_iff₀' hθ_pos).2 hprod
    have hlb_pos : 0 < (m - l) / (b - l) := div_pos hml hbl
    calc ϕ t ≤ (|ϕ m| + |ϕ l|) / θ := hbound
      _ ≤ (|ϕ m| + |ϕ l|) / ((m - l) / (b - l)) := div_le_div_of_nonneg_left (by positivity)
          hlb_pos hθ_lb
      _ = C₂ := by dsimp [C₂]; field_simp [hml.ne', hbl.ne']

/-- Any log-concave weight `w : ℝ → ℝ≥0∞` that is positive and finite on `(a, b)` (`a < b`) is
bounded above on `(a, b)` in `.toReal`. -/
theorem logConcave_toReal_bddAbove_Ioo {a b : ℝ} (hab : a < b) {w : ℝ → ℝ≥0∞}
    (hw : TauCeti.LogConcave w) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hw_top : ∀ t ∈ Ioo a b, w t < ⊤) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ioo a b, (w t).toReal ≤ M := by
  obtain ⟨C, hC⟩ := concaveOn_bddAbove_Ioo hab (log_toReal_concaveOn_Ioo hw hw_pos hw_top)
  refine ⟨Real.exp C, Real.exp_pos C, fun t ht ↦ ?_⟩
  have hwt : 0 < (w t).toReal := ENNReal.toReal_pos (hw_pos t ht).ne' (hw_top t ht).ne
  rw [← Real.exp_log hwt]
  exact Real.exp_le_exp.2 (hC t ht)

private lemma logConcave_toReal_continuousOn_Ioo {a b : ℝ} {w : ℝ → ℝ≥0∞}
    (hw : TauCeti.LogConcave w) (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hw_top : ∀ t ∈ Ioo a b, w t < ⊤) :
    ContinuousOn (fun t ↦ (w t).toReal) (Ioo a b) := by
  have hϕ_cont := (log_toReal_concaveOn_Ioo hw hw_pos hw_top).continuousOn isOpen_Ioo
  refine (Real.continuous_exp.comp_continuousOn hϕ_cont).congr fun t ht ↦ ?_
  have hwt : 0 < (w t).toReal := ENNReal.toReal_pos (hw_pos t ht).ne' (hw_top t ht).ne
  exact (Real.exp_log hwt).symm

private lemma tendsto_natCast_add_inv_zero (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) atTop (𝓝 0) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + c)) = (fun r : ℝ ↦ r⁻¹) ∘ fun n : ℕ ↦ (n : ℝ) + c := by
    ext n; simp [one_div]
  rw [heq]
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma tendsto_norm_bddAbove {α : ℕ → ℝ} {l : ℝ} (h : Tendsto α atTop (𝓝 l)) :
    ∃ C : ℝ, ∀ n : ℕ, ‖α n‖ ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h.norm 1 one_pos
  let M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    fun k ↦ ‖α k‖
  refine ⟨max (‖l‖ + 1) M, fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · refine le_trans ?_ (le_max_left _ _)
    have hdist : dist ‖α n‖ ‖l‖ < 1 := hN n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    linarith [hdist.1]
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (fun k ↦ ‖α k‖) (Finset.mem_range.2 (hn.trans (Nat.lt_succ_self N)))

private lemma smooth_concave_mollification {a b a' b' : ℝ}
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {ϕ : ℝ → ℝ} (hϕ : ConcaveOn ℝ (Ioo a b) ϕ) :
    ∃ (ϕn : ℕ → ℝ → ℝ) (C_low C_high : ℝ),
      (∀ n, ContDiff ℝ 2 (ϕn n)) ∧
      (∀ n, ∀ t ∈ Icc a' b', deriv (deriv (ϕn n)) t ≤ 0) ∧
      (∀ n, ∀ t, ϕn n t ∈ Icc C_low C_high) ∧
      (∀ t ∈ Icc a' b', Tendsto (fun n ↦ ϕn n t) atTop (𝓝 (ϕ t))) := by
  let a₀ := (a + a') / 2
  let b₀ := (b' + b) / 2
  have haa₀ : a < a₀ := by dsimp [a₀]; linarith
  have ha₀a' : a₀ < a' := by dsimp [a₀]; linarith
  have hb'b₀ : b' < b₀ := by dsimp [b₀]; linarith
  have hb₀b : b₀ < b := by dsimp [b₀]; linarith
  have ha₀b₀ : a₀ ≤ b₀ := by linarith
  have hIcc_sub : Icc a₀ b₀ ⊆ Ioo a b :=
    fun t ht ↦ ⟨haa₀.trans_le ht.1, ht.2.trans_lt hb₀b⟩
  have hϕ_cont : ContinuousOn ϕ (Ioo a b) := hϕ.continuousOn isOpen_Ioo
  let ϕ_ext : ℝ → ℝ := fun t ↦ ϕ (projIcc a₀ b₀ ha₀b₀ t)
  have hϕ_ext_cont : Continuous ϕ_ext :=
    (hϕ_cont.mono hIcc_sub).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun t ↦ (projIcc a₀ b₀ ha₀b₀ t).property
  have hcomp : IsCompact (ϕ '' Icc a₀ b₀) :=
    isCompact_Icc.image_of_continuousOn (hϕ_cont.mono hIcc_sub)
  let C_low := sInf (ϕ '' Icc a₀ b₀)
  let C_high := sSup (ϕ '' Icc a₀ b₀)
  have hϕ_ext_mem : ∀ t : ℝ, ϕ_ext t ∈ Icc C_low C_high := fun t ↦
    ⟨csInf_le hcomp.bddBelow ⟨_, (projIcc a₀ b₀ ha₀b₀ t).property, rfl⟩,
     le_csSup hcomp.bddAbove ⟨_, (projIcc a₀ b₀ ha₀b₀ t).property, rfl⟩⟩
  let η := min (a' - a₀) (b₀ - b') / 2
  have hη : 0 < η := by
    have : 0 < min (a' - a₀) (b₀ - b') := lt_min (sub_pos.2 ha₀a') (sub_pos.2 hb'b₀)
    positivity
  let ρ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    ⟨η / (2 * ((n : ℝ) + 2)), η / ((n : ℝ) + 2), by positivity, by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      linarith [show η / (2 * ((n : ℝ) + 2)) = (η / ((n : ℝ) + 2)) / 2 by field_simp,
        show (0 : ℝ) < η / ((n : ℝ) + 2) from div_pos hη hpos]⟩
  let ϕn : ℕ → ℝ → ℝ := fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ϕ_ext
  refine ⟨ϕn, C_low, C_high, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ((ρ n).hasCompactSupport_normed).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hϕ_ext_cont.locallyIntegrable
  · intro n t ht
    let I := Ioo (a' - η) (b' + η)
    have hIcc_I : Icc a' b' ⊆ I := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hconc : ConcaveOn ℝ I (ϕn n) := by
      refine ⟨convex_Ioo _ _, fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
      have hsub_mem : ∀ x ∈ I, ∀ y ∈ Metric.ball (0 : ℝ) (ρ n).rOut, x - y ∈ Icc a₀ b₀ := by
        intro x hx y hy
        rw [_root_.mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hy
        have hr_le : (ρ n).rOut ≤ η := by
          dsimp [ρ]
          exact div_le_self hη.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hη1 : 2 * η ≤ a' - a₀ := by
          have : min (a' - a₀) (b₀ - b') ≤ a' - a₀ := min_le_left _ _
          dsimp [η]; linarith
        have hη2 : 2 * η ≤ b₀ - b' := by
          have : min (a' - a₀) (b₀ - b') ≤ b₀ - b' := min_le_right _ _
          dsimp [η]; linarith
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have h_int_eq : ∀ x, ϕn n x = ∫ y, (ρ n).normed volume y * ϕ_ext (x - y) := fun x ↦ by
        simp [ϕn, convolution_def]
      have h_integrable : ∀ x, Integrable (fun y ↦ (ρ n).normed volume y * ϕ_ext (x - y)) := by
        intro x
        have hc : Continuous fun y ↦ (ρ n).normed volume y * ϕ_ext (x - y) :=
          (ρ n).continuous_normed.mul (hϕ_ext_cont.comp (continuous_const.sub continuous_id))
        have hsupp : HasCompactSupport fun y ↦ (ρ n).normed volume y * ϕ_ext (x - y) :=
          (ρ n).hasCompactSupport_normed.mul_right
        exact hc.integrable_of_hasCompactSupport hsupp
      rw [h_int_eq, h_int_eq, h_int_eq, smul_eq_mul, smul_eq_mul,
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
        ← integral_add ((h_integrable t₁).const_mul α) ((h_integrable t₂).const_mul β)]
      refine integral_mono (((h_integrable t₁).const_mul α).add ((h_integrable t₂).const_mul β))
        (h_integrable (α • t₁ + β • t₂)) fun y ↦ ?_
      by_cases hy : y ∈ Metric.ball (0 : ℝ) (ρ n).rOut
      · have ht12 : α • t₁ + β • t₂ ∈ I := (convex_Ioo _ _) ht₁ ht₂ hα hβ hαβ
        have h1 : t₁ - y ∈ Icc a₀ b₀ := hsub_mem t₁ ht₁ y hy
        have h2 : t₂ - y ∈ Icc a₀ b₀ := hsub_mem t₂ ht₂ y hy
        have h3 : (α • t₁ + β • t₂) - y ∈ Icc a₀ b₀ := hsub_mem _ ht12 y hy
        have hcomb : α • (t₁ - y) + β • (t₂ - y) = (α • t₁ + β • t₂) - y := by
          simp only [smul_eq_mul]
          calc α * (t₁ - y) + β * (t₂ - y) = (α * t₁ + β * t₂) - (α + β) * y := by ring
            _ = (α * t₁ + β * t₂) - y := by rw [hαβ, one_mul]
        have hconc_pt := hϕ.2 (hIcc_sub h1) (hIcc_sub h2) hα hβ hαβ
        rw [hcomb] at hconc_pt
        have hρ_nn := (ρ n).nonneg_normed (μ := volume) y
        dsimp only [ϕ_ext]
        rw [projIcc_of_mem ha₀b₀ h1, projIcc_of_mem ha₀b₀ h2, projIcc_of_mem ha₀b₀ h3]
        calc α * ((ρ n).normed volume y * ϕ (t₁ - y)) +
                β * ((ρ n).normed volume y * ϕ (t₂ - y))
            = (ρ n).normed volume y * (α • ϕ (t₁ - y) + β • ϕ (t₂ - y)) := by
                simp only [smul_eq_mul]; ring
          _ ≤ (ρ n).normed volume y * ϕ (α • t₁ + β • t₂ - y) :=
              mul_le_mul_of_nonneg_left hconc_pt hρ_nn
      · have h0 : (ρ n).normed volume y = 0 := by
          rw [← Function.notMem_support, (ρ n).support_normed_eq]
          exact hy
        simp [h0]
    have hCD : ContDiff ℝ 2 (ϕn n) :=
      ((ρ n).hasCompactSupport_normed).contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (ρ n).contDiff_normed hϕ_ext_cont.locallyIntegrable
    have hdiff : ∀ x ∈ I, DifferentiableAt ℝ (ϕn n) x := fun x _ ↦
      (hCD.differentiable (by norm_num)) x
    have hanti : AntitoneOn (deriv (ϕn n)) I := hconc.antitoneOn_deriv hdiff
    have hderiv_cd : ContDiff ℝ 1 (deriv (ϕn n)) := by
      have hfd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (ϕn n) x 1) :=
        (hCD.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      convert hfd using 1
      ext x
      simp
    have hdiff2 : DifferentiableAt ℝ (deriv (ϕn n)) t :=
      (hderiv_cd.differentiable one_ne_zero) t
    have htI : t ∈ I := hIcc_I ht
    have hslope_le : ∀ᶠ s in 𝓝[>] t, slope (deriv (ϕn n)) t s ≤ 0 := by
      have hmem : I ∩ Ioi t ∈ 𝓝[>] t :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htI)) self_mem_nhdsWithin
      filter_upwards [hmem] with s hs
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hanti htI hs.1 hs.2.le))
        (sub_nonneg.2 hs.2.le)
    exact le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.1 hdiff2.hasDerivAt).mono_left
        (nhdsWithin_mono t (fun _ h ↦ ne_of_gt h)))
      hslope_le
  · intro n t
    exact (ρ n).normed_convolution_mem_Icc hϕ_ext_cont.locallyIntegrable (.of_forall hϕ_ext_mem) t
  · intro t ht
    have hrOut : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) := by
      simpa [ρ, mul_one, div_eq_mul_inv] using
        (tendsto_const_nhds (x := η)).mul (tendsto_natCast_add_inv_zero (2 : ℝ))
    have ht_conv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hrOut
      hϕ_ext_cont t
    simpa only [ϕn, ϕ_ext, projIcc_of_mem ha₀b₀ ⟨ha₀a'.le.trans ht.1, ht.2.trans hb'b₀.le⟩] using
      ht_conv

end ConcaveHelpers

/-! ### 3. General Log-Concave Weighted Wirtinger Inequality -/

section GeneralCase

private lemma logConcave_sub_weightedAverage_on_subinterval {a b a' b' : ℝ}
    (haa' : a < a') (ha'b' : a' < b') (hb'b : b' < b)
    {w : ℝ → ℝ≥0∞} (hw : TauCeti.LogConcave w)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hw_top : ∀ t ∈ Ioo a b, w t < ⊤)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc a' b', HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a' b')) :
    let m := (∫ t in a'..b', g t * (w t).toReal) / ∫ t in a'..b', (w t).toReal
    ∫ t in a'..b', (g t - m) ^ 2 * (w t).toReal ≤
      ((b' - a') / Real.pi) ^ 2 * ∫ t in a'..b', g' t ^ 2 * (w t).toReal := by
  have hϕ_conc := log_toReal_concaveOn_Ioo hw hw_pos hw_top
  obtain ⟨ϕn, C_low, C_high, hϕn_cd, hϕn_dd, hϕn_bdd, hϕn_tend⟩ :=
    smooth_concave_mollification haa' ha'b' hb'b hϕ_conc
  let wn : ℕ → ℝ → ℝ := fun n t ↦ Real.exp (ϕn n t)
  let w_r : ℝ → ℝ := fun t ↦ (w t).toReal
  have hw_cont : ContinuousOn w_r (Icc a' b') :=
    (logConcave_toReal_continuousOn_Ioo hw hw_pos hw_top).mono
      (fun t ht ↦ ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩)
  have hg_cont : ContinuousOn g (Icc a' b') :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hIoc_sub : Ioc a' b' ⊆ Icc a' b' := Ioc_subset_Icc_self
  have hwn_tend : ∀ t ∈ Icc a' b', Tendsto (fun n ↦ wn n t) atTop (𝓝 (w_r t)) := by
    intro t ht
    have hwt : 0 < w_r t :=
      ENNReal.toReal_pos (hw_pos t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩).ne'
        (hw_top t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩).ne
    have hlim : Tendsto (fun n ↦ Real.exp (ϕn n t)) atTop (𝓝 (Real.exp (Real.log (w t).toReal))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (hϕn_tend t ht)
    simpa only [wn, w_r, Real.exp_log hwt] using hlim
  have hwn_bdd : ∀ n t, t ∈ Icc a' b' → ‖wn n t‖ ≤ Real.exp C_high := by
    intro n t _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (hϕn_bdd n t).2
  have hwn_meas : ∀ n, AEStronglyMeasurable (wn n) (volume.restrict (Ioc a' b')) := fun n ↦
    (Real.continuous_exp.comp (hϕn_cd n).continuous).aestronglyMeasurable
  have hw_int : Tendsto (fun n ↦ ∫ t in a'..b', wn n t) atTop (𝓝 (∫ t in a'..b', w_r t)) := by
    simp_rw [intervalIntegral.integral_of_le ha'b'.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp C_high) hwn_meas
      (integrableOn_const (by simp))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht ↦ hwn_bdd n t (hIoc_sub ht)))
      ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht ↦ hwn_tend t (hIoc_sub ht)))
  have hw_pos_int : 0 < ∫ t in a'..b', w_r t := by
    rw [intervalIntegral.integral_of_le ha'b'.le]
    have hcont_pos : ∀ t ∈ Icc a' b', 0 < w_r t := fun t ht ↦
      ENNReal.toReal_pos (hw_pos t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩).ne'
        (hw_top t ⟨haa'.trans_le ht.1, ht.2.trans_lt hb'b⟩).ne
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hw_cont.integrableOn_Icc.mono_set
      hIoc_sub)).2 ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht ↦ (hcont_pos t (hIoc_sub ht)).le)
    · have hsub : Ioo a' b' ⊆ Function.support w_r ∩ Ioc a' b' := fun t ht ↦
        ⟨(hcont_pos t (Ioo_subset_Icc_self ht)).ne', Ioo_subset_Ioc_self ht⟩
      exact (measure_mono hsub).trans_lt' (by simp [ha'b'])
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨Mg', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  have hgw_int : Tendsto (fun n ↦ ∫ t in a'..b', g t * wn n t) atTop
      (𝓝 (∫ t in a'..b', g t * w_r t)) := by
    simp_rw [intervalIntegral.integral_of_le ha'b'.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mg * Real.exp C_high)
      (fun n ↦ ((hg_cont.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc).mul (hwn_meas n))
      (integrableOn_const (by simp))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul (hMg t (hIoc_sub ht)) (hwn_bdd n t (hIoc_sub ht)) (norm_nonneg _)
          ((norm_nonneg _).trans (hMg t (hIoc_sub ht)))))
      ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht ↦ tendsto_const_nhds.mul (hwn_tend t (hIoc_sub ht))))
  let mn : ℕ → ℝ := fun n ↦ (∫ t in a'..b', g t * wn n t) / ∫ t in a'..b', wn n t
  let m : ℝ := (∫ t in a'..b', g t * w_r t) / ∫ t in a'..b', w_r t
  have hmk_tend : Tendsto mn atTop (𝓝 m) := hgw_int.div hw_int hw_pos_int.ne'
  have h_each : ∀ n : ℕ, ∫ t in a'..b', (g t - mn n) ^ 2 * wn n t ≤
      ((b' - a') / Real.pi) ^ 2 * ∫ t in a'..b', g' t ^ 2 * wn n t := by
    intro n
    have hg_sub : ∀ t ∈ Icc a' b', HasDerivAt (fun s ↦ g s - mn n) (g' t) t :=
      fun t ht ↦ (hg t ht).sub_const (mn n)
    have hϕ_d : ∀ t ∈ Icc a' b', HasDerivAt (ϕn n) (deriv (ϕn n) t) t := fun t _ ↦
      (((hϕn_cd n).differentiable (by norm_num)) t).hasDerivAt
    have hderiv_cd : ContDiff ℝ 1 (deriv (ϕn n)) := by
      have hfd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (ϕn n) x 1) :=
        ((hϕn_cd n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      convert hfd using 1
      ext x
      simp
    have hϕ'_d : ∀ t ∈ Icc a' b',
        HasDerivAt (deriv (ϕn n)) (deriv (deriv (ϕn n)) t) t := fun t _ ↦
      ((hderiv_cd.differentiable one_ne_zero) t).hasDerivAt
    have hϕ''_c : ContinuousOn (deriv (deriv (ϕn n))) (Icc a' b') := by
      have hfd : Continuous (fun x ↦ fderiv ℝ (deriv (ϕn n)) x 1) :=
        (hderiv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have heq : deriv (deriv (ϕn n)) = fun x ↦ fderiv ℝ (deriv (ϕn n)) x 1 := by
        ext x; simp
      rw [heq]
      exact hfd.continuousOn
    have hwn_pos : 0 < ∫ t in a'..b', wn n t := by
      refine intervalIntegral.integral_pos ha'b'
        (Real.continuous_exp.comp (hϕn_cd n).continuous).continuousOn
        (fun t _ ↦ (Real.exp_pos _).le) ⟨a', left_mem_Icc.2 ha'b'.le, Real.exp_pos _⟩
    have hint_n : ∫ t in a'..b', (g t - mn n) * Real.exp (ϕn n t) = 0 := by
      have hwn_cont : Continuous (wn n) := Real.continuous_exp.comp (hϕn_cd n).continuous
      have hi1 : IntervalIntegrable (fun t ↦ g t * wn n t) volume a' b' :=
        (hg_cont.mul hwn_cont.continuousOn).intervalIntegrable_of_Icc ha'b'.le
      have hi2 : IntervalIntegrable (fun t ↦ mn n * wn n t) volume a' b' :=
        (continuousOn_const.mul hwn_cont.continuousOn).intervalIntegrable_of_Icc ha'b'.le
      have heq : (fun t ↦ (g t - mn n) * Real.exp (ϕn n t)) =
          fun t ↦ g t * wn n t - mn n * wn n t := by
        ext t; simp [wn]; ring
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      dsimp only [mn]
      rw [div_mul_cancel₀ _ hwn_pos.ne', sub_self]
    exact smooth_logConcave_wirtinger ha'b' hg_sub hg' hϕ_d hϕ'_d hϕ''_c (hϕn_dd n) hint_n
  obtain ⟨Cm, hCm⟩ := tendsto_norm_bddAbove hmk_tend
  have hLHS_tend : Tendsto (fun n ↦ ∫ t in a'..b', (g t - mn n) ^ 2 * wn n t) atTop
      (𝓝 (∫ t in a'..b', (g t - m) ^ 2 * w_r t)) := by
    simp_rw [intervalIntegral.integral_of_le ha'b'.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (Mg + Cm) ^ 2 * Real.exp C_high)
      (fun n ↦ ((((hg_cont.sub continuousOn_const).pow 2).mono
        hIoc_sub).aestronglyMeasurable measurableSet_Ioc).mul (hwn_meas n))
      (integrableOn_const (by simp))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_pow]
        have hsub : |g t - mn n| ≤ Mg + Cm := calc
          |g t - mn n| ≤ ‖g t‖ + ‖mn n‖ := by
            simpa [Real.norm_eq_abs] using norm_sub_le (g t) (mn n)
          _ ≤ Mg + Cm := add_le_add (hMg t (hIoc_sub ht)) (hCm n)
        have hsq : |g t - mn n| ^ 2 ≤ (Mg + Cm) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsub 2
        exact mul_le_mul hsq (hwn_bdd n t (hIoc_sub ht)) (norm_nonneg _)
          (by positivity)))
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦
        ((tendsto_const_nhds.sub hmk_tend).pow 2).mul (hwn_tend t (hIoc_sub ht))))
  have hRHS_tend : Tendsto (fun n ↦ ((b' - a') / Real.pi) ^ 2 * ∫ t in a'..b', g' t ^ 2 * wn n t)
      atTop (𝓝 (((b' - a') / Real.pi) ^ 2 * ∫ t in a'..b', g' t ^ 2 * w_r t)) := by
    refine tendsto_const_nhds.mul ?_
    simp_rw [intervalIntegral.integral_of_le ha'b'.le]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mg' ^ 2 * Real.exp C_high)
      (fun n ↦ (((hg'.pow 2).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc).mul
        (hwn_meas n))
      (integrableOn_const (by simp))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_pow]
        have hsq : |g' t| ^ 2 ≤ Mg' ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMg' t (hIoc_sub ht)) 2
        exact mul_le_mul hsq (hwn_bdd n t (hIoc_sub ht)) (norm_nonneg _) (by positivity)))
      ((ae_restrict_iff' measurableSet_Ioc).2
        (.of_forall fun t ht ↦ tendsto_const_nhds.mul (hwn_tend t (hIoc_sub ht))))
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (.of_forall h_each)

private lemma tendsto_intervalIntegral_subinterval_of_bdd {a b : ℝ} (hab : a < b)
    (ak bk : ℕ → ℝ) (hak : ∀ k, a < ak k) (hbk : ∀ k, bk k < b) (hak_bk : ∀ k, ak k < bk k)
    (hak_tend : Tendsto ak atTop (𝓝 a)) (hbk_tend : Tendsto bk atTop (𝓝 b))
    {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) (volume.restrict (Ioo a b)))
    (hf_bdd : ∀ k, ∀ t ∈ Ioo a b, ‖f k t‖ ≤ C)
    (hf_tend : ∀ t ∈ Ioo a b, Tendsto (fun k ↦ f k t) atTop (𝓝 (f₀ t))) :
    Tendsto (fun k ↦ ∫ t in ak k..bk k, f k t) atTop (𝓝 (∫ t in a..b, f₀ t)) := by
  have h_ind_tend : ∀ t ∈ Ioo a b,
      Tendsto (fun k ↦ (Ioc (ak k) (bk k)).indicator (fun _ ↦ (1 : ℝ)) t) atTop (𝓝 1) := by
    intro t ht
    have hev1 : ∀ᶠ k in atTop, ak k < t := hak_tend.eventually (gt_mem_nhds ht.1)
    have hev2 : ∀ᶠ k in atTop, t ≤ bk k :=
      (hbk_tend.eventually (lt_mem_nhds ht.2)).mono fun _ h ↦ h.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev1, hev2] with k hk1 hk2
    have hmem : t ∈ Ioc (ak k) (bk k) := ⟨hk1, hk2⟩
    rw [indicator_of_mem hmem]
  have h_ind_eq : ∀ k : ℕ,
      ∫ t in ak k..bk k, f k t = ∫ t, (Ioc (ak k) (bk k)).indicator (f k) t := fun k ↦ by
    rw [intervalIntegral.integral_of_le (hak_bk k).le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  have h_ab_eq : ∫ t in a..b, f₀ t = ∫ t, (Ioo a b).indicator f₀ t := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
  simp_rw [h_ind_eq, h_ab_eq]
  refine tendsto_integral_of_dominated_convergence ((Ioo a b).indicator fun _ ↦ C)
    (fun k ↦ ?_) ((integrableOn_const (by simp [Real.volume_Ioo])).integrable_indicator
      measurableSet_Ioo)
    (fun k ↦ Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun t ↦ ?_)
  · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
    have hsub : Ioc (ak k) (bk k) ⊆ Ioo a b :=
      fun t ht ↦ ⟨(hak k).trans ht.1, ht.2.trans_lt (hbk k)⟩
    exact (hf_meas k).mono_measure (Measure.restrict_mono hsub le_rfl)
  · by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      by_cases hk : t ∈ Ioc (ak k) (bk k)
      · rw [indicator_of_mem hk]
        exact hf_bdd k t ht
      · rw [indicator_of_notMem hk, norm_zero]
        exact hC
    · have hnot : t ∉ Ioc (ak k) (bk k) := fun hk ↦
        ht ⟨(hak k).trans hk.1, hk.2.trans_lt (hbk k)⟩
      simp [indicator_of_notMem ht, indicator_of_notMem hnot]
  · by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
      have h1 := (h_ind_tend t ht).mul (hf_tend t ht)
      simp only [one_mul] at h1
      exact h1.congr fun k ↦ by
        by_cases hk : t ∈ Ioc (ak k) (bk k) <;> simp [indicator, hk]
    · have hnot : ∀ k, t ∉ Ioc (ak k) (bk k) := fun k hk ↦
        ht ⟨(hak k).trans hk.1, hk.2.trans_lt (hbk k)⟩
      simp only [indicator_of_notMem ht]
      exact tendsto_const_nhds.congr fun k ↦ (indicator_of_notMem (hnot k) _).symm

private lemma logConcave_sub_weightedAverage_wirtinger_core {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ≥0∞} (hw : TauCeti.LogConcave w)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hw_top : ∀ t ∈ Ioo a b, w t < ⊤)
    {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Ioo a b))
    (hg'_bdd : ∃ Mg' : ℝ, ∀ t ∈ Ioo a b, ‖g' t‖ ≤ Mg') :
    let m := (∫ t in a..b, g t * (w t).toReal) / ∫ t in a..b, (w t).toReal
    ∫ t in a..b, (g t - m) ^ 2 * (w t).toReal ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, g' t ^ 2 * (w t).toReal := by
  obtain ⟨Mw, hMw, hw_bdd⟩ := logConcave_toReal_bddAbove_Ioo hab hw hw_pos hw_top
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨Mg', hMg'⟩ := hg'_bdd
  have hMg_nn : 0 ≤ Mg := (norm_nonneg (g a)).trans (hMg a (left_mem_Icc.2 hab.le))
  have hm_pt : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hMg'_nn : 0 ≤ Mg' := (norm_nonneg (g' ((a + b) / 2))).trans (hMg' _ hm_pt)
  let w_r : ℝ → ℝ := fun t ↦ (w t).toReal
  have hw_cont : ContinuousOn w_r (Ioo a b) := logConcave_toReal_continuousOn_Ioo hw hw_pos hw_top
  have hw_meas : AEStronglyMeasurable w_r (volume.restrict (Ioo a b)) :=
    hw_cont.aestronglyMeasurable measurableSet_Ioo
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a b)) :=
    (hg_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hg'_meas : AEStronglyMeasurable g' (volume.restrict (Ioo a b)) :=
    hg'_cont.aestronglyMeasurable measurableSet_Ioo
  have hw_nn : ∀ t ∈ Ioo a b, 0 < w_r t := fun t ht ↦
    ENNReal.toReal_pos (hw_pos t ht).ne' (hw_top t ht).ne
  let δ := b - a
  have hδ : 0 < δ := sub_pos.2 hab
  let ak : ℕ → ℝ := fun k ↦ a + δ / (2 * ((k : ℝ) + 3))
  let bk : ℕ → ℝ := fun k ↦ b - δ / (2 * ((k : ℝ) + 3))
  have hak_lt : ∀ k, a < ak k := fun k ↦ by
    dsimp [ak]
    have : 0 < δ / (2 * ((k : ℝ) + 3)) := by positivity
    linarith
  have hbk_gt : ∀ k, bk k < b := fun k ↦ by
    dsimp [bk]
    have : 0 < δ / (2 * ((k : ℝ) + 3)) := by positivity
    linarith
  have hak_bk : ∀ k, ak k < bk k := fun k ↦ by
    dsimp [ak, bk, δ]
    have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have : (b - a) / (2 * ((k : ℝ) + 3)) ≤ (b - a) / 6 := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hhalf_tend : Tendsto (fun k : ℕ ↦ δ / (2 * ((k : ℝ) + 3))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ δ / (2 * ((k : ℝ) + 3))) =
        fun k : ℕ ↦ (δ / 2) * (1 / ((k : ℝ) + 3)) := by
      ext k; field_simp
    rw [heq]
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := δ / 2)).mul (tendsto_natCast_add_inv_zero 3)
  have hak_tend : Tendsto ak atTop (𝓝 a) := by
    simpa only [ak, add_zero] using tendsto_const_nhds.add hhalf_tend
  have hbk_tend : Tendsto bk atTop (𝓝 b) := by
    simpa only [bk, sub_zero] using tendsto_const_nhds.sub hhalf_tend
  have hw_k_tend : Tendsto (fun k ↦ ∫ t in ak k..bk k, w_r t) atTop (𝓝 (∫ t in a..b, w_r t)) :=
    tendsto_intervalIntegral_subinterval_of_bdd hab ak bk hak_lt hbk_gt hak_bk hak_tend hbk_tend
      hMw.le (fun _ ↦ hw_meas)
      (fun _ t ht ↦ by rw [Real.norm_of_nonneg (hw_nn t ht).le]; exact hw_bdd t ht)
      (fun t _ ↦ tendsto_const_nhds)
  have hw_pos_int : 0 < ∫ t in a..b, w_r t := by
    have h0 : 0 < ∫ t in ak 0..bk 0, w_r t := by
      refine intervalIntegral.integral_pos (hak_bk 0)
        (hw_cont.mono (fun t ht ↦ ⟨(hak_lt 0).trans_le ht.1, ht.2.trans_lt (hbk_gt 0)⟩))
        (fun t ht ↦ (hw_nn t ⟨(hak_lt 0).trans ht.1, ht.2.trans_lt (hbk_gt 0)⟩).le)
        ⟨ak 0, left_mem_Icc.2 (hak_bk 0).le, hw_nn _ ⟨hak_lt 0, (hak_bk 0).trans (hbk_gt 0)⟩⟩
    have hle : ∫ t in ak 0..bk 0, w_r t ≤ ∫ t in a..b, w_r t := by
      rw [intervalIntegral.integral_of_le (hak_bk 0).le, intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have hsub : Ioo (ak 0) (bk 0) ⊆ Ioo a b :=
        fun t ht ↦ ⟨lt_trans (hak_lt 0) ht.1, lt_trans ht.2 (hbk_gt 0)⟩
      refine setIntegral_mono_set ?_ ?_ hsub.eventuallySubset
      · refine IntegrableOn.of_bound (by simp [Real.volume_Ioo]) hw_meas Mw ?_
        refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ ?_)
        rw [Real.norm_of_nonneg (hw_nn t ht).le]
        exact hw_bdd t ht
      · exact (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht ↦ (hw_nn t ht).le)
    exact h0.trans_le hle
  have hgw_k_tend : Tendsto (fun k ↦ ∫ t in ak k..bk k, g t * w_r t) atTop
      (𝓝 (∫ t in a..b, g t * w_r t)) :=
    tendsto_intervalIntegral_subinterval_of_bdd hab ak bk hak_lt hbk_gt hak_bk hak_tend hbk_tend
      (mul_nonneg hMg_nn hMw.le) (fun _ ↦ hg_meas.mul hw_meas)
      (fun _ t ht ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw_nn t ht).le]
        exact mul_le_mul (hMg t (Ioo_subset_Icc_self ht)) (hw_bdd t ht) (hw_nn t ht).le hMg_nn)
      (fun t _ ↦ tendsto_const_nhds)
  let mk : ℕ → ℝ := fun k ↦ (∫ t in ak k..bk k, g t * w_r t) / ∫ t in ak k..bk k, w_r t
  let m : ℝ := (∫ t in a..b, g t * w_r t) / ∫ t in a..b, w_r t
  have hmk_tend : Tendsto mk atTop (𝓝 m) := hgw_k_tend.div hw_k_tend hw_pos_int.ne'
  obtain ⟨Cm, hCm⟩ := tendsto_norm_bddAbove hmk_tend
  have hCm_nn : 0 ≤ Cm := (norm_nonneg (mk 0)).trans (hCm 0)
  have h_each : ∀ k : ℕ, ∫ t in ak k..bk k, (g t - mk k) ^ 2 * w_r t ≤
      ((bk k - ak k) / Real.pi) ^ 2 * ∫ t in ak k..bk k, g' t ^ 2 * w_r t := by
    intro k
    have hg_k : ∀ t ∈ Icc (ak k) (bk k), HasDerivAt g (g' t) t :=
      fun t ht ↦ hg t ⟨(hak_lt k).trans_le ht.1, ht.2.trans_lt (hbk_gt k)⟩
    have hg'_k : ContinuousOn g' (Icc (ak k) (bk k)) :=
      hg'_cont.mono fun t ht ↦ ⟨(hak_lt k).trans_le ht.1, ht.2.trans_lt (hbk_gt k)⟩
    exact logConcave_sub_weightedAverage_on_subinterval (hak_lt k) (hak_bk k) (hbk_gt k)
      hw hw_pos hw_top hg_k hg'_k
  have hLHS_tend : Tendsto (fun k ↦ ∫ t in ak k..bk k, (g t - mk k) ^ 2 * w_r t) atTop
      (𝓝 (∫ t in a..b, (g t - m) ^ 2 * w_r t)) :=
    tendsto_intervalIntegral_subinterval_of_bdd hab ak bk hak_lt hbk_gt hak_bk hak_tend hbk_tend
      (mul_nonneg (sq_nonneg _) hMw.le)
      (fun k ↦ ((hg_meas.sub aestronglyMeasurable_const).pow 2).mul hw_meas)
      (fun k t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (hw_nn t ht).le]
        have hsub : |g t - mk k| ≤ Mg + Cm := calc
          |g t - mk k| ≤ ‖g t‖ + ‖mk k‖ := by
            simpa [Real.norm_eq_abs] using norm_sub_le (g t) (mk k)
          _ ≤ Mg + Cm := add_le_add (hMg t (Ioo_subset_Icc_self ht)) (hCm k)
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsub 2) (hw_bdd t ht)
          (hw_nn t ht).le (sq_nonneg _))
      (fun t _ ↦ ((tendsto_const_nhds.sub hmk_tend).pow 2).mul tendsto_const_nhds)
  have hRHS_tend : Tendsto (fun k ↦ ((bk k - ak k) / Real.pi) ^ 2 *
      ∫ t in ak k..bk k, g' t ^ 2 * w_r t) atTop
      (𝓝 (((b - a) / Real.pi) ^ 2 * ∫ t in a..b, g' t ^ 2 * w_r t)) := by
    have hconst : Tendsto (fun k ↦ ((bk k - ak k) / Real.pi) ^ 2) atTop
        (𝓝 (((b - a) / Real.pi) ^ 2)) :=
      (((hbk_tend.sub hak_tend).div_const Real.pi).pow 2)
    refine hconst.mul (tendsto_intervalIntegral_subinterval_of_bdd hab ak bk hak_lt hbk_gt hak_bk
      hak_tend hbk_tend (mul_nonneg (sq_nonneg _) hMw.le)
      (fun _ ↦ (hg'_meas.pow 2).mul hw_meas)
      (fun _ t ht ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (hw_nn t ht).le]
        have hsq : |g' t| ^ 2 ≤ Mg' ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hMg' t ht) 2
        exact mul_le_mul hsq (hw_bdd t ht) (hw_nn t ht).le (sq_nonneg _))
      (fun t _ ↦ tendsto_const_nhds))
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (.of_forall h_each)

/-- **Log-concave weighted Wirtinger inequality with weighted average** (`a < b`):
for a `LogConcave` weight `w` positive and finite on `(a, b)` and `g ∈ C¹([a, b])`, subtracting
the `w`-weighted average `m = (∫ t in a..b, g t * (w t).toReal) / ∫ t in a..b, (w t).toReal`
gives
`∫ t in a..b, (g t - m) ^ 2 * (w t).toReal ≤`
`((b - a) / π) ^ 2 * ∫ t in a..b, g' t ^ 2 * (w t).toReal`. -/
theorem logConcave_sub_weightedAverage_wirtinger {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ≥0∞} (hw : TauCeti.LogConcave w)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hw_top : ∀ t ∈ Ioo a b, w t < ⊤)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b)) :
    let m := (∫ t in a..b, g t * (w t).toReal) / ∫ t in a..b, (w t).toReal
    ∫ t in a..b, (g t - m) ^ 2 * (w t).toReal ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, g' t ^ 2 * (w t).toReal := by
  have hg_cont : ContinuousOn g (Icc a b) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨Mg', hMg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  exact logConcave_sub_weightedAverage_wirtinger_core hab hw hw_pos hw_top hg_cont
    (fun t ht ↦ hg t (Ioo_subset_Icc_self ht)) (hg'.mono Ioo_subset_Icc_self)
    ⟨Mg', fun t ht ↦ hMg' t (Ioo_subset_Icc_self ht)⟩

/-- **Log-concave weighted Wirtinger inequality (`HasDerivAt` form)** (`a < b`):
for a `LogConcave` weight `w` positive and finite on `(a, b)` and `g` with continuous derivative
`g'` on `[a, b]` satisfying `∫ t in a..b, g t * (w t).toReal = 0`,
`∫ t in a..b, g t ^ 2 * (w t).toReal ≤ ((b - a) / π) ^ 2 * ∫ t in a..b, g' t ^ 2 * (w t).toReal`. -/
theorem logConcave_wirtinger_of_hasDerivAt {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ≥0∞} (hw : TauCeti.LogConcave w)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hw_top : ∀ t ∈ Ioo a b, w t < ⊤)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Icc a b))
    (hint : ∫ t in a..b, g t * (w t).toReal = 0) :
    ∫ t in a..b, g t ^ 2 * (w t).toReal ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, g' t ^ 2 * (w t).toReal := by
  have h := logConcave_sub_weightedAverage_wirtinger hab hw hw_pos hw_top hg hg'
  simpa only [hint, zero_div, sub_zero] using h

/-- **Log-concave weighted Wirtinger inequality (`ContDiffOn ℝ 1` form)** (`a < b`):
for a `LogConcave` weight `w` positive and finite on `(a, b)` and `g ∈ C¹([a, b])` with
`∫ t in a..b, g t * (w t).toReal = 0`,
`∫ t in a..b, g t ^ 2 * (w t).toReal ≤`
`((b - a) / π) ^ 2 * ∫ t in a..b, deriv g t ^ 2 * (w t).toReal`. -/
theorem logConcave_wirtinger_of_contDiffOn {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ≥0∞} (hw : TauCeti.LogConcave w)
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t) (hw_top : ∀ t ∈ Ioo a b, w t < ⊤)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc a b))
    (hint : ∫ t in a..b, g t * (w t).toReal = 0) :
    ∫ t in a..b, g t ^ 2 * (w t).toReal ≤
      ((b - a) / Real.pi) ^ 2 * ∫ t in a..b, deriv g t ^ 2 * (w t).toReal := by
  have hg_cont : ContinuousOn g (Icc a b) := hg.continuousOn
  have hg_oo : ContDiffOn ℝ 1 g (Ioo a b) := hg.mono Ioo_subset_Icc_self
  have hg_deriv : ∀ t ∈ Ioo a b, HasDerivAt g (deriv g t) t := fun t ht ↦
    ((hg_oo.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
  have hg'_cont : ContinuousOn (deriv g) (Ioo a b) := by
    have hcont := (hg_oo.continuousOn_derivWithin (uniqueDiffOn_Ioo a b) le_rfl)
    refine hcont.congr fun t ht ↦ ?_
    exact (derivWithin_of_isOpen isOpen_Ioo ht).symm
  have hg'_bdd : ∃ Mg' : ℝ, ∀ t ∈ Ioo a b, ‖deriv g t‖ ≤ Mg' := by
    have hdw_cont : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
      hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdw_cont
    refine ⟨M, fun t ht ↦ ?_⟩
    have heq : deriv g t = derivWithin g (Icc a b) t := by
      have h1 := ((hg_oo.differentiableOn one_ne_zero t ht).differentiableAt
        (isOpen_Ioo.mem_nhds ht)).hasDerivAt
      exact ((h1.hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc hab) t (Ioo_subset_Icc_self ht))).symm
    rw [heq]
    exact hM t (Ioo_subset_Icc_self ht)
  have h := logConcave_sub_weightedAverage_wirtinger_core hab hw hw_pos hw_top hg_cont
    hg_deriv hg'_cont hg'_bdd
  simpa only [hint, zero_div, sub_zero] using h

end GeneralCase

end ConvexPoincare
